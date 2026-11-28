module FatouCompilerSnapshot

export load_trusted!, export_snapshot

const MAX_SOURCE_BYTES = 1_048_576
const MAX_HINTS = 256
const MAX_DIAGNOSTICS = 256

struct LoadedSource
    path::String
    text::String
    first_world::UInt
    last_world::UInt
end

"""
Explicitly evaluate a trusted file, exactly once, in `mod` and record the
exact bytes passed to Julia. This is an ordinary Julia source-load action,
not a sandbox. Fatou never calls it. Do not use it on an untrusted file.
"""
function load_trusted!(mod::Module, path::AbstractString)
    file = realpath(path)
    text = open(file, "r") do io
        String(read(io, MAX_SOURCE_BYTES + 1))
    end
    isvalid(text) && ncodeunits(text) <= MAX_SOURCE_BYTES ||
        throw(ArgumentError("source is not bounded UTF-8"))
    # Neovim and LSP send LF even when the on-disk Windows buffer uses CRLF.
    # Normalize before loading in Julia as well, so the reported text is still
    # the exact input to include_string, never a post-hoc anchor rewrite.
    text = replace(text, "\r\n" => "\n")
    before = Base.get_world_counter()
    Base.include_string(mod, text, file)
    LoadedSource(file, text, before, Base.get_world_counter())
end

# JSON subset for wire-only, non-executable compiler records. No package install.
function json(io, s::AbstractString)
    print(io, '"')
    for c in s
        if c == '"'
            print(io, "\\\"")
        elseif c == '\\'
            print(io, "\\\\")
        elseif UInt32(c) < 0x20
            print(io, "\\u", string(UInt32(c), base=16, pad=4))
        else
            print(io, c)
        end
    end
    print(io, '"')
end
json(io, n::Int) = print(io, n)
function json(io, a::AbstractVector)
    print(io, '[')
    for (i, value) in enumerate(a)
        i>1 && print(io, ',')
        json(io, value)
    end
    print(io, ']')
end
function json(io, x::NamedTuple)
    print(io, '{')
    for (i, (key,value)) in enumerate(pairs(x))
        i>1 && print(io, ',')
        json(io, String(key)); print(io, ':'); json(io, value)
    end
    print(io, '}')
end

function record(line, offset, sub, t, kind)
    start = offset + first(sub) - 1
    anchor = String(collect(codeunits(line)[sub]))
    (; startByte=start, endByte=start+ncodeunits(anchor), anchor,
        inferredType=sprint(show, t), kind)
end

# Use Julia's identifier grammar to retain exact original source bytes.
function identifier_span(line, start)
    start <= ncodeunits(line) && Base.is_id_start_char(line[start]) || return nothing
    stop = nextind(line, start)
    while stop <= ncodeunits(line) && Base.is_id_char(line[stop])
        stop = nextind(line, stop)
    end
    start:stop-1
end

# A source frame referring to this Method (or its optimized MethodInstance)
# alone is necessary: caller locations with inlined callees are ambiguous.
function source_line(ci, m, i, path, nlines)
    stack = Base.IRShow.buildLineInfoNode(ci.debuginfo, m, i)
    length(stack) == 1 || return nothing
    frame = only(stack)
    owner = frame.method
    (owner === m || (owner isa Core.MethodInstance && owner.def === m)) || return nothing
    String(frame.file) == path || return nothing
    line = Int(frame.line)
    1 <= line <= nlines ? line : nothing
end

function const_callee(c)
    c isa QuoteNode && return c.value
    if c isa GlobalRef && isdefined(c.mod, c.name) && isconst(c.mod, c.name)
        return getfield(c.mod, c.name)
    end
    c
end

function builtin_callee(ci, operand)
    c = const_callee(operand)
    c isa Union{Core.Builtin, Core.IntrinsicFunction} && return true
    lattice = if c isa Core.SSAValue && ci.ssavaluetypes isa AbstractVector
        ci.ssavaluetypes[c.id]
    elseif c isa Core.Argument && ci.slottypes isa AbstractVector
        ci.slottypes[c.n]
    elseif c isa Core.SlotNumber && ci.slottypes isa AbstractVector
        ci.slottypes[c.id]
    end
    lattice isa Core.Const && return lattice.val isa Union{Core.Builtin, Core.IntrinsicFunction}
    lattice isa Type && lattice !== Union{} && lattice <: Union{Core.Builtin, Core.IntrinsicFunction}
end

function macro_lines(text, offsets, nlines)
    js = Base.JuliaSyntax
    tree = js.parseall(js.SyntaxNode, text)
    blocked = falses(nlines)
    function visit(node)
        if string(js.kind(node)) == "macrocall" || string(js.kind(node)) == "string_macro" ||
            string(js.kind(node)) == "cmdstring_macro"
            span = js.byte_range(node)
            a = clamp(searchsortedlast(offsets, first(span) - 1), 1, nlines)
            b = clamp(searchsortedlast(offsets, last(span) - 1), 1, nlines)
            blocked[a:b] .= true
        elseif js.haschildren(node)
            foreach(visit, js.children(node))
        end
    end
    visit(tree)
    blocked
end

function diagnostic(line, offset, span, kind, binding="")
    start = offset + first(span) - 1
    anchor = String(collect(codeunits(line)[span]))
    (; startByte=start, endByte=start+ncodeunits(anchor), anchor, kind, binding)
end

function closure_anchor(line, m)
    header = match(r"^[ \t]*function[ \t]+", line)
    header === nothing && return nothing
    span = identifier_span(line, ncodeunits(header.match) + 1)
    span === nothing && return nothing
    spelling = String(collect(codeunits(line)[span]))
    Meta.parse(spelling; raise=false) === m.name &&
        startswith(SubString(line, last(span)+1), "(") ? span : nothing
end

function safe_anchor(s; allow_tabs=false)
    all(c -> (allow_tabs && c == '\t') ||
        (!iscntrl(c) && !(UInt32(c) in (0x061c, 0xfeff)) &&
        !(0x200b <= UInt32(c) <= 0x200f) && !(0x2028 <= UInt32(c) <= 0x202e) &&
        !(0x2060 <= UInt32(c) <= 0x2069)), s)
end

function types_for(receipt::LoadedSource, f, sig::Type{<:Tuple})
    VERSION == v"1.13.4" ||
        throw(ArgumentError("this example is pinned to Julia 1.13.4 CodeInfo provenance"))
    isconcretetype(sig) || throw(ArgumentError("choose a concrete argument tuple"))
    current = Base.get_world_counter()
    m = which(f, sig)
    if String(m.file) != receipt.path || !(receipt.first_world < m.primary_world <= receipt.last_world)
        throw(ArgumentError("method was not defined by the recorded source load or was replaced"))
    end
    ci, ret = only(Base.code_typed(f, sig; optimize=false, debuginfo=:source, world=current))
    ci isa Core.CodeInfo || throw(ArgumentError("compiler returned no typed IR"))
    optimized, _ = only(Base.code_typed(f, sig; optimize=true, debuginfo=:source, world=current))
    optimized isa Core.CodeInfo || throw(ArgumentError("compiler returned no optimized typed IR"))
    current == Base.get_world_counter() || throw(ArgumentError("Julia world changed during inference"))
    lines = split(receipt.text,'\n')
    offsets = accumulate(+, [0; [ncodeunits(line)+1 for line in lines]])
    entries = NamedTuple[]
    diagnostics = NamedTuple[]
    blocked = macro_lines(receipt.text, offsets, length(lines))
    for (i, stmt) in pairs(ci.code)
        stmt isa Expr && stmt.head === :(=) && stmt.args[1] isa Core.SlotNumber || continue
        name = ci.slotnames[stmt.args[1].id]
        count(==(name), ci.slotnames) == 1 || continue
        ln = source_line(ci, m, i, receipt.path, length(lines))
        ln === nothing && continue
        line = lines[ln]
        parsed = Meta.parse(line; raise=false)
        parsed isa Expr && parsed.head === :(=) && parsed.args[1] === name || continue
        start = findfirst(c -> c != ' ' && c != '\t', line)
        start === nothing && continue
        span = identifier_span(line, start)
        span === nothing && continue
        tail = lstrip(c -> c == ' ' || c == '\t', SubString(line, last(span)+1))
        startswith(tail, "=") && !startswith(tail, "==") && !startswith(tail, "=>") || continue
        rhs = stmt.args[2]
        if !blocked[ln] && rhs isa Expr && rhs.head === :call &&
            length(rhs.args) == 1 && const_callee(rhs.args[1]) === Core.Box
            spelling = String(collect(codeunits(line)[span]))
            safe_anchor(spelling) &&
                push!(diagnostics, diagnostic(line, offsets[ln], span, "boxedCapture", spelling))
        end
        lattice = ci.ssavaluetypes[i]
        t = lattice isa Core.Const ? typeof(lattice.val) : lattice
        t isa Type || continue
        push!(entries, record(line,offsets[ln], span, t, "assignment"))
    end
    # No duplicate hint next to a written return annotation, multiline or macro
    # signature. Establish file and definition line from the actual method.
    method_line = Int(m.line)
    1 <= method_line <= length(lines) || throw(ArgumentError("method source line is outside the receipt"))
    l = lines[method_line]
    if f isa Function && !blocked[method_line]
        span = closure_anchor(l, m)
        if span !== nothing
            for (field, type) in zip(fieldnames(typeof(f)), fieldtypes(typeof(f)))
                type === Core.Box || continue
                binding = String(field)
                id = identifier_span(binding, 1)
                id == 1:ncodeunits(binding) && safe_anchor(binding) || continue
                push!(diagnostics, diagnostic(l, offsets[method_line], span, "boxedCapture", binding))
            end
        end
    end
    warned = Set{Int}()
    for (i, stmt) in pairs(optimized.code)
        stmt isa Expr && stmt.head === :call && !isempty(stmt.args) || continue
        builtin_callee(optimized, stmt.args[1]) && continue
        ln = source_line(optimized, m, i, receipt.path, length(lines))
        ln === nothing && continue
        (blocked[ln] || ln in warned) && continue
        line = lines[ln]
        isempty(strip(line)) && continue
        safe_anchor(line; allow_tabs=true) || continue
        push!(warned, ln)
        push!(diagnostics, diagnostic(line, offsets[ln], 1:ncodeunits(line), "runtimeDispatch"))
    end
    header = match(r"^[ \t]*function[ \t]+", l)
    if header !== nothing && ret isa Type
        name_span = identifier_span(l, ncodeunits(header.match)+1)
        if name_span !== nothing
            spelling = String(collect(codeunits(l)[name_span]))
            tail = SubString(l, last(name_span)+1)
            if Meta.parse(spelling; raise=false) === m.name && occursin(r"^\([^()]*\)[ \t\r]*$", tail)
                i = findlast(==(')'), l)
                push!(entries, record(l, offsets[m.line], i:i, ret, "return"))
            end
        end
    end
    # Ambiguous same-source-position entries are never emitted.
    counts = Dict{Int,Int}()
    for entry in entries
        counts[entry.endByte] = get(counts,entry.endByte,0) + 1
    end
    filter!(entry -> counts[entry.endByte]==1, entries)
    length(entries)<=MAX_HINTS || throw(ArgumentError("too many compiler hints"))
    unique!(diagnostics)
    sort!(diagnostics; by=x -> (x.startByte, x.endByte, x.kind, x.binding))
    resize!(diagnostics, min(length(diagnostics), MAX_DIAGNOSTICS))
    signature = string(m.module, ".", m.name, " ", sig)
    (; source=receipt.text, sourcePath=receipt.path, juliaVersion=string(VERSION), world=string(current), signature, hints=entries, diagnostics)
end

"""
Export a data-only snapshot for one verified loaded method specialization.
Compiler reflection may execute generated functions. Only use this explicit
action in a session and environment you trust. No evaluation of CLI/editor
strings takes place during export. Source gets sent only to the local LSP
client you explicitly import it into.
"""
function export_snapshot(io::IO, receipt::LoadedSource, f, sig::Type{<:Tuple})
    json(io, types_for(receipt,f,sig))
    println(io)
end
end # module
