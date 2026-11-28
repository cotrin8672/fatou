include("bridge.jl")
using .FatouCompilerSnapshot
module CompilerHintFixture end
infer(receipt, f, sig) = FatouCompilerSnapshot.types_for(receipt, f, sig)
receipt = load_trusted!(CompilerHintFixture, joinpath(@__DIR__, "fixture.jl"))

output = infer(receipt, CompilerHintFixture.callers, Tuple{})
@assert length(output.hints) == 5
@assert only(filter(x->x.kind=="return", output.hints)).inferredType ==
    "Tuple{Int64, Float64, Int64, Float64}"
@assert only(filter(x->x.anchor=="β",output.hints)).inferredType == "Float64"
@assert only(infer(receipt, CompilerHintFixture.scaled,Tuple{Int}).hints).inferredType == "Int64"
@assert only(infer(receipt, CompilerHintFixture.scaled,Tuple{Float64}).hints).inferredType == "Float64"
@assert only(infer(receipt, CompilerHintFixture.branch,Tuple{Bool}).hints).inferredType == "Union{Missing, Int64}"

@assert map(x->x.inferredType, infer(receipt, CompilerHintFixture.any_input,Tuple{Vector{Any}}).hints) == ["Any", "Any"]
@assert only(infer(receipt, CompilerHintFixture.no_normal_return,Tuple{}).hints).inferredType == "Union{}"
@assert only(infer(receipt, CompilerHintFixture.maybe_none,Tuple{Bool}).hints).inferredType == "Union{Nothing, Int64}"

# Unrelated definitions do not invalidate the exact method source receipt.
Core.eval(CompilerHintFixture, :(world_change_sentinel(x) = x))
@assert length(infer(receipt, CompilerHintFixture.callers,Tuple{}).hints) == 5
# A changed candidate cannot be attached to the old source receipt.
Core.eval(CompilerHintFixture, :(callers() = :replacement))
stale = try
    infer(receipt, CompilerHintFixture.callers,Tuple{})
    false
catch e
    e isa ArgumentError && occursin("recorded source load", string(e))
end
@assert stale
# Preserve exact source spelling even when Julia normalizes identifier symbols.
mktempdir() do dir
    source = "function optical()\r\n    ûₖ = 2.0\r\n    P̃ₖᵘ = 3.0\r\n    δ′ = 4.0\r\n    return ûₖ + P̃ₖᵘ + δ′\r\nend\r\n"
    file = joinpath(dir, "unicode.jl")
    write(file, source)
    receipt = load_trusted!(CompilerHintFixture, file)
    result = Base.invokelatest() do
        infer(receipt, CompilerHintFixture.optical, Tuple{})
    end
    @assert result.source == replace(source, "\r\n" => "\n")
    for name in ["ûₖ", "P̃ₖᵘ", "δ′"]
        hint = only(filter(x -> x.anchor == name, result.hints))
        @assert hint.inferredType == "Float64"
        @assert String(collect(codeunits(result.source))[hint.startByte+1:hint.endByte]) == name
    end
end
println("bridge: concrete specializations, Any, bottom, small Union, UTF-8 and stale world passed")

F = CompilerHintFixture
kind(r, code) = filter(d -> d.kind == code, r.diagnostics)
boxed(r) = kind(r, "boxedCapture")
dispatched(r) = kind(r, "runtimeDispatch")
assignment_box = only(boxed(infer(receipt, F.closure_factory, Tuple{Int})))
@assert assignment_box.anchor == assignment_box.binding == "work"
step! = F.closure_factory(1)
closure = infer(receipt, step!, Tuple{typeof(F.perf_kernel)})
@assert only(boxed(closure)).anchor == "step!"
@assert only(boxed(closure)).binding == "work"
@assert strip(only(dispatched(closure)).anchor) == "work = f(work)"
performance = infer(receipt, F.performance, Tuple{Vector{Any}})
@assert strip(only(dispatched(performance)).anchor) == "result = perf_kernel(𐐀) + perf_kernel(𐐀)"
@assert any(h -> h.anchor == "𐐀" && h.inferredType == "Any", performance.hints)
@assert length(dispatched(infer(receipt, F.apply_callback, Tuple{F.ErasedCallback, Int}))) == 1
@assert length(dispatched(infer(receipt, F.apply_field, Tuple{F.AbstractField}))) == 1
for (f, args) in [
    (F.performance, Tuple{Vector{Int}}),
    (F.apply_callback, Tuple{F.ConcreteCallback{typeof(F.perf_kernel)}, Int}),
    (F.any_input, Tuple{Vector{Any}}),
    (F.maybe_none, Tuple{Bool}),
    (F.split_union, Tuple{Bool}),
    (F.ambiguous_macro, Tuple{Vector{Any}}),
    (F.inline_only, Tuple{Vector{Any}}),
]
    @assert isempty(dispatched(infer(receipt, f, args))) (f, args)
end
for report in (performance, closure)
    for d in report.diagnostics
        @assert String(collect(codeunits(report.source))[d.startByte+1:d.endByte]) == d.anchor
    end
end
println("bridge: captured boxes, dynamic calls in three patterns, filtering, and diagnostic provenance passed")
