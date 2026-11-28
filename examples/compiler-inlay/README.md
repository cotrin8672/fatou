# Opt-in Julia compiler hints and performance diagnostics

This is an experimental example; Fatou never launches Julia or loads your
workspace to obtain a hint. Until an explicit compiler watch or import, Julia source gets no
compiler type hints from this provider. The existing Project TOML hints are unchanged.

## Ordinary Julia inlay hints (no execution)

Enable your editor's standard LSP inlay hint UI. For example, in Neovim
0.11+ the session-only command is `:lua vim.lsp.inlay_hint.enable(true)`.
Julia buffers automatically show **static initializer types** such as
`::Int`, `::Float64`, and selected standard `Vector{T}(undef, length(...))`
constructors. The tooltip says these are static, not compiler results.
Fatou omits unknown calls, later reassignments, and conditional or loop-local initializers
rather than making a claim about an inferred type. These basic hints never
launch Julia. Follow the next section for real Julia compiler inference.

## Neovim: continuously show actual compiler hints

1. Open the exact bundled `examples/compiler-inlay/fixture.jl` in Neovim
   0.11+ with Fatou attached. Put Julia 1.13.4 on PATH.
2. Run `:luafile /absolute/path/to/examples/compiler-inlay/nvim.lua`.
   This is session-only and makes no configuration changes.
3. Run `:FatouCompilerHintsWatch`. For the bundled fixture, choose
   `callers` and the argument type `Tuple{}`; for your own code, enter
   a function and concrete argument tuple (e.g. `MyModule.solve` and
   `Tuple{Vector{Float64}}`). Confirm once if you trust the file.
   No custom Julia file or JSON report is necessary. On each save, a fresh
   Julia subprocess updates the compiler type hints and performance diagnostics asynchronously.
   Unsaved changes invalidate old hints; source is never executed on
   keystrokes. Use `:FatouCompilerHintsClear` to stop the watch and clear
   the results. One watch per Fatou client is supported.

   The default driver **loads your saved source** in a local Julia process.
   This can execute top-level code, macros or generated functions. Do not
   approve untrusted source or a file that starts a simulation at top level.
   For such simulations, place the reusable definitions in a library file.

For advanced setup, `:FatouCompilerHintsWatch /path/to/my-driver.jl` uses
your explicitly trusted driver, modeled on `watch-demo.jl`. It receives
the absolute buffer filename as its only argument, runs in the nearest
Julia project found by walking up from the buffer, and must emit exactly
one snapshot on stdout. Keep logging on stderr. This supports setups
such as closure specialization, where the driver may construct a closure
but inspect rather than run its body.

## Performance diagnostics for the selected specialization

- **`runtime-dispatch` (Warning):** an ordinary dynamic Julia call remains
  in the optimized typed IR for a source line owned by the selected method.
  A source line with several such calls receives one warning. It is not
  enough for an expression or return value to have an inferred type of
  `Any` or a small union.
- **`captured-boxed-variable` (Information):** the unoptimized typed IR
  creates a `Core.Box` in a source-matched slot, or the closure you selected
  has a `Core.Box` field. The latter attaches to the verified local function
  name, without guessing the outer declaration's location.
- A warning does not measure frequency, allocation size, or slowdown.
  Profile or measure with `@allocated` and a representative input before
  optimizing. Missing warnings do not certify type stability: intrinsic and
  builtin calls (including builtin splat forwarding), statically resolved
  invokes, inlined callees, and ambiguous macro-covered lines are excluded.

Use your editor's Code Action menu on either diagnostic to inspect the
selected specialization and the next place to look. Dynamic dispatch points
to the called value and argument types; boxed captures point to reassignment
and distinguish shared state from a by-value snapshot. These actions give
guidance without executing Julia, adding type assertions, or modifying code.
A saved, cleared, or replaced report invalidates its old actions.

For example, choose `performance` in the bundled fixture and
`Tuple{Vector{Any}}` to see a warning at the use of an erased value. The
same function specialized at `Tuple{Vector{Int}}` does not warn.
For a closure returned by your own factory, have a trusted driver load
the definition-only file using `load_trusted!`, construct the closure, and
call `export_snapshot(stdout, receipt, step!, Tuple{Vector{ComplexF64}})`.
The bridge does not invoke the selected specialization. The driver must
not start the main sweep.

## Manual snapshot import

1. With Julia 1.13.4, run the **trusted example**:
   ```sh
   julia --startup-file=no examples/compiler-inlay/demo.jl > compiler-hints.json
   ```
   The bridge explicitly evaluates the fixture once, captures the bytes loaded
   by Julia, then uses the compiler's typed IR at the selected signature. On
   PowerShell, ensure the report is UTF-8 if redirecting stdout; alternatively
   use Julia's `open` with write mode as below.
2. Open the exact `examples/compiler-inlay/fixture.jl` file using the Fatou
   prototype. Do not copy it to a different path. In **Neovim 0.11+**, use
   `:luafile /absolute/path/to/examples/compiler-inlay/nvim.lua` to add two
   commands for this session only (no configuration file is edited).
3. Run `:FatouCompilerHintsImport /absolute/path/to/compiler-hints.json`.
   A successful import enables standard inlay rendering for this buffer only.
   `:FatouCompilerHintsClear` discards the report. Other editors can send the
   same small JSON-RPC sequence below.

For your own trusted code, deliberately load a file into a Julia module using
`FatouCompilerSnapshot.load_trusted!` and save its receipt. Then choose a
concrete argument signature explicitly. The selected method must still be
the one defined by that exact source load:
```julia
open("compiler-hints.json", "w") do io
    export_snapshot(io, receipt, MyModule.solve, Tuple{Vector{Float64}})
end
```
Do not load an untrusted file or reflect on untrusted call targets. Julia
compile-time code, including generated functions, can execute during reflection.
Fatou does not discover, load, evaluate or send a report anywhere on its own.
The JSON includes the full source text; keep the artifact private.

### Protocol

A trusted client sends the custom request `fatou/compilerHintsTarget` with
`{"uri":"file:///..."}`. The server replies with the current open document's
`version` and a one-use `ticket`. Immediately send
`fatou/compilerHintsImport` with `{uri,version,ticket,snapshot}`; its snapshot
is the exact report in the file above. A successful request returns
`{"imported": N}`. The server verifies exact source path and bytes, anchor
byte ranges, document identity/version, and independent limits (1 MiB
source, 256 hints and 256 diagnostics). The optional `diagnostics` array
accepts `startByte`, `endByte`, `anchor`, `kind`, and `binding` per record.
Kinds are `boxedCapture` and `runtimeDispatch`; runtime dispatch uses an empty
binding. Ranges are UTF-8 half-open source offsets. Existing reports that
omit diagnostics still import, and `imported` counts type hints only.
It never uses these parameters to read the filesystem or execute anything.
Then use ordinary `textDocument/inlayHint`. Clients can request
`fatou/compilerHintsClear` to remove the loaded snapshot. Fatou requests an
inlay refresh only if the client advertises support. Performance diagnostics
are combined with the same document's ordinary diagnostics. A pull report's
result ID covers the combined items, and a supporting pull client receives
`workspace/diagnostic/refresh` when the compiler diagnostics change.

### Scope

- **Compiler snapshot of one explicit specialization**, not the declared
  generic type. The tooltip records signature, Julia version and world at
  export; an inference result is not an observation of runtime values.
  JETLS can analyze declared signatures and far more expressions using its
  own compiler context/lowering; this small bridge doesn't infer methods at
  `Any` or choose a specialization for you.
- The bridge shows verified direct single-line assignments and a verified
  simple function return label. It does not add edits or duplicate declared
  return annotations. A compiler result of `Any` indicates no narrower
  inferred answer for this signature; an absent or unmapped result emits
  no hint. `Union{}` explains no normal return, not necessarily a throw.
  A small union such as `Union{Nothing, Int64}` is not itself a warning.
  To reduce noise, clear the current report or disable inlays for that buffer;
  there is no separate type filter in this prototype. Long labels are
  shortened, with full types in tooltips.
  Macro-generated spans, incomplete syntax, nested ambiguous provenance and
  unknown cases are omitted rather than guessed.
- Editing, closing, saving, or a watched/environment change invalidates the
  in-memory report or ticket. A terminal's Julia world cannot be monitored by
  this offline file transfer: clear/re-export/import after interactive
  changes or a restart. It is a clearly dated-to-world snapshot, not live
  Julia state across processes. Windows/UNC path conversion uses Fatou's
  existing codec; alternate path spelling or symlinks may fail closed.


### Regression checks

Run `julia --startup-file=no examples/compiler-inlay/test_bridge.jl`,
`cargo test --lib compiler_hints`, and `cargo test --test lsp`.
Run `demo.jl` five times with `callers`, `any`, `bottom`, `optional`, and
`performance` respectively, writing UTF-8 JSON. Pass these five paths in
that order to `test_lsp.py <fatou-binary> <json-paths...>`.
`test_neovim_performance.lua` tests save, edit, and clear in a temporary
Neovim session with the candidate Fatou binary and Julia 1.13.4 on PATH.
