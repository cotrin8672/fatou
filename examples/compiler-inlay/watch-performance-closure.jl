# Trusted regression driver. Loads definitions, constructs a closure, and
# reflects on it. Does not call the closure or start a loop.
include("bridge.jl")
using .FatouCompilerSnapshot
module PerformanceWatchFixture end

receipt = load_trusted!(PerformanceWatchFixture, only(ARGS))
step! = PerformanceWatchFixture.closure_factory(1)
export_snapshot(stdout, receipt, step!, Tuple{typeof(PerformanceWatchFixture.perf_kernel)})
