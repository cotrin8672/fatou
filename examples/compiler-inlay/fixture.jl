function scaled(x::T) where {T<:Real}
    y = x * 2
    return y + one(x)
end
function branch(flag::Bool)
    return flag ? 1 : missing
end
function configured(x; factor=2)
    return x * factor
end
function callers()
    a = scaled(2)
    β = scaled(2.0)
    c = branch(true)
    d = configured(2; factor=2.5)
    return a, β, c, d
end
function any_input(values::Vector{Any})
    item = values[1]
    return item
end

function no_normal_return()
    throw(ArgumentError("fixture not called during inference"))
end

function maybe_none(flag::Bool)
    return flag ? 7 : nothing
end

Base.@noinline perf_kernel(x) = x + 1

function performance(values)
    𐐀 = values[1]
    result = perf_kernel(𐐀) + perf_kernel(𐐀)
    return result
end

function closure_factory(init)
    work = init
    function step!(f)
        work = f(work)
        return work
    end
    return step!
end

struct ErasedCallback
    f::Function
end

struct ConcreteCallback{F}
    f::F
end

function apply_callback(container, x)
    result = container.f(x)
    return result
end

struct AbstractField
    x::Real
end

function apply_field(container)
    return perf_kernel(container.x)
end

function split_union(flag)
    value = flag ? 1 : 2.0
    return perf_kernel(value)
end

macro apply_erased(x)
    :(perf_kernel($(esc(x))))
end

function ambiguous_macro(values)
    @apply_erased begin
        values[1]
    end
end

@inline function dispatch_inside(values)
    perf_kernel(values[1])
end

function inline_only(values)
    return dispatch_inside(values)
end

function ordinary_warning()
    return 1
    println("unreachable")
end
