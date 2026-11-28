-- Run with native Neovim, FATOU_BIN, and Julia 1.13.4 on PATH.
-- The editor settings, buffers and physical files used here are disposable.
local source = vim.fs.dirname(debug.getinfo(1, 'S').source:sub(2))
local dir = vim.fn.tempname() .. ' Fatou performance'
vim.fn.mkdir(dir, 'p')
for _, name in ipairs({'bridge.jl', 'nvim.lua', 'fixture.jl', 'watch-function.jl', 'watch-performance-closure.jl'}) do
  assert(vim.uv.fs_copyfile(vim.fs.joinpath(source, name), vim.fs.joinpath(dir, name)))
end
vim.api.nvim_create_autocmd('VimLeavePre', {
  callback = function() vim.fn.delete(dir, 'rf') end,
})
local target = vim.fs.joinpath(dir, 'fixture.jl')
vim.cmd.edit(vim.fn.fnameescape(target))
local buf = vim.api.nvim_get_current_buf()
vim.diagnostic.config({ underline = true, virtual_text = true })
local caps = vim.lsp.protocol.make_client_capabilities()
if vim.env.FATOU_TEST_PUSH == '1' then
  caps.textDocument.diagnostic = nil
end
local id = assert(vim.lsp.start({
  name = 'fatou', cmd = {assert(vim.env.FATOU_BIN), '--no-config', 'lsp'},
  root_dir = dir, capabilities = caps,
}, {bufnr = buf}))
assert(vim.wait(10000, function()
  local c = vim.lsp.get_client_by_id(id)
  return c and c.initialized
end, 20))
vim.cmd.luafile(vim.fn.fnameescape(vim.fs.joinpath(dir, 'nvim.lua')))

local perf_line
for i, line in ipairs(vim.api.nvim_buf_get_lines(buf, 0, -1, false)) do
  if line:find('𐐀 = values[1]', 1, true) then perf_line = i - 1 end
end
assert(perf_line)
local function compiler_rows()
  local rows = {}
  for _, item in ipairs(vim.diagnostic.get(buf)) do
    if item.source == 'Fatou compiler' then rows[#rows + 1] = item end
  end
  return rows
end
local function await_warning(on)
  assert(vim.wait(45000, function()
    local rows = compiler_rows()
    if not on then return #rows == 0 end
    if #rows ~= 1 then return false end
    local row = rows[1]
    return row.code == 'runtime-dispatch' and row.severity == vim.diagnostic.severity.WARN
      and row.lnum == perf_line + 1 and row.col == 0
  end, 20), vim.inspect(compiler_rows()))
end
local function await_ordinary()
  assert(vim.wait(10000, function()
    for _, item in ipairs(vim.diagnostic.get(buf)) do
      if item.code == 'unreachable-code' and item.source ~= 'Fatou compiler' then return true end
    end
  end, 20))
end
local confirmed = false
vim.fn.confirm = function(prompt, options, default)
  assert(prompt:find('every save', 1, true) and options == '&No\n&Yes' and default == 1)
  confirmed = true
  return 2
end
vim.fn.input = function(prompt)
  if prompt:find('Julia function', 1, true) then return 'performance' end
  return 'Tuple{Vector{Any}}'
end
vim.cmd.FatouCompilerHintsWatch()
assert(confirmed)
await_warning(true)
await_ordinary()
assert(vim.wait(10000, function()
  for _, h in ipairs(vim.lsp.inlay_hint.get({bufnr = buf})) do
    if h.inlay_hint.position.line == perf_line and h.inlay_hint.label == '::Any' then return true end
  end
end, 20))

-- Verify a warning is actually placed as a diagnostic decoration in the buffer.
local function painted_warning()
  for _, mark in ipairs(vim.api.nvim_buf_get_extmarks(buf, -1, {perf_line + 1, 0}, {perf_line + 2, 0}, {details = true})) do
    local details = mark[4]
    if details.hl_group == 'DiagnosticUnderlineWarn' then return true end
    for _, chunk in ipairs(details.virt_text or {}) do
      if tostring(chunk[1]):find('Runtime Julia dispatch', 1, true) then return true end
    end
  end
end
assert(vim.wait(10000, painted_warning, 20), 'warning not painted')
local function apply_action_at(line, expected, col)
  local seen
  local old_notify = vim.notify
  vim.notify = function(message, level, opts)
    if message:find(expected, 1, true) then seen = message end
    old_notify(message, level, opts)
  end
  vim.api.nvim_win_set_cursor(0, {line + 1, col or 0})
  vim.lsp.buf.code_action({
    apply = true,
    filter = function(action)
      return type(action.command) == 'table' and action.command.command == 'fatou.explainCompilerPerformance'
    end,
  })
  assert(vim.wait(10000, function() return seen ~= nil end, 20), 'no explanation for ' .. expected)
  assert(seen:find('Specialization:', 1, true))
  vim.notify = old_notify
end
apply_action_at(perf_line + 1, '@code_warntype')


vim.api.nvim_buf_set_lines(buf, perf_line, perf_line + 1, false, {'    𐐀 = 2'})
await_warning(false)
vim.bo[buf].fileformat = 'dos'
vim.cmd.write()
assert(vim.wait(45000, function()
  for _, h in ipairs(vim.lsp.inlay_hint.get({bufnr = buf})) do
    if h.inlay_hint.position.line == perf_line and h.inlay_hint.label == '::Int64' then return true end
  end
end, 20))
await_warning(false)
vim.api.nvim_buf_set_lines(buf, perf_line, perf_line + 1, false, {'    𐐀 = values[1]'})
vim.cmd.write()
await_warning(true)
assert(vim.wait(10000, painted_warning, 20), 'warning not repainted')
vim.cmd.FatouCompilerHintsClear()
await_warning(false)
await_ordinary()
assert(not painted_warning(), 'warning decoration was not removed')
print('Fatou compiler: warning painted, cleared on edit, absent after concrete save, restored on save, then cleared with ordinary diagnostics intact')
vim.cmd.FatouCompilerHintsWatch(vim.fn.fnameescape(vim.fs.joinpath(dir, 'watch-performance-closure.jl')))
assert(vim.wait(45000, function()
  local rows = compiler_rows()
  if #rows ~= 2 then return false end
  local info, warning = rows[1], rows[2]
  return info.code == 'captured-boxed-variable' and info.severity == vim.diagnostic.severity.INFO
    and info.message:find('work', 1, true) and warning.code == 'runtime-dispatch'
    and warning.severity == vim.diagnostic.severity.WARN
end, 20), vim.inspect(compiler_rows()))
for _, row in ipairs(compiler_rows()) do
  if row.code == 'captured-boxed-variable' then
    apply_action_at(row.lnum, 'Check which scope reassigns', row.col)
  end
end
vim.cmd.FatouCompilerHintsClear()
await_warning(false)
print('Fatou compiler: custom closure driver rendered captured-box Information and direct-dispatch Warning')
vim.cmd('qa!')
