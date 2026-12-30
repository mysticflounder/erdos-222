-- Pandoc filter for the PDF (see build-pdf.sh).
-- 1. Point relative links at the repository, so that they work in the PDF.
--    The base URL comes from the metadata field link-base.
-- 2. Move the first paragraph that starts with "Version " (the version and
--    date line of proof.md) to the title block, so the date has one source.
-- 3. Start each part (level-1 heading) after the first on a new page.
-- 4. Give wide tables column widths in proportion to their longest cells,
--    so that LaTeX wraps them inside the margins.
--    Every column gets at least 4% of the width, so a column of single
--    letters still fits.
-- 5. Drop a level-1 heading that repeats the title of the title block.
-- 6. Typeset inline code so that LaTeX may break it after '.', '_' and '/',
--    since long Lean names have no other break points.
local base

local function text_length(blocks)
  local s = pandoc.utils.stringify(blocks)
  return utf8.len(s) or #s
end

local function widen(tbl)
  local longest = {}
  for i = 1, #tbl.colspecs do longest[i] = 1 end
  local function scan(rows)
    for _, row in ipairs(rows) do
      for i, cell in ipairs(row.cells) do
        if longest[i] then
          longest[i] = math.max(longest[i], text_length(cell.contents))
        end
      end
    end
  end
  scan(tbl.head.rows)
  for _, body in ipairs(tbl.bodies) do scan(body.body) end
  local total = 0
  for _, l in ipairs(longest) do total = total + l end
  if total > 90 then
    local share, sum = {}, 0
    for i = 1, #longest do
      share[i] = math.max(longest[i] / total, 0.04)
      sum = sum + share[i]
    end
    for i, spec in ipairs(tbl.colspecs) do
      tbl.colspecs[i] = { spec[1], share[i] / sum }
    end
  end
  return tbl
end

local latex_escape = {
  ['\\'] = '\\textbackslash{}', ['{'] = '\\{', ['}'] = '\\}', ['$'] = '\\$',
  ['&'] = '\\&', ['#'] = '\\#', ['%'] = '\\%', ['_'] = '\\_',
  ['~'] = '\\textasciitilde{}', ['^'] = '\\textasciicircum{}',
}

local function breakable_code(code)
  local out = {}
  for _, cp in utf8.codes(code.text) do
    local ch = utf8.char(cp)
    out[#out + 1] = latex_escape[ch] or ch
    if ch == '.' or ch == '_' or ch == '/' then
      out[#out + 1] = '\\allowbreak{}'
    end
  end
  return pandoc.RawInline('latex', '\\texttt{' .. table.concat(out) .. '}')
end

local function is_version_line(block)
  return block.t == 'Para'
    and pandoc.utils.stringify(block):sub(1, 8) == 'Version '
end

return {
  {
    Meta = function(meta)
      base = pandoc.utils.stringify(meta['link-base'])
    end,
  },
  {
    Link = function(link)
      local target = link.target
      local has_scheme = target:match('^%a[%w+.-]*:') ~= nil
      if not has_scheme and target:sub(1, 1) ~= '#' then
        link.target = base .. target
      end
      return link
    end,
    Table = widen,
    Code = breakable_code,
  },
  {
    Pandoc = function(doc)
      local blocks = pandoc.Blocks({})
      local found_version, seen_part = false, false
      local title = doc.meta.title and pandoc.utils.stringify(doc.meta.title)
      for _, block in ipairs(doc.blocks) do
        if block.t == 'Header' and block.level == 1
            and pandoc.utils.stringify(block) == title then
          seen_part = true
        elseif not found_version and is_version_line(block) then
          doc.meta.date = pandoc.Inlines(block.content)
          found_version = true
        else
          if block.t == 'Header' and block.level == 1 then
            if seen_part then
              blocks:insert(pandoc.RawBlock('latex', '\\clearpage'))
            end
            seen_part = true
          end
          blocks:insert(block)
        end
      end
      doc.blocks = blocks
      return doc
    end,
  },
}
