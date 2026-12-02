-- Link backticked names using the evidence in this page's checked Agda blocks.
local name_kind = {
  Function = true, Field = true, Module = true, Record = true, Datatype = true,
  InductiveConstructor = true, CoinductiveConstructor = true, Macro = true,
  Postulate = true, Primitive = true, PrimitiveType = true,
}

local function highlight(link, classes)
  for _, class in ipairs(classes) do link.classes:insert(class) end
  return pandoc.Span({link}, pandoc.Attr("", {"Agda", "inline-Agda"}))
end

function Pandoc(doc)
  local mentioned = {}
  doc:walk({Code = function(code) mentioned[code.text] = true end})
  if not next(mentioned) then return end

  local exact, short, targets = {}, {}, {}
  local function remember(names, name, link)
    if not mentioned[name] then return end
    targets[link.target] = link
    local previous = names[name]
    if previous == nil then
      names[name] = link
    elseif previous and previous.target ~= link.target then
      names[name] = false -- This spelling refers to multiple declarations.
    end
  end

  local function index_name(name, link)
    remember(exact, name, link)
    for dot in name:gmatch("()%.") do
      remember(short, name:sub(dot + 1), link)
    end
  end

  doc:walk({RawBlock = function(block)
    if block.format ~= "html" then return end
    local tokens = block.text:match('^<pre class="Agda">(.*)</pre>%s*$')
    if not tokens then return end
    -- Read outside the pre so Pandoc retains individual links and decodes
    -- the HTML entities in operator names.
    pandoc.read(tokens, "html"):walk({Inlines = function(inlines)
      for i, link in ipairs(inlines) do
        if link.t == "Link" and name_kind[link.classes[1]] then
          index_name(pandoc.utils.stringify(link.content), link)
          -- Agda puts a named anchor just before a declaration's token.
          local anchor = inlines[i - 1]
          if anchor and anchor.t == "Span" and #anchor.content == 0 and anchor.identifier ~= "" then
            index_name(anchor.identifier, link)
          end
        end
      end
    end})
  end})

  return doc:walk({
    traverse = "topdown",
    Link = function(link)
      local ref = targets[link.target]
      if ref and #link.content == 1 and link.content[1].t == "Code" then
        return highlight(link, ref.classes), false
      end
      return link, false -- Preserve explicit destinations and avoid nested links.
    end,
    Code = function(code)
      local ref = exact[code.text]
      if ref == nil then ref = short[code.text] end
      if ref then
        return highlight(pandoc.Link({code}, ref.target), ref.classes), false
      end
    end,
  })
end
