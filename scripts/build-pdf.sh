#!/usr/bin/env bash
# Typeset proof.md as paper/erdos-222.pdf with pandoc and LuaLaTeX.
# Needs pandoc 3.1 or later, LuaLaTeX, and the fonts STIX Two Text, STIX Two Math,
# Menlo and JuliaMono (the fallback for subscript and superscript letters such as ᵢ).
# Relative links become links to this repository at REF (default v1.0.0).
set -euo pipefail
cd "$(dirname "$0")/.."
REF=${REF:-v1.0.0}
mkdir -p paper
pandoc proof.md -f gfm --standalone \
  --lua-filter scripts/pdf.lua \
  -M link-base="https://github.com/mysticflounder/erdos-222/blob/$REF/" \
  -M title="Erdős problem 222: gaps between sums of two squares" \
  -M author="Adam McKenna (adam@flounder.net)" \
  --pdf-engine=lualatex \
  -V mainfont="STIX Two Text" -V mathfont="STIX Two Math" -V monofont="Menlo" \
  -V mainfontfallback="STIX Two Math:mode=harf" -V mainfontfallback="JuliaMono:mode=harf" \
  -V monofontfallback="STIX Two Math:mode=harf" -V monofontfallback="JuliaMono:mode=harf" \
  -V geometry:margin=1in -V colorlinks=true \
  -o paper/erdos-222.pdf
