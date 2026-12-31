#!/bin/sh
# Build an HTML edition with LaTeXML 0.8.8, without changing the TeX source.
# Usage: build-html.sh SOURCE.tex LANG OUTPUT.html CSS_DIR   (CSS_DIR is relative to the output)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
src=$1; lang=$2; out=$3; css=$4
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
outdir=$(dirname "$out"); mkdir -p "$outdir/$css"
# --noparse keeps the spacing of formulas exactly as written in the source
latexml --quiet --log="$tmp/a.log" --noparse --path="$here/bindings" --dest="$tmp/a.xml" "$src"
latexmlpost --quiet --log="$tmp/b.log" --format=html5 --pmml --mathtex --nodefaultresources --timestamp=0 \
  --css=LaTeXML.css --css=ltx-article.css --css="$here/article.css" --dest="$tmp/a.html" "$tmp/a.xml"
cp "$tmp"/*.css "$outdir/$css/"
sed -i -e "s/\(<html[^>]*\) lang=\"[a-z]*\"/\1 lang=\"$lang\"/" \
  -e "s|\(<link[^>]*href=\"\)\([A-Za-z-]*\.css\"\)|\1$css/\2|g" "$tmp/a.html"
# keep punctuation attached to the formula before it
perl -0pe 's{(<math(?:(?!</math>).)*</math>)([.,;:)]+)}{<span style="white-space:nowrap">$1$2</span>}gs' "$tmp/a.html" > "$tmp/b.html"
perl "$here/add-navigation.pl" "$here/navigation.js" < "$tmp/b.html" > "$out"
