# Turn the LaTeXML table of contents into the navigation menu. Reads HTML on stdin.
# Usage: perl add-navigation.pl navigation.js < in.html > out.html
use strict; use warnings;
open(my $fh, '<', $ARGV[0]) or die "$ARGV[0]: $!"; my $js = do { local $/; <$fh> };
my $s = do { local $/; <STDIN> };
my ($bib) = $s =~ m{<section id="bib"[^>]*>\s*<h2[^>]*>(.*?)</h2>}s;
if ($s =~ s{<nav class="(ltx_TOC[^"]*)">(.*?)</nav>}{
    my ($class, $toc) = ($1, $2);
    $toc =~ s/ title="[^"]*"//g;
    $toc =~ s{</ol>\s*$}{<li class="ltx_tocentry ltx_tocentry_bibliography"><a href="#bib" class="ltx_ref">$bib</a></li>\n</ol>} if defined $bib;
    qq{<nav id="toc" class="$class">$toc</nav>}}se) {
  $s =~ s{</body>}{<script>\n$js</script>\n</body>};
}
print $s;
