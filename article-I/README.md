# Article I

**The Category of Categories in First-Order Logic**
Independence of Thirteen Axiom Blocks and Reconstruction with Eight Named Constants

Miquel A. Perelló · Version 1 · 31 December 2026

| Document | Read online | PDF | TeX source |
|---|---|---|---|
| English edition | [HTML](https://maperello.github.io/research-articles/article-I/English/article-I-categories-en.html) | [PDF, 43 pages](English/article-I-categories-en.pdf) | [XeLaTeX](English/article-I-categories-en.tex) |
| Catalan edition | [HTML](https://maperello.github.io/research-articles/article-I/Catala/article-I-categories.html) | [PDF, 42 pages](Catala/article-I-categories.pdf) | [XeLaTeX](Catala/article-I-categories.tex) |
| Cross-reference guide (bilingual) | [HTML](https://maperello.github.io/research-articles/article-I/correspondencia-article-I.html) | [PDF](correspondencia-article-I.pdf) | [XeLaTeX](correspondencia-article-I.tex) |

The numbering of statements is the same in both editions. The [formal supplement](https://github.com/maperello/research-articles/tree/main/article-I/Lean) contains the Lean files.

## Typesetting

Each article is self-contained. To rebuild a PDF, run XeLaTeX three times on the chosen source from its directory. The cross-reference guide gives page numbers for the distributed PDFs. Page breaks may vary across TeX distributions.

The HTML files are generated from the same TeX sources with LaTeXML 0.8.8, using the script in [`tools/latexml`](https://github.com/maperello/research-articles/tree/main/tools/latexml). The PDF is the reference version. To rebuild the English HTML, run this command from the present directory.

    sh ../tools/latexml/build-html.sh English/article-I-categories-en.tex en English/article-I-categories-en.html ../css

## Verification

Check the hashes from this directory before rebuilding anything. Verifying the supplement requires Linux, Lean 4.37.1 with `leanchecker`, Python 3 and `unzip`. The script runs in a fresh directory. A successful run exits with status 0 and prints `coincideix` ("matches") for each of the twelve reference logs.

    sha256sum -c SHA256SUMS.txt
    inputs="$PWD/Lean"
    work=$(mktemp -d)
    cd "$work"
    unzip -q "$inputs/Exemples-FIII.zip"
    sh Exemples-FIII/verifica-tot.sh "$inputs"

## Numbering in comments

The six original Lean files are distributed unchanged. Some comments still use the numbering that preceded the division of the manuscript. Appendix B of the article specifies the scope of each certificate.

| Earlier reference | Article I |
|---|---|
| RevisioEtapa4.lean, 5.3 | 4.3 |
| RevisioEtapa4.lean, 5.9 | 4.9 |
| FinSub.lean, 7.11 | 6.1 |
| FinSub.lean, 7.17 | 6.7 |
| FinSub.lean, remark after 7.18 | 6.9 |
| Concordanca-final.lean, Appendix C | Appendix B |

The joint query also includes declarations not used in Article I. `Exemples-FIII.zip` completes the certificates of (X) and (CF) for the first example.

## License

Copyright 2026 Miquel A. Perelló.

- **Text.** The article, in all formats and languages, and the cross-reference guide are licensed under [Creative Commons Attribution 4.0 International](https://github.com/maperello/research-articles/blob/main/LICENSE) (CC BY 4.0). You may share and adapt it, provided that you give credit, link to the license and indicate any changes.
- **Code.** The files in the `Lean` folder, including the contents of the archives, are licensed under the [Apache License 2.0](https://github.com/maperello/research-articles/blob/main/article-I/Lean/LICENSE).
