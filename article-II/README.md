# Article II

**Admissibility and the Limits of Definable Returns in Three First-Order Foundations**

Miquel A. Perelló · Version 1 · 1 January 2027

| Document | Read online | PDF | TeX source |
|---|---|---|---|
| English edition | [HTML](https://maperello.github.io/research-articles/article-II/English/article-II-logica-en.html) | [PDF, 44 pages](English/article-II-logica-en.pdf) | [XeLaTeX](English/article-II-logica-en.tex) |
| Catalan edition | [HTML](https://maperello.github.io/research-articles/article-II/Catala/article-II-logica.html) | [PDF, 44 pages](Catala/article-II-logica.pdf) | [XeLaTeX](Catala/article-II-logica.tex) |
| Mathematical supplement, English | [HTML](https://maperello.github.io/research-articles/article-II/English/supplement-II-en.html) | [PDF, 5 pages](English/supplement-II-en.pdf) | [XeLaTeX](English/supplement-II-en.tex) |
| Mathematical supplement, Catalan | [HTML](https://maperello.github.io/research-articles/article-II/Catala/suplement-II.html) | [PDF, 5 pages](Catala/suplement-II.pdf) | [XeLaTeX](Catala/suplement-II.tex) |
| Cross-reference guide (bilingual) | [HTML](https://maperello.github.io/research-articles/article-II/correspondencia-article-II.html) | [PDF](correspondencia-article-II.pdf) | [XeLaTeX](correspondencia-article-II.tex) |

The numbering of statements is the same in both editions. References of the form I.n are to [Article I](../article-I/). The [formal supplement](https://github.com/maperello/research-articles/tree/main/article-II/Lean) contains the Lean archive.

## Typesetting

Article II resolves its references to Article I from the `.aux` file of Article I, which must be next to the source of Article II. To rebuild the English PDF, run these commands from the `English` directory. For the Catalan edition use the `Catala` directory and the corresponding file names.

    for i in 1 2 3; do xelatex -output-directory=. ../../article-I/English/article-I-categories-en.tex; done
    for i in 1 2 3; do xelatex article-II-logica-en.tex; done
    for i in 1 2 3; do xelatex supplement-II-en.tex; done

The cross-reference guide gives page numbers for the distributed PDFs. Line and page breaks may vary across TeX distributions.

The HTML files are generated from the same TeX sources with LaTeXML 0.8.8, using the script in [`tools/latexml`](https://github.com/maperello/research-articles/tree/main/tools/latexml). The PDF is the reference version. The `.aux` file of Article I is needed here too. To rebuild the English HTML, run this command from the present directory.

    sh ../tools/latexml/build-html.sh English/article-II-logica-en.tex en English/article-II-logica-en.html ../css

## Verification

Check the hashes from this directory before rebuilding anything. Verifying the formal supplement requires Linux or WSL, Lean 4.37.1 with `leanchecker`, Python 3 and the GNU tools. Mathlib is not needed. The script runs in a fresh temporary directory. A successful run exits with status 0 and prints `OK` on its last line.

    sha256sum -c SHA256SUMS.txt
    work=$(mktemp -d)
    python3 -m zipfile -e Lean/Article-II-89-Lean.zip "$work"
    sh "$work/Article-II-89-Lean/verify.sh"

Without arguments the script also rebuilds the Lean base of Article I. With two arguments it reuses an existing build, as explained in the README inside the archive.

## Scope of the certificates

Appendix A of the article and Sections S5 and S6 of the supplement state what each certificate covers. Three limits are worth keeping in mind.

- **7.19.** Lean constructs one model of the thirteen blocks and rules out the two returns for that model and any model of the ten blocks. The extension to every model of the third theory is in the written proof.
- **8.9.** `PaperII.theorem89` starts from `Transfer84a`, Theorem 8.4(a), which is partially certified. The route `PaperII.viaBase` requires `GraphSound` and `GraphCover`, which correspond to Theorems 6.5 and 7.1 and are justified in the text.
- **8.1–8.8.** `Eight.Prior` takes the model constructions, the returns and the satisfaction and invariance laws as hypotheses.

## Working editions inside the archive

The Lean archive is distributed unchanged. As its reproducible base it contains the working texts CA 9 and EN 7 of Article II with their internal documentation. The current texts are those in the `Catala` and `English` folders.

## License

Copyright 2027 Miquel A. Perelló.

- **Text.** The article and its supplement, in all formats and languages, and the cross-reference guide are licensed under [Creative Commons Attribution 4.0 International](https://github.com/maperello/research-articles/blob/main/LICENSE) (CC BY 4.0). You may share and adapt it, provided that you give credit, link to the license and indicate any changes. The same holds for the working texts and reports inside the Lean archive.
- **Code.** The Lean files and scripts in the `Lean` folder, including those inside the archive, are licensed under the [Apache License 2.0](https://github.com/maperello/research-articles/blob/main/article-II/Lean/LICENSE).
