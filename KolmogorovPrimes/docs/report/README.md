# Report (revision in progress)

The report is being revised to focus exclusively on the verified infinitude-of-primes proof via Kolmogorov complexity and the incompressibility method. The introduction and theoretical foundations are complete drafts; Sections 3–9 are explicit placeholders pending the corresponding revisions. The original report remains recoverable in Git history.

```text
report/
├── main.tex          ACM preamble, section order, and bibliography
├── sections/         report content
│   ├── intro.tex                    title, authors, abstract, keywords, introduction
│   └── theoretical_foundations.tex  theoretical background and Lean listings
├── config/           document class and shared formatting
│   ├── acmart.cls
│   ├── ACM-Reference-Format.bst
│   └── lean_listings.tex            formatting for Lean snippets
├── references/
│   └── refs.bib      bibliography (unused historical entries retained until final cleanup)
└── figures/          figures (SVG sources with PDF versions, plus raster images)
```

All paths in the `.tex` files are relative to this directory, so always compile `main.tex` from here:

```sh
latexmk -pdf main.tex
```

Or manually (the citation package may require one extra `pdflatex` pass to settle cross-references):

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

`latexmk -c` removes the auxiliary files. The harmless warning about the requested class `config/acmart` is caused by loading the local class from `config/`. The Lean project and its audited mathematical proof are unchanged.

The next section to develop is Section 3, The Incompressibility-Based Proof. Add subsequent sections as separate `.tex` files in `sections/` and replace their placeholders with `\input{...}`, preserving the labels used in the introduction.
