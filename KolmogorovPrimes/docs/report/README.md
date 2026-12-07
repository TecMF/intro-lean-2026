# Report (revision in progress)

The report is being revised to focus exclusively on the verified infinitude-of-primes proof via Kolmogorov complexity and the incompressibility method. The introduction and theoretical foundations are complete drafts; Sections 3–9 are explicit placeholders pending the corresponding revisions. The original report remains recoverable in Git history.

- `main.tex`: ACM preamble, section order, and bibliography.
- `intro.tex`: title, author information, abstract, keywords, and revised introduction.
- `theoretical_foundations.tex`: theoretical background and seven contextual Lean listings.
- `lean_listings.tex`: shared formatting for Lean snippets.
- `refs.bib`: bibliography (merged by key; unused historical entries retained until final cleanup).
- `figures/`: new vector figures (SVG sources and PDF versions).

Build from this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The previously tracked `main.pdf` and old illustrations belong to the former scope; regenerate `main.pdf` locally to view the current draft. The old illustrations are not referenced by the revised text. The Lean project and its audited mathematical proof are unchanged.

The next section to develop is Section 3, The Incompressibility-Based Proof. Add subsequent sections in separate `.tex` files and replace their placeholders with `\input{...}`, preserving the labels used in the introduction.
