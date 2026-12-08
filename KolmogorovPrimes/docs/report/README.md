# Report

The submission version has five main sections, followed by references and five numbered appendices. The extended nine-section study version is preserved at commit aa4917e639fdbb4c2ff3d06ce8c7d5b0d282db09 (and in Git history).

- main.tex assembles the main article and appendices.
- sections/ contains the five main sections.
- appendices/ contains auxiliary Lean listings and their explanations.
- references/refs.bib includes the cited literature and the new methodological research direction.
- figures/ retains the original illustrations.

Build from this directory:

    latexmk -pdf main.tex

Alternatively run pdflatex, bibtex, pdflatex, pdflatex. The log reports REPORT-MAIN-PAGES after the references and before the appendices, so that the length of the submission can be measured separately. The appendices start on a new page.

The Lean mathematical sources, audit, and presentation are unchanged. The outdated tracked PDF was removed from the current tree; it remains available in Git history. Compile main.tex to obtain the current version.
