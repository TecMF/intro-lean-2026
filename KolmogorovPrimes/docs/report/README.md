# Report

The article retains its five main sections, references and five numbered appendices.
It integrates the restricted-prime-support extension in the validated source revision
853d1bc53d373493be8f718308581abdd25c0470.

- main.tex assembles the article and appendices.
- sections/ contains the five main sections.
- appendices/ contains auxiliary Lean listings, including the extended results and proof explanations.
- references/refs.bib includes the cited literature and pinned library sources.
- figures/ retains the existing illustrations; the original architecture and proof diagrams describe the construction reused by the extension.
- ../study/GUIA_ESTUDO.md is a separate Portuguese study and oral-defense guide, outside the article page limit.

Build from this directory:

    latexmk -pdf main.tex
    grep REPORT-MAIN-PAGES main.log

Alternatively run pdflatex, bibtex, pdflatex, pdflatex. The log reports REPORT-MAIN-PAGES after the references and before the appendices. The intended submission length is 15–20 pages, including references and excluding appendices. Confirm the actual pagination using the pinned class before submission.

The outdated PDF is removed from the updated tree to avoid serving the previous report.
The mathematical sources, audit, presentation, and existing figures are unchanged by this documentation revision.
