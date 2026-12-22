# Chromatic interpolation for infinite graphs

**Javi Lopez · 22 December 2026**

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean guide](formal/README.md) · [Public checks](https://github.com/Javilop/erdos-739-chromatic-interpolation/actions)

This paper proposes a relative independence result for [Galvin’s question, Erdős #739](https://www.erdosproblems.com/739). If a graph needs infinitely many colors, can we delete edges and vertices to obtain exactly any smaller infinite chromatic number? We may delete edges between retained vertices. The number of vertices is unrestricted.

## Result and scope

Theorem 1 gives the implication

$$
\operatorname{Con}(\mathsf{ZFC}+\mathsf{GCH}+\text{a huge cardinal})
\quad\Longrightarrow\quad
\operatorname{Con}(\mathsf{ZFC}+\mathsf{GCH}+\mathsf{GI}),
$$

where GI denotes this interpolation property for all graphs. [Komjáth’s 1988 theorem](https://doi.org/10.1007/BF02772573) supplies the opposite consistency direction. This is a joint model construction. It does not assert that GCH alone implies GI.

The paper gives the written argument. The Lean files prove the conditional graph theorem, with the hypotheses about ideals and cardinals in the statement. **The forcing construction and the relative consistency assertion are outside Lean.** A passing automated check has only the scope described below.

## The graph argument in one example

Suppose a graph needs exactly ℵ₂ colors. Encode each color as a sequence of length ℵ₁ in such a way that distinct sequences eventually disagree. Each coordinate gives a spanning subgraph by retaining only edges whose endpoint codes differ there. Each such subgraph needs at most ℵ₁ colors.

If they were all countably colorable, give every vertex the sequence of its colors in these new colorings. Adjacent vertices again have eventually different sequences. The function-graph bound in the paper would then color the original graph with ℵ₁ colors, a contradiction. So one coordinate works.

Section 2 implements that argument at all double successors and handles limits separately. Sections 3–9 construct a model in which the inputs hold together. The references give the earlier results of Galvin, Komjáth, Foreman and Laver, Foreman, Cummings, Eskew, Eskew and Hayut, Tsukuura, DotCSV and Yi Yu, with their roles in the proof.

## Reproduction

Run these commands from the repository root with Python 3.10+, Poppler and either Tectonic or pdfLaTeX installed.

```sh
python3 -B checks/files.py
bash checks/build.sh
```

The first command checks the file manifest, bibliography and source references. The second extracts and checks text from both the supplied PDF and a new build in an isolated directory. Neither checks the mathematical deductions. [The Lean guide](formal/README.md) gives the build, replay and negative tests for the six proof modules.

## Authorship and licenses

Javi Lopez used OpenAI Codex extensively for research, proof development, review, programming, formalization and writing. Claude also reviewed the manuscript. Please identify the exact revision when citing the work.

The original code uses the [MIT license](LICENSE). The copied definition in Palette.lean retains its [Apache 2.0 terms](formal/LICENSE-APACHE) and [attribution](formal/NOTICE). The paper and original exposition are available under [CC BY 4.0](LICENSE-DATA).
