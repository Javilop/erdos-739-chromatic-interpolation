# Lean 4 verification of the graph theorem

[Back to the paper](../README.md) · [Statement of Erdős #739 in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/739.lean)

The final entry point is [Galvin.of_ideals](ModelStep.lean). Fix a cardinal θ. Assume GCH below θ, no inaccessible cardinal below θ and a linked ideal as defined there at every uncountable successor below θ. For each graph G of chromatic cardinal below θ and each infinite n smaller than that cardinal, the conclusion is

```lean
∃ H : G.Subgraph, H.coe.chromaticCardinal = n
```

This conclusion and the [definition of the chromatic cardinal](Palette.lean) use the conventions of Formal Conjectures. The proof needs no upper bound on the number of vertices. The Lean statement has extra hypotheses. It is not a proof of the unconditional statement in the problem file or of the consistency implication in Theorem 1.

The modules [Centered](Centered.lean), [Final](Final.lean), [Foreman](Foreman.lean) and [Bridge](Bridge.lean) add the formal layer for the forcing half. `Galvin.gi_of_finalModel` derives the conclusion for every graph of chromatic cardinal below θ from the named hypothesis `FinalModel θ`: GCH below θ, no inaccessible cardinal below θ and the paper's centered ideal C(κ) at every uncountable successor κ below θ. `Galvin.gi_of_globalFinalModel` derives it for every infinite cardinal from the unbounded form `GlobalFinalModel`. That form is refutable above universe 0 (`Galvin.not_globalFinalModel_succ`). `Galvin.fc_of_globalFinalModel` restates the conclusion as the verbatim Formal Conjectures statement. These hypotheses are structure fields, not axioms, and Lean does not construct a model of them.

## Reading order

| Module | What is proved |
| --- | --- |
| [Palette](Palette.lean) | Eventually different color codes, reduced coordinate graphs and the successor step under the function-graph coloring bound. |
| [Split](Split.lean) | Disjoint vertex sets retaining a successor chromatic number and gluing across disjoint sets. |
| [Singular](Singular.lean) | Descent from a singular chromatic number and exact attainment of a strong-limit singular target. |
| [Compact](Compact.lean) | Finite compactness and the countably infinite target. |
| [Galvin](Galvin.lean) | Induction on the chromatic cardinal, a spanning version and the ordinary subgraph statement under the spectrum assumptions. |
| [ModelStep](ModelStep.lean) | Linked ideals imply the required function coloring. Cardinal arithmetic supplies the remaining inputs to induction. |
| [Centered](Centered.lean) | The paper's C(κ) with finite centering implies the linked version. Display (1) for the Erdős–Hajnal graph is equivalent to the function coloring, and Lemma 5 gives display (1) from C(μ⁺). |
| [Final](Final.lean) | Theorem 4 without GCH, the named hypotheses `FinalModel θ` and `GlobalFinalModel`, interpolation for every infinite cardinal under them, the universe caveat and a bounded test up to ℵ<sub>ω+1</sub>. |
| [Foreman](Foreman.lean) | Ideals of the kind Foreman's 2009 theorem provides, together with GCH and no inaccessible cardinal (`ForemanModel θ`), give `FinalModel θ`. GCH in Foreman's model is not asserted by the review cited in the paper. |
| [Bridge](Bridge.lean) | The definition in Palette is Formal Conjectures' definition (`copy_is_fc`, by `rfl`). The hypotheses give the verbatim statement of `erdos_739` in the same universe. Above universe 0 the hypothesis of no inaccessible cardinal is refutable, and the complete graph on `Cardinal.{u}` lies outside every admissible instance. |

A linked label only asks for positive intersection for pairs. The centered labels in the manuscript suffice. The model construction in Sections 3–9, apart from the deduction of the function coloring, is a written argument.

## Reproduce the checks

Use Lean and Mathlib v4.36.0, Python 3.10+ and a Bash shell. From this directory run

```bash
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash ci/check.sh
```

The [check script](ci/check.sh) invokes [verify.py](verify.py). It requires all 61 named reports in [Audit.lean](Audit.lean) to use at most `propext`, `Classical.choice` and `Quot.sound`. It re-elaborates the original modules and requires rejection of 33 altered statements at the affected declarations. The final loop runs `leanchecker -v --fresh` on every proof module, including imported declarations. Before the build, [ci/fc.py](ci/fc.py) downloads `Vertex.lean` and `739.lean` from Formal Conjectures at commit [e86fe5e](https://github.com/google-deepmind/formal-conjectures/tree/e86fe5e8baea92df5a106dfd3720eb995041f626), which uses Lean v4.36.0 and the Mathlib revision of this project. It checks their SHA-256 digests and requires the copied definition and statement to match them token for token. The workflow retains logs as artifacts.

The negative tests check sensitivity to those changes. They cannot establish that the written consistency proof is correct. The project imports Mathlib and does not import Formal Conjectures. See [NOTICE](NOTICE) for the copied definition and statement.
