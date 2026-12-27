# Chromatic interpolation for infinite graphs

**Javi Lopez · 22 December 2026 · v2.2, 28 December 2026**

[Paper v2.2 (PDF, CI artifact)](https://github.com/Javilop/erdos-739-chromatic-interpolation/actions/workflows/check.yml?query=branch%3Amain) · [LaTeX source](paper.tex) · [Paper v1 (PDF)](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/8f3ef3e254a035dcd7449636995900ebd494fb70/paper.pdf) · [Forcing proof guide](CHECKING.md) · [Line-by-line verification guide](VERIFICATION-GUIDE-96a4h8.md) · [Review notes](REVIEW-NOTES.md) · [Lean guide](formal/README.md) · [Public checks](https://github.com/Javilop/erdos-739-chromatic-interpolation/actions)

This paper proposes a relative independence result for [Galvin’s question, Erdős #739](https://www.erdosproblems.com/739). If a graph needs infinitely many colors, can we delete edges and vertices to obtain exactly any smaller infinite chromatic number? We may delete edges between retained vertices. The number of vertices is unrestricted.

**Version 2.2.** The article now includes the three forcing arguments. The mathematical statements and Lean sources are unchanged. The proof of the consistency result is written mathematics.

| Step | Article |
|---|---|
| Lemma 11 | [The four hypotheses and the lift](paper.tex#L529-L618), [the second projection and the ideal](paper.tex#L619-L709). The [separate first-projection note](FIRST-PROJECTION.md) also gives the cross-references to version 2.1. |
| Proposition 12(iii) | [The lift through a single tree and the extender](paper.tex#L937-L1022) |
| Lemma 14 | [Insertion and regularity](paper.tex#L1216-L1352), including [the number of tests in the target model](paper.tex#L1333-L1340) |

**Supplement to version 2.1, 27 December 2026.** [Read online](THREE-CHECKS.md) · [LaTeX source](THREE-CHECKS.tex) · [CI artifacts](https://github.com/Javilop/erdos-739-chromatic-interpolation/actions/workflows/check.yml). Page 1 checks the centered quotient in Lemma 11. Page 2 derives the extender of Proposition 12(iii) by lifting through one tree. Page 3 gives a shorter regularity argument for Lemma 14 with downward closed sets of upper conditions. All three are written arguments keyed to the earlier article at `da706974`. I prepared the guide with OpenAI Codex (Astra). The internal AI checks do not constitute independent human verification. Lean checks the graph implication under model hypotheses. The forcing arguments here still require mathematical review.

The `three-checks-pdf` artifact contains the supplement. To rebuild locally, run `pdflatex -no-shell-escape -halt-on-error THREE-CHECKS.tex` twice, or run `tectonic --untrusted THREE-CHECKS.tex`.

**Clarifications of 26 December 2026.** [Five checks after the second reading](SECOND-READ-96a4h8.md) follows Lemmas 10, 11, 13 and 14 and Proposition 12(iii) in the accompanying source. The paper now specifies the use of the maximum principle for lifted generics and the directed-infimum bound for the top lift. The statements and numbering are unchanged.

**Version 2.** After three AI review passes, [paper.tex](paper.tex) makes these changes:
* Lemma 10 states the union form that Lemma 11 uses.
* Proposition 12(i) asserts GCH at every cardinal of the prepared model $W$, with a proof in four cases.
* §7 proves the closure of the direct order for Radin cones with any finite number of entries. Eskew states his Corollary 6.7 without proof, and §7 now derives it.
* Lemma 14 derives the splitting at the inserted quadruple, which Eskew's Lemma 6.3 does not state, and explains why the lower cone is the same in $W$ and $M$.
* Lemma 11 fixes the names of the lifted generics before defining its Boolean values.
* Attributions: Lemma 6 to Foreman and Tsukuura (arXiv:2207.04665, Lemma 3.2), and Definition 7 and Lemma 11 to Foreman–Laver and Eskew's Lemma 4.2. §1 now states what Foreman's *Forbidden intervals* (2009) gives and what is new here, and Komjáth's *Subgraph chromatic number* (2002) is cited at Lemma 3.
* The scope of the independence claim is stated as in [the formal layer](#formal-layer-for-the-forcing-half) below.

A "Changes in v2" note at the end of the paper lists these changes. No statement is weakened and the numbering is unchanged.

**Version 2.1.** A hostile AI red-team pass found no error and three text defects. [REVIEW-NOTES.md](REVIEW-NOTES.md) records its attacks and rebuttals together with the two earlier review passes. Version 2.1 fixes the three defects:
* **Prior art (§1).** If Foreman's 2009 model satisfies GCH, Theorem 1 follows from his theorem plus §2. No source we could consult asserts GCH for that model, and the full text was not accessible to us. §1 therefore states this conditionally and calls §2 the main new ingredient. Eskew and Hayut's dense ideals (their Theorem 56 and Proposition 57) give GCH and GI for graphs of chromatic number at most ℵ_{ω+1}. Dense normal ideals cannot exist at successors of singular cardinals, and that is where §§3–9 need centered ideals. Size-bounded results of Baumgartner and Todorcevic do not decide GI.
* **Lean universes (proof-files section).** `Type 0` is read as $V_\rho$ and `Type n` as $V_{\kappa_n}$ for inaccessibles $\kappa_n>\rho$, which exist in the final model.
* **Citation.** Eskew's paper is cited by its journal version, J. Math. Log. 20 (2020) 2050019.

No mathematical statement changes. A line in the paper's "Changes in v2" note records version 2.1.

**Where the PDF is.** The authoritative PDF of the current version is the `paper-pdf` artifact of the [check workflow](https://github.com/Javilop/erdos-739-chromatic-interpolation/actions/workflows/check.yml?query=branch%3Amain) run for the current commit.
* The job compiles `paper.tex` with `checks/build.sh`, which fails on any LaTeX warning or unresolved reference, and prints the PDF's SHA-256 in its log.
* Downloading an artifact needs a GitHub login. Artifacts expire after the repository's retention period, but `bash checks/build.sh` rebuilds the PDF at any time into `build/paper.pdf`.
* So that no committed PDF can ever disagree with the source, the repository no longer tracks `paper.pdf`. It has been removed from `SHA256SUMS` and from the files required by `checks/files.py`.
* The v1 PDF that EPAD reviewed remains at [commit 8f3ef3e](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/8f3ef3e254a035dcd7449636995900ebd494fb70/paper.pdf), its last commit, byte-identical to the file added in 65a0001.

## Result and scope

Theorem 1 gives the implication

$$
\operatorname{Con}(\mathsf{ZFC}+\mathsf{GCH}+\text{a huge cardinal})
\quad\Longrightarrow\quad
\operatorname{Con}(\mathsf{ZFC}+\mathsf{GCH}+\mathsf{GI}),
$$

where GI denotes this interpolation property for all graphs. [Komjáth’s 1988 theorem](https://doi.org/10.1007/BF02772573) supplies the opposite consistency direction. Together they say that Galvin’s statement is independent relative to a huge cardinal. This concerns the set-theoretic statement GI. For the universe-polymorphic statement in Formal Conjectures see [the formal layer](#formal-layer-for-the-forcing-half) below. This is a joint model construction. It does not assert that GCH alone implies GI.

**Status on the problem list.** The Erdős problems database lists #739 as "not provable", which Komjáth's model establishes. If Theorem 1 is accepted, the honest update is "not provable" → "independent", relative to a huge cardinal. That is not a change to "solved". There is a precedent: #623 is listed as "independent", although its positive side needs a measurable cardinal, by Koepke's equiconsistency theorem (J. Symbolic Logic 49, 1984). Whether GCH alone implies GI, the question the problem page leaves open, remains open.

The paper gives the written argument. The Lean files prove the conditional graph theorem, with the hypotheses about ideals and cardinals in the statement. **The forcing construction and the relative consistency assertion are outside Lean.** A passing automated check has only the scope described below.

## The graph argument in one example

Suppose a graph needs exactly ℵ₂ colors. Encode each color as a sequence of length ℵ₁ in such a way that distinct sequences eventually disagree. Each coordinate gives a spanning subgraph by retaining only edges whose endpoint codes differ there. Each such subgraph needs at most ℵ₁ colors.

If they were all countably colorable, give every vertex the sequence of its colors in these new colorings. Adjacent vertices again have eventually different sequences. The function-graph bound in the paper would then color the original graph with ℵ₁ colors, a contradiction. So one coordinate works.

Section 2 implements that argument at all double successors and handles limits separately. Sections 3–9 construct a model in which the inputs hold together. The references give the earlier results of Galvin, Komjáth, Foreman and Laver, Foreman, Cummings, Eskew, Eskew and Hayut, Tsukuura, DotCSV and Yi Yu, with their roles in the proof.

## Where the centered ideals come from

[Chromatic interpolation for infinite graphs, §§3–9 (source, v2.2)](paper.tex)

**Indexing the successors.** Start from ZFC + GCH + a huge cardinal. Proposition 12 (§6) gives the prepared model $W$. Fix consecutive points $u<v$ of the Radin club, both Mahlo in $W$ (§7, Eskew Lemma 6.4). Write $u_i=(u^{+i})^W$, with $u_0=u$. In §9 the cone factors as $F_u\times D_{u,v}\times T_v$. For the ideals take the gap factor $D_{u,v}$ first, then the lower factor $F_u$, then the upper factor $T_v$.

**Supply.** Write $C(\kappa)$ for a proper uniform $\kappa$-complete ideal with $\kappa$-centered positive quotient (§3). All four applications of Proposition 12(ii) use Lemma 11 (§5), built from Lemmas 8–10 (§4). The parameters below denote iteration endpoints. The final starting cardinal is $s=\lvert u\rvert$.

| Final cardinal | Lemma 11 parameters $(m,\kappa,\delta,\lambda)$ | When the witness is available |
|---|---|---|
| $s^+=u_1$ | $(u,u_1,u_1,u_2)$ | In $W$, preserved by gap closure |
| $s^{++}=u_2$ | $(u_1,u_2,u_2,u_3)$ | In $W$, preserved by gap closure |
| $s^{+3}=u_3$ | $(u_2,u_3,u_3,u_4)$ | In $W$, preserved by gap closure |
| $s^{+4}=u_4=\lvert v\rvert$ | $(u_3,u_4,v,v^+)$ | In $W[D_{u,v}]$, by the collapse clause |

At the preparation cut before stage $m$, §6 verifies GCH at and above the regular cardinal $m$, the three Mahlo parameters and the almost-huge tower from $\kappa$ to $\lambda$. The intervening forcing $\mathbb A$ of Lemma 11 is trivial in the first three rows. In the fourth it is $\kappa$-closed, $\delta$-cc and of size at most $\delta$. The $\lambda$-closed preparation tail preserves the short cases. In the long case §6 commutes it past the collapse using Easton’s lemma. Thus the fourth row **does not require** $C(u_4)$ in $W$.

**Preservation in every row.** The gap is a cone of $\operatorname{Col}(u_4,v)$. It adds no subsets of $u_3$, so $2^m=m^+=\kappa$ still holds by Proposition 12(i). The lower factor includes the bottom collapse. It is $u$-centered by Lemma 13 (§7) at limit points and by size at the minimum and successor points (§9). Hence it is $m$-centered. Lemma 6 (§3) preserves $C(\kappa)$ via the generated ideal and gives $\kappa=|m|^+$ even when $m$ collapses. The upper factor adds no subsets of $v^{++}$ over the other factors (§7, Eskew Corollary 6.7), enough to preserve all four witnesses.

**Exhaustion.** The minimum of the club becomes countable. Limit points remain cardinals by cofinality of the preserved successors below them. The next block starts at $|v|$. Lemma 14 (§8) preserves regularity at the top. With §9’s GCH calculation one passes to $V_\rho$ for the least inaccessible $\rho$. All required witnesses belong to it by rank. Lemma 5 (§3) gives the function colorings and Theorem 4 (§2) gives interpolation. Lean checks the graph reduction under its stated hypotheses. The forcing and relative consistency argument are written proofs.

## Two details of the forcing argument

Earlier revisions of this README supplied two details that only the README and [CHECKING.md](CHECKING.md) contained. Version 2 of the paper now contains both.

* **The Boolean value in Lemma 11.** The end of the proof of Lemma 11 fixes the names for the lifted generics $\widehat K$ and $\widehat F=j_0(\sigma)[\widehat K]$ before evaluating any subset of $\kappa$, and shows that $b_X$ does not depend on the ground name chosen for $X$.
* **Cardinal arithmetic before the final forcing.** Proposition 12(i) asserts GCH at every cardinal of $W$, proved in four cases: the stage bases, regular and singular non-Mahlo limits, and cardinals from $\Omega$ on. §§7–9 use GCH in $W$ only at Mahlo cardinals and their first finitely many successors. Full GCH is needed because Eskew's §6 and Cummings' construction, which the paper imports, are carried out over a model of GCH.

## Formal layer for the forcing half

The modules [Centered](formal/Centered.lean), [Final](formal/Final.lean), [Foreman](formal/Foreman.lean) and [Bridge](formal/Bridge.lean) formalize the step from the properties of the final model to GI. They do not formalize the forcing.

**Proved in Lean.** For every infinite cardinal m, every graph of chromatic number m has subgraphs of every smaller infinite chromatic number, under the named hypothesis below. There is no bound on the number of vertices. The bounded form `gi_of_finalModel` covers graphs of chromatic number below θ, and `gi_of_globalFinalModel` covers all of them. The proof formalizes Lemma 5 with the paper's finite centering C(κ) and Theorem 4 without GCH (`lemma5`, `theorem4`).

**Assumed.** The hypothesis is `FinalModel θ`, or its unbounded form `GlobalFinalModel`. It states GCH below θ, no inaccessible cardinal below θ and C(κ) at every uncountable successor κ below θ. Section 9 asserts these properties for $V_\rho$. They are fields of a Lean structure, not axioms, and no Lean proof shows that a model satisfies them. `ForemanModel θ` is an alternative hypothesis. It asks for Foreman's 2009 ideals together with GCH and no inaccessible cardinal below θ, and it implies `FinalModel θ`. No source we could consult asserts GCH in Foreman's model. See [REVIEW-NOTES.md](REVIEW-NOTES.md).

**Universe limit.** `not_globalFinalModel_succ` proves that `GlobalFinalModel` is refutable in every universe above the lowest, because `Cardinal.{u+1}` contains the inaccessible cardinal `univ.{u, u+1}`. The unbounded conclusion therefore holds only in the lowest universe, which is the universe interpreted by $V_\rho$. The paper reads `Type n` for $n\ge1$ as $V_{\kappa_n}$ for inaccessibles $\rho<\kappa_1<\kappa_2<\cdots$ of the final model, which exist by §6. Under this reading `erdos_739.{0}` holds there, and nothing is claimed above universe 0.

**Formal Conjectures.** `copy_is_fc` shows by `rfl` that the definition used here is the definition in Formal Conjectures. A workflow step compares the copied text with the files at Formal Conjectures commit [e86fe5e](https://github.com/google-deepmind/formal-conjectures/blob/e86fe5e8baea92df5a106dfd3720eb995041f626/FormalConjectures/ErdosProblems/739.lean). `fc_of_globalFinalModel` derives the verbatim statement of `erdos_739` from `GlobalFinalModel` in the same universe. **The strongest conclusion about Formal Conjectures checked in Lean is `erdos_739.{0}`, under the named hypothesis `FinalModel` in its global form `GlobalFinalModel.{0}`.** Above universe 0 the hypothesis is refutable (`no_inacc_false`), and the complete graph on `Cardinal.{u}` lies outside every admissible instance (`uncovered`).

All 61 theorems in the ten modules use only `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions builds them and checks their axioms, 33 altered statements and a fresh kernel replay, as described in the [Lean guide](formal/README.md).

## Reproduction

Run these commands from the repository root with Python 3.10+, Poppler and either Tectonic or pdfLaTeX installed.

```sh
python3 -B checks/files.py
bash checks/build.sh
```

The first command checks the file manifest, bibliography and source references, and fails if a `paper.pdf` is present. The second builds the article in an isolated directory, fails on any LaTeX warning or unresolved reference, checks the extracted text and copies the result to `build/paper.pdf`. Neither checks the mathematical deductions. [The Lean guide](formal/README.md) gives the build, replay and negative tests for the ten proof modules.

## Authorship and licenses

Javi Lopez used OpenAI Codex extensively for research, proof development, review, programming, formalization and writing. Claude also reviewed the manuscript and prepared v2 and v2.1 of the paper from AI review passes. Please identify the exact revision when citing the work.

The original code uses the [MIT license](LICENSE). The copied definition in Palette.lean retains its [Apache 2.0 terms](formal/LICENSE-APACHE) and [attribution](formal/NOTICE). The paper and original exposition are available under [CC BY 4.0](LICENSE-DATA).
