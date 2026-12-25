# Chromatic interpolation for infinite graphs

**Javi Lopez · 22 December 2026**

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Forcing proof guide](CHECKING.md) · [Line-by-line verification guide](VERIFICATION-GUIDE-96a4h8.md) · [Lean guide](formal/README.md) · [Public checks](https://github.com/Javilop/erdos-739-chromatic-interpolation/actions)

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

## Where the centered ideals come from

[Chromatic interpolation for infinite graphs, §§3–9](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/65a0001d83c12549c24a6bf1b524be21952cc006/paper.pdf)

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

**The Boolean value in Lemma 11.** Work in $V[G][F]$ with the quotient $D$. Fix well-orders for the antichains and choices in the tower construction. Use the resulting name for $\widehat K$ and put $\widehat F=j_0(\sigma)[\widehat K]$. This fixes the lifted generics as names before evaluating any subset of $\kappa$. For each $X\subseteq\kappa$ use a ground name $\dot X$ evaluating to $X$ under $G*F$ and take the Boolean value of $\kappa\in j(\dot X)^{\widehat G*\widehat F}$ in the quotient. If two names evaluate to the same $X$, a condition in $G*F$ forces their equality and its image belongs to the lifted generic. Thus the quotient forces their images equal. The zero fiber is the ideal. Only a set of names for subsets is involved.

**Cardinal arithmetic before the final forcing.** The count in Proposition 12(i) extends to all infinite cardinals below $\Omega$ in $W$. Apply the construction with the image club. At a stage with base $b(a)$ the prefix has size at most $b(a)$, and the next endpoint $c(a)$ is inaccessible before that stage. The chain condition bounds the number of nice names for subsets of $b(a)$ by $c(a)$. The stage makes $c(a)=b(a)^+$ and the remaining tail is $c(a)$-closed. This includes isolated endpoints as bases. At a regular non-Mahlo limit $a$ the prefix through the earlier stages has size at most $a$, so ground GCH bounds the names for subsets of $a$ by $a^+$. The stage based at the old successor and the later tail add none.

For a singular limit $a$ let $\mu=\operatorname{cf}^V(a)$ and choose an increasing ground sequence of isolated endpoints $c_i$ cofinal in $a$, of length $\mu$. Each restriction to $c_i$ of a subset of $a$ can be coded by a ground name from the prefix up to $c_{i+1}$. There are fewer than $a$ choices for each such code by the prefix size bound and ground GCH. A sequence of these ordinal codes already belongs to the extension at a fixed earlier isolated endpoint $c$ with $\mu<c<a$, by closure of the tail. The prefix of size at most $c$ admits at most $a^{c\cdot\mu}\le(2^a)^a=a^+$ names for such sequences, counting in the ground model. Proposition 12 preserves the old successor at these limits. This proves GCH there as well and supplies the arithmetic used when importing the results of Eskew in §§7–9.

## Formal layer for the forcing half

The modules [Centered](formal/Centered.lean), [Final](formal/Final.lean), [Foreman](formal/Foreman.lean) and [Bridge](formal/Bridge.lean) formalize the step from the properties of the final model to GI. They do not formalize the forcing.

**Proved in Lean.** For every infinite cardinal m, every graph of chromatic number m has subgraphs of every smaller infinite chromatic number, under the named hypothesis below. There is no bound on the number of vertices. The bounded form `gi_of_finalModel` covers graphs of chromatic number below θ, and `gi_of_globalFinalModel` covers all of them. The proof formalizes Lemma 5 with the paper's finite centering C(κ) and Theorem 4 without GCH (`lemma5`, `theorem4`).

**Assumed.** The hypothesis is `FinalModel θ`, or its unbounded form `GlobalFinalModel`. It states GCH below θ, no inaccessible cardinal below θ and C(κ) at every uncountable successor κ below θ. Section 9 asserts these properties for $V_\rho$. They are fields of a Lean structure, not axioms, and no Lean proof shows that a model satisfies them. `ForemanModel θ` is an alternative hypothesis. It asks for Foreman's 2009 ideals together with GCH and no inaccessible cardinal below θ, and it implies `FinalModel θ`. GCH in Foreman's model is not asserted by the review cited in the paper.

**Universe limit.** `not_globalFinalModel_succ` proves that `GlobalFinalModel` is refutable in every universe above the lowest, because `Cardinal.{u+1}` contains the inaccessible cardinal `univ.{u, u+1}`. The unbounded conclusion therefore holds only in the lowest universe, which is the universe interpreted by $V_\rho$.

**Formal Conjectures.** `copy_is_fc` shows by `rfl` that the definition used here is the definition in Formal Conjectures. A workflow step compares the copied text with the files at Formal Conjectures commit [e86fe5e](https://github.com/google-deepmind/formal-conjectures/blob/e86fe5e8baea92df5a106dfd3720eb995041f626/FormalConjectures/ErdosProblems/739.lean). `fc_of_globalFinalModel` derives the verbatim statement of `erdos_739` from `GlobalFinalModel` in the same universe. **The strongest conclusion about Formal Conjectures checked in Lean is `erdos_739.{0}`, under the named hypothesis `FinalModel` in its global form `GlobalFinalModel.{0}`.** Above universe 0 the hypothesis is refutable (`no_inacc_false`), and the complete graph on `Cardinal.{u}` lies outside every admissible instance (`uncovered`).

All 61 theorems in the ten modules use only `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions builds them and checks their axioms, 33 altered statements and a fresh kernel replay, as described in the [Lean guide](formal/README.md).

## Reproduction

Run these commands from the repository root with Python 3.10+, Poppler and either Tectonic or pdfLaTeX installed.

```sh
python3 -B checks/files.py
bash checks/build.sh
```

The first command checks the file manifest, bibliography and source references. The second extracts and checks text from both the supplied PDF and a new build in an isolated directory. Neither checks the mathematical deductions. [The Lean guide](formal/README.md) gives the build, replay and negative tests for the ten proof modules.

## Authorship and licenses

Javi Lopez used OpenAI Codex extensively for research, proof development, review, programming, formalization and writing. Claude also reviewed the manuscript. Please identify the exact revision when citing the work.

The original code uses the [MIT license](LICENSE). The copied definition in Palette.lean retains its [Apache 2.0 terms](formal/LICENSE-APACHE) and [attribution](formal/NOTICE). The paper and original exposition are available under [CC BY 4.0](LICENSE-DATA).
