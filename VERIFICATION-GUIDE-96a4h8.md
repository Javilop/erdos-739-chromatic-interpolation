# Line-by-line verification guide for the forcing half (EPAD 96a4h8)

This guide covers §§3–9 of [*Chromatic interpolation for infinite graphs*, version 1](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/8f3ef3e254a035dcd7449636995900ebd494fb70/paper.pdf): the large-cardinal and forcing construction. The [review of submission 96a4h8](https://erdosproblemaday.com/submission/96a4h8) checked the graph half (§2, Lemma 5 and the Lean CI) and left this part open. **All line numbers below refer to version 1 of `paper.tex`**, the file at the reviewed commit [65a0001](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/65a0001d83c12549c24a6bf1b524be21952cc006/paper.tex), unchanged through 8f3ef3e. Version 2 of the paper (25 December 2026) moves the fills below into the text and changes the line numbers; see the note after §0. Every step is listed with its location, its claim, the standard result it uses and the check.

Claude (Anthropic) prepared this guide at the author's request. It is an author-side check, **not** an independent human verification. It complements [CHECKING.md](CHECKING.md). Where CHECKING.md already gives a full argument, this guide checks that argument and does not repeat it.

Numbering in the PDF: Theorem 1, Proposition 2, Lemma 3, Theorem 4, Lemma 5, Lemma 6 (preservation), Definition 7 (the tree $R(m,l)$), Lemma 8 (tree facts), Lemma 9 (term projection), Lemma 10 (centering the old tree), Lemma 11 (ideal across a gap), Proposition 12 (preparation), Lemma 13 (lower cone), Lemma 14 (regularity at the top). The review's "not checked" list calls the preservation lemma "Lemma 9". In the PDF it is Lemma 6.

---

## 0. Findings

**No error was found that breaks Theorem 1.** Every step of §§3–9 was traced to a standard result or checked directly. The submitted text has the following gaps. Each is filled in this guide, in the section indicated.

| # | Gap in the submitted text | Severity | Where it is filled |
|---|---|---|---|
| G1 | Proposition 12(i) states GCH in the prepared model $W$ only at Mahlo cardinals and their first finitely many successors (lines 538–539, 661–673). Eskew's construction is carried out over a GCH model, and §7 uses GCH at measurable cardinals. The argument for **all** cardinals below $\Omega$, including singular limits, was added only later in README.md and CHECKING.md. | Presentation. The argument is routine, and §9 itself uses GCH only where (i) states it. | [§6.4](#64-gch-at-every-cardinal-of-w-gap-g1) gives the complete argument. |
| G2 | Lemma 6 is a claim that Foreman made without proof. Tsukuura proved it as [arXiv:2207.04665](https://arxiv.org/abs/2207.04665), Lemma 3.2. The paper cites Tsukuura only for context. | Attribution | [§3](#3-section-3-lemmas-5-and-6) |
| G3 | Prior art is understated. Version 1 cites Foreman, *Forbidden intervals* (2009), only in passing (lines 101–102, "Foreman [foreman] obtained simultaneous centered ideals", and the bibitem `foreman`), although that paper builds centered ideals at every regular uncountable cardinal from a huge cardinal and GCH. Komjáth 2002, which overlaps Lemma 3, is not cited. | Attribution | [§11](#11-prior-art-and-what-is-new) |
| G4 | Wording: the result makes **Galvin's statement GI** independent relative to a huge cardinal. It does not show that the universe-polymorphic Formal Conjectures statement `erdos_739` is independent. | Wording | [§1](#1-what-is-claimed-and-how-to-word-it) |
| G5 | Lemma 10 uses that $d$ is uncountable (for the level count). This holds automatically since $d>m\ge\omega$, but it is not stated. | Cosmetic | [§4.4](#44-lemma-10-lines-360399-centering-the-old-tree) |

**Version 2 of the paper** implements these fills. Proposition 12(i) asserts GCH in $W$ with Cases A–D of §6.4 (G1). Lemma 6 is credited to Foreman and Tsukuura, Definition 7 and Lemma 11 to Foreman–Laver and E, Lemma 4.2, and §1 states Foreman's 2009 theorem and what is new; Komjáth 2002 is cited at Lemma 3 (G2, G3). §1 and the last section use the wording of G4. Version 2 also states the union form of Lemma 10 (§4.4), names the lifted generics in Lemma 11 (§5(k)), proves the closure of the direct order for Radin cones with more than two entries, from which E, Corollary 6.7 follows, and derives the splitting used in Lemma 14 (§8). The paper's "Changes in v2" note lists these changes.

The steps that most need a set theorist's reading are **Lemma 10, Lemma 11, Lemma 13 and Lemma 14**. Sections 4.4, 5, 7.3 and 8 give each of them in full.

**External theorems taken on trust** (statements read in E; Cummings' sections are cited as E cites them):

* Eskew, [*Local saturation and square everywhere*, arXiv:1901.02821v4](https://arxiv.org/abs/1901.02821v4) (24 Apr 2020), cited below as **E**: Lemma 2.1(4) (quotients by projections), 2.4 (Easton), 2.7 (towers for almost-huge cardinals), 2.9 (lifting through a $(\kappa,\lambda)$-nice forcing, with the definition on p. 5), Lemma 6.1 (Cummings: measure sequences), Lemmas 6.3–6.4, Theorem 6.5 (Cummings: Prikry property) and Corollary 6.7.
* Cummings, [*A model in which GCH holds at successors but fails at limits*](https://doi.org/10.1090/S0002-9947-1992-1041044-9), Trans. AMS 329 (1992), §§3.1, 3.4 and 3.8, which E cites for 6.1, 6.5 and 6.9.

Every other step is proved in the paper or in this guide.

---

## 1. What is claimed and how to word it

Theorem 1 (lines 73–77): $\mathrm{Con}(\mathsf{ZFC}+\mathsf{GCH}+\text{huge})\Rightarrow\mathrm{Con}(\mathsf{ZFC}+\mathsf{GCH}+\mathsf{GI})$, where

$$\mathsf{GI}:\quad \forall X\ \forall\nu\ \big(\aleph_0\le\nu<\chi(X)\Rightarrow\exists Y\subseteq X\ \chi(Y)=\nu\big),$$

for non-induced subgraphs of any size. Komjáth, *Consistency results on infinite graphs*, Israel J. Math. 61 (1988), 285–294, gives $\mathrm{Con}(\mathsf{ZFC})\Rightarrow\mathrm{Con}(\mathsf{ZFC}+\neg\mathsf{GI})$ in a model where GCH fails.

**Correct wording:** *Galvin's statement GI is independent of ZFC relative to a huge cardinal* (more precisely, relative to ZFC + GCH + a huge cardinal).

**Not:** "FC `erdos_739` is independent". The Formal Conjectures statement quantifies over `Type u` for every universe `u`. In the standard semantics the final model $V_\rho$ interprets only the lowest universe. Graphs in higher universes can have inaccessible chromatic number, and Theorem 4 does not cover that case. FC notes that consistency results are not formalizable there. The GCH variant (does GCH alone imply GI?) remains open, as the paper says.

---

## 2. Dependency map

```
huge θ with target Ω
 ├─ normal measure → X ⊆ θ, every α<β in X almost huge with target β     (§6, ground points)
 │    └─ for each block, an almost-huge tower → Lemma 11 → C(u^{+i}), i ≤ 4  (§§4–6)
 ├─ almost-huge tower θ→Ω → force with P_Ω = j(P_θ), lift → W            (Prop 12)
 │    └─ (θ, θ^{++})-extender with V_{θ+2} ⊆ Ult                          (Prop 12(iii))
 └─ in W: Radin forcing R_w with interleaved Col(α^{+4}, β)               (§7, E §6)
      ├─ factorisation F_u × D_{u,v} × T_v at consecutive club points      (§9)
      │    ├─ F_u u-centered (Lemma 13) + Lemma 6 → C(|u|^+), …, C(u^{+3})
      │    ├─ D_{u,v} = Col(u^{+4}, v) and Prop 12(ii) → C(u^{+4}) = C(|v|)
      │    └─ T_v adds no subsets of v^{++} (E Cor 6.7)
      ├─ θ stays regular (Lemma 14) → cut at the least inaccessible ρ
      └─ V_ρ ⊨ GCH + C(κ) at every successor κ
           → Lemma 5: χ(EH(μ^+,μ)) ≤ μ^+ for every infinite μ
           → Theorem 4 (Prop 2, Lemma 3, compactness): GI           (§2, checked in the review)
```

Here $\mathsf C(\kappa)$ (lines 214–221) says that $\kappa$ carries a proper, uniform, $\kappa$-complete ideal whose positive sets can be labeled below $\kappa$ so that every finite family with one label has positive intersection.

---

## 3. Section 3: Lemmas 5 and 6

**Lemma 5 (lines 223–231).** The review checked it, and it is correct. $\kappa$-completeness gives a positive fiber $A_f$, and equal records give agreement on a positive set, which has size $\kappa$ by uniformity.

**Lemma 6 (lines 233–267): $\mu$-centered forcing preserves $\mathsf C(\mu^+)$ when $2^\mu=\mu^+$.**

| Step | Line | Check |
|---|---|---|
| $\kappa$-cc and $\kappa=\lvert\mu\rvert^+$ | 239–241 | A $\mu$-centered poset is $\mu^+$-cc. Every ordinal in $(\mu,\kappa)$ already had size $\mu$. ✓ |
| Completeness of the generated $\mathcal J$ | 242–246 | Take a name for a sequence of length $\gamma<\kappa$ of old null covers. Each term has at most $\mu$ possible values by the chain condition. The union of $\le\gamma\cdot\mu<\kappa$ old null sets is null. ✓ |
| Records | 248–255 | $A(\dot X,i)$ is a ground set. A record is a function $\mu\to\kappa\cup\{\text{null}\}$, so there are $\kappa^\mu=(2^\mu)^\mu=\kappa$ records. ✓ |
| Centering | 257–266 | Suppose $p$ forces equal-record names positive with intersection inside an old $B\in I$. The possible members of $\dot X_1$ below $p$ form an $I$-positive set, since otherwise they would give an old null cover. By $\kappa$-completeness some $F_i$-piece is positive, which gives $q_0\in F_i$ with $q_0\le p$. Now $A(\dot X_k,i)$ is positive with the same label for all $k$. Pick $\alpha$ in their intersection outside $B$, with witnesses $q_k\in F_i$. A common extension of $q_0,q_1,\dots,q_n$ in the center $F_i$ lies below $p$ and forces $\alpha\in\bigcap\dot X_k\setminus B$, a contradiction. ✓ |

Normality is not used. **Attribution (G2):** this is Tsukuura, arXiv:2207.04665, Lemma 3.2 with $\nu=\omega$. Tsukuura attributes it to Foreman, who claimed it without proof in *Forbidden intervals*. Tsukuura's proof matches the paper's, with the sets $B_\alpha$ and the same claim. The saturated analogue is Foreman, *More saturated ideals*, Cabal Seminar 79–81, LNM 1019 (1983), 1–27 (Tsukuura's Lemma 1.1).

---

## 4. Section 4: the tree of collapses

### 4.1 Definition 7 (lines 286–300)

Nodes are finite sequences of pairs $(b,i)$. The root has label $m$, and a child $s^\frown(b,i)$ has label $b$. Terminal positions $(s,b,i,\xi)$ take values in $b$. At a node with label $a$, the number of used terminals plus the number of children with a used descendant is $<a$. The factor at a fixed $(s,b,i)$ is $\mathrm{Col}(a,b)$, and the copy index $i<a$ gives $a$ copies of each subtree. This is a variant of the Foreman–Laver poset $R(\kappa,\lambda)$ (Foreman and Laver, Adv. Math. 67 (1988), 230–238), which was built to make quotients centered. Kunen's Silver-collapse ideal on $\aleph_1$ is **not** centered (Tsukuura, [arXiv:2207.11959](https://arxiv.org/abs/2207.11959)). This explains the use of a Foreman–Laver-type tree in place of the collapse from Kunen, *Saturated ideals*, J. Symbolic Logic 43 (1978), 65–76, the template for huge-cardinal ideal constructions.

### 4.2 Lemma 8 (lines 302–326)

| Claim | Check |
|---|---|
| Size $l$ | By induction on depth, fewer than $l$ nodes are used at each depth (regularity of $l$), and there are only $\omega$ depths. There are $l^{<l}=l$ conditions. ✓ |
| Directed infima for families of size $<m$ | Take the union. At a node with label $a\ge m$, a union of fewer than $m\le a$ sets, each of size $<a$, has size $<a$ by regularity. Finite unions of conditions that agree on overlaps are also legal. ✓ |
| $l$-cc for Mahlo $l$ | For an antichain $\langle p_\alpha:\alpha<l\rangle$ and inaccessible $\alpha$, the part of $p_\alpha$ with types $<\alpha$ has size $<\alpha$, hence lies in $V_\alpha$. Fodor's lemma on the stationary set of inaccessibles gives a stationary set where this part is a fixed $r$. Take $\alpha<\beta$ in that set with $\beta$ above every type of $p_\alpha$. The part of $p_\beta$ with types $<\beta$ is $r$, which equals the part of $p_\alpha$ with types $<\alpha$. So the two agree on overlaps, and their union is a condition. ✓ |
| $l=m^+$ | The root factors $\mathrm{Col}(m,b)$ collapse each regular $b\in[m,l)$, and every cardinal in $(m,l)$ lies below some regular $b<l$. $m$ is preserved by $m$-closure and $l$ by the $l$-cc. ✓ |
| Cuts by type | $q\mapsto q\restriction\{\text{types}<t\}$ is a projection with $q\le q\restriction t$, and pasting a stronger restriction into $q$ is legal. By E, Lemma 2.1(2) the cut is a regular suborder. It has size $\le 2^t<l$. ✓ |

### 4.3 Lemma 9 (lines 328–358): term projection

This is the tree version of Laver's term-forcing lemma, $\mathbb A\times T(\mathbb A,\dot Q)\to\mathbb A*\dot Q$ (stated as Tsukuura 2207.04665, Lemma 3.1), in the explicit form of E, Lemma 4.1 (Shioya's argument).

* **Names.** There are at most $\sum_{|A'|<a}b^{|A'|}\le b^{<a}=b$ nice $\mathbb A$-names for ordinals below a regular $b\ge a$, using $a$-cc and $|\mathbb A|\le a\le b$. Fix an enumeration $\langle\tau^b_\xi:\xi<b\rangle$ of these names modulo forced equality.
* **The map.** $(p,r)\mapsto(p,\tilde r)$, where $\tilde r$ has the same domain as $r$ and value $\tau^b_{r(x)}$ at a position $x$ of type $b$. The legality conditions concern only the domain. $\mathbb A$ preserves regular cardinals $\ge a$, and no forcing creates new ones, so the labels are the same and $\tilde r$ is forced to be a condition. The map preserves order. ✓
* **Lifting.** Suppose $(p',\dot r')\le(p,\tilde r)$. Build a ground support $S$ by recursion on depth. At a node with label $c\ge a$ that may be used, the name for its local support has size $<c$ in the extension, so by $c$-cc the possible members form a ground set of size $<c$. The union over all depths is a legal ground support. Put $r''=r$ on $\mathrm{dom}\,r$. At $x\in S\setminus\mathrm{dom}\,r$ of type $b$, let $r''(x)$ be the index of the name that equals $\dot r'(x)$ if $x\in\mathrm{dom}\,\dot r'$, and $0$ otherwise. Then $p'\Vdash\tilde r''\le\dot r'$ and $(p',r'')\le(p,r)$. ✓
* **Unions.** For a fixed generic, evaluation acts position by position, so it preserves domains and finite unions of agreeing conditions. ✓

### 4.4 Lemma 10 (lines 360–399): centering the old tree

**Hypotheses.** $V\subseteq W$ is a forcing extension. $m<d<l$ are regular in $V$, and $d$ is uncountable because $d>m\ge\omega$ (G5). The regular cardinals in $[d,l]$ are the same in $V$ and $W$. $l$ is Mahlo in $W$, $W\models d^{<d}=d$, and $H$ is $R(d,l)^W$-generic over $W$.

**Conclusion.** In $W[H]$ there is a coloring of $R(m,l)^V$ with $d$ colors such that every finite one-colored family has its **union** as a condition of $R(m,l)^V$ extending each member.

*Step 0 (same positions).* For every regular $a\in[d,l)$, $R(a,l)^V$ and $R(a,l)^W$ have the same nodes and positions, and $R(a,l)^V\subseteq R(a,l)^W$. A finite union of $V$-conditions that agree on overlaps is a $V$-condition.

*Step 1 (copies; lines 370–381).* Fix a regular $a\in(d,l)$. The root children $(a,i)$, $i<d$, of $R(d,l)^W$ carry subtrees $T_{a,i}\cong R(a,l)^W$. Restriction to $T_{a,i}$ is a projection, so its image $H_{a,i}$ is $R(a,l)^W$-generic over $W$. For $p\in R(a,l)^V$, the set of conditions that place $p$ inside some copy is dense. Indeed, a condition $q$ uses fewer than $d$ root children, so some copy $i$ is unused, and $q\cup p^{(i)}$ is legal because the root count grows by one. Let $c_a(p)$ be the least $i$ with $p\in H_{a,i}$. Conditions with the same value of $c_a$ lie in one filter. They are therefore pairwise compatible, so they agree on overlaps, and their finite union is in $R(a,l)^V$.

For $a=d$, use a fixed bijection $d\cong d\times d$ to split the copy indices at each root terminal type and each root child label into $d$ blocks of size $d$. Block $k$, together with its descendants, is isomorphic to $R(d,l)^W$. Since $d$ is regular, a root support of size $<d$ is the same as fewer than $d$ blocks, each with fewer than $d$ entries, so $R(d,l)^W\cong\prod^{<d\text{-supp}}_{k<d}R(d,l)^W$. The same density argument gives $c_d(p)$.

*Step 2 (records; lines 382–388).* For $p\in R(m,l)^V$, its record consists of:

* its terminals at **low** nodes (label $<d$), of every type, including types $\ge d$;
* the set of **first high** nodes $x$ that it uses (label $\ge d$, parent's label $<d$), each with the value $c_{\mathrm{label}(x)}(p_x)$, where $p_x\in R(\mathrm{label}(x),l)^V$ is the part of $p$ below $x$.

The record has fewer than $d$ entries. By induction, fewer than $d$ low nodes are used at depth $n$, since each used low node of label $a<d$ has fewer than $a$ used children and $d$ is regular. Summing over $n<\omega$ keeps the count below $d$ because $\mathrm{cf}(d)>\omega$.

In $W[H]$ every $b<l$ has size $\le d$ (Lemma 8 in $W$). Code values of type $b$ by fixed injections $e_b:b\to d$.

*Step 3 (Engelking–Karłowicz coding; lines 390–395).* There are $l$ positions, and $l=d^+\le 2^d$ in $W[H]$. Fix an injection $s$ from positions into ${}^d2$. For a record $\varrho$ choose $B\subseteq d$ with $|B|<d$ so that the restrictions $s(x)\restriction B$ for $x\in\mathrm{dom}\,\varrho$ are distinct: take one distinguishing bit for each pair, giving fewer than $d$ pairs. Define

$$\mathrm{col}(p)=\big(B,\ \{(s(x)\restriction B,\ \varrho(x)):x\in\mathrm{dom}\,\varrho\}\big).$$

$R(d,l)^W$ is $d$-directed closed, so it adds no new sequences of length $<d$ and $d^{<d}=d$ persists. Hence there are at most $|[d]^{<d}|\cdot|[{}^{<d}2\times d]^{<d}|=d$ colors. If two conditions have the same color, their records agree at every shared position, because the key $s(x)\restriction B$ identifies $x$ within each record. (Engelking and Karłowicz, Fund. Math. 57 (1965), 275–285.)

*Step 4 (finite unions; lines 395–398).* Let $p_1,\dots,p_n$ have the same color. Their low terminal values agree on shared positions. At a shared first high node $x$ the indices $c(p_{k,x})$ are equal, so by Step 1 $\bigcup_kp_{k,x}\in R(\mathrm{label}(x),l)^V$. At a low node of label $a$ the union of the local supports is a finite union of sets of size $<a$. Hence $\bigcup_kp_k\in R(m,l)^V$ extends every $p_k$. ∎

Lemma 11 needs the specific common extension (the union), and the proof gives it.

---

## 5. Section 5: Lemma 11 (lines 400–531), the ideal across a gap

**Template.** This is E, Lemma 4.2 (pp. 13–14) with two changes. The Shioya collapse $P(\mu,\kappa)$ is replaced by the tree $R(m,\kappa)$. Instead of deriving a $\lambda$-saturated ideal on $[\delta]^{<\kappa}$ and moving it down with E, Lemma 4.3, the proof derives an ideal on $\kappa$ directly after $\mathrm{Col}(\kappa,\delta)$, with a $\kappa$-centered quotient.

**Setting.** GCH holds at cardinals $\ge m$. $j:V\to M$ is a tower embedding with $\mathrm{crit}\,j=\kappa$, $j(\kappa)=\lambda$, $M^{<\lambda}\subseteq M$ and $\sup j''\lambda=j(\lambda)<\lambda^+$ (E, Lemma 2.7(1)–(3)). $\kappa,\delta,\lambda$ are Mahlo. Write $P=R(m,\kappa)$. $\mathbb A\in V^P$ is $\kappa$-closed, $\delta$-cc and of size $\le\delta$.

| Step | Lines | Claim | Check |
|---|---|---|---|
| (a) | 433–434 | $j(P)=R(m,\lambda)^V$ and $j(P)$ is $\lambda$-cc | By elementarity $j(P)=R(m,\lambda)^M$. Since $M^{<\lambda}\subseteq M$, $V_\lambda\subseteq M$ and $M$ has the same regular cardinals below $\lambda$. The chain condition is Lemma 8. ✓ |
| (b) | 434–438 | A projection $j(P)\to P\times R(\kappa,\lambda)^V$ | Use $p\mapsto(p\restriction\{\text{types}<\kappa\},\,p_{(\kappa,0)})$, where $(\kappa,0)$ is a root child and the two parts have disjoint positions. Given strengthenings $q$ and $r$, the union $p\cup q\cup r$ is legal: the root count is $<m$. ✓ |
| (c) | 438–446 | $\pi:j(P)\to P*\dot Q$ with $Q=R(\kappa,\lambda)^{V[G]}$ and $\pi(p)=(p,\dot 1)$ on $P$ | Apply Lemma 9 with $\mathbb A=P$ ($\kappa$-cc, size $\kappa$), $a=\kappa$, and $b^{<\kappa}=b$ for regular $b\in[\kappa,\lambda)$ by GCH. ✓ |
| (d) | 446–447 | $Q$ is $(\kappa,\lambda)$-nice in the sense of E, p. 5 | Let $Q_\alpha$ be the cut at types $<\alpha$ for $\alpha<\lambda$, and $Q_\lambda=Q$. These are regular suborders of size $<\lambda$, and they and $Q$ have infima of compatible pairs and of directed sets of size $<\kappa$, namely unions (§4.2). $\lambda$ stays Mahlo after the small forcing $P$. ✓ |
| (e) | 449–455 | E, Lemma 2.9 applies | Its hypotheses (1)–(4) are (a)–(d), and $P\subseteq V_\kappa$. Conclusion: in $V[\widehat G]$ there are $j_0:V[G]\to M[\widehat G]$ and $\widehat K$, generic for $j_0(Q)$ over $M[\widehat G]$, with $j_0''K\subseteq\widehat K$. E builds $\widehat K$ through all the $m_\alpha=\inf j''(K\cap Q_\alpha)$. ✓ |
| (f) | 457–468 | $\delta>\kappa$: a projection $\varphi:\mathrm{Col}(\kappa,\delta)\to\mathbb A$ in $V[G]$ | Map the tree ${}^{<\kappa}\delta$ into $\mathbb A$ from the top. The immediate successors of a node go onto the cone below its value: the cone has size $\le\delta$ and there are $\delta$ successors. At limits take lower bounds by $\kappa$-closure. Send $p$ to the value at its longest initial segment $s=p\restriction\alpha$. To realize any $a\le\varphi(p)$, extend $p$ by setting the first missing coordinate $\alpha$ to $\xi$ with $s^\frown\xi\mapsto a$. The new image can be stronger than $a$. This is the [direct projection argument](SECOND-READ-96a4h8.md#projection-check) at [lines 558–564 of version 2.1](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L558-L564). It uses no collapse equivalence for the intermediate forcing. ✓ |
| (g) | 468–474 | $\sigma:Q\to S=(\mathbb A*\dot R(\delta,\lambda))\times\mathrm{Col}(\kappa,\delta)$ | Use the disjoint pieces $(\mathrm{root},\delta,0,\cdot)$, $(\mathrm{root},\delta,1,\cdot)$ and the child $(\delta,0)$. Apply $\varphi$ to the first piece and Lemma 9 through $\mathbb A$ to the third, with $a=\delta$ and $b^{<\delta}=b$ in $V[G]$ because $|P|=\kappa\le\delta$. $\mathrm{Col}(\kappa,\delta)$ is the same poset in $V[G][h][H]$, since the intervening forcings add no sequences of length $<\kappa$. A composite of projections is a projection. ✓ |
| (h) | 475–480 | Lift to $V[G][F]$, where $F=\sigma[K]=(h,H,g)$ | $\widehat F=j_0(\sigma)[\widehat K]$ is the image of a generic, so it is generic for $j_0(S)$ over $M[\widehat G]$. Also $j_0(\sigma(q))=j_0(\sigma)(j_0(q))$, so $j_0''F\subseteq\widehat F$. Silver's criterion (E, p. 5) gives $j^*:V[G][F]\to M[\widehat G][\widehat F]$ with critical point $\kappa$. $K$ need not lie in $V[G][F]$. ✓ |
| (i) | 483–485 | The quotient $D$ | $\varrho=(\mathrm{id}*\sigma)\circ\pi$ is a projection $j(P)\to P*\dot S$. Put $D=\{p:\varrho(p)\in G*F\}$, ordered as in $j(P)$. By E, Lemma 2.1(4), $D$-generics over $V[G][F]$ are exactly the $j(P)$-generics over $V$ that project to $G*F$. ✓ |

**(j) $D$ is $\kappa$-centered (lines 485–509).** Let $W=V[G][h]$. Lemma 10 applies to $(V,W,m,d=\delta,l=\lambda)$:

* the regular cardinals in $[\delta,\lambda]$ are preserved, since $P$ is $\kappa$-cc and $\mathbb A$ is $\delta$-cc;
* $\lambda$ stays Mahlo, since $|P*\mathbb A|\le\delta<\lambda$;
* $\delta^{<\delta}=\delta$ in $W$. For $\delta>\kappa$, $\delta$ is inaccessible in $V[G]$, and a $\delta$-cc forcing of size $\le\delta$ has at most $\delta^{<\delta}$ names for short sequences. For $\delta=\kappa$ apply the same count to $P$;
* $H$ is $R(\delta,\lambda)^W$-generic over $W$.

Color each $p\in D$ by its Lemma 10 color together with the raw ground restriction of $p_{(\kappa,0)}$ to the two designated root factors. There are $\delta^{<\kappa}=\delta$ possibilities for the latter in $V$. After $g$ we have $|\delta|=\kappa$, so there are $\kappa$ colors in $V[G][F]$.

Let $p_1,\dots,p_n\in D$ have one color, and put $p=\bigcup_kp_k$. Then $p\in j(P)$ and $p\le p_k$ by Lemma 10, and $p\in D$:

* the part with types $<\kappa$ is $\bigcup_k(p_k\restriction{<\kappa})$. The pieces lie in $G$, so they have a common lower bound in $G$, which contains their union. The union is legal, so it is in $G$ by upward closure;
* term evaluation acts position by position, so $\widetilde{(\bigcup_kq_k)}{}^G=\bigcup_k\tilde q_k^{\,G}$, where $q_k=p_{k,(\kappa,0)}$;
* the two designated root factors are **identical** in all the $q_k$, so the $h$- and $g$-coordinates of $\sigma$ are unchanged, even though $\varphi$ need not preserve unions;
* the $H$-coordinate is a union after the second term evaluation through $\mathbb A$ by $h$. Each piece lies in $H$, so the union lies in $H$.

Hence $\varrho(p)\in G*F$. ✓

**(k) The ideal (lines 511–531).** **Clarification of 26 December 2026.** The listed antichains may depend on $\widehat G$. By E, Lemma 2.9 the quotient forces the existence of a target-generic filter containing $j_0[K]$. Apply the maximum principle to fix a $D$-name for such a $\widehat K$, and thus for the projected filter $\widehat F$. The set of names needed for this assertion is described in [Check 2](SECOND-READ-96a4h8.md#2-lemma-11-needs-two-projections-and-a-union-surviving-both). For $X=\dot X^{G*F}$ put $b_X=\Vert\kappa\in j(\dot X)^{\widehat G*\widehat F}\Vert_{\mathrm{RO}(D)}$. Two names for the same $X$ are forced equal by a condition of $G*F$, and the image of that condition lies in the lifted generic, so $b_X$ does not depend on the name. The map $X\mapsto b_X$ is a Boolean homomorphism:

* complements: $j^*(\kappa\setminus X)=\lambda\setminus j^*(X)$;
* joins of length $<\kappa$: the critical point is $\kappa$;
* $b_\kappa=1$, and $b_X=0$ for bounded $X$.

The kernel $I$ is therefore proper, uniform and $\kappa$-complete, and $[X]\mapsto b_X$ embeds $\mathcal P(\kappa)/I$ into $\mathrm{RO}(D)$. Each nonzero $b$ lies above some $d\in D$; label $b$ by the color of $d$. Then $\mathrm{RO}(D)^+$ is $\kappa$-centered, so equally labeled positive sets have nonzero meet, which is $b_{\bigcap X_i}$. Hence $\mathsf C(\kappa)$ holds, and $\kappa=m^+$ in $V[G][F]$. ✓ Compare the same derivation in E, proof of Lemma 4.2 (p. 14), where $e([X]_I)=\Vert j[\delta]\in j(X)\Vert$.

---

## 6. Section 6: Proposition 12 (lines 532–764)

### 6.1 Ground points (lines 548–561)

$\theta$ is huge with target $\Omega$: there is $j_h:V\to M_h$ with critical point $\theta$, $j_h(\theta)=\Omega$ and $M_h^\Omega\subseteq M_h$ (E, p. 4). $\Omega$ is Mahlo in $M_h$, and $M_h$ contains every club of $\Omega$ and $V_\Omega$, so $\Omega$ is Mahlo in $V$. ✓

Let $U=\{A:\theta\in j_h(A)\}$. The almost-huge tower derived from $j_h$ lies in $M_h$, so $M_h\models$ "$\theta$ is almost huge with target $j_h(\theta)$". Hence $A_1=\{\alpha<\theta:\alpha\text{ almost huge with target }\theta\}\in U$.

For $\alpha\in A_1$, the tower from $\alpha$ to $\theta$ lies in $V_{\theta+\omega}\subseteq M_h$. Hence $M_h\models$ "$\alpha$ is almost huge with target $\theta$". Since $j_h(\alpha)=\alpha$, this says $\theta\in j_h(B_\alpha)$, so $B_\alpha=\{\beta:\alpha\text{ almost huge with target }\beta\}\in U$. Put $X=A_1\cap\triangle_{\alpha\in A_1}B_\alpha$. Then $X\in U$, and every pair $\alpha<\beta$ in $X$ has $\beta\in B_\alpha$. The tower property is first order (E, Lemma 2.7(4)). This is E, p. 17. ✓ Every member of $X$ is measurable, hence Mahlo.

### 6.2 The iteration and cardinal structure (lines 563–659)

This is E's iteration (p. 17), with $R(b(a),c(a))$ in place of $P(\cdot,\cdot)$. $C_0$ is the closure of $X\cup\{\omega\}$, $c(a)$ is the next point, and $b(a)=(a^+)^V$ at non-Mahlo limit points, $b(a)=a$ otherwise. Supports are Easton.

| Fact | Lines | Check |
|---|---|---|
| $\lvert P_a\rvert\le b(a)$ | 589–598, 621–631 | Induction. At isolated $a$, the previous stage has size $a$. At limits, use a direct limit of size $\le a$ (regular) or $\le a^a=a^+$ (singular). ✓ |
| The tail from $a$ has directed infima for families of size $<b(a)$ | 608–618 | Take unions of supports, which stay Easton because ground inaccessibles above $a$ remain regular, and unions coordinatewise. ✓ |
| Stage $a$ makes $c(a)=b(a)^+$ | 621–626 | Lemma 8 in $V[P_a]$: $c(a)$ is Mahlo there because $\lvert P_a\rvert<c(a)$. ✓ |
| Singular limits $a$ keep $(a^+)^V$ | 631–637 | A new cofinality $\mu<a$ for $(a^+)^V$ would already be added by $P_c$ for an isolated $c\in(\mu,a)$, because the tail from $c$ is $c$-closed. But $\lvert P_c\rvert\le c<a$. ✓ |
| Regular limits stay inaccessible, and Mahlo limits give $a$-cc | 639–651 | Fodor on the inaccessibles below $a$, then paste disjoint supports. ✓ |
| The Mahlo cardinals of $W$ below $\theta$ are ground Mahlo limit points of $C_0$ | 652–659 | A club avoiding inaccessibles persists. Under GCH, regular limits are inaccessible. ✓ This is the direction §9 needs. |

### 6.3 The ideals (lines 661–706)

For a Mahlo $u$ of $W$, write $u_i=(u^{+i})^W$. The successive endpoints are $u_1=c(u)$, $u_2$, $u_3$, $u_4$, all in $X$.

| Target | $(m,\kappa,\delta,\lambda)$ | $\mathbb A$ | Status |
|---|---|---|---|
| $u_1$ | $(u,u_1,u_1,u_2)$ | trivial | $\mathsf C(u_1)$ holds after stage $\kappa$, so in $V[P_{\kappa+1}]$, hence in $W$ |
| $u_2$ | $(u_1,u_2,u_2,u_3)$ | trivial | the same |
| $u_3$ | $(u_2,u_3,u_3,u_4)$ | trivial | the same |
| $u_4$ | $(u_3,u_4,v,(v^+)^W)$ | the iteration from $u_4$ to $v$ | $\mathsf C(u_4)$ holds after stage $v$ and $\mathrm{Col}(u_4,v)$; in $W$ only as forced by $\mathrm{Col}(u_4,v)$ |

Checks:

1. The forcing from stage $m$ to stage $\lambda$ is exactly $R(m,\kappa)*\mathbb A*R(\delta,\lambda)$, since there are no stages strictly between consecutive points.
2. $P_m\in V_\kappa$ has size $\le m$. The tower lifts through this small forcing using the same generic on both sides. The lifted embedding is again a tower, with the same seeds $j''\alpha$ and pointwise evaluation of names (lines 680–692; E, Lemma 2.7(2)).
3. GCH holds at cardinals $\ge m$ in $V[P_m]$ by counting names.
4. In the fourth row, $\mathbb A$ is $\kappa$-closed, of size $\le\delta$, and $\delta$-cc. If $P*\dot Q$ is $\delta$-cc, then $\Vdash_P$ "$\dot Q$ is $\delta$-cc", since a forced antichain gives an antichain of pairs.
5. The tail after stage $\lambda$ is $\lambda$-closed, so it preserves the short-case ideals. In the long case, $\mathrm{Col}(\kappa,\delta)$ is the same poset in the tail extension and has size $\delta<\lambda$. E, Lemma 2.4, applied in the reverse order, shows the tail is $\lambda$-distributive after the collapse, so it adds no subsets of $\kappa$. ✓

### 6.4 GCH at every cardinal of $W$ (gap G1)

**Claim.** $W=V[\widehat G]$, where $\widehat G$ is generic for $P_\Omega=j(P_\theta)$, satisfies $2^\nu=\nu^+$ for every infinite cardinal $\nu$.

Write $C^*$ for the closure of $j(X)\cup\{\omega\}$ below $\Omega$. By §6.2 the cardinals of $W$ below $\Omega$ are $\omega$, the points of $C^*$, and the $(a^+)^V$ for non-Mahlo limit points $a$. Isolated points $c$ of $C^*$ satisfy $b(c)=c$. Three facts are used:

* (S) $\lvert P_a\rvert\le b(a)$;
* (T) the tail of stages $\ge a$ is $b(a)$-closed in $V[P_a]$;
* (K) stage $a$ is $c(a)$-cc of size $c(a)$ in $V[P_a]$, where $c(a)$ is inaccessible.

*Case A: $\nu=b(a)$ for a point $a$.* This covers $\omega$, isolated points, Mahlo limits and $(a^+)^V$ at non-Mahlo limits. The next point $c(a)$ is isolated, so by (T) every subset of $\nu$ in $W$ lies in $V[P_{a+1}]$. By (S), $c(a)$ is still inaccessible in $V[P_a]$. By (K) there are at most $(c(a)^{<c(a)})^{\nu}=c(a)$ nice names for subsets of $\nu$, and $c(a)=\nu^+$ in $V[P_{a+1}]$ and in $W$. So $2^\nu=\nu^+$. (Lines 662–668.)

*Case B: $\nu=a$, a non-Mahlo limit point that is regular in $V$.* Stage $a$ is $R((a^+)^V,c(a))$, which is $a^+$-closed, so together with (T) every subset of $a$ lies in $V[P_a]$. By (S) and the Easton support, $\lvert P_a\rvert\le a$. Ground GCH gives at most $(a^a)^a=a^+$ nice names, and $(a^+)^V$ is preserved. (README, "Cardinal arithmetic before the final forcing".)

*Case C: $\nu=a$, a limit point that is singular in $V$.* As in Case B, $\mathcal P(a)^W\subseteq V[P_a]$. Let $\mu=\mathrm{cf}^V(a)$, and choose isolated points $c_i$ ($i<\mu$) increasing and cofinal in $a$, with $c_0>\mu$. For $Y\subseteq a$ and $i<\mu$, (T) puts $Y\cap c_i$ into $V[P_{c_{i+1}}]$, where it is the value of a nice name $\tau_i\in V$. There are at most $(c_{i+1}^{+})^{c_i}=c_{i+1}^+<a$ such names. Fix ground injections $e_i$ of them into $a$. In $W$ the map $Y\mapsto s_Y=\langle e_i(\tau_i):i<\mu\rangle$ is injective. Since $s_Y\in{}^\mu a$ and the tail from $c_0$ is $c_0$-closed, $s_Y\in V[P_{c_0}]$. By (S) the number of $P_{c_0}$-names for such sequences is at most $(a^{c_0})^\mu=a^{c_0}$, and by GCH in $V$, $a^{c_0}=a^+$, because $\mathrm{cf}\,a<c_0<a$. Since $(a^+)^V$ is preserved (§6.2), $2^a=a^+$. (README, same paragraph.)

*Case D: $\nu\ge\Omega$.* $P_\Omega$ is $\Omega$-cc of size $\Omega$, and $\Omega$ is inaccessible. There are at most $(\Omega^{<\Omega})^\nu=2^\nu=\nu^+$ nice names, and cardinals $\ge\Omega$ are preserved. (Lines 670–671.)

Cases A–D cover every cardinal of $W$. ∎ §7 uses GCH at measurable cardinals, which are Mahlo and so already in (i). Eskew's §6 is set over a model satisfying GCH (E, Lemma 5.2(1)), which the claim supplies.

### 6.5 Lifting the top tower and the extender (lines 708–763)

These lines correspond to steps 1–5 and "Why the short extender suffices" in [CHECKING.md](CHECKING.md). Points checked:

* $\theta\in j(C_0)$ as a Mahlo limit point, so $b(\theta)=\theta$, and $j_0(Q)$ has directed infima for families of size $<\Omega$ in $M[\widehat G]$.
* $j(\Omega)<\Omega^+$ (E, Lemma 2.7(3)), so $M[\widehat G]$ has only $\Omega$ maximal antichains of $j_0(Q)$ from the viewpoint of $W$.
* Each such antichain lies in some $j_0(Q_t)$, by the internal $j(\Omega)$-cc, Easton supports and $\sup j''\Omega=j(\Omega)$.
* The master conditions are coherent, $m_t\restriction j(s)\equiv m_s$, and the descending recursion with appended tails is as in CHECKING.md step 4.
* $V_\Omega^W\subseteq N$. The factor map from the $(\theta,\theta^{++})$-extender ultrapower fixes $V_{\theta+2}^W$, by the enumeration $f(\xi)$ of $V_{\xi+2}$ and induction on rank. ✓

---

## 7. Section 7: the interleaved Radin forcing (lines 765–901)

### 7.1 E's hypotheses (E, p. 23) for $P(\alpha,\beta)=Q(\alpha,\beta)=\mathrm{Col}(\alpha^{+4},\beta)$ and $\pi=\mathrm{id}$

| E's clause | Check (lines 778–788) |
|---|---|
| (1) $(2^\alpha)^{++}$-closed, size $\le 2^\beta$ | The collapse is $\alpha^{+4}$-closed and $(2^\alpha)^{++}=\alpha^{+3}$ by GCH. Its size is $\beta$ by inaccessibility. ✓ |
| (2) $\pi$ is a projection | The identity. ✓ |
| (3a) $P(\alpha,\beta)^N=P(\alpha,\beta)$ for a normal ultrapower $N$ at $\beta$ | $N^\beta\subseteq N$ and the poset is a subset of $V_\beta$. ✓ |
| (3b) a generic for $P(\beta,i(\beta))^N$ over $N$ exists | There are at most $i(\beta^+)$ dense sets in $N$, and externally $\lvert i(\beta^+)\rvert\le(\beta^+)^\beta=\beta^+$ by GCH at $\beta$. Descending sequences of length $\le\beta$ lie in $N$ and have lower bounds there. A construction of length $\beta^+$ meets all the dense sets. ✓ |
| Acceptable pair: $[\lambda]^\theta\subseteq M$ and $\lambda\le(2^\theta)^+$ | Here $\lambda=\theta^{++}$. Code by well-orders inside $V_{\theta+2}^W\subseteq M$ (lines 796–801). ✓ |

Since $\pi=\mathrm{id}$, we have $R_u=R'_u$, so E's Theorem 6.5 (Cummings) applies directly. E's Lemma 6.1 (Cummings, §3.1) supplies $z\in\mathcal U_\infty$ of length $\theta^{++}$ from the extender of Proposition 12(iii).

### 7.2 Repeat point (lines 811–818)

Each $z(\xi)$ for $1<\xi<\lambda$ is a subset of $\mathcal P(V_\theta)$, which has size $\theta^+<\lambda$. If no $\nu$ were a repeat point, choosing a new set at each $\nu$ would inject $\lambda$ into $\mathcal P(V_\theta)$. Put $w=z\restriction\nu$, which lies in $\mathcal U_\infty$ (E, p. 23). If $A$ is $w$-measure-one but $A\notin z(\nu)$, then its complement lies in $z(\nu)$, hence in some $z(\xi)$ with $1<\xi<\nu$, a contradiction. So $w\in j(A)$. ✓

### 7.3 Lemma 13 (lines 868–901): the lower cone is $b$-centered

**Setting.** $v$ is a sequence at $b=v(0)$, with normal measure $U_v$ and guiding filter $G_v$. A condition in the cone has the form $\vec s^\frown\langle v,A,H,h\rangle$, where the stem $\vec s\in V_b$ has last point $a$, and the inserted lower sequences have rank $<b$.

*Count.* There are at most $\lvert V_b\rvert=b$ stems. Since $h(\alpha)\in\mathrm{Col}(a^{+4},\alpha)$, the class $[h]_{U_v}$ lies in $\mathrm{Col}(a^{+4},b)^{\mathrm{Ult}}=\mathrm{Col}(a^{+4},b)$, which has size $b$. Label each condition by $(\vec s,[h]_{U_v})$: at most $b$ labels.

*Compatibility.* Take $p_1,\dots,p_n$ with stem $\vec s$ whose last classes have a common refinement $[h]$. This covers equal labels, and Lemma 14 uses the general case.

1. $Z_1=\{\alpha:\forall k\ h(\alpha)\le h_k(\alpha)\}\in U_v$ by Łoś.
2. Each $H_k$ lies in the guiding family: $i_2(H_k)(b,i(b))\in G_v$ (E, p. 23). $G_v$ is a filter, so it contains a common lower bound $g$. Since the two-step ultrapower is generated by the seeds $b$ and $i(b)$, $g=i_2(H)(b,i(b))$ for some $H:[b]^2\to V_b$. Then $H$ is in the guiding family, and $S=\{(\alpha,\beta):\forall k\ H(\alpha,\beta)\le H_k(\alpha,\beta)\}\in U_v^2$.
3. For a normal $U$ and $S\in U^2$, let $A_0=\{\alpha:S_\alpha\in U\}$ (where $S_\alpha$ is the section) and $B=A_0\cap\triangle_\alpha S_\alpha$. Then $B\in U$ and $[B]^2\subseteq S$.
4. Put $A=\bigcap_kA_k$, restricted to ordinals and first coordinates of sequences in $B\cap Z_1$. Every higher measure $z(\xi)$ projects to $U_v$ through the first coordinate, so $A$ is still $v$-measure-one.
5. By E, p. 24, clause 4(a) (same predecessor), $\vec s^\frown\langle v,A,H\restriction[A\cap b]^2,h\restriction(A\cap b)\rangle\le p_k$ for all $k$. ✓

This is the centered form of E, Lemma 6.8, which proves the $\kappa^+$-cc with the same labels.

---

## 8. Section 8: Lemma 14 (lines 902–1001), regularity of $\theta$

*Cross-check.* Since $R_w=R'_w$ here, E's Lemma 6.9 (Cummings, §3.8) applied to the full-length $z$ (length $(2^\theta)^+$) would already give measurability of $\theta$. The paper cuts at a repeat point and proves only regularity. Both routes are valid. The direct proof below does not rely on E's claim that Cummings' §3.8 transfers to the parametric setting.

| Step | Lines | Check |
|---|---|---|
| The filter generated by $k''g$ is $M$-generic | 917–932 | A dense open set of $M$ has the form $j(f)(a)$ with $a\in[\lambda]^{<\omega}$ (extender generators). In $N$, intersect the $(\theta^{++})^N$ dense open sets $i(f)(b)$; the result is dense because the collapse is $\theta^{+4}$-closed in $N$. Take a condition of $g$ in the intersection and apply $k$ to the universal statement. This uses $k(\theta)=\theta$ and $k((\theta^{++})^N)=\lambda$, which $M$ computes correctly since $V_{\theta+2}\subseteq M$. ✓ |
| $r^\dagger=r^\frown\langle j(w),B,J,d\rangle\le j(r)$ | 934–943 | For the inserted entry $\langle w,A,H,h\rangle$ at $\theta$, E p. 24 clause 4(b) needs $w\in j(A)$ (the repeat point) and $A\subseteq j(A)$; $j(H)\restriction[A\cap\theta]^2=H$, $j(h)\restriction\theta=h$, and the predecessor is unchanged. For the top entry, clause 4(a) needs $B\subseteq j(A)$ and $J\le j(H)$, and, since the predecessor grows to $\theta$, $d(\beta)\le j(H)(\theta,\beta)$; equality holds, and the value is defined because $\theta\in j(A)$. ✓ |
| The lower cone is the same in $W$ and $M$ | 944–949 | Its data are subsets of $V_\theta$ or are coded in $V_{\theta+2}^W\subseteq M$. Since $j(x)=x$ for $x\in V_\theta$, $w\in j(\mathcal U_\infty\cap V_\theta)$ gives the right admissibility test. ✓ |
| $[d]_{j(U)}\in k''g$ | 951–968 | $[d]_{j(U)}=j(i(H))(\theta,j(\theta))=j(F)(\theta)=k(i_2(H)(\theta,i(\theta)))$ with $F(\alpha)=i(H)(\alpha,\theta)$. This uses $i^M_{j(U)}\circ j=j\circ i$, $i(i(H))=i_2(H)$ and $j=k\circ i$. ✓ |
| The contradiction | 970–1000 | In $M$, the cone below $p^\dagger$ is $(R_w\restriction p)\times(R_{j(w)}\restriction T_p)$, and the lower factor has size $\le 2^\theta$. By the Prikry property (E, Theorem 6.5) and the $(2^\theta)^{++}$-closed direct order (E, p. 24), the deciding direct extensions are dense, and genericity puts one, $T$, in the filter generated by $k''g$. For $r\le q$ deciding $\dot f(\xi)=\alpha$, $T_r$ and $T$ have compatible last classes and guiding values in one filter. By §7.3 they are compatible, so $(r,T_r\wedge T)$ forces both $j(\dot f)(\xi)\ge\theta$ and $j(\dot f)(\xi)=\alpha<\theta$. ✓ |

---

## 9. Section 9: the final model (lines 1002–1083)

| Step | Lines | Check |
|---|---|---|
| Factorization $F_u\times D_{u,v}\times T_v$ | 1012–1034 | E, Lemma 6.3. At a limit point $u$ (a quadruple), the next point $v$ is a pair. At a successor point or the minimum, use the order directly. $\mathrm{Col}(\omega,u_0)$ is a ground product factor. ✓ |
| $F_u$ is $u$-centered and has size $\le u^+$ | 1028–1032 | At a limit point use Lemma 13, recording the bottom condition exactly. Otherwise $\lvert F_u\rvert\le u$. ✓ |
| $T_v$ adds no subsets of $v^{++}$ over a factor of size $\le v$ | 1033–1034 | E, Corollary 6.7, with the product version proved by coding names as subsets of $S\times\tau$ (CHECKING.md). ✓ |
| Four ideals per block | 1036–1049 | $D_{u,v}$ first: it is $u_4$-closed, preserves $\mathsf C(u_1),\mathsf C(u_2),\mathsf C(u_3)$ and $2^{u_3}=u_4$, and supplies $\mathsf C(u_4)$ by Proposition 12(ii). Then $F_u$ by Lemma 6 with $m\in\{u,u_1,u_2,u_3\}$; $u$-centered implies $m$-centered, and $u$ may be collapsed. Then $T_v$ by Corollary 6.7. ✓ |
| GCH below $\theta$ | 1058–1071 | $F_u$ first. It is $u^+$-cc, so there are $(u^+)^m\le m^+$ names. $D$ adds no subsets of $m\times F_u$ (ground size $\le u_3$), and $T_v$ adds none either. The case $\lvert v\rvert=u_4$ is handled by the next block. ✓ |
| Exhaustion | 1051–1056 | The minimum becomes $\aleph_0$, each successor point has size $u_4$, and limit points remain cardinals. ✓ |
| $\theta$ is inaccessible, and the cut at $\rho$ | 1072–1082 | Lemma 14, plus the small final collapse. $\rho$ is the least inaccessible $\le\theta$. $V_\rho\models\mathsf{ZFC}+\mathsf{GCH}$ and has no weakly inaccessible cardinal. The witnesses lie in $V_\rho$ by rank. ✓ |

---

## 10. How the forcing output meets the graph half, by type of $m=\chi(X)$

In $V_\rho$: GCH holds, $\mathsf C(\kappa)$ holds at every successor $\kappa$, and there is no weakly inaccessible cardinal. Theorem 4 (lines 191–210) argues by induction on $m$.

| $m=\chi(X)$ | Step used | Input from the forcing |
|---|---|---|
| $\le\aleph_0$ | none | none |
| singular (for example $\aleph_\omega$) | Lemma 3(a): induced subgraphs with chromatic numbers cofinal in $m$, then induction | none (ZFC) |
| $\aleph_1$ | compactness (de Bruijn–Erdős) gives disjoint finite subgraphs of unbounded chromatic number, and their union has $\chi=\aleph_0$ | none |
| $\kappa^+$ with $\kappa=\mu^+$ (for example $\aleph_2$, or $\aleph_{\omega+2}$ with $\mu=\aleph_\omega$) | Proposition 2: a spanning subgraph with $\chi=\kappa$, then induction | $\mathsf C(\mu^+)$, giving (1) at $\mu$ by Lemma 5. For $\mu=\aleph_0$: $u_0^+$ with Lemma 6 through $\mathrm{Col}(\omega,u_0)$. For singular $\mu$: the limit point $u$ with $F_u$ $u$-centered (Lemma 13) and Lemma 6. |
| $\tau^+$ with $\tau$ singular (for example $\aleph_{\omega+1}$) | Lemma 3(b): a subgraph with $\chi=\tau$ | $\tau$ is a strong limit (GCH) |
| weakly inaccessible | excluded | none occur in $V_\rho$ |

---

## 11. Prior art and what is new

* **Foreman, *Forbidden intervals*, J. Symbolic Logic 74 (2009), 1081–1099 (Zbl 1191.03033).** According to Matet's zbMATH review, the main theorem says: if there is a huge cardinal and GCH holds, then there are a forcing $\mathbb P$ and an ordinal $\alpha$ such that $V_\alpha^{\mathbb P}$ satisfies ZFC, every regular uncountable $\kappa$ carries a normal, $\kappa$-complete, $\kappa$-centered ideal, and a transfer principle holds at successors of singular cardinals. This gives $\mathsf C(\kappa)$ at every successor. Tsukuura (2207.04665, p. 2) notes that Foreman's proof uses, without proof, the centered analogue of Foreman's 1983 preservation lemma. Tsukuura proves it as Lemma 3.2, which is the paper's Lemma 6.
* **What the paper adds.** (i) **GCH** in the final model. Matet's review does not mention GCH or the strong-limit property in Foreman's model, and Theorem 4 needs singular cardinals to be strong limits (Lemma 3(b)). (ii) A self-contained route through Eskew's GCH preparation and Radin forcing, with the tree $R(m,l)$ and Lemma 10 giving centered quotients. (iii) The application to Galvin's problem: Lemma 5, Proposition 2, Lemma 3 and Theorem 4. No earlier statement of $\mathrm{Con}(\mathsf{GI})$ for all graphs was found.
* **Possible shortcut, still to be checked against the full text of Foreman 2009.** Suppose every singular cardinal is a strong limit in Foreman's $V_\alpha^{\mathbb P}$. Then every weakly inaccessible cardinal there is strongly inaccessible, and $V_\rho$ for the least inaccessible $\rho$ has no weakly inaccessible cardinal. In that case Foreman 2009, Main Theorem (ii), with Tsukuura's Lemma 3.2 for the step Foreman left unproved, together with Lemma 5 and Theorem 4, gives $\mathrm{Con}(\mathsf{ZFC}+\mathsf{GI})$, and $\mathrm{Con}(\mathsf{ZFC}+\mathsf{GCH}+\mathsf{GI})$ if GCH holds there. This would rest the set-theoretic input on a refereed construction. The full text was not available to us.
* **Komjáth, *Subgraph chromatic number*, in *Set theory* (Hajnal conference), DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 58, AMS (2002), 99–106 (Zbl 1023.03044).** The zbMATH review reports these results:
  * the uncountable chromatic numbers of induced subgraphs form a closed set, and a singular member is a limit of smaller members, which overlaps Lemma 3(a);
  * the uncountable chromatic numbers of all subgraphs form a set closed at singular limit points, which overlaps the last step of Lemma 3(b);
  * non-closure of the latter set is consistent relative to a measurable cardinal.

  This should be cited next to Yi Yu.
* **Related.** Foreman–Laver 1988 proves the transfer from $\aleph_2$ to $\aleph_1$ with the size of the graph bounded. Eskew and Hayut, [arXiv:2410.14359](https://arxiv.org/abs/2410.14359), Theorem 73, together with Proposition 2, already give GI for $\chi(X)<\aleph_\omega$. A referee may raise Baumgartner's 1984 GCH graph construction. It bounds the size of the subgraphs, so it does not contradict GI. Foreman–Magidor–Shelah (Ann. of Math. 127 (1988), 1–47) is **not** used: there is no Martin's Maximum, no stationary tower and no semiproper iteration. For background on generic embeddings and induced ideals see Foreman's chapter *Ideals and generic elementary embeddings*, and for lifting see Cummings' chapter *Iterated forcing and elementary embeddings*, both in the *Handbook of Set Theory* (Springer, 2010). No numbered result from either chapter is needed beyond what E restates.

---

## 12. Checklist for a set-theory referee

1. Lemma 10, Steps 1 and 3. Check copy genericity for $a=d$ and that $d^{<d}=d$ survives in $W[H]$.
2. Lemma 11(j). Check that the union of one-colored conditions stays in $D$. The point is that the raw root factors are recorded **before** evaluation, so the non-linear $\varphi$ is never applied to a union.
3. Lemma 11(e). Check the hypotheses of E, Lemma 2.9 for the tree $Q$.
4. Lemma 13, steps 2–4: the two-variable refinement and the diagonal intersection.
5. Lemma 14: the clauses of E, p. 24 for $r^\dagger$, and genericity of the filter generated by $k''g$.
6. §6.4: GCH at singular limits of $W$ (Case C).
7. Optionally, compare with Foreman 2009 (§11) for a shortcut through a refereed construction.
