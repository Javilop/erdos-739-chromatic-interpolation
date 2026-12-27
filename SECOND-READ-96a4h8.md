# Erdős 739 · Five checks after the second reading

**Supplement of 27 December 2026** · [A direct union proof for Lemma 13](#a-direct-union-proof-for-lemma-13)

For [EPAD 96a4h8](https://erdosproblemaday.com/submission/96a4h8), following the update of 26 December 2026. Line references use the [companion paper.tex][src] at f6fa2c55, with the clarifications of 26 December based on [61d8121](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/61d8121327d58f117780a492f890f3005555d062/paper.tex). The argument constructs a model of GCH and the **set-theoretic** interpolation statement GI from a model of GCH with a huge cardinal. The Lean implication for Formal Conjectures reaches universe zero only. The forcing construction is written mathematics.

This guide takes as read Lemma 6, GCH in the prepared model and the direct closure calculation in Section 7. It does not use a conclusion about the continuum function in Foreman's model. E denotes [Eskew, *Local saturation and square everywhere*, version 4](https://arxiv.org/pdf/1901.02821v4). The page numbers below are those printed on that version.

The SHA-256 digest of the cited source is `3f4e6f34ded367a7e3ad8827d66738d273506f95e3c8864998a3afa4de519009`.

## 1. Lemma 10 gives a union inside the ground tree

[Definition and tree facts, 363–403][tree] · [Lemma 10, 438–484][ten]

The output is stronger than a family of compatible conditions in an extension. Given **finitely many** same-color old conditions, their literal union must be a condition in the old tree. This will give a condition in a quotient in Check 2.

1. For a regular label $a>d$, the root of $R(d,l)^W$ offers $d$ immediate copies of $R(a,l)^W$. For $a=d$, partition the indices at each root terminal type and child type into $d$ blocks of size $d$. For each block, reindex only the root indices. The subtrees below the root are unchanged. A condition touches fewer than $d$ copies by the *root* support restriction. For any one old high-tree condition, putting it in a fresh copy is dense. Regulars at and above $d$ agree, so the old assignment is still legal.
2. Within each high type, select for each old condition a copy containing it in the generic. In one copy the conditions agree on all overlaps. Any finite list of old conditions belongs to the ground model, and agreement of the partial assignments is absolute. Their finite union obeys every old local support bound.
3. Below $d$, record all terminals **even those with high value type**, and the first high node of each used path with its copy label. At each finite depth the number of records is less than $d$. Their countable union still has size less than $d$ since $d>m\ge\omega$ is regular. In the extension the collapse supplies injections of all terminal value sets into $d$. Fix one injection for each type.
4. There are at most $l=d^+\le 2^d$ record positions. Fix an injective encoding of positions by binary strings of length $d$. For one record select one differing bit for each pair of positions in its domain. The set of selected bits has size less than $d$. Record that set together with the table on the restricted strings. Both pieces together have only $d$ possibilities by $d^{<d}=d$, which persists by closure. Same colors therefore give equal values wherever both are defined. A low node in one record cannot lie strictly below a first high node in a different record along the same path, since the labels on the path are fixed. The finite unions in step 2 now give the required literal union throughout.

## 2. Lemma 11 needs two projections, and a union surviving both

[First projection, 487–552][first] · [Second projection, 554–578][second] · [Quotient and its ideal, 580–645][quot]

Check the generic extensions in order. $\widehat G$ is generic for $j(P)$, $G*K$ is its first projection, and $F$ is the projection of $K$ under $\sigma$ in $V[G]$. The ideal is constructed in $V[G][F]$. The larger generic need not already belong to this model.

* **Tower input.** [E, Lemma 2.7, p. 4](https://arxiv.org/pdf/1901.02821v4#page=4) supplies the tower, closure and $\sup j[\lambda]=j(\lambda)<\lambda^+$. Conditions of $P=R(m,\kappa)$ have rank below $\kappa$. The image tree is the ground $R(m,\lambda)$ by closure, and it is $\lambda$-cc by Lemma 8. The low terminal restriction and one immediate $\kappa$-subtree use disjoint assignments. Lifting both refinements at once is legal by finite union. Evaluate the latter through Lemma 9 with the first generic fixed. The map is $(p,\dot 1)$ on old $p\in P$. Cuts by terminal label in $Q=R(\kappa,\lambda)^{V[G]}$ are regular by restriction, of size below $\lambda$ and cover $Q$. Unions give the requisite infima in every cut and in $Q$. These are the four hypotheses of [E, Lemma 2.9, p. 5](https://arxiv.org/pdf/1901.02821v4#page=5). It is applied here to the tree only.
* **Second projection.** For $\delta>\kappa$ use two root collapse factors and a separate $\delta$-subtree of $Q$. The first factor maps onto the intermediate forcing by recursively mapping one-step successors onto the cone below the current value. At a limit of length less than $\kappa$ use closure. For a partial map, fill its first missing coordinate to request any desired improvement. Existing entries farther along might improve the image further, which is allowed. The other factor is the final collapse computed in $V[G]$. The intermediate forcing followed by the high tree is $\kappa$-closed, so it leaves the partial maps of size below $\kappa$ unchanged. Lemma 9 through the intermediate forcing evaluates the $\delta$-subtree. For $\delta=\kappa$ take the identity. Since $j_0(\sigma)[\widehat K]$ generates a generic containing $j_0[F]$, Silver's criterion gives the needed lift on $V[G][F]$.
* **The quotient check.** Use Lemma 10 after $P$ and the intermediate forcing, then the high tree. These forcings before the high tree preserve the regulars in $[\delta,\lambda]$ and Mahloness at $\lambda$ by the stated chain and size bounds. Counting deciding antichains of size below $\delta$ gives $\delta^{<\delta}=\delta$. When $\delta>\kappa$, augment the color with the **two raw restrictions** before name evaluation. There are at most $\delta$ pairs by $\delta^{<\kappa}=\delta$ in the ground, hence at most $\kappa$ colors after the last collapse. Take the old union from Check 1. Its low projection is the union of finitely many members of $G$, so a common stronger member of $G$ witnesses membership by weakening. With $G$ fixed the first evaluation commutes with the union. The nonlinear projection and the last collapse are unchanged by equality of the raw restrictions. With the intermediate generic fixed the second evaluation also commutes with the union and the same directedness argument works in $H$. This is precisely membership in the quotient $D$.
* **Extract the ideal.** Use the maximum principle at 612–637. By E, Lemma 2.9 the quotient $D$ forces that a filter on $j_0(Q)$ meets all dense subsets in $M[\widehat G]$ and contains $j_0[K]$. A name in $M$ for the collection of dense subsets and the ground set of pairs of possible member names with their $j$-images make this a set-sized assertion. The dense subsets can depend on $\widehat G$. Fix a $D$-name for one such $\widehat K$ and hence for the filter generated by $j_0(\sigma)[\widehat K]$. If two ground names have the same $G*F$-value, some member of $G*F$ forces their equality and its image belongs to the lifted filter. Consequently the Boolean value of $\kappa\in j^*(X)$ is well-defined. It preserves complements and joins indexed below the critical point, vanishes on bounded sets, and takes the whole set to one. Regularity makes all sets of size below $\kappa$ bounded. To center the positive quotient, below each nonzero Boolean value select a condition from $D$ and take its color. A common stronger condition witnesses positivity of the finite intersection. This step does not require surjectivity onto the completion.

[E, Lemma 4.2, pp. 13–14](https://arxiv.org/pdf/1901.02821v4#page=13) is a template. Its ideal has a different underlying set and its conclusion does not supply the last two bullets.

## 3. Proposition 12(iii) needs coherent cuts in the iteration

[Choice of the image iteration, 692–711][image] · [Tail names, 713–731][tail] · [Lift, 873–920][lift] · [Extender, 922–939][ext]

Here the first tower is the one at $\theta$ with target $\Omega$. The embedding used in Checks 4–5 will be a **different** embedding. Three points permit a direct lift.

1. In $V[G]$ the tail $Q$ is $\Omega$-cc and of size at most $\Omega$, with $\Omega$ inaccessible. Its maximal antichains can be listed in length $\Omega$ because each has size less than $\Omega$. Apply elementarity. In $W=V[\widehat G]$ the list in the target can be enumerated in length $\Omega$ since $j(\Omega)<(\Omega^+)^V$. Each antichain is supported in some $j_0(Q_t)$, by the internal chain condition and regularity, and the external cofinality of $j[\Omega]$ in $j(\Omega)$. The list need not itself be in the target. Each initial segment of the construction of length less than $\Omega$ belongs to the target by its closure in $W$.
2. In the long iteration $b(\theta)=\theta$ because $\theta$ is a Mahlo limit point of $j(X)$. The directed-infimum bound at 721–729 therefore applies to families of size below $\theta$ in $Q$ and its cuts. Apply $j_0$ to this assertion to obtain the bound $\Omega$ in $M[\widehat G]$. With $H_t=H\cap Q_t$, the directed sets $j_0[H_t]$ have listings of length below $\Omega$ in the target by step 1. Hence their infima $m_t$ exist there. For $s<t$ the restriction of $H_t$ onto $Q_s$ gives $H_s$ because the short conditions can be viewed in the longer cut with an empty tail. The infima commute with restriction by 721–729. At the next cut append to every earlier chosen $q_\xi$ the corresponding tail of the **new** master condition. The result is a chain. On an earlier cut this follows by the inductive extension property. On the intervening segment use $q_\eta\le m_{t_\eta}$ for $\xi<\eta$. Beyond both cuts the two tails agree. The chain belongs to the target by closure. The same directed-infimum bound gives its lower bound within the new cut, where regularity permits a refinement meeting the next antichain. Cofinal cuts put every image of a member of $H$ into the resulting filter. This proves the lift without assuming that arbitrary compatible pairs in the iteration have infima.
3. In $W$, every member of $V_\Omega$ has hereditary size below $\Omega$ and is in the target by closure, inducting on rank. Take $\lambda=\theta^{++}=(2^\theta)^+$. The factor map from the derived short extender has every ordinal below $\lambda$ in its range by the singleton seeds, hence fixes them by induction. Its range contains $j^*(f)(\theta)$, with $f$ as in 930–939. This enumerates the target's $V_{\theta+2}$ in length $\lambda$ by agreement and GCH. Evaluation puts every member of that rank segment in the range. To justify the last induction, for $y=k(x)$ in the segment, every $z\in y$ already has itself as preimage by the induction hypothesis. By elementarity $z\in x$, and by injectivity there can be no other elements of $x$. Thus $x=y$. This yields actual inclusion of the segment in the extender ultrapower.

## 4. Lemma 13 must give finite common refinements

[Guides and conditions, 943–1038][guides] · [Lower cone, 1089–1126][lower] · [E, pp. 23–24](https://arxiv.org/pdf/1901.02821v4#page=23)

The guide is the identity projection on $P(a,b)=\mathrm{Col}(a^{+4},b)$. It meets the closure requirement since $(2^a)^{++}=a^{+3}$ in the prepared model. The first normal ultrapower computes $P(a,b)$ correctly by closure. Applied internally this gives the same collapse for the guiding values in the first and second normal ultrapowers. This is the equality of posets used at E p. 23, just before the definition of the guiding functions. At $\theta$, each guiding function has graph contained in $V_\theta$, so the family $G^*$ belongs to $V_{\theta+2}\subseteq M$. The length bound for acceptability holds with equality.

Fix the top sequence $v$ at $b$ and the starting condition. The lower stem has at most $b$ possibilities. Newly inserted data are in $V_b$ and any previously prescribed sequences are fixed. The remaining variable data at the top are coded by subsets of $V_b$. This proves the size bound $2^b$. For the color use the stem and the last one-variable class $[h]_{U_v}$ in $P(a,b)$, giving at most $b$ labels.

Take finitely many conditions with one stem and last classes having a **common lower bound**. Represent that bound by a one-variable function. Choose a lower bound in the fixed guiding filter for the finitely many two-variable values. By the preceding agreement it belongs to the second ultrapower and therefore has a representative on pairs. Let $S$ be the set of increasing pairs witnessing all its required refinements. Almost every first coordinate has measure-one section $S_\alpha$. Intersect those good first coordinates with the diagonal intersection of the sections. For $\alpha<\beta$ in the result we get $\beta\in S_\alpha$, which is the pointwise assertion needed for the order. Intersect further for the one-variable inequalities and the original domains.

For a higher measure, restricting a sequence to have first coordinate in this common large set costs no measure. At the defining seed the first coordinate is $b$, which is in the image of the large set. For the new common set $A'$, the two-variable representative restricted to $[A'\cap b]^2$ keeps its value at $(b,i(b))$ in the second ultrapower. It still belongs to $v(1)$ and witnesses the first measure-one requirement of E, p. 23. Together with the finite intersection of the higher-measure requirements this gives a legal condition extending them all. This proves the result for equal colors and also the compatibility assertion needed next. A chain condition by itself would not suffice.

## 5. Lemma 14 only asks for regularity

[Repeat point, 966–998][repeat] · [Upper generic, 1134–1157][upper] · [Insertion and classes, 1159–1205][insert] · [Contradiction, 1207–1252][finish]

Use the notation of Section 8, now with the **short extender** $j:W\to M$, its normal ultrapower $i$ and factor $k$. [Cummings, author's text, Section 3, part 8, pp. 48–49, Lemmas 1–3](https://www.math.cmu.edu/users/jcumming/papers/paper1.pdf#page=48) gives the repeat-point and insertion pattern. Two scope checks matter here. The paper uses the cut sequence $w$, whose length is smaller than the bound in E, Lemma 6.9. Also [E, p. 26](https://arxiv.org/pdf/1901.02821v4#page=26) specializes the forcing before Lemmas 6.8 and 6.9. The following check of the cut sequence does not invoke Lemma 6.9.

1. **The upper generic.** $M$ computes $\theta^{++}$ correctly. Under GCH the ordinals below it can be coded by well-orders on subsets of $\mathcal P(\theta)$, and pairs of subsets are encoded by one subset. The codes belong to $V_{\theta+2}$. For a dense open set $j(f)(a)$ in $M$, intersect in $N$ all applicable dense open $i(f)(b)$ as $b$ ranges over tuples of the same length below $(\theta^{++})^N$. There are fewer than the closure bound $(\theta^{+4})^N$ of the collapse. A member of $g$ meeting the intersection satisfies a universal statement. Its $k$-image meets the required dense set because $k$ takes the bound to $(\theta^{++})^M$. This does not assume $a\in k[N]$.
2. **Insertion.** For $r$ with top $(w,A,H,h)$ apply [E, p. 24, 4(b)](https://arxiv.org/pdf/1901.02821v4#page=24) to insert this same quadruple at $\theta$ in $j(r)$. Repetition gives $w\in j(A)$ by the complement argument, and $A\subseteq j(A)$ by rank. Data below the new point agree. For the retained top entry use 4(a). Keep in $B$ just the ordinals above $\theta$ and those sequences whose first point is above $\theta$. This restriction is large for the normal measure of $j(w)$ and for its higher measures by projection. Restricting $j(H)$ to these ordinal pairs leaves the guide value at the two normal seeds unchanged. Its predecessor is now $\theta$, so its last function must refine $j(H)(\theta,\cdot)$. We use equality. Normal measure one gives $\theta\in j(A)$. The pointwise comparison of the two-variable functions gives $T_r\le T_p$ whenever $r\le p$, even with a longer lower stem.
3. **The two factors.** At the old quadruple point $\theta$, clause 3 rules out a pair and clause 4(b) concerns only new points. Thus 4(a) retains the same sequence. Inserting a point on one side of $\theta$ refers only to the next old quadruple and the predecessor on that side, allowing $\theta$ itself as initial predecessor upstairs. This proves the split for consecutive quadruples directly. [E, Lemma 6.3, p. 25](https://arxiv.org/pdf/1901.02821v4#page=25) states the case with an intervening block of pairs. For lower sequences put $Z=\mathcal U_\infty\cap V_\theta$. Elementarity alone gives $j(Z)=\mathcal U_\infty^M\cap V_{j(\theta)}^M$ and $j(Z)\cap V_\theta=Z$, since $j$ fixes $V_\theta$ pointwise. Separately, $Z$ is $w$-measure-one by E, p. 23. Repetition gives $w\in j(Z)$, ensuring membership of the inserted sequence in $\mathcal U_\infty^M$. The variable top data are coded in $V_{\theta+2}$ and use the fixed measures of $w$. Thus the lower cone and its order agree between $W$ and $M$.
4. **Last classes.** With $F(\alpha)=i(H)(\alpha,\theta)$, the identity at 1198–1201 first uses the definable normal ultrapower by $j(U)$ inside $M$, fixing the first argument $\theta$. The factorization uses $k(\theta)=\theta$. Applying $i$ to the definition of $F$ then evaluates the second normal ultrapower at its seed $i(\theta)$. This proves $[d]_{j(U)}=k(i_2(H)(\theta,i(\theta)))\in k[g]$.
5. **Decide in the right order.** Under the supposed cofinal map, the product below $p^\dagger$ forces that one of its image values is at least $\theta$. First force with the upper part. Name a lower condition $q\le p$ and an index $\xi<\eta$ witnessing the inequality. In $M$ apply the images of the Prikry property and the closure assertion in Section 7 to $j(w)$ with first point $\theta$. The direct order is $(2^\theta)^{++}$-closed there. There are at most $2^\theta$ possible pairs. Decide each equality test by direct extension and take a direct lower bound to determine a pair. This works below any direct upper refinement. To start below any stronger last class, take a representative and thin on a normal large set as in Check 4. The deciding last classes are therefore dense below the original one. The filter generated by $k[g]$ meets them, giving $T$ and a pair $(q,\xi)$. In $W$ decide the original value below $q$ by $r\le q$. Its value $\alpha<\theta$ is fixed. Now $r^\dagger=(r,T_r)\le j(r)$ forces the value $\alpha$. Its upper condition is compatible with $T$ by Check 4 inside $M$, because both last classes are in the same filter and both two-variable values use the same guide. This contradicts the choice of $(q,\xi)$.

## Final dependency check

[Lines 1255–1334][end] use Check 5 only to keep the top regular. For successive club points $u<v$, the lower factor from Check 4 is $u$-centered of size at most $u^+$, including the bottom collapse. The middle collapse adds no subsets of $u^{+3}$ and gives the fourth ideal by Proposition 12(ii). Apply the already checked Lemma 6 to the lower factor at each of the four predecessors. The already checked direct closure calculation protects the resulting sets and short sequences through the upper factor. For GCH, reverse the first two factors in the product and count nice names as in 1309–1319. The cut at the first inaccessible gives the model required by the graph proof.

This is an AI-assisted reading guide. It does not claim independent human verification. In particular it leaves the general parametric forcing facts from E, pp. 23–25, as cited inputs.

[src]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex
[tree]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L363-L403
[ten]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L438-L484
[first]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L487-L552
[second]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L554-L578
[quot]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L580-L645
[image]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L692-L711
[tail]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L713-L731
[lift]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L873-L920
[ext]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L922-L939
[guides]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L943-L1038
[lower]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1089-L1126
[repeat]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L966-L998
[upper]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1134-L1157
[insert]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1159-L1205
[finish]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1207-L1252
[end]: https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1255-L1334

## A direct union proof for Lemma 13

This supplement to [Lemma 13](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1089-L1126) checks the finite
compatibility step directly against [Eskew, version 4, p. 23](https://arxiv.org/pdf/1901.02821v4#page=23)
and [the ordering on p. 24](https://arxiv.org/pdf/1901.02821v4#page=24).
It avoids choosing a new representative of a common lower bound in the
second ultrapower. Its scope is the particular guide made of collapses.

**Local assertion.** Fix a nontrivial sequence $v$ at $b$ and a common stem ending at
$a<b$. Consider finitely many conditions with precisely that stem and last
entries $(v,A_j,H_j,h_j)$. Use the presentation of
[Section 7](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L943-L964) with $P=Q$, the identity projection and
$P(\alpha,\beta)=\mathrm{Col}(\alpha^{+4},\beta)$. If the last classes
$[h_j]_{U_v}$ have a common lower bound, then the conditions have a common
direct extension with the very same stem.

**What has to be checked.** Fix one acceptable pair constructing $v$.
Let $U=U_v$ be its normal measure, $i$ the first normal ultrapower, $i_2$
the two-step embedding and $g_v$ its guiding filter. In Eskew's notation
these are $U,i_{0,1},i_{0,2},G$. Page 23 defines $v(1)=G^*$ by evaluation
at $(b,i(b))$, using the identification of the class posets in the two
ultrapowers. Here the identification also follows from correctness of
the collapse by closure for the normal ultrapower, applied inside the
first ultrapower at $i(b)$. The one-variable functions need no such
filter membership. Page 24, (2)(b)–(e) and (3), requires the two domains
to be $A\cap b$ and its increasing pairs. Clause (4)(a) of the order
requires pointwise extension of both functions on the smaller domains
because the predecessor $a$ does not change.

**One-variable step.** In a collapse a finite compatible family has its
literal union as a common extension. A common lower bound implies
agreement wherever two maps are both defined, and a finite union
satisfies the size bound. By Łoś's theorem there is $D\in U$ inside
every $A_j\cap b$ on which the maps $h_j(\alpha)$ have such a union.

**Two-variable step.** The values
$u_j=i_2(H_j)(b,i(b))$ lie in $g_v$. Choose a common stronger member
of this filter. It extends the union of the $u_j$, so that union itself
belongs to $g_v$ by closure towards weaker conditions. In particular
this argument does not assume that a generic filter is closed under
arbitrary infima. Let $S$ consist of the increasing pairs where all
$H_j$ are defined and their union is a collapse condition. Since the
seed pair belongs to $i_2(S)$, for $U$-many $\alpha$ the section
$S_\alpha$ is in $U$. Write $D_0$ for those good first coordinates.
Normality now gives

$$
 B=D\cap D_0\cap
 \{\beta<b:\ \beta\in S_\alpha\text{ for every }\alpha\in D_0\cap\beta\}
 \ \in U .
$$

Thus every increasing pair in $B$ belongs to $S$. This last universal
property is stronger than holding on a set of full product measure.

**Recovering a condition.** In $\bigcap_j A_j$ keep ordinals in $B$ and
sequences whose first coordinate belongs to $B$, obtaining $A$.
The ordinal part is $B$. Each higher measure still contains $A$.
Indeed its defining initial-segment seed has first coordinate $b$, and
$b$ belongs to the image of $B$ under the embedding producing $v$.
On $B$ use the pointwise union of the $h_j$, and on $[B]^2$ use the
pointwise union $H$ of the $H_j$. Restriction to this domain preserves
the seed evaluation, since $(b,i(b))\in i_2([B]^2)$. Consequently
$i_2(H)(b,i(b))=\bigcup_j u_j\in g_v$. Hence $H\in v(1)$ and its
domain also witnesses the first measure-one requirement of p. 23.
All pointwise inequalities required by (4)(a) now hold. There are no
insertions, so (4)(b) is not used.

**Two applications.** Equal stem and equal last class suffice for the
centering assertion. The number of codes is at most $b$ by the
[stem and collapse count](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1094-L1102). The stronger compatible-class
version is used [at the end of Lemma 14](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1236-L1251).
There the calculation is internal to $M$. The one-variable classes are
compatible because they are in the filter generated by the image of
$g$. The two-variable values are in the guiding filter for $j(w)$ by
legality of the upper conditions. These are separate uses of filters.

This argument checks the local compatibility implication. It assumes
the indicated guide and sequence exist. The preparation, construction
of the sequence, and the decision step of Lemma 14 remain separate
written arguments. This is an author-side clarification prepared by
OpenAI Codex for Javi Lopez.

## Three checks around the union proof

Here are short ways to test the remaining steps in Checks 2, 3 and 5 above.
The tower used in the preparation and the short extender used in the
Radin argument are different embeddings.

### Lemma 11. Why the colour is still good in the quotient

Check the [four hypotheses of Eskew's Lemma 2.9](https://arxiv.org/pdf/1901.02821v4#page=5)
at the **first** projection. The tower hypotheses are at
[488–502](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L488-L502), the chain condition and the restriction
to old conditions at [529–544](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L529-L544), and the cover by
regular cuts and the two types of infima follow from
[379–403](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L379-L403) in the first extension. The projection
uses the spare subtree with label $\kappa$ disjoint from the low
restriction. The lift with the required containment is built in the
extension by the larger generic.

### Projection check

In [the second projection](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L554-L577), assume $\delta>\kappa$.
Work in $V[G]$. The order on partial maps puts extensions below their
restrictions. For a condition $p$ the least missing ordinal $\alpha$ exists
because the domain has size below $\kappa$. Put $s=p\restriction\alpha$.
The recursive map on initial segments is order preserving, so extending
$p$ always strengthens or preserves its image.

The projection test asks for an image **below** a requested condition.
If $a\leq\varphi(p)$, pick a successor of $s$ mapped to $a$ and fill just
the gap at $\alpha$ with its last digit. The longer initial segment now
visible may pass through coordinates already present in $p$. Its image
is still below $a$. The only inputs here are the top element,
$\kappa$-closure at limits of length below $\kappa$, and the size bound
$\lvert\mathbb A\rvert\leq\delta$ for the successor choices. This argument
does not invoke an equivalence of Boolean completions.

For the quotient there is a separate issue. The images of two conditions
can both lie in $h$ while their union reveals more coordinates. Being
stronger than two members of a filter does not by itself imply membership
in that filter. The paper avoids this inference by keeping the two raw
restrictions fixed. The following table checks sufficiency of this choice.

Here is a test of the [second projection and quotient](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L554-L609).
Take any finite same-colour family. Lemma 10 gives a ground condition
by literal union. Test each projected coordinate of the union.

| Coordinate | Why the union passes |
| --- | --- |
| Low tree $G$ | The restrictions have a common stronger member of the filter. This member extends their union, so the union lies in the filter. |
| Intermediate $h$ if present | The raw root coordinate, before name evaluation, is recorded in the colour. It is identical throughout the family, so no preservation of unions by the nonlinear projection is needed. |
| Final collapse $g$ if present | Its separate raw coordinate is recorded as well. The intervening closed iteration adds no short sequences changing the collapse. |
| High tree $H$ | Evaluation commutes with finite agreeing unions by [Lemma 9](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L405-L436). The same directedness and weakening argument as for $G$ applies. |

At $\delta=\kappa$ omit both raw coordinates. In the other case each
has at most $\delta$ ground possibilities, and the final collapse brings
the number of colours down to $\kappa$. For [612–644](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L612-L644)
the order of operations matters. Choose **one** name for the lifted
generic satisfying the set-sized requirements, before choosing $X$.
Then take all Boolean values in the same completion. For
$\gamma<\kappa$ the embedding fixes the length of a union indexed
by $\gamma$, giving preservation of that join. Bounded sets have
Boolean value zero. To label a positive value, choose a dense
quotient condition below it and use its colour. A common refinement
of finitely many such representatives witnesses that the intersection
has positive Boolean value. No claim about joins of length $\kappa$
is needed.

### Proposition 12(iii). Check the extension across a new cut

Use [the initial segment and closure](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L873-L891) for the
tower of target $\Omega$. The master condition construction uses
the [directed infima of the tail](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L721-L731) transported
from size below $\theta$ to size below $\Omega$. The closure of
$M[\widehat G]$ puts the relevant lists there. For $s<t$ the restriction of
$H_t$ is $H_s$. One inclusion uses weakening, and a member of $H_s$ is
already a condition of $H_t$ with empty tail. Thus the corresponding
master conditions commute with restriction, up to forcing equivalence.

At [901–920](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L901-L920) take $\xi<\eta<\gamma$. Compare the
extensions of the two earlier choices obtained by appending the tail
of $m_{t_\gamma}$.

1. Below $j(t_\xi)$ the later choice refines the earlier one.
2. On $[j(t_\xi),j(t_\eta))$ the later choice refines the new master
   tail there, by coherence and $q_\eta\le m_{t_\eta}$.
3. At and above $j(t_\eta)$ both use the same tail.

Thus an infimum of a descending chain suffices. The antichain is met
inside the new regular cut. Cofinal cuts put every image of a member of
$H$ in the generated filter. The [factor map](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L922-L939) then
uses singleton seeds to fix ordinals below $\theta^{++}$. Evaluation
of the image enumeration at these ordinals puts the whole rank segment
in the range. Induction on rank and injectivity identify its elements
with their preimages.

### Lemma 14. Why the two upper conditions can be compared

* [1134–1157](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1134-L1157). To meet a dense open set
  $j(f)(a)$ first intersect, in the normal ultrapower, the candidate
  dense sets indexed by tuples below its $\theta^{++}$. There are at
  most $\theta^{++}$ of them there, fewer than the closure bound
  $\theta^{+4}$. It is the universal assertion about the intersection
  which transfers to $M$. The actual tuple need not be a pointwise
  image.
* [1159–1205](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1159-L1205). The inserted old top uses
  [Eskew p. 24, (4)(b)](https://arxiv.org/pdf/1901.02821v4#page=24),
  with its original predecessor. The retained top uses (4)(a), now
  with predecessor $\theta$. Thus its one-variable map is the section
  of $j(H)$ at $\theta$. Its class is the factor image of the two-seed
  evaluation of $H$, by the displayed identity in the paper. Hence it
  belongs to the filter generated by the image of $g$.
* [1207–1251](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/f6fa2c5538594b8ed249c861ea2c1ea65bc1d9d2/paper.tex#L1207-L1251). In the product the two
  coordinates can be strengthened separately because the old
  quadruple stays present. Decide the name for a **lower condition
  and an index** by direct refinement upstairs. There are at most
  $2^\theta$ possibilities and the upper direct order is
  $(2^\theta)^{++}$-closed in $M$. Deciding classes are dense below
  the original one since one can strengthen the one-variable class
  first, shrinking its domain as above. Pick a deciding refinement
  $T$ with class in the generated filter. Only now choose $r\le q$
  downstairs deciding the old value. The conditions $T_r,T$ have
  compatible one-variable classes in the same collapse. The required
  witness to their compatibility is a collapse condition in $M$,
  even though the generic filter used to select it need not belong to
  $M$. Apply the direct union proof in $M$ to their common stem
  $\langle\theta\rangle$. The two product conditions would force
  incompatible values at the same index.

This proves only the stated regularity implication from the inputs
of Section 7. It requires no transfer of measurability.
