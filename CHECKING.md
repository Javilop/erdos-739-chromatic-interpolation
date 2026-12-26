# Checking the forcing argument for Erdős #739

This guide concerns §§3–9 of Javi Lopez’s [*Chromatic interpolation for infinite graphs*](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/8f3ef3e254a035dcd7449636995900ebd494fb70/paper.pdf) (version 1). Line numbers refer to the [submitted source](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/65a0001d83c12549c24a6bf1b524be21952cc006/paper.tex). The [later README](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/a3692615b178b2be3c3b1d5be5432f0297bf8f57/README.md) expands two details of the same proof. Both are included below. The [first review](https://erdosproblemaday.com/submission/96a4h8) checked the graph reduction and left the consistency construction open for review.

OpenAI Codex (GPT-6) prepared this guide with input from a separate reading by Claude. It is an author-side check. The cited forcing theorems remain external inputs.

The proposed implication is

$$
\operatorname{Con}(\mathsf{ZFC}+\mathsf{GCH}+\text{a huge cardinal})
\ \Longrightarrow\
\operatorname{Con}(\mathsf{ZFC}+\mathsf{GCH}+\mathsf{GI}).
$$

Here $\mathsf{GI}$ allows deletion of edges as well as vertices and puts no bound on the number of vertices. [Komjáth (1988)](https://doi.org/10.1007/BF02772573) supplies the negative consistency direction separately. His counterexample model fails GCH. Whether GCH alone implies $\mathsf{GI}$ remains a separate question.

**For a first reading, start at [the lift](#lifting-the-top-tower).** It explains how to pass from the whole image iteration to a short extender without assuming that arbitrary compatible pairs in an iteration have infima. The other two places where a change of forcing matters are [the quotient](#the-quotient-in-lemma-11) and [the repeat point](#regularity-at-the-repeat-point).

## Inputs and proof obligations

Throughout, $p\le q$ means that $p$ is stronger. Closure at $\rho$ concerns sequences of length **less than** $\rho$. Write $\mathrm{Col}(a,b)$ for partial maps from $a$ into $b$ of size less than $a$, ordered by extension. The first parameter will be regular.

| Input | Use here |
| --- | --- |
| [Eskew, *Local saturation and square everywhere*, v4](https://arxiv.org/pdf/1901.02821v4), denoted by E | Lemma 2.4 gives Easton’s distributivity lemma. Lemma 2.7 gives the tower presentation of almost hugeness. Lemma 2.9 applies to the tree in Lemma 11. The lift in Proposition 12 requires the argument below. |
| [E, pp. 23–25](https://arxiv.org/pdf/1901.02821v4#page=23) | Use the parametric measure-sequence theorem (Lemma 6.1), the order on p. 24, the factorization and club facts (Lemmas 6.3–6.4), and the Prikry property for the identity projection (Theorem 6.5). The product consequence of Corollary 6.7 is explained below. |
| [Cummings, *A model in which GCH holds at successors but fails at limits*](https://www.math.cmu.edu/users/jcumming/papers/paper1.pdf) | Sections 3.1 and 3.4 are the background for E’s measure-sequence and Prikry theorems. [Section 3.8](https://www.math.cmu.edu/users/jcumming/papers/paper1.pdf#page=48) (author's preprint, p. 48; the journal pages are 1–39) gives the repeat-point insertion. We check the insertion against **E’s order** and prove the regularity needed here. |

This guide takes E’s Lemma 6.1 and Theorem 6.5 as external theorems in the parametric form stated there. E refers to Cummings for the underlying arguments. The checks below concern the hypotheses and the use of these results in this proof.

The initial theory supplies GCH and a huge cardinal. The centered quotients, simultaneous preparation, lower-cone centering and preservation of regularity in this particular forcing are deductions to check. E’s conclusions about local saturation and square supply none of these. In particular no assumption about the existence of the desired ideals is added to the initial theory.

The [Lean development](formal/README.md) checks a conditional graph theorem. Its linked labels require positive intersection for **two** equally labeled sets. The written construction produces positive intersection for **every finite** family with one label. This stronger property is used in the preservation argument. The forcing and the consistency implication are mathematical arguments outside Lean.

## From centered ideals to the graph input

Write $\mathsf C(\kappa)$ for a proper, uniform, $\kappa$-complete ideal $I$ on $\kappa$ with labels below $\kappa$ on positive sets such that equally labeled finite families have positive intersection. If $\kappa=\mu^+$, each $f:\kappa\to\mu$ has a positive fiber by completeness. Record its value and label. Equal records give agreement on a positive set, hence on $\kappa$ coordinates. This proves Lemma 5.

**Lemma 6, lines 233–267, is the preservation lemma.** Lemma 9 is the term projection. Work initially with $\kappa=2^\mu=\mu^+$ and $F=\bigcup_{i<\mu}F_i$ where each $F_i$ is centered. The $\kappa$-chain condition preserves the regular cardinal $\kappa$. Every ordinal in $[\mu,\kappa)$ already had size $\mu$, so $\kappa=|\mu|^+$ even if $F$ collapses $\mu$.

In the extension take all subsets of old members of $I$. A sequence of fewer than $\kappa$ old covers can be covered by one old null set. Decide the length and use fewer than $\kappa$ possible covers per index by the chain condition. Regularity and old completeness finish the count. The resulting ideal contains all bounded sets and remains proper.

For each nice name $\dot X$ record the old labels, with a special null symbol, of

$$
A_i(\dot X)=\{\xi<\kappa:\exists q\in F_i\ (q\Vdash \xi\in\dot X)\}.
$$

There are at most $\kappa^\mu=\kappa$ records in the old model. If $p$ forces a finite list with the same record to be positive and its intersection covered by a fixed old null set $B$, look at possible members of the first name **below $p$**. They form a positive set. For some $i$ the possibilities witnessed in $F_i$ below $p$ are positive. Choose one such condition $q_0\le p$. All the unrestricted $A_i$ in the list now have the same positive label. Pick a common member outside $B$. The membership witnesses in $F_i$ have a common extension **together with $q_0$**. This last condition puts the contradiction below $p$. No cardinality bound on $F$ is required.

## The tree of collapses

In [Definition 7 and Lemmas 8–10](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/65a0001d83c12549c24a6bf1b524be21952cc006/paper.tex#L286-L399), the support bound applies at each node separately. At a node of label $a$ one counts the terminals used at the node and the children whose subtrees have at least one entry. Heights of individual positions are finite. A condition may meet unboundedly many finite levels.

**Closure and chain condition.** In $R(m,l)$ a directed union of fewer than $m$ conditions satisfies every local bound by regularity of the labels. Finite unions only need agreement on overlaps. At each finite depth fewer than $l$ positions are used, so each condition uses fewer than $l$ positions. Restriction to terminal types $b<t$ gives a regular suborder since one can paste a stronger restriction into the condition. For inaccessible $\alpha\in(m,l)$ the restriction below $\alpha$ has rank below $\alpha$ by the same level count. In an antichain indexed by $l$, press down a bound on these ranks at inaccessible indices. Thin to a fixed restriction, then choose a later index above all labels of an earlier condition. The two agree on their overlaps. This uses Mahloness of $l$. The root collapses and preservation of $m,l$ now give $l=m^+$.

**Term projection.** Under the hypotheses of Lemma 9, deciding antichains of size less than $a$ give at most $b^{<a}=b$ names modulo forced equality for ordinals below $b$. Evaluate the indexed name at each terminal. For a requested refinement below a condition of the first forcing, take all its possible positions. At a fixed node of label $c\ge a$ the $c$-chain condition bounds the possible local support by less than $c$, first bounding the length of an enumeration and then the choices at each index. This works at every node at once. On new positions use the requested name where specified and zero otherwise. For fixed generic, evaluation preserves domains and finite unions of agreeing conditions. This is the tree analogue of [E, Lemma 4.1](https://arxiv.org/pdf/1901.02821v4).

**Centering the old tree.** In Lemma 10 the extension $W$ preserves the regulars in $[d,l]$. Thus the high subtrees have the same positions. In $R(d,l)^W$ there are $d$ independent immediate copies of $R(a,l)^W$ for each regular $a>d$. For $a=d$ partition the indices at each root terminal type and child type into $d$ blocks of size $d$. Reindex inside each block. This gives

$$
R(d,l)^W\ \cong\ \prod_{\xi<d}^{<d\text{-support}} R(d,l)^W.
$$

Fewer than $d$ occupied blocks, each using fewer than $d$ root entries, use fewer than $d$ entries in total. Descendant restrictions are unchanged. Any old condition from the pertinent subtree can be put into a fresh copy below any condition of the new forcing. The generic therefore supplies a copy for each old condition. A common copy gives agreement on overlaps.

For an old condition with root $m<d$, record every terminal at a low node **including terminals of high type**, and the chosen copy at every first high node. There are fewer than $d$ entries by the level count and regularity of the uncountable $d$. In $W[H]$ all terminal values can be coded below $d$ by the collapses. There are at most $l=d^+\le 2^d$ positions. Code positions by distinct binary strings of length $d$ and choose fewer than $d$ bits distinguishing those in the record. The selected bits and the table on the resulting short strings cost only $d$ colors since $d^{<d}=d$ survives the $d$-closed forcing. Equal colors give agreement at shared low terminals and common copy labels at shared first high nodes. The resulting finite union is a condition already in the ground model.

## The quotient in Lemma 11

Use the tower of E, Lemma 2.7 with critical point $\kappa$ and target $\lambda$. Its target is closed under sequences shorter than $\lambda$. Thus the image of $P=R(m,\kappa)$ is the ground $R(m,\lambda)$, which is $\lambda$-cc. Restriction below $\kappa$ and a designated immediate subtree of label $\kappa$ can be strengthened independently. Apply Lemma 9 through $P$ to obtain the projection to $P*\dot Q$, with $Q=R(\kappa,\lambda)^{V[G]}$. It is the identity on the first factor. In fact each condition extends its low restriction.

The hypotheses of [E, Lemma 2.9](https://arxiv.org/pdf/1901.02821v4#page=5) hold here. The terminal cuts are increasing regular suborders of size below $\lambda$ covering $Q$. They and $Q$ have binary infima for compatible pairs and directed infima for families of size below $\kappa$, all by unions. In the extension by the full image generic $\widehat G$ this gives $j_0:V[G]\to M[\widehat G]$ and a generic $\widehat K$ containing $j_0''K$ for the projected $Q$-generic $K$.

If $\delta=\kappa$, use the identity as the second projection. Otherwise take two distinct root factors $\mathrm{Col}(\kappa,\delta)$ in $Q$ and a separate subtree of label $\delta$.

1. For the first factor, map the immediate successors of each initial sequence onto the cone below its current value in $\mathbb A$. At limits use $\kappa$-closure. Map a partial function by its longest initial segment. Filling the first hole realizes a refinement, even if later preassigned coordinates strengthen it further.
2. Keep the second factor as the final collapse. The intervening forcings add no sequences of length below $\kappa$, so this is the same poset.
3. Apply the term projection through $\mathbb A$ to the subtree. For $\delta>\kappa$, forcing with $P$ has size below $\delta$ and preserves GCH at and above $\delta$.

Write $\sigma$ for this projection and $F=\sigma[K]$ for the generated filter. The generic $j_0(\sigma)[\widehat K]$ contains $j_0''F$. Silver’s criterion thus lifts the embedding on $V[G][F]$. That intermediate model need not contain $K$.

**Check membership in the quotient.** In $V[G][F]$ let $D$ consist of image-forcing conditions whose composite projection is in the projected generic. Before the high tree generic, the two initial forcings preserve the regulars in $[\delta,\lambda]$, as well as Mahloness of $\lambda$ by size. The equality $\delta^{<\delta}=\delta$ follows by counting antichains of size below $\delta$ for a $\delta$-cc forcing of size at most $\delta$. When $\delta=\kappa$ apply this count to $P$ alone. Lemma 10 therefore gives $\delta$ colors on the old tree.

For $\delta>\kappa$ also record the **raw** restrictions to the two collapse factors before term evaluation. In the ground model $\delta^{<\kappa}=\delta$, so the total cost is still $\delta$, of final size $\kappa$. In a finite union of equally labeled conditions the low restriction remains in $G$ by directedness and weakening. The first evaluation commutes with the union. Equal raw factors give identical evaluated factors for the fixed generic, so the possibly nonlinear map onto $\mathbb A$ has unchanged value. The collapse coordinate also stays fixed. The high-tree coordinate is a union after the required evaluations and belongs to its generic by directedness and weakening. This proves centeredness **inside $D$**.

**Fix the names before taking Boolean values.** The target dense sets can depend on $\widehat G$. By E, Lemma 2.9, $D$ forces the existence of a filter on $j_0(Q)$ generic over $M[\widehat G]$ and containing $j_0[K]$. Apply the maximum principle to this set-sized assertion to fix a $D$-name for $\widehat K$, hence also for the filter generated by $j_0(\sigma)[\widehat K]$. See [Check 2](SECOND-READ-96a4h8.md#2-lemma-11-needs-two-projections-and-a-union-surviving-both). Use a ground set of names $\dot X$ for subsets of $\kappa$. For $X=\dot X^{G*F}$ put

$$
b_X=\big\Vert\,\kappa\in j(\dot X)^{\widehat G*\widehat F}\,\big\Vert_{\mathrm{RO}(D)}.
$$

If two names give the same set, some condition in $G*F$ forces equality. Its image lies in the lifted generic, so the quotient forces the two images equal. The lift preserves complements and joins indexed below its critical point. Thus the zero fiber is a proper $\kappa$-complete ideal killing bounded sets. The nonzero values can be labeled by a center of a stronger condition in $D$. Finite meets with a common label stay nonzero. An embedding of the quotient into the completion suffices here. Surjectivity onto the completion is unnecessary.

## The preparation in Proposition 12

Keep the original huge embedding separate from the almost-huge tower used to lift the iteration. For the huge embedding with critical point $\theta$ and target $\Omega$, closure under $\Omega$-sequences transfers Mahloness of $\Omega$ to the ground model. The derived tower up to $\Omega$ is in that target. The rank test of E, Lemma 2.7 therefore gives a normal-measure-one set of $\alpha<\theta$ with towers to $\theta$. For each such $\alpha$, a tower to $\theta$ belongs to the huge target and $\alpha$ is fixed, so measure-one many $\beta$ admit a tower from $\alpha$ to $\beta$. A diagonal intersection gives $X$ with the required property for **every** pair $\alpha<\beta$ in $X$. Compare [E, p. 17](https://arxiv.org/pdf/1901.02821v4#page=17).

Use the closure of $X\cup\{\omega\}$ as in lines 563–577. At a point $a$ let $c(a)$ be the next endpoint. Use $b(a)=a$ except at non-Mahlo limit points, where $b(a)=(a^+)^V$. The stage forcing is $R(b(a),c(a))$. Use the actual ordinal heights for Easton support. The following checks apply also to the image iteration computed with $j(X)$.

* **Names and cuts.** When the prefix has size at most $b(a)<c(a)$, the set of possible entries of a name for a stage condition has size below $c(a)$ by the chain condition. Normalized names use deciding antichains, with empty default off the relevant case. Inaccessibility of $c(a)$ gives at most $c(a)$ such names of rank below it. A support in the quotient can be covered by its possible ground members. At any ground inaccessible $\rho>a$ use deciding antichains for a bound below $\rho$. The prefix has size less than $\rho$, so the possible bounds stay bounded. Thus the quotient may be presented as the full tail in the prefix extension.
* **Directed infima.** For a directed family of size below $b(a)$ take the union of supports. Each higher inaccessible support cut is regular at the cut $a$. Recursively, the common stronger prefix already constructed forces that the family of graphs at the current stage is directed, using empty graphs for absent coordinates. Its size there is less than the stage base. Use the union, with empty default where it is illegal. Every lower bound forces extension of that union at this coordinate. This proves greatestness by induction. The recursion depends only on the prefix, so it commutes with initial restriction up to forcing equivalence. This argument to any given height only uses the bases already verified below it.
* **Isolated endpoints.** The prefix of size below the next endpoint preserves its Mahloness. Lemma 8 makes that endpoint the successor of the base. The prefix through the stage has size at most the endpoint. The subsequent tail is closed at the endpoint.
* **Limit points.** Preserved earlier endpoints are cofinal in $a$. At a singular ground limit $a$ the prefix has size at most $a^a=a^+$. The ordinal $a$ is still singular. Any collapse or singularization of its old successor would give a cofinal sequence of regular length at most $a$, hence of length **below** $a$. Choose an earlier isolated endpoint $c$ above that length. The sequence would already occur after a prefix of size at most $c<a$, which cannot change the old successor’s cofinality. At a regular limit $a$ the support bound gives a direct limit of size at most $a$. The same short-sequence argument preserves regularity. Each bounded power set is already computed at a small earlier prefix, preserving the strong limit property.
* **Chain condition at a Mahlo limit.** Press down support bounds below inaccessible indices. Thin to a fixed restriction below the resulting common bound. Take two indices with the later one above the earlier support and paste the disjoint remainders. This gives the chain condition also at $\Omega$. A club witnessing failure of Mahloness persists at a surviving regular limit. New regular limits cannot arise from singulars or successors. Consequently the Mahlo points needed below $\theta$ are ground Mahlo limits of the iteration.

### Arithmetic in the prepared model

Before a stage of base $b$ the prefix has size at most $b$. Counting names over ground GCH gives GCH at and above $b$. Its next endpoint $c$ is inaccessible before the stage. There are at most $c$ nice names for subsets of $b$ because the stage has size $c$ and is $c$-cc. It makes $c=b^+$, and the $c$-closed tail adds no subsets of $b$. This covers isolated bases as well as Mahlo limits, including the stage at $\theta$ in the image iteration.

Here is the extension of this calculation in the README. At a regular non-Mahlo limit $a$ the prefix has size at most $a$. Ground GCH bounds the names for subsets by $a^+$, and the tail starts at the old successor. At a singular limit $a$ let $\mu=\operatorname{cf}^V(a)$ and choose increasing isolated endpoints $c_i$ cofinal in $a$ for $i<\mu$. The restriction of any subset of $a$ to $c_i$ already has a name at the prefix through $c_{i+1}$, by subsequent closure. There are fewer than $a$ choices for such a name by the prefix bound and ground GCH. Fix ground ordinal codes below $a$ for these choices.

The sequence of codes has length $\mu$. It belongs to the extension at a **fixed** earlier isolated endpoint $c$ with $\mu<c<a$, since the tail from $c$ is $c$-closed. A prefix of size at most $c$ has at most

$$
a^{c\cdot\mu}\le (2^a)^a=a^+
$$

names for such sequences, using deciding antichains in the ground model. The full generic and the codes recover the subset. The old $a^+$ was preserved, so this is GCH at $a$. Above and at $\Omega$ the total size bound suffices. This accounts for the arithmetic before applying E’s parametric construction.

### Which ideal is available when?

For Mahlo $u<v<\theta$ in the prepared model $W$, put $u_i=(u^{+i})^W$, with $u_0=u$. In this table the entries denote **ordinal endpoints** of the iteration. For the final application $u,v$ will be consecutive points of the Radin club. They need not be consecutive during preparation.

| Target | $(m,\kappa,\delta,\lambda)$ for Lemma 11 | First needed |
| --- | --- | --- |
| $u_1$ | $(u,u_1,u_1,u_2)$ | In $W$ |
| $u_2$ | $(u_1,u_2,u_2,u_3)$ | In $W$ |
| $u_3$ | $(u_2,u_3,u_3,u_4)$ | In $W$ |
| $u_4$ | $(u_3,u_4,v,(v^+)^W)$ | After $\mathrm{Col}(u_4,v)$ over $W$ |

At the cut before stage $m$, $\kappa$ and $\lambda$ are isolated points of $X$. The prefix has size at most $m$ and lies in $V_\kappa$. The tower from $\kappa$ to $\lambda$ lifts using the same small generic on both sides. Closure under sequences shorter than $\lambda$ is preserved by deciding antichains and coding names. For the tower presentation, an old target name $j(f)(j''\alpha)$ can be evaluated by evaluating the names in $f$ pointwise in the small generic, defaulting to the empty name on invalid entries. This keeps the seed $j''\alpha$.

The small prefix preserves the three Mahlo parameters. In the first three rows $\mathbb A$ is trivial. In the last row the tail up to $\delta$ from $\kappa$ is $\kappa$-closed, of size at most $\delta$ in the cut extension, and $\delta$-cc. For the last assertion factor the full $\delta$-cc prefix. A name forced by a condition to enumerate a $\delta$-antichain in the quotient would yield a $\delta$-antichain in the two-step iteration.

The tail after the stage ending at $\lambda$ is $\lambda$-closed. In the last row it preserves the collapse as a poset and preserves its size $\delta<\lambda$. In that tail extension the collapse is thus $\lambda$-cc. Easton’s lemma, E 2.4, gives $\lambda$-distributivity of the tail after reversing the order. The ideal and its labels survive. The fourth row requires only the **forced** conclusion about $\mathsf C(u_4)$.

## Lifting the top tower

This expands [lines 708–748](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/65a0001d83c12549c24a6bf1b524be21952cc006/paper.tex#L708-L748). Take the tower embedding $j:V\to M$ with $j(\theta)=\Omega$ supplied by E 2.7. Force with the **whole** image $P_\Omega=j(P_\theta)$ and write $\widehat G=G*H$ and $W=V[\widehat G]$. The initial segment is $P_\theta$, whose conditions have rank below $\theta$. Hence $j''G\subseteq\widehat G$ and the first lift is

$$
j_0:V[G]\longrightarrow M[\widehat G].
$$

The task is to construct a generic **in $W$** containing $j_0''H$. The binary-infimum hypothesis of E 2.9 is unnecessary for this construction.

**1. Closure of the target.** In $W$, $M[\widehat G]$ is closed under sequences shorter than $\Omega$. For an ordinal sequence use deciding antichains in $P_\Omega$. The $\Omega$-chain condition, regularity and ground closure put the sequence of antichains and their values in $M$. For a short sequence of target elements choose names in $M$, bound their ranks and code them by a well-order of the corresponding set of names in $M$. Apply the ordinal case and evaluate.

**2. Enough bounded antichains.** In $V[G]$ let $Q$ be the tail from $\theta$ to $\Omega$ and $Q_t$ its cut before $t$, for $\theta<t<\Omega$. Truncations are projections. The cuts have size below $\Omega$ and cover $Q$. In this model $\Omega$ is inaccessible and $Q$ is $\Omega$-cc of size at most $\Omega$. Thus the set of maximal antichains has size at most $\Omega^{<\Omega}=\Omega$. By elementarity the target’s set of maximal antichains of $j_0(Q)$ has internal size at most $j(\Omega)$. Since $j(\Omega)<\Omega^+$ in the ground model, in $W$ list them as $A_\gamma$ for $\gamma<\Omega$, allowing repetitions.

Internally each such antichain has size below the regular $j(\Omega)$ and the image iteration has bounded supports. Consequently it is bounded in the image iteration. Use $\sup j''\Omega=j(\Omega)$ to choose increasing cofinal cuts $t_\gamma<\Omega$ with $A_\gamma\subseteq j_0(Q_{t_\gamma})$. Regularity of $\Omega$ in $W$ permits the choices at limit stages.

**3. Coherent master conditions.** For $H_t=H\cap Q_t$, restriction maps $H_t$ onto $H_s$ when $s<t$. One inclusion follows by weakening. For the other, view a shorter condition as a longer one with empty tail. Each $H_t$ is directed, by projecting common extensions.

In $V[G]$ the base at $\theta$ is $\theta$, since it was a ground Mahlo limit of $X$. Only the limit-point property is needed here, since $X$ is unbounded in $\theta$ and $j(X)$ agrees with $X$ below $\theta$. There is no need to assume $\theta\in j(X)$ for the chosen tower. The directed-infimum and restriction statements of lines 608–616 hold for $Q$ and all its cuts for families of size below $\theta$. **Apply $j_0$ to these statements.** The bound in $M[\widehat G]$ becomes $\Omega$. The set $j_0''H_t$ is obtained in $W$ by applying the ground tower to a set of names. A listing of it of length less than $\Omega$ belongs to the target by step 1. It is directed there, so

$$
m_t=\inf j_0''H_t\in j_0(Q_t),\qquad
m_t\mathbin{\upharpoonright}j(s)\equiv m_s.
$$

The second assertion follows by commutation of the infimum with restriction and the surjectivity just proved. Here $\equiv$ means mutual extension. Merely having lower bounds for descending chains would not establish this coherence.

**4. The recursion.** Choose $q_\gamma\in j_0(Q_{t_\gamma})$ below $m_{t_\gamma}$ and below a member of $A_\gamma$, decreasing with $\gamma$. At step $\gamma$, set $t=t_\gamma$. For each $\xi<\gamma$ replace the prefix of $m_t$ before $j(t_\xi)$ by $q_\xi$, retaining the tail names of $m_t$. Call the result $r_\xi$.

This replacement is legal because $q_\xi\le m_{t_\xi}\equiv m_t\upharpoonright j(t_\xi)$. Strengthening a prefix preserves what that prefix forces about subsequent coordinates. Thus $r_\xi\le m_t,q_\xi$. For $\xi<\eta<\gamma$, $q_\eta$ extends $q_\xi$ and is below $m_t\upharpoonright j(t_\eta)$. It therefore extends the entire restriction of $r_\xi$ to $j(t_\eta)$. Beyond that cut the tails agree. Hence $r_\eta\le r_\xi$.

The chain belongs to the target by step 1. Its length is below $\Omega$, so step 3 gives a lower bound in the current cut. At step zero use $m_t$ itself. The antichain $A_\gamma$ is maximal in the cut by regularity of the suborder. Take a common refinement of the bound and a compatible antichain member. This completes the recursion without needing a greatest lower bound for that pair.

**5. Containment and lift.** The filter generated by the $q_\gamma$ meets every listed antichain. For $h\in H$ choose $t$ with $h\in H_t$ and then $\gamma$ with $t_\gamma\ge t$. Now $q_\gamma\le m_{t_\gamma}\le j_0(h)$, viewing shorter conditions in longer cuts. Thus $\widehat H$ contains $j_0''H$. Silver’s criterion gives $j^*:W\to N=M[\widehat G*\widehat H]$. All choices took place in $W$. No bound at stage $\Omega$ was needed.

**Cross-check for the tree lift in Lemma 11.** Steps 1–5 also give the instance of E 2.9 used there. Replace $\theta,\Omega$ by $\kappa,\lambda$ and the tail by $Q=R(\kappa,\lambda)^{V[G]}$. Use terminal cuts instead of iteration cuts. Restriction commutes with directed unions, and replacing a restriction by a stronger one is legal by the finite-union rule of Lemma 8. The antichain count uses inaccessibility of $\lambda$ in $V[G]$. After forcing with $j(P)$ only regularity of $\lambda$ and the inherited short-sequence closure of the target are needed for the recursion. In that case $\lambda$ need no longer be inaccessible.

### Why the short extender suffices

Since $\Omega$ remains inaccessible, step 1 gives $V_\Omega^W\subseteq M[\widehat G]\subseteq N$ by induction on rank. Set $\lambda=(2^\theta)^+=\theta^{++}$. The rank segment $V_{\theta+2}$, where $+2$ is ordinal addition, has size $\lambda$ in both models. Derive a $(\theta,\lambda)$-extender from $j^*$ using sets of names for subsets of finite powers of $\theta$. This produces a set in $W$.

The factor map from its ultrapower into $N$ fixes all ordinals below $\lambda$ since they are available as seeds. Its range contains $j^*(f)(\theta)$, with $f(\xi)$ an enumeration of $V_{\xi+2}$ by its cardinal. Evaluating at the fixed indices below $\lambda$ puts **every** member of $V_{\theta+2}^W$ in the range. Induct on rank. For $k(x)=y$ in this segment, every member of $y$ already has itself as preimage. Elementarity and injectivity then give $x=y$. This yields the containment required by Proposition 12(iii).

## The interleaved Radin forcing

Change notation as in §7. Now $j:W\to M$ is the **short extender** embedding. Let $U$ be its normal measure on $\theta$, $i:W\to N$ the normal ultrapower, $k:N\to M$ the factor map, and $i_2=i^N_{i(U)}\circ i$. Keep $\lambda=\theta^{++}$. The tree $R(m,l)$ used in preparation has finished its role.

### Checking the hypotheses of E

For Mahlo $\alpha<\beta$ take $P(\alpha,\beta)=Q(\alpha,\beta)=\mathrm{Col}(\alpha^{+4},\beta)$ with identity projection. This is the identity case of [E, pp. 23–24](https://arxiv.org/pdf/1901.02821v4#page=23).

* The collapse has size $\beta$ by inaccessibility, and is $\alpha^{+4}$-closed. Under the prepared GCH this is more than the required $(2^\alpha)^{++}=\alpha^{+3}$ closure.
* A normal ultrapower $i_\beta:W\to N_\beta$ at measurable $\beta$ computes the same $P(\alpha,\beta)$ by closure under $\beta$-sequences. Inside $N_\beta$ there are at most $i_\beta(\beta^+)$ dense subsets of $P(\beta,i_\beta(\beta))$. Externally $|i_\beta(\beta^+)|\le(\beta^+)^\beta=\beta^+$. The internal collapse has lower bounds for the external descending sequences of length below $\beta^+$, since these sequences belong to $N_\beta$. Enumerate the dense sets and descend for $\beta^+$ stages. No final lower bound is required.
* For acceptability, $[\lambda]^\theta\subseteq M$. To see the cardinal computation, a relation on a subset of $\mathcal P(\theta)$ can be coded by a family of subsets of $\theta$, using a fixed pairing of two subsets into one. All these codes lie in $V_{\theta+2}^W\subseteq M$. In particular the well-order codes compute $(\theta^{++})^M=\lambda$ by GCH. A $\theta$-sequence below $\theta^+$ can be coded by $\theta$ many well-orders on subsets of $\theta$. Any $\theta$-sequence below $\lambda$ has bounded range. Use in $M$ a surjection from $\theta^+$ onto a nonzero bound and apply the previous coding to the indices.

Fix the resulting guide $g\subseteq P(\theta,i(\theta))^N$. **E, Lemma 6.1** supplies a sequence $z\in\mathcal U_\infty$ of length $\lambda$. Its two-variable guide consists of functions $H$ with $i_2(H)(\theta,i(\theta))\in g$ on the required domains. For $1<\xi<\lambda$ the measure $z(\xi)$ tests membership of $z\upharpoonright\xi$ in the image of a set. There are only $2^{|V_\theta|}=\theta^+$ possible subsets of $V_\theta$. Thus for some $2<\nu<\lambda$ every member of $z(\nu)$ already belongs to one of the measures indexed strictly between $1$ and $\nu$. Put $w=z\upharpoonright\nu$. If $A$ is $w$-measure-one, its complement cannot belong to $z(\nu)$. Consequently $w\in j(A)$. Separately, $\theta\in j(A)$ follows from the normal measure on the ordinal part.

### Lower cones and small subsets

In a quadruple at $b$ with sequence $v$ and previous point $a$, $h$ describes the collapse out of $a$ and $H$ the collapses between later inserted points. All higher measures project by the first coordinate to the same normal measure $U_v$. Indeed the first coordinate of each generating initial segment is $b$. Thus thinning the ordinal domain to a normal-measure-one set and restricting the first coordinates of sequences accordingly preserves all the measures.

**Lemma 13.** For a fixed lower cone through $v$, the stem before the last quadruple has at most $b$ possibilities. Newly inserted smaller objects have rank below $b$, and any previously displayed sequences are fixed. The remaining data have at most $2^b=b^+$ possibilities. Label a condition by the stem and the last class $[h]_{U_v}$. The class belongs to $P(a,b)$ by correctness of the normal ultrapower, so there are at most $b$ labels.

Here is the compatibility argument in the slightly stronger form needed at the top. Assume a common stem and **compatible** last classes for a finite family, meaning that they have a common refinement. Represent such a refinement by a one-variable function. Choose a common refinement of the two-variable evaluations in the guiding filter. The collapse is computed identically in the first and second normal ultrapowers by the correctness clause above, applied internally. Hence the refinement has a representative on pairs by the two normal seeds.

The simultaneous pointwise inequalities hold on a set large for the iterated normal measure. For each good first coordinate take its measure-one section of good second coordinates. Intersect the good first coordinates with the diagonal intersection of these sections. Every increasing pair from the resulting set satisfies the inequalities. Shrink further for the one-variable inequalities and the original domains. The first-coordinate observation keeps all higher measures. This gives a common refinement of the conditions themselves. Equal labels in particular suffice, proving $b$-centeredness.

**Direct closure.** For a cone starting at $a$, a decreasing direct chain of length below $(2^a)^{++}$ has fixed points and sequence entries. Every later point $b$ is Mahlo and exceeds this length. Take intersections in the $b$-complete measures and unions in the collapse factors. For a guiding filter, the short chain of its values belongs to the normal ultrapower by closure. Its union is a condition there. Conditions below that union or incompatible with a term form a dense set, since a condition compatible with every term can be united with the union. Genericity puts the union in the filter. Represent it on pairs and use the preceding thinning argument, now intersecting fewer than $b$ measure-one sets. This works at each of the finitely many fixed entries.

**E, Theorem 6.5** is the external Prikry-property input. It applies directly to the identity projection. For $\tau=(2^a)^+$, make $\tau$ successive direct decisions about membership and take a final bound by $\tau^+$-closure. Thus the cone adds no subset of $\tau$. If a ground factor $S$ has size at most $\tau$, take the cone first in the product. An $S$-name for a subset of $\tau$ can be coded by a subset of $S\times\tau$, already in the ground model. This proves the product assertion of E, Corollary 6.7, without assuming closure survives a change of order.

## Regularity at the repeat point

[The proof of Lemma 14](https://github.com/Javilop/erdos-739-chromatic-interpolation/blob/65a0001d83c12549c24a6bf1b524be21952cc006/paper.tex#L909-L1001) needs regularity only. The following checks keep the genericity and compatibility assertions in their respective models.

**The filter generated by $k''g$.** The factor map fixes $\theta$ by the choice of normal seed, and $k((\theta^{++})^N)=\lambda$. A dense open subset of $P(\theta,j(\theta))^M$ in $M$ has the form $j(f)(d)=k(i(f))(d)$ for a finite tuple $d$ below $\lambda$. Inside $N$ intersect the dense open sets of $P(\theta,i(\theta))^N$ of the form $i(f)(e)$ for all tuples of the same length below $(\theta^{++})^N$, ignoring inapplicable values. This family has size at most $(\theta^{++})^N$, below the closure bound $(\theta^{+4})^N$. A condition of $g$ meeting the intersection satisfies a universal statement about the tuples. Its image therefore belongs to $j(f)(d)$, even if $d$ is outside the pointwise range of $k$. This proves genericity over $M$.

**Check the insertion using [E, p. 24, clauses 4(a) and 4(b)](https://arxiv.org/pdf/1901.02821v4#page=24).** Write $r$ with final quadruple $(w,A,H,h)$. In $j(r)$ insert that quadruple at $\theta$, and above it use $(j(w),B,J,d)$ with $B$ the part of $j(A)$ strictly above $\theta$, $J$ the corresponding restriction of $j(H)$, and $d(\beta)=j(H)(\theta,\beta)$. Denote the two-entry upper condition starting at $\theta$ by $T_r$.

* For the inserted entry, clause 4(b) requires $w\in j(A)$ and $A\subseteq j(A)$. The repeat point gives the former. Every member of $A$ has rank below $\theta$, giving the latter. The predecessor is unchanged. The functions on lower arguments agree with their images.
* For the retained top entry, clause 4(a) requires the restricted measure-one set, refinement of the two-variable function, and, with the larger predecessor $\theta$, refinement of $j(H)(\theta,\cdot)$. The definition of $d$ gives equality, and $\theta\in j(A)$ makes the evaluation legal.

Thus $r^\dagger=(r,T_r)\le j(r)$ in the factored cone. Moreover, if $r\le p$, the retained top quadruple in $r$ refines the two-variable function of $p$ on its whole domain even when its predecessor changes. Evaluating the image inequality at $(\theta,\beta)$ gives $T_r\le T_p$.

**Agreement on the lower cone.** The repeat point applied to $\mathcal U_\infty\cap V_\theta$ gives $w\in j(\mathcal U_\infty\cap V_\theta)$. For every $x\in V_\theta$, membership in this image agrees with membership in $\mathcal U_\infty\cap V_\theta$, simply because $j(x)=x$. This checks admissibility of lower sequences without needing absoluteness of arbitrary extender existence. All lower sequences inserted below the fixed starting condition come from sets contained in $V_\theta$. The variable data at the top are subsets of $V_\theta$ or functions coded by such subsets, available in $M$ by $V_{\theta+2}^W\subseteq M$. The measure and guide tests use the fixed entries of $w$. Thus the lower cone and its order agree in the two models.

**Compute the last class.** For the $H$ of $r$ put $F(\alpha)=i(H)(\alpha,\theta)$ on its natural domain. Then

$$
[d]_{j(U)}
 =j(i(H))(\theta,j(\theta))
 =j(F)(\theta)
 =k(i(F)(\theta))
 =k\big(i_2(H)(\theta,i(\theta))\big)\in k''g.
$$

The first evaluation is the normal ultrapower inside $M$ by $j(U)$, since the ultrapower operation is definable from the measure. Its critical point is $j(\theta)$, so it leaves the first argument $\theta$ unchanged. For the last, apply $i$ to the same definition to compute the second ultrapower inside $N$. The middle factorization uses $k(\theta)=\theta$.

**The contradiction.** Suppose $p$ forces a cofinal $\dot f:\eta\to\theta$ for $\eta<\theta$. In $M$ the cone below $p^\dagger$ splits at the inserted quadruple. The lower part is the cone below $p$, of size at most $2^\theta$ in $M$. The upper part starts at $\theta$ below $T_p$. The product forces $j(\dot f)(\xi)\ge\theta$ for some $\xi<\eta$. With the upper factor first, name a pair $(q,\xi)$ consisting of a lower condition $q\le p$ forcing this inequality and its index. There are at most $2^\theta$ possible pairs. By the Prikry property and direct closure, below every direct refinement of $T_p$ a further direct refinement decides the pair.

Inside $M$ the last classes of these deciding direct refinements are dense below the last class of $T_p$. Indeed any stronger class has a representative which refines the old function after shrinking to a measure-one set. Restrict the first coordinates of sequences too, then decide the pair. Use the generic filter generated by $k''g$ to select a deciding upper condition $T$ with its last class in that filter. Equivalently, meet the downward closure of the dense set and use upward closure of the filter. Then $(q,T)$ forces the inequality in $M$.

In $W$ choose $r\le q$ deciding $\dot f(\xi)=\alpha<\theta$. By elementarity $j(r)$ forces the value $\alpha$ in $M$. But $r^\dagger\le j(r)$ has lower part $r\le q$. Its upper condition $T_r$ has last class compatible with that of $T$, witnessed by a common stronger class in $M$ from the generated filter. The two-variable values belong to the same guide for $j(w)$ inside $M$. The compatibility argument of Lemma 13 now supplies a common upper refinement in $M$. This contradicts the inequality forced by $(q,T)$.

## Final cardinal and ideal calculation

Use the club and splitting from E, Lemmas 6.3–6.4. The extra bottom collapse to make the minimum countable consists of finite maps and can be taken as a ground product factor. It preserves top regularity by size. Take consecutive club points $u<v$. A pair fixes its predecessor. Below a displayed quadruple the measure-one domain permits insertions arbitrarily high below that point, so a noninitial limit point is represented by a quadruple and a successor point by a pair. Directedness puts the finite block from the last limit or minimum through $u,v$ in one condition.

The cone, including the bottom collapse, splits as $F_u\times D_{u,v}\times T_v$. Each displayed pair fixes a gap and factors out its collapse. Splitting at a quadruple with no intervening pair follows directly from the order. The three relevant bounds are as follows.

| Factor | Bound in $W$ |
| --- | --- |
| Lower factor $F_u$ through $u$ | $u$-centered and of size at most $u^+$ by Lemma 13 at a limit, recording also the exact bottom condition. At a successor or minimum the size is at most $u$ by the finite product. |
| Gap $D_{u,v}$ | A cone in $\mathrm{Col}(u_4,v)$, $u_4$-closed, of size at most $v$, making $\lvert v\rvert=u_4$. |
| Upper factor $T_v$ | Adds no subsets of $(2^v)^+=v^{++}$ over the first two factors, whose product has size at most $v$. |

**Take the gap first for the ideals.** It preserves the first three ideals and supplies the fourth by Proposition 12(ii). For each $m=u,u_1,u_2,u_3$ it preserves $2^m=m^+$ since it adds no subsets of $u_3$ and preserves $u_4$. The ground lower factor remains $m$-centered. Lemma 6 now preserves all four ideals and identifies each successor as $|m|^+$, including when $u$ collapses. Subsets and sequences needed for the ideals, cardinal comparisons and labels can all be coded below $v^{++}$. Thus the upper factor preserves the conclusions.

**Take the lower factor first for GCH.** By the $u^+$-chain condition, a nice name for a subset of $m$ has size at most $m$. In $W$ the number of such names is at most $(u^+)^m\le(2^m)^m=m^+$. Reversing the product, a name over $F_u$ is coded by a subset of $m\times F_u$ of ground ambient size at most $u_3$. The gap adds no such codes. The upper factor adds no relevant subsets either. Hence $2^{|m|}=m^+$, including at a singular limit point. The case $u_4=|v|$ follows from the next block starting at $v$.

The minimum becomes countable, each next point has the size of the fourth successor, and each limit point remains a cardinal because preserved successors are cofinal in it. The club is unbounded, so these blocks exhaust all infinite cardinals below $\theta$. Regularity from Lemma 14 and GCH below $\theta$ make $\theta$ inaccessible.

Finally let $\rho\le\theta$ be the least inaccessible of the final extension. In $V_\rho$, ZFC and GCH hold and there is no weakly inaccessible cardinal. The ideal and labeling witnesses for successors below $\rho$ belong to $V_\rho$ by rank. Lemma 5 supplies the function colorings, and GCH makes every singular cardinal there strong limit. Theorem 4 applies internally to every graph of this model. This is why the construction yields the unbounded graph statement while only arranging the witnesses below $\theta$.
