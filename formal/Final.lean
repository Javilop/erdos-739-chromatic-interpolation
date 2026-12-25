/- New module (25 Dec 2026). Layer 1 of the #739 formalisation: the combinatorial
derivation of chromatic interpolation from the properties of the final model, with
those properties as explicit named hypotheses (structure fields, not axioms). MIT. -/
module

public import Centered

@[expose] public section

open Cardinal SimpleGraph Ordinal

universe u

namespace Galvin

/-! ### Galvin's interpolation property, in the Formal Conjectures shape -/

/-- `GI` for graphs whose chromatic cardinal is below `Θ`. -/
def GIBelow (Θ : Cardinal.{u}) : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V) (n : Cardinal.{u}), G.chromaticCardinal < Θ →
    ℵ₀ ≤ n → n < G.chromaticCardinal → ∃ H : G.Subgraph, H.coe.chromaticCardinal = n

/-- `GI` for all graphs in the universe `u`: the conclusion of Erdős #739 (positive form). -/
def GI : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V) (n : Cardinal.{u}),
    ℵ₀ ≤ n → n < G.chromaticCardinal → ∃ H : G.Subgraph, H.coe.chromaticCardinal = n

/-- A weakly inaccessible cardinal: uncountable, regular and a limit. -/
def WeaklyInaccessible (c : Cardinal.{u}) : Prop :=
  ℵ₀ < c ∧ c.IsRegular ∧ Order.IsSuccLimit c

/-! ### A sharp spectrum: agreement is only needed at `μ` with `μ⁺⁺` below the bound -/

/-- Like `Spectrum`, but the agreement colouring is only requested at `μ⁺` when some
chromatic number `μ⁺⁺` below the bound has to be lowered to `μ⁺`. -/
structure SharpSpectrum (θ : Cardinal.{u}) : Prop where
  decompose : ∀ κ < θ, ℵ₀ < κ → κ.IsSingular ∨ ∃ μ, κ = Order.succ μ
  arithmetic : ∀ κ < θ, κ.IsSingular → κ.IsStrongLimit
  agreement : ∀ μ, Order.succ (Order.succ μ) < θ → ℵ₀ ≤ μ → EH (Order.succ μ) μ

variable {V : Type u} {θ : Cardinal.{u}} {G : SimpleGraph V}

theorem sharpStep (spec : SharpSpectrum θ)
    {n : Cardinal.{u}} (hn : ℵ₀ ≤ n) (hg : G.chromaticCardinal < θ)
    (hlt : n < G.chromaticCardinal) :
    ∃ H ≤ G, n ≤ H.chromaticCardinal ∧ H.chromaticCardinal < G.chromaticCardinal := by
  rcases spec.decompose _ hg (hn.trans_lt hlt) with hsing | ⟨κ, eq⟩
  · obtain ⟨H, sub, h1, h2⟩ := singularDescent hsing rfl hlt
    exact ⟨H, sub, h1.le, h2⟩
  have hnκ := Order.lt_succ_iff.mp (hlt.trans_eq eq)
  have hk : κ < G.chromaticCardinal := (Order.lt_succ κ).trans_eq eq.symm
  have smaller : ∃ H ≤ G, H.chromaticCardinal = κ := by
    rcases (hn.trans hnκ).eq_or_lt with he | hltκ
    · exact he ▸ countableStep (G := G) (hn.trans hnκ |>.trans hk.le)
    rcases spec.decompose _ (hk.trans hg) hltκ with hs | ⟨μ, hm⟩
    · exact targetSingular hs (spec.arithmetic _ (hk.trans hg) hs) eq
    · refine successorStep hltκ.le hm ?_ eq
      rw [hm]
      refine spec.agreement _ ?_ (predecessor (hltκ.trans_eq hm))
      rw [← hm, ← eq]
      exact hg
  obtain ⟨H, sub, val⟩ := smaller
  exact ⟨H, sub, hnκ.trans_eq val.symm, val.trans_lt hk⟩

theorem sharpSpanning (spec : SharpSpectrum θ) {n : Cardinal.{u}} (hn : ℵ₀ ≤ n)
    (hg : G.chromaticCardinal < θ) (hl : n ≤ G.chromaticCardinal) :
    ∃ H ≤ G, H.chromaticCardinal = n := by
  generalize he : G.chromaticCardinal = κ at hg hl
  induction κ using WellFoundedLT.induction generalizing G with
  | ind κ ih =>
    rcases hl.eq_or_lt with e | lt
    · exact ⟨G, le_rfl, he.trans e.symm⟩
    obtain ⟨Z, sub, h1, h2⟩ := sharpStep spec hn (he.trans_lt hg) (lt.trans_eq he.symm)
    obtain ⟨H, hsub, eq⟩ := ih _ (h2.trans_eq he) (G := Z) rfl ((h2.trans_eq he).trans hg) h1
    exact ⟨H, hsub.trans sub, eq⟩

theorem sharpInterpolation (spec : SharpSpectrum θ) : GIBelow θ := by
  intro V G n hg hn hlt
  obtain ⟨H, sub, eq⟩ := sharpSpanning spec hn hg hlt.le
  exact ⟨SimpleGraph.toSubgraph H sub, (spanning_eq sub).trans eq⟩

/-! ### The paper's Theorem 4 -/

/-- Hypotheses of the paper's Theorem 4 below a bound `Θ`. The paper takes `Θ` to be the
first weakly inaccessible cardinal; any `Θ` with no weakly inaccessible cardinal below it
is allowed here. Display (1) is only requested where the proof uses it. -/
structure Theorem4Hyp (Θ : Cardinal.{u}) : Prop where
  noWeak : ∀ c < Θ, ¬ WeaklyInaccessible c
  display1 : ∀ μ, ℵ₀ ≤ μ → Order.succ (Order.succ μ) < Θ →
    (ehGraph (Order.succ μ) μ).chromaticCardinal ≤ Order.succ μ
  strongLimit : ∀ c < Θ, c.IsSingular → c.IsStrongLimit

/-- Below a cardinal with no weakly inaccessible cardinal under it, every uncountable
cardinal is singular or a successor. -/
theorem decompose_of_noWeak {Θ : Cardinal.{u}} (h : ∀ c < Θ, ¬ WeaklyInaccessible c) :
    ∀ c < Θ, ℵ₀ < c → c.IsSingular ∨ ∃ μ, c = Order.succ μ := by
  intro c hc hinf
  rcases isRegular_or_isSingular hinf.le with hr | hs
  · right
    have nlim : ¬ Order.IsSuccPrelimit c := by
      intro hl
      have h0 := (aleph0_pos.trans hinf).ne'
      exact h c hc ⟨hinf, hr, Cardinal.isSuccLimit_iff.mpr ⟨h0, hl⟩⟩
    obtain ⟨m, _, hm⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp nlim
    exact ⟨m, hm.symm⟩
  · exact Or.inl hs

/-- Paper, Theorem 4. No GCH is needed: only display (1), strong limits at singulars and
the absence of weakly inaccessible cardinals below the bound. -/
theorem theorem4 {Θ : Cardinal.{u}} (h : Theorem4Hyp Θ) : GIBelow Θ :=
  sharpInterpolation
    { decompose := decompose_of_noWeak h.noWeak
      arithmetic := h.strongLimit
      agreement := fun μ hμ hinf => eh_of_chromatic (h.display1 μ hinf hμ) }

/-! ### The final model of §9, as named hypotheses -/

/-- The properties that §9 of the paper asserts for `V_ρ` of the final extension, where
`ρ` is the least inaccessible cardinal there: GCH, no inaccessible cardinal, and the
centered ideal `C(κ)` of §3 at every uncountable successor `κ`. Here they are only
required below a bound `θ`. Source: paper, Proposition 12 and §§7–9 (unrefereed). -/
structure FinalModel (θ : Cardinal.{u}) : Prop where
  gch : ∀ c < θ, ℵ₀ ≤ c → 2 ^ c = Order.succ c
  noInaccessible : ∀ c < θ, ¬ c.IsInaccessible
  centered : ∀ μ, ℵ₀ ≤ μ → Order.succ μ < θ → CenteredIdeal (Order.succ μ)

/-- Under GCH below `θ`, a weakly inaccessible cardinal below `θ` is inaccessible. -/
theorem inaccessible_of_weak {θ c : Cardinal.{u}} (hg : BelowGCH θ) (hc : c < θ)
    (hw : WeaklyInaccessible c) : c.IsInaccessible :=
  isInaccessible_def.mpr ⟨hw.1, hw.2.1, limit_arithmetic hg hc hw.2.2⟩

theorem FinalModel.theorem4Hyp {θ : Cardinal.{u}} (h : FinalModel θ) : Theorem4Hyp θ where
  noWeak c hc hw := h.noInaccessible c hc (inaccessible_of_weak h.gch hc hw)
  display1 μ hμ hlt := lemma5 hμ (h.centered μ hμ ((Order.lt_succ _).trans hlt))
  strongLimit _ hc hs := limit_arithmetic h.gch hc hs.isSuccLimit

/-- Layer 1, bounded form: the properties of the final model imply `GI` below `θ`. -/
theorem gi_of_finalModel {θ : Cardinal.{u}} (h : FinalModel θ) : GIBelow θ :=
  theorem4 h.theorem4Hyp

/-- The same properties for the whole universe `u`, as they hold inside `V_ρ`. -/
structure GlobalFinalModel : Prop where
  gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c
  noInaccessible : ∀ c : Cardinal.{u}, ¬ c.IsInaccessible
  centered : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → CenteredIdeal (Order.succ μ)

/-- Layer 1, all infinite `m`: in a universe with GCH, no inaccessible cardinal and `C(κ)`
at every uncountable successor, every graph of infinite chromatic number `m` has
subgraphs of every infinite chromatic number below `m`. Singular `m`, successors of
singulars and `m = ℵ₀⁺` are all covered; there is no bound on the number of vertices. -/
theorem gi_of_globalFinalModel (h : GlobalFinalModel.{u}) : GI.{u} := by
  intro V G n hn hlt
  have hm : FinalModel (Order.succ G.chromaticCardinal) :=
    { gch := fun c _ hc => h.gch c hc
      noInaccessible := fun c _ => h.noInaccessible c
      centered := fun μ hμ _ => h.centered μ hμ }
  exact gi_of_finalModel hm V G n (Order.lt_succ _) hn hlt

/-- Universe caveat, proved: the global hypothesis can only hold in the lowest universe.
`Cardinal.{u+1}` always contains the inaccessible `univ.{u, u+1}`, so `GlobalFinalModel.{u+1}`
is refutable and `gi_of_globalFinalModel` says nothing about `GI.{u+1}`. In the standard
semantics `Type 0` is `V_ρ` of the final model; higher universes contain graphs whose
chromatic number is inaccessible, which Theorem 4 does not reach. -/
theorem not_globalFinalModel_succ : ¬ GlobalFinalModel.{u+1} :=
  fun h => h.noInaccessible _ IsInaccessible.univ.{u, u+1}

/-- Theorem 4 without a bound: no weakly inaccessible cardinal anywhere, display (1) at every
infinite `μ` and every singular a strong limit give `GI` for all graphs. -/
theorem gi_of_display1 (hw : ∀ c : Cardinal.{u}, ¬ WeaklyInaccessible c)
    (h1 : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ →
      (ehGraph (Order.succ μ) μ).chromaticCardinal ≤ Order.succ μ)
    (hs : ∀ c : Cardinal.{u}, c.IsSingular → c.IsStrongLimit) : GI.{u} := by
  intro V G n hn hlt
  exact theorem4 (Θ := Order.succ G.chromaticCardinal)
    ⟨fun c _ => hw c, fun μ hμ _ => h1 μ hμ, fun c _ => hs c⟩ V G n (Order.lt_succ _) hn hlt

/-! ### Transfer at finitely many alephs only: what it gives

If display (1) is only known at the `ℵₙ` (`n < ω`), e.g. from a model with centered or dense
ideals on every `ℵₙ₊₁`, and `ℵ_ω` is a strong limit, interpolation holds exactly for chromatic
numbers up to `ℵ_{ω+1}`. Nothing is claimed at `ℵ_{ω+2}` or above. -/

theorem eq_aleph_nat_of_lt_aleph_omega {c : Cardinal.{u}} (h0 : ℵ₀ ≤ c) (h : c < ℵ_ ω) :
    ∃ n : ℕ, c = ℵ_ n := by
  obtain ⟨o, ho⟩ := mem_range_aleph_iff.mpr h0
  rw [← ho, aleph_lt_aleph] at h
  obtain ⟨n, rfl⟩ := lt_omega0.mp h
  exact ⟨n, ho.symm⟩

theorem below_aleph_omega_succ_succ {c : Cardinal.{u}}
    (hc : c < Order.succ (Order.succ (ℵ_ ω))) (hr : c.IsRegular) (hl : Order.IsSuccLimit c) :
    c < ℵ_ ω := by
  have h1 : c ≤ Order.succ (ℵ_ ω) := Order.lt_succ_iff.mp hc
  have h2 : c ≠ Order.succ (ℵ_ ω) := fun e => hl.succ_ne _ e.symm
  have h3 : c ≤ ℵ_ ω := Order.lt_succ_iff.mp (lt_of_le_of_ne h1 h2)
  exact lt_of_le_of_ne h3 fun e => isSingular_aleph_omega0.not_isRegular (e ▸ hr)

theorem gi_upto_aleph_omega_succ
    (h1 : ∀ n : ℕ, (ehGraph (Order.succ (ℵ_ n)) (ℵ_ n)).chromaticCardinal ≤
      Order.succ (ℵ_ n : Cardinal.{u}))
    (hs : (ℵ_ ω : Cardinal.{u}).IsStrongLimit) :
    GIBelow (Order.succ (Order.succ (ℵ_ ω : Cardinal.{u}))) := by
  apply theorem4
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hw
    have hlt := below_aleph_omega_succ_succ hc hw.2.1 hw.2.2
    obtain ⟨n, rfl⟩ := eq_aleph_nat_of_lt_aleph_omega hw.1.le hlt
    cases n with
    | zero =>
      have e : (ℵ_ ((0 : ℕ) : Ordinal) : Cardinal.{u}) = ℵ₀ := by simp
      exact (lt_irrefl (ℵ₀ : Cardinal.{u})) (e ▸ hw.1)
    | succ k =>
      have e : (ℵ_ ((k + 1 : ℕ) : Ordinal) : Cardinal.{u}) = Order.succ (ℵ_ (k : Ordinal)) := by
        rw [succ_aleph]; norm_cast
      exact hw.2.2.succ_ne _ e.symm
  · intro μ hμ hlt
    have hμω : μ < ℵ_ ω := Order.succ_lt_succ_iff.mp (Order.succ_lt_succ_iff.mp hlt)
    obtain ⟨n, rfl⟩ := eq_aleph_nat_of_lt_aleph_omega hμ hμω
    exact h1 n
  · intro c hc hsing
    have hle : c ≤ ℵ_ ω := by
      have h1' : c ≤ Order.succ (ℵ_ ω) := Order.lt_succ_iff.mp hc
      rcases h1'.eq_or_lt with e | lt
      · exact absurd (e ▸ hsing) (not_isSingular_succ _)
      · exact Order.lt_succ_iff.mp lt
    rw [le_antisymm hle hsing.aleph_omega0_le]
    exact hs

end Galvin
