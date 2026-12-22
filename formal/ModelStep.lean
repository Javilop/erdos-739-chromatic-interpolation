module

public import Galvin

@[expose] public section

open Cardinal SimpleGraph

universe u

namespace Galvin

/-- Uniform complete null ideal together with a linked coloring of its positive sets.
Labels on null sets are immaterial. Pairwise intersection suffices here. -/
def LinkedIdeal (κ : Cardinal.{u}) : Prop :=
  ∃ (I : Set (Set (Idx κ))) (lab : Set (Idx κ) → Idx κ),
    Set.univ ∉ I ∧
    (∀ s t, s ⊆ t → t ∈ I → s ∈ I) ∧
    (∀ s : Set (Idx κ), #s < κ → s ∈ I) ∧
    (∀ (J : Type u) (f : J → Set (Idx κ)), #J < κ → (∀ j, f j ∈ I) → (⋃ j, f j) ∈ I) ∧
    (∀ s t, s ∉ I → t ∉ I → lab s = lab t → (s ∩ t) ∉ I)

theorem ideal_linked {μ κ : Cardinal.{u}} (hm : μ < κ) (hi : LinkedIdeal κ) :
    Linked κ μ := by
  obtain ⟨I, lab, hu, _, hs, hc, hl⟩ := hi
  refine ⟨fun s => s ∉ I, lab, ?_, ?_⟩
  · intro f
    by_contra! h
    have low := hc (Idx μ) (fun v => {x | f x = v}) ((mk_ord_toType μ).trans_lt hm) h
    have he : (⋃ v, {x | f x = v}) = Set.univ := by
      exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨f x, rfl⟩
    exact hu (he ▸ low)
  · intro s t h1 h2 h3
    exact le_of_not_gt fun h => hl _ _ h1 h2 h3 (hs _ h)

def BelowGCH (θ : Cardinal.{u}) : Prop :=
  ∀ c < θ, ℵ₀ ≤ c → 2 ^ c = Order.succ c

theorem limit_arithmetic {θ c : Cardinal.{u}} (hg : BelowGCH θ)
    (hc : c < θ) (hl : Order.IsSuccLimit c) : c.IsStrongLimit := by
  refine ⟨hl.ne_zero, ?_⟩
  intro b hb
  rcases lt_or_ge b ℵ₀ with h | h
  · exact (isStrongLimit_aleph0.isStrongPrelimit h).trans_le (aleph0_le_of_isSuccLimit hl)
  rw [hg b (hb.trans hc) h]
  exact hl.succ_lt hb

/-- In a model with the stated arithmetic and ideals the entire graph assertion holds
below the first inaccessible. This is a theorem in the ambient universe with explicit
hypotheses. It does not construct the forcing extension. -/
theorem of_ideals {θ : Cardinal.{u}} (hg : BelowGCH θ)
    (hir : ∀ c < θ, ¬ c.IsInaccessible)
    (hi : ∀ μ, Order.succ μ < θ → ℵ₀ ≤ μ → LinkedIdeal (Order.succ μ))
    (V : Type u) (G : SimpleGraph V) (n : Cardinal.{u}) (hb : G.chromaticCardinal < θ) :
    ℵ₀ ≤ n → n < G.chromaticCardinal → ∃ H : G.Subgraph, H.coe.chromaticCardinal = n := by
  apply interpolation _ V G n hb
  refine ⟨?_, fun _ hc h => limit_arithmetic hg hc h.isSuccLimit, ?_⟩
  · intro c hc hinf
    rcases isRegular_or_isSingular hinf.le with hr | hs
    · right
      have nlim : ¬ Order.IsSuccPrelimit c := by
        intro hl
        have h0 := (aleph0_pos.trans hinf).ne'
        have h := limit_arithmetic hg hc (Cardinal.isSuccLimit_iff.mpr ⟨h0, hl⟩)
        exact hir c hc (isInaccessible_def.mpr ⟨hinf, hr, h⟩)
      obtain ⟨m, _, h⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp nlim
      exact ⟨m, h.symm⟩
    · exact Or.inl hs
  · intro μ hμ hinf
    exact linked_agreement (hinf.trans (Order.le_succ μ)) (Order.le_succ μ)
      (ideal_linked (Order.lt_succ μ) (hi μ hμ hinf))

end Galvin

