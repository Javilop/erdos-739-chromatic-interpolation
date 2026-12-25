/- New module (25 Dec 2026). An alternative supply route, from the literature:
Foreman, "Forbidden intervals", J. Symbolic Logic 74 (2009) 1081–1099, Main Theorem (ii)
as reviewed by P. Matet (Zbl 1191.03033): from a huge cardinal and GCH there are a poset
`P` and an ordinal `α` such that in `V_α^P` every regular uncountable `κ` carries a normal,
`κ`-complete ideal with `κ`-centered quotient. This module states that conclusion
literally and shows that, together with GCH and the cut at the least inaccessible,
it supplies every hypothesis of `FinalModel`. MIT. -/
module

public import Final

@[expose] public section

open Cardinal SimpleGraph

universe u

namespace Galvin

/-- A family of subsets of `κ` is centered modulo `I` when every nonempty finite
subfamily has an `I`-positive intersection, i.e. a nonzero common lower bound in the
quotient `P(κ)/I`. -/
def CenteredMod {κ : Cardinal.{u}} (I : Set (Set (Idx κ))) (C : Set (Set (Idx κ))) : Prop :=
  ∀ F : Finset (Set (Idx κ)), F.Nonempty → (∀ s ∈ F, s ∈ C) → (⋂ s ∈ F, s) ∉ I

/-- Foreman's notion: a proper, nonprincipal, `κ`-complete, normal ideal on `κ` whose
positive quotient is `κ`-centered (covered by `κ` many centered families). -/
def ForemanIdeal (κ : Cardinal.{u}) : Prop :=
  ∃ I : Set (Set (Idx κ)),
    Set.univ ∉ I ∧
    (∀ s t, s ⊆ t → t ∈ I → s ∈ I) ∧
    (∀ i : Idx κ, ({i} : Set (Idx κ)) ∈ I) ∧
    (∀ (J : Type u) (f : J → Set (Idx κ)), #J < κ → (∀ j, f j ∈ I) → (⋃ j, f j) ∈ I) ∧
    (∀ A : Idx κ → Set (Idx κ), (∀ i, A i ∈ I) → {b | ∃ a, a < b ∧ b ∈ A a} ∈ I) ∧
    ∃ C : Idx κ → Set (Set (Idx κ)),
      (∀ c, CenteredMod I (C c)) ∧ ∀ s, s ∉ I → ∃ c, s ∈ C c

/-- Foreman's ideals are `C(κ)` ideals: normality is not needed; nonprincipality and
completeness give uniformity; the centered cover gives the labels. -/
theorem foreman_centered {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (h : ForemanIdeal κ) :
    CenteredIdeal κ := by
  classical
  obtain ⟨I, hu, hd, hsing, hc, _, C, hC, hcov⟩ := h
  have hne : Nonempty (Idx κ) := by
    refine Cardinal.mk_ne_zero_iff.mp ?_
    rw [mk_ord_toType]
    exact (aleph0_pos.trans hκ).ne'
  let lab (s : Set (Idx κ)) : Idx κ :=
    if hs : s ∉ I then Classical.choose (hcov s hs) else Classical.arbitrary _
  have hlab (s : Set (Idx κ)) (hs : s ∉ I) : s ∈ C (lab s) := by
    simp only [lab, dite_eq_left hs]
    exact Classical.choose_spec (hcov s hs)
  refine ⟨I, lab, hu, hd, ?_, hc, ?_⟩
  · intro s hs
    have e : (⋃ x : s, ({x.val} : Set (Idx κ))) = s := by
      ext y; simp
    rw [← e]
    exact hc s (fun x => {x.val}) hs (fun x => hsing x.val)
  · intro F hF hpos hsame
    obtain ⟨s0, hs0⟩ := hF
    apply hC (lab s0) F ⟨s0, hs0⟩
    intro s hs
    have := hlab s (hpos s hs)
    rwa [hsame s hs s0 hs0] at this

/-- The supply hypothesis of the Foreman route below a cut `θ`: GCH, no inaccessible
cardinal, and Foreman's ideal on every regular uncountable `κ`. GCH is NOT asserted by
Matet's review of Foreman 2009; it must be checked in Foreman's model. -/
structure ForemanModel (θ : Cardinal.{u}) : Prop where
  gch : ∀ c < θ, ℵ₀ ≤ c → 2 ^ c = Order.succ c
  noInaccessible : ∀ c < θ, ¬ c.IsInaccessible
  ideals : ∀ κ < θ, ℵ₀ < κ → κ.IsRegular → ForemanIdeal κ

theorem ForemanModel.finalModel {θ : Cardinal.{u}} (h : ForemanModel θ) : FinalModel θ where
  gch := h.gch
  noInaccessible := h.noInaccessible
  centered μ hμ hlt := foreman_centered (hμ.trans_lt (Order.lt_succ μ))
    (h.ideals _ hlt (hμ.trans_lt (Order.lt_succ μ)) (isRegular_succ hμ))

/-- Foreman route, bounded form. -/
theorem gi_of_foremanModel {θ : Cardinal.{u}} (h : ForemanModel θ) : GIBelow θ :=
  gi_of_finalModel h.finalModel

/-- Foreman route, all infinite `m`, in a universe that is `V_ρ` of Foreman's model. -/
theorem gi_of_foreman_global
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c)
    (noInacc : ∀ c : Cardinal.{u}, ¬ c.IsInaccessible)
    (ideals : ∀ κ : Cardinal.{u}, ℵ₀ < κ → κ.IsRegular → ForemanIdeal κ) : GI.{u} :=
  gi_of_globalFinalModel
    ⟨gch, noInacc, fun μ hμ => foreman_centered (hμ.trans_lt (Order.lt_succ μ))
      (ideals _ (hμ.trans_lt (Order.lt_succ μ)) (isRegular_succ hμ))⟩

end Galvin
