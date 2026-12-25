/- New module (25 Dec 2026). Built on the six graph modules in this folder.
MIT, like the original code. -/
module

public import ModelStep

@[expose] public section

open Cardinal SimpleGraph

universe u

namespace Galvin

/-! ### The paper's definitions, stated literally

`CenteredIdeal κ` is the property `C(κ)` of §3 of the paper: a proper uniform
`κ`-complete ideal on `κ` whose positive sets carry labels below `κ` such that
every nonempty *finite* family of positive sets with a common label has positive
intersection. The existing `LinkedIdeal` only asks this for pairs. -/

/-- The paper's `C(κ)` (§3). -/
def CenteredIdeal (κ : Cardinal.{u}) : Prop :=
  ∃ (I : Set (Set (Idx κ))) (lab : Set (Idx κ) → Idx κ),
    Set.univ ∉ I ∧
    (∀ s t, s ⊆ t → t ∈ I → s ∈ I) ∧
    (∀ s : Set (Idx κ), #s < κ → s ∈ I) ∧
    (∀ (J : Type u) (f : J → Set (Idx κ)), #J < κ → (∀ j, f j ∈ I) → (⋃ j, f j) ∈ I) ∧
    (∀ F : Finset (Set (Idx κ)), F.Nonempty → (∀ s ∈ F, s ∉ I) →
      (∀ s ∈ F, ∀ t ∈ F, lab s = lab t) → (⋂ s ∈ F, s) ∉ I)

/-- Finite centering implies the pairwise version used by the graph proof. -/
theorem centered_linked {κ : Cardinal.{u}} (h : CenteredIdeal κ) : LinkedIdeal κ := by
  classical
  obtain ⟨I, lab, hu, hd, hs, hc, hl⟩ := h
  refine ⟨I, lab, hu, hd, hs, hc, ?_⟩
  intro s t hsI htI hst
  have hpos : ∀ x ∈ ({s, t} : Finset (Set (Idx κ))), x ∉ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h <;> rw [h] <;> assumption
  have hlab : ∀ x ∈ ({s, t} : Finset (Set (Idx κ))), ∀ y ∈ ({s, t} : Finset (Set (Idx κ))),
      lab x = lab y := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with h | h <;> rcases hy with h' | h' <;> rw [h, h']
    exacts [hst, hst.symm]
  have key := hl {s, t} (Finset.insert_nonempty _ _) hpos hlab
  have he : (⋂ x ∈ ({s, t} : Finset (Set (Idx κ))), x) = s ∩ t := by
    ext i; simp
  rwa [he] at key

/-- The Erdős–Hajnal graph `EH(κ, μ)` of display (1): functions `κ → μ`, adjacent
when they agree on fewer than `κ` coordinates. -/
def ehGraph (κ μ : Cardinal.{u}) : SimpleGraph (Idx κ → Idx μ) where
  Adj f g := f ≠ g ∧ #{i | f i = g i} < κ
  symm := ⟨fun f g h => ⟨h.1.symm, by
    have e : {i | g i = f i} = {i | f i = g i} := by ext i; exact eq_comm
    rw [e]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A coloring of the Erdős–Hajnal graph with `κ` colors gives the agreement coloring
used in `successorStep`. Needs only that `κ` is infinite. -/
theorem eh_of_chromatic {κ μ : Cardinal.{u}}
    (h : (ehGraph κ μ).chromaticCardinal ≤ κ) : EH κ μ := by
  obtain ⟨p⟩ := palette_of_bound h
  refine ⟨p, fun f g hfg j => ?_⟩
  by_cases he : f = g
  · exact ⟨j, le_rfl, by rw [he]⟩
  by_contra! hno
  have hsub : {i | f i = g i} ⊆ Set.Iio j := by
    intro i hi
    exact lt_of_not_ge fun hij => hno i hij hi
  exact p.valid ⟨he, (mk_le_mk_of_subset hsub).trans_lt (earlier j)⟩ hfg

/-- Conversely, at a regular `κ` the agreement coloring colors `EH(κ, μ)` with `κ` colors. -/
theorem chromatic_of_eh {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (h : EH κ μ) :
    (ehGraph κ μ).chromaticCardinal ≤ κ := by
  obtain ⟨c, hc⟩ := h
  have good {f g : Idx κ → Idx μ} (a : (ehGraph κ μ).Adj f g) : c f ≠ c g := by
    intro e
    have cof : IsCofinal {i | f i = g i} := by
      intro j
      obtain ⟨i, hij, hi⟩ := hc f g e j
      exact ⟨i, hi, hij⟩
    have low := Order.cof_le cof
    rw [Ordinal.cof_toType, hκ.cof_ord] at low
    exact a.2.not_ge low
  exact (palette_le (G := ehGraph κ μ) (Coloring.mk c good)).trans_eq (mk_ord_toType κ)

/-- Display (1) of the paper is equivalent to the agreement hypothesis at successors. -/
theorem eh_iff_chromatic {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    EH (Order.succ μ) μ ↔ (ehGraph (Order.succ μ) μ).chromaticCardinal ≤ Order.succ μ :=
  ⟨chromatic_of_eh (isRegular_succ hμ), eh_of_chromatic⟩

/-- Paper, Lemma 5: `C(μ⁺)` implies display (1) at `μ`. -/
theorem lemma5 {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (h : CenteredIdeal (Order.succ μ)) :
    (ehGraph (Order.succ μ) μ).chromaticCardinal ≤ Order.succ μ :=
  (eh_iff_chromatic hμ).mp (linked_agreement (hμ.trans (Order.le_succ μ)) (Order.le_succ μ)
    (ideal_linked (Order.lt_succ μ) (centered_linked h)))

end Galvin
