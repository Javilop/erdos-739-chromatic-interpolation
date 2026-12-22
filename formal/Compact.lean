module

public import Split
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

open Cardinal SimpleGraph Filter

universe u

namespace Galvin

variable {V : Type u} {G : SimpleGraph V}

/-- A finite palette that works on every finite part works on the whole graph. -/
theorem compactness {C : Type u} [Finite C]
    (hp : ∀ s : Finset V, Nonempty ((zone G ↑s).Coloring C)) : Nonempty (G.Coloring C) := by
  classical
  let p (s : Finset V) := (hp s).some
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have cv (x : V) : ∃ c : C, ∀ᶠ s in U, p s x = c := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun s => ⟨p s x, rfl⟩
  choose c hc using cv
  have large (x : V) : ∀ᶠ s in (U : Filter (Finset V)), x ∈ s := by
    apply Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter (Finset V)))
    exact (eventually_ge_atTop ({x} : Finset V)).mono fun _ hs => hs (Finset.mem_singleton_self x)
  refine ⟨Coloring.mk c ?_⟩
  intro x y he eq
  obtain ⟨s, ⟨hx, hy⟩, ex, ey⟩ := (((large x).and (large y)).and ((hc x).and (hc y))).exists
  exact (p s).valid ⟨he, hx, hy⟩ (ex.trans (eq.trans ey.symm))

theorem countableStep (h : ℵ₀ ≤ G.chromaticCardinal) :
    ∃ H ≤ G, H.chromaticCardinal = ℵ₀ := by
  classical
  have big (n : ℕ) : ∃ s : Finset V, (n : Cardinal.{u}) < (zone G ↑s).chromaticCardinal := by
    by_contra! hno
    have : Finite (Idx (n : Cardinal.{u})) :=
      lt_aleph0_iff_finite.mp ((mk_ord_toType (n : Cardinal.{u})).trans_lt (lt_aleph0.mpr ⟨n, rfl⟩))
    obtain ⟨p⟩ := compactness (G := G) fun s => palette_of_bound (hno s)
    exact (show (n : Cardinal.{u}) < ℵ₀ from lt_aleph0.mpr ⟨n, rfl⟩).not_ge (h.trans ((palette_le p).trans_eq (mk_ord_toType _)))
  choose s hs using big
  let S : Set V := ⋃ n, (s n : Set V)
  have hc : S.Countable := Set.countable_iUnion (fun i => (s i).countable_toSet)
  let p : G.Coloring V := Coloring.mk id fun h => h.ne
  have bound : (zone G S).chromaticCardinal ≤ #S + 1 :=
    option_bound p S S fun _ hx => hx
  have one : (1 : Cardinal.{u}) ≤ ℵ₀ := one_lt_aleph0.le
  refine ⟨zone G S, zone_le _, le_antisymm ?_ ?_⟩
  · have le : #S ≤ ℵ₀ := mk_le_aleph0_iff.mpr hc.to_subtype
    exact bound.trans ((add_le_add le one).trans_eq (add_eq_self le_rfl))
  · apply Cardinal.aleph0_le.mpr
    intro n
    have le : zone G ↑(s n) ≤ zone G S := by
      intro x y h'
      exact ⟨h'.1, Set.mem_iUnion.mpr ⟨n, h'.2.1⟩, Set.mem_iUnion.mpr ⟨n, h'.2.2⟩⟩
    exact (hs n).le.trans (mono le)

end Galvin

