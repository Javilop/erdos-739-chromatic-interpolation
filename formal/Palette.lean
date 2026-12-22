/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Modified on 2026-12-22. The only copied declaration is the definition
of chromaticCardinal from FormalConjecturesForMathlib/Combinatorics/
SimpleGraph/Coloring/Vertex.lean. New proofs by Javi Lopez with OpenAI Codex. -/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.SetTheory.Cardinal.Pigeonhole

@[expose] public section

open Cardinal SimpleGraph

namespace SimpleGraph

noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

universe u

namespace Galvin

abbrev Idx (κ : Cardinal.{u}) := κ.ord.ToType

theorem earlier {κ : Cardinal.{u}} (i : Idx κ) : #(Set.Iio i) < κ := by
  have h := mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
  rwa [mk_ord_toType] at h

theorem initial {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (i : Idx κ) : #(Set.Iic i) < κ := by
  have hi : Set.Iic i ⊆ insert i (Set.Iio i) := fun _ h => eq_or_lt_of_le h
  apply (mk_le_mk_of_subset hi).trans_lt
  exact mk_insert_le.trans_lt (add_lt_of_lt hκ (earlier i) (one_lt_aleph0.trans_le hκ))

theorem omitPoint {α β : Type u} (h : #α < #β) (f : α → β) : ∃ b, ∀ a, f a ≠ b := by
  by_contra! h'
  have surj : Function.Surjective f := h'
  exact h.not_ge (mk_le_of_surjective surj)

theorem tests {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ t : Idx (Order.succ κ) → Idx κ → Idx κ,
      ∀ a b, a < b → ∃ j, ∀ i ≥ j, t a i ≠ t b i := by
  let J := Idx (Order.succ κ)
  let K := Idx κ
  have lab (b : J) : Nonempty (Set.Iio b ↪ K) := by
    change #(Set.Iio b) ≤ #κ.ord.ToType
    rw [mk_ord_toType]
    exact Order.lt_succ_iff.mp (earlier b)
  let e (b : J) := Classical.choice (lab b)
  let A (b : J) (i : K) := {a : Set.Iio b // e b a ≤ i}
  have small (b : J) (i : K) : #(A b i) < #K := by
    let m : A b i → Set.Iic i := fun a => ⟨e b a.val, a.property⟩
    have hi : Function.Injective m :=
      fun x y h => Subtype.ext ((e b).injective (congrArg Subtype.val h))
    exact (mk_le_of_injective hi).trans_lt ((initial hκ i).trans_eq (mk_ord_toType κ).symm)
  let R (b : J) (f : ∀ a : J, a < b → K → K) (i : K) (a : A b i) := f a.val a.val.property i
  let step (b : J) (f : ∀ a : J, a < b → K → K) (i : K) :=
    Classical.choose (omitPoint (small b i) (R b f i))
  have wf : WellFounded ((· < ·) : J → J → Prop) := wellFounded_lt
  let t : J → K → K := wf.fix (C := fun _ => K → K) step
  refine ⟨t, fun a b hab => ⟨e b ⟨a, hab⟩, ?_⟩⟩
  intro i hi
  have ht : t b = step b (fun j _ => t j) := wf.fix_eq _ _
  rw [ht]
  exact Classical.choose_spec (omitPoint (small b i) (R b (fun j _ => t j) i)) ⟨⟨a, hab⟩, hi⟩


/-- Agreement unboundedly often on the initial ordinal of κ. -/
def EH (κ μ : Cardinal.{u}) : Prop :=
  ∃ c : (Idx κ → Idx μ) → Idx κ,
    ∀ f g, c f = c g → ∀ j, ∃ i ≥ j, f i = g i

/-- Only the positive partition and linkedness properties of the ideal are needed. -/
def Linked (κ μ : Cardinal.{u}) : Prop :=
  ∃ (P : Set (Idx κ) → Prop) (lab : Set (Idx κ) → Idx κ),
    (∀ g : Idx κ → Idx μ, ∃ v, P {i | g i = v}) ∧
    (∀ A B, P A → P B → lab A = lab B → κ ≤ #(A ∩ B : Set (Idx κ)))

theorem linked_agreement {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hm : μ ≤ κ)
    (h : Linked κ μ) : EH κ μ := by
  obtain ⟨P, lab, hp, hl⟩ := h
  choose v hv using hp
  have he : Nonempty ((Idx μ × Idx κ) ↪ Idx κ) := by
    change #(Idx μ × Idx κ) ≤ #κ.ord.ToType
    rw [mk_prod, lift_id, lift_id, mk_ord_toType, mk_ord_toType]
    exact (mul_le_mul_left hm κ).trans_eq (mul_eq_self hκ)
  let e := Classical.choice he
  let A (g : Idx κ → Idx μ) := {i | g i = v g}
  refine ⟨fun g => e (v g, lab (A g)), ?_⟩
  intro f g hfg j
  obtain ⟨heq, heq'⟩ := Prod.mk.inj (e.injective hfg)
  have hc := hl (A f) (A g) (hv f) (hv g) heq'
  by_contra! hnone
  have hs : A f ∩ A g ⊆ Set.Iio j := by
    intro i hi
    change i < j
    apply lt_of_not_ge
    intro hij
    exact hnone i hij (Eq.trans hi.1 (heq.trans (Eq.symm hi.2)))
  exact (earlier j).not_ge (hc.trans (mk_le_mk_of_subset hs))

variable {V : Type u} {G H : SimpleGraph V}

theorem palette_le {C : Type u} (p : G.Coloring C) : G.chromaticCardinal ≤ #C :=
  csInf_le (OrderBot.bddBelow _) ⟨C, rfl, ⟨p⟩⟩

theorem palette_of_le {C : Type u} (h : G.chromaticCardinal ≤ #C) :
    Nonempty (G.Coloring C) := by
  have hn : {κ : Cardinal | ∃ (D : Type u) (_ : #D = κ), Nonempty (G.Coloring D)}.Nonempty :=
    ⟨#V, V, rfl, ⟨Coloring.mk id fun h => G.ne_of_adj h⟩⟩
  obtain ⟨D, hd, ⟨p⟩⟩ := csInf_mem hn
  have he : Nonempty (D ↪ C) := by
    change #D ≤ #C
    exact hd.le.trans h
  let e := Classical.choice he
  exact ⟨Coloring.mk (fun v => e (p v)) fun a h' => p.valid a (e.injective h')⟩

theorem palette_of_bound {κ : Cardinal.{u}} (h : G.chromaticCardinal ≤ κ) :
    Nonempty (G.Coloring (Idx κ)) :=
  palette_of_le (h.trans_eq (mk_ord_toType κ).symm)

def cut (G : SimpleGraph V) {C : Type u} (t : V → C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ t x ≠ t y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- A spanning subgraph drops exactly one step. The order of the host is unrestricted. -/
theorem successorStep {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hsc : κ = Order.succ μ) (hc : EH κ μ)
    (hG : G.chromaticCardinal = Order.succ κ) :
    ∃ H ≤ G, H.chromaticCardinal = κ := by
  obtain ⟨p⟩ := palette_of_bound hG.le
  obtain ⟨t, ht⟩ := tests hκ
  obtain ⟨lab, hl⟩ := hc
  let X (i : Idx κ) := cut G (fun x => t (p x) i)
  by_contra! hf
  have hμ (i : Idx κ) : (X i).chromaticCardinal ≤ μ := by
    have le : X i ≤ G := fun _ _ h => h.1
    have hub : (X i).chromaticCardinal ≤ κ :=
      (palette_le (G := X i) (Coloring.mk (fun x => t (p x) i) fun h => h.2)).trans_eq
        (mk_ord_toType κ)
    exact Order.lt_succ_iff.mp ((lt_of_le_of_ne hub (hf _ le)).trans_eq hsc)
  let q (i : Idx κ) : (X i).Coloring (Idx μ) := (palette_of_bound (hμ i)).some
  let f (x : V) (i : Idx κ) := q i x
  have disagree {x y : V} (h : G.Adj x y) : ∃ j, ∀ i ≥ j, t (p x) i ≠ t (p y) i := by
    rcases (p.valid h).lt_or_gt with lt | gt
    · exact ht _ _ lt
    · obtain ⟨j, hj⟩ := ht _ _ gt
      exact ⟨j, fun i hi => (hj i hi).symm⟩
  have good {x y : V} (h : G.Adj x y) : lab (f x) ≠ lab (f y) := by
    intro he
    obtain ⟨j, hj⟩ := disagree h
    obtain ⟨i, hi, he'⟩ := hl _ _ he j
    exact (q i).valid ⟨h, hj i hi⟩ he'
  have final := palette_le (G := G) (Coloring.mk (fun x => lab (f x)) good)
  rw [hG, mk_ord_toType] at final
  exact (Order.lt_succ κ).not_ge final

end Galvin

