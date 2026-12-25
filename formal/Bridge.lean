/-
Copyright 2025-2026 The Formal Conjectures Authors.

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
/- Modified on 2026-12-25. Two pieces of text are copied verbatim from Formal Conjectures
at commit e86fe5e8baea92df5a106dfd3720eb995041f626, which uses Lean v4.36.0 and the
Mathlib revision of this project:
* the definition of `SimpleGraph.chromaticCardinal` in
  FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean,
  renamed `fcChromaticCardinal`;
* the statement of `Erdos739.erdos_739` in FormalConjectures/ErdosProblems/739.lean,
  as the proposition `FCErdos739`.
`ci/fc.py` compares both, and the definition in Palette.lean, with the pinned files.
No proof from Formal Conjectures is used. The theorems below are original, MIT. -/
module

public import Foreman

@[expose] public section

open Cardinal SimpleGraph

namespace Galvin

/-- Formal Conjectures' chromatic cardinal, verbatim under a fresh name. -/
noncomputable def fcChromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

universe u

-- The definition used in this project is Formal Conjectures' definition.
theorem copy_is_fc {V : Type u} (G : SimpleGraph V) :
    G.chromaticCardinal = fcChromaticCardinal G := rfl

/-- The statement of `Erdos739.erdos_739` in universe `u`, verbatim. -/
def FCErdos739 : Prop :=
    ∀ (V : Type u) (G : SimpleGraph V) (n : Cardinal.{u}),
      ℵ₀ ≤ n → n < G.chromaticCardinal →
        ∃ H : G.Subgraph, H.coe.chromaticCardinal = n

/-- GCH, no inaccessible cardinal and linked ideals at all uncountable successors in
universe `u` give the Formal Conjectures statement in universe `u`. -/
theorem bridge
    (hgch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c)
    (hinacc : ∀ c : Cardinal.{u}, ¬ c.IsInaccessible)
    (hideal : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → LinkedIdeal (Order.succ μ)) :
    FCErdos739.{u} := by
  intro V G n hn hlt
  exact of_ideals (θ := Order.succ G.chromaticCardinal)
    (fun c _ hc => hgch c hc) (fun c _ => hinacc c) (fun μ _ hμ => hideal μ hμ)
    V G n (Order.lt_succ _) hn hlt

/-- The named hypothesis `GlobalFinalModel` gives the Formal Conjectures statement in the
same universe. By `not_globalFinalModel_succ` this has content only in universe 0. -/
theorem fc_of_globalFinalModel (h : GlobalFinalModel.{u}) : FCErdos739.{u} :=
  gi_of_globalFinalModel h

/-- Universe caveat: above universe 0 the hypothesis "no inaccessible" is refutable. -/
theorem no_inacc_false : ¬ ∀ c : Cardinal.{u+1}, ¬ c.IsInaccessible :=
  fun h => h _ Cardinal.IsInaccessible.univ.{u, u+1}

/-- In `Cardinal.{u+1}`, `of_ideals` applies only to bounds `θ ≤ univ.{u, u+1}`. -/
theorem theta_le_univ {θ : Cardinal.{u+1}} (h : ∀ c < θ, ¬ c.IsInaccessible) :
    θ ≤ univ.{u, u+1} :=
  le_of_not_gt fun hlt => h _ hlt Cardinal.IsInaccessible.univ.{u, u+1}

theorem top_chromatic {V : Type u} : (⊤ : SimpleGraph V).chromaticCardinal = #V := by
  apply le_antisymm
  · exact palette_le (G := ⊤) (Coloring.mk id fun h => h)
  · obtain ⟨p⟩ := palette_of_bound (G := (⊤ : SimpleGraph V)) (le_refl _)
    calc #V ≤ #(Idx (⊤ : SimpleGraph V).chromaticCardinal) :=
          mk_le_of_injective fun x y hxy => by
            by_contra hne
            exact p.valid hne hxy
      _ = _ := mk_ord_toType _

/-- The complete graph on `Cardinal.{u}` has inaccessible chromatic cardinal
`univ.{u, u+1}` and lies outside every admissible instance of `of_ideals.{u+1}`. -/
theorem uncovered :
    ∃ (V : Type (u+1)) (G : SimpleGraph V), ∀ θ : Cardinal.{u+1},
      (∀ c < θ, ¬ c.IsInaccessible) → ¬ G.chromaticCardinal < θ := by
  refine ⟨Cardinal.{u}, ⊤, fun θ h hlt => ?_⟩
  have h1 := theta_le_univ h
  rw [top_chromatic, Cardinal.mk_cardinal] at hlt
  exact (hlt.trans_le h1).false

end Galvin
