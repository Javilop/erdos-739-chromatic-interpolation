module

public import Singular
public import Compact

@[expose] public section

open Cardinal SimpleGraph

universe u

namespace Galvin

variable {V : Type u} {θ : Cardinal.{u}} {G H : SimpleGraph V}

theorem spanning_eq (h : H ≤ G) :
    (SimpleGraph.toSubgraph H h).coe.chromaticCardinal = H.chromaticCardinal := by
  apply le_antisymm
  · obtain ⟨p⟩ := palette_of_bound (G := H) (le_refl _)
    exact (palette_le (G := (SimpleGraph.toSubgraph H h).coe)
      (Coloring.mk (fun v => p v.val) fun a => p.valid a)).trans_eq (mk_ord_toType _)
  · obtain ⟨p⟩ := palette_of_bound (G := (SimpleGraph.toSubgraph H h).coe) (le_refl _)
    exact (palette_le (G := H)
      (Coloring.mk (fun v => p ⟨v, Set.mem_univ _⟩)
        fun {x y} a => p.valid (v := ⟨x, Set.mem_univ _⟩)
          (w := ⟨y, Set.mem_univ _⟩) a)).trans_eq (mk_ord_toType _)

/-- Local cardinal hypotheses. Only cardinals below the chosen bound matter. -/
structure Spectrum (θ : Cardinal.{u}) : Prop where
  decompose : ∀ κ < θ, ℵ₀ < κ → κ.IsSingular ∨ ∃ μ, κ = Order.succ μ
  arithmetic : ∀ κ < θ, κ.IsSingular → κ.IsStrongLimit
  agreement : ∀ μ, Order.succ μ < θ → ℵ₀ ≤ μ → EH (Order.succ μ) μ

theorem predecessor {κ : Cardinal.{u}} (h : ℵ₀ < Order.succ κ) : ℵ₀ ≤ κ :=
  Order.lt_succ_iff.mp h

theorem step (spec : Spectrum θ)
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
    · exact successorStep hltκ.le hm
        (by rw [hm]; exact spec.agreement _ (hm.symm.trans_lt (hk.trans hg)) (predecessor (hltκ.trans_eq hm))) eq
  obtain ⟨H, sub, val⟩ := smaller
  exact ⟨H, sub, hnκ.trans_eq val.symm, val.trans_lt hk⟩

/-- All smaller infinite targets, with no restriction on the vertex set. -/
theorem spanning (spec : Spectrum θ) {n : Cardinal.{u}} (hn : ℵ₀ ≤ n)
    (hg : G.chromaticCardinal < θ) (hl : n ≤ G.chromaticCardinal) :
    ∃ H ≤ G, H.chromaticCardinal = n := by
  generalize he : G.chromaticCardinal = κ at hg hl
  induction κ using WellFoundedLT.induction generalizing G with
  | ind κ ih =>
    rcases hl.eq_or_lt with e | lt
    · exact ⟨G, le_rfl, he.trans e.symm⟩
    obtain ⟨Z, sub, h1, h2⟩ := step spec hn (he.trans_lt hg) (lt.trans_eq he.symm)
    obtain ⟨H, hsub, eq⟩ := ih _ (h2.trans_eq he) (G := Z) rfl ((h2.trans_eq he).trans hg) h1
    exact ⟨H, hsub.trans sub, eq⟩

/-- Same subgraph conclusion as the principal Formal Conjectures declaration for #739.
The additional hypotheses are exactly the graph reduction's inputs. -/
theorem interpolation (spec : Spectrum θ)
    (V : Type u) (G : SimpleGraph V) (n : Cardinal.{u}) (hg : G.chromaticCardinal < θ) :
    ℵ₀ ≤ n → n < G.chromaticCardinal → ∃ H : G.Subgraph, H.coe.chromaticCardinal = n := by
  intro hn hlt
  obtain ⟨H, sub, eq⟩ := spanning spec hn hg hlt.le
  exact ⟨SimpleGraph.toSubgraph H sub, (spanning_eq sub).trans eq⟩

end Galvin

