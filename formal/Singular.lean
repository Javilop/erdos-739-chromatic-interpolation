module

public import Split

@[expose] public section

open Cardinal SimpleGraph

universe u

namespace Galvin

variable {V I : Type u} {γ τ : Cardinal.{u}} {G H : SimpleGraph V}

theorem small_cover (h : τ.IsSingular) :
    ∃ (I : Type u) (S : I → Set (Idx τ)),
      Nonempty I ∧ #I < τ ∧ (∀ i, #(S i) < τ) ∧ (⋃ i, S i) = Set.univ := by
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (Idx τ)
  have he : Nonempty (Idx τ) := by
    apply Ordinal.nonempty_toType_iff.mpr
    intro hz
    have hc := mk_ord_toType τ
    have ht := h.aleph0_le
    rw [hz] at hc
    simp only [mk_toType, Ordinal.card_zero] at hc
    exact aleph0_ne_zero ((ht.trans_eq hc.symm).antisymm zero_le)
  obtain ⟨a, ha, _⟩ := hs he.some
  refine ⟨s, (fun i => Set.Iic i.val), ⟨⟨a, ha⟩⟩, ?_, fun _ => initial h.aleph0_le _, ?_⟩
  · rw [hcard, Ordinal.cof_toType]
    exact h.cof_ord_lt
  · apply Set.eq_univ_of_forall
    intro i
    obtain ⟨j, hj, hi⟩ := hs i
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hi⟩

theorem singularDescent (h : τ.IsSingular) (hG : G.chromaticCardinal = τ)
    (hg : γ < τ) : ∃ H ≤ G, γ < H.chromaticCardinal ∧ H.chromaticCardinal < τ := by
  obtain ⟨I, S, _, hi, hs, hu⟩ := small_cover h
  obtain ⟨p⟩ := palette_of_bound hG.le
  have hc (x : V) : ∃ i, p x ∈ S i := by
    apply Set.mem_iUnion.mp
    rw [hu]
    trivial
  choose f hf using hc
  by_contra! hno
  have perClass (i : I) : (zone G {x | f x = i}).chromaticCardinal ≤ γ := by
    have hn (x : V) (hx : f x = i) : p x ∈ S i := hx ▸ hf x
    have hb := option_bound p {x | f x = i} (S i) hn
    have hup := hb.trans_lt (add_lt_of_lt h.aleph0_le (hs i)
      (one_lt_aleph0.trans_le h.aleph0_le))
    exact le_of_not_gt fun h' => hup.not_ge (hno _ (zone_le _) h')
  have low := (byClass G f perClass).trans_lt (mul_lt_of_lt h.aleph0_le hi hg)
  exact low.not_ge hG.ge

theorem paletteProduct (h : τ.IsSingular) :
    ∃ (I : Type u) (r : I → Cardinal.{u}),
      Nonempty I ∧ #I < τ ∧ (∀ i, r i < τ) ∧
      (∀ γ < τ, ∃ i, γ < r i) ∧ Order.succ τ ≤ #(∀ i, Idx (Order.succ (r i))) := by
  obtain ⟨I, S, hne, hi, hs, hu⟩ := small_cover h
  let r (i : I) := #(S i)
  have hc : τ ≤ sum r := by
    have low := mk_iUnion_le_sum_mk (f := S)
    rw [hu, mk_univ, mk_ord_toType] at low
    exact low
  refine ⟨I, r, hne, hi, hs, ?_, ?_⟩
  · intro γ hg
    by_contra! hnone
    have bound : (⨆ i, r i) ≤ γ := ciSup_le hnone
    exact (mul_lt_of_lt h.aleph0_le hi (bound.trans_lt hg)).not_ge
      (hc.trans (sum_le_mk_mul_iSup r))
  · simp only [mk_pi, Idx, mk_ord_toType]
    exact Order.succ_le_iff.mpr (hc.trans_lt (sum_lt_prod r _ fun i => Order.lt_succ _))

theorem below_power (ht : τ.IsStrongLimit) {a b : Cardinal.{u}} (ha : a < τ)
    (hb : b < τ) : a ^ b < τ := by
  apply lt_of_le_of_lt (power_le_power_right (cantor a).le)
  rw [← power_mul]
  exact ht.isStrongPrelimit (mul_lt_of_lt ht.aleph0_le ha hb)

theorem one_coordinate (h : τ.IsSingular) (ht : τ.IsStrongLimit)
    (hG : G.chromaticCardinal = Order.succ τ) (hg : γ < τ) :
    ∃ H ≤ G, γ < H.chromaticCardinal ∧ H.chromaticCardinal < τ := by
  obtain ⟨I, r, _, hi, hs, _, hp⟩ := paletteProduct h
  obtain ⟨p⟩ := palette_of_le (hG.le.trans hp)
  let X (i : I) := cut G (fun x => p x i)
  have hub (i : I) : (X i).chromaticCardinal < τ :=
    ((palette_le (G := X i) (Coloring.mk (fun x => p x i) fun h => h.2)).trans_eq
      (mk_ord_toType _)).trans_lt (h.isSuccLimit.succ_lt (hs i))
  by_contra! hno
  have hμ (i : I) : (X i).chromaticCardinal ≤ γ := by
    have le : X i ≤ G := fun _ _ h => h.1
    exact le_of_not_gt fun hh => (hub i).not_ge (hno _ le hh)
  let q (i : I) : (X i).Coloring (Idx γ) := (palette_of_bound (hμ i)).some
  let c (x : V) (i : I) := q i x
  have good {x y : V} (a : G.Adj x y) : c x ≠ c y := by
    intro e
    apply p.valid a
    funext i
    by_contra h'
    exact (q i).valid ⟨a, h'⟩ (congrFun e i)
  have low := palette_le (G := G) (Coloring.mk c good)
  rw [hG, mk_arrow, lift_id, lift_id, mk_ord_toType] at low
  exact (below_power ht hg hi).not_ge ((Order.le_succ τ).trans low)

theorem targetSingular (h : τ.IsSingular) (ht : τ.IsStrongLimit)
    (hG : G.chromaticCardinal = Order.succ τ) : ∃ H ≤ G, H.chromaticCardinal = τ := by
  obtain ⟨I, r, _, hi, hs, hun, _⟩ := paletteProduct h
  obtain ⟨S, hS, hd⟩ := split h.aleph0_le hG (hi.le.trans (Order.le_succ τ))
  choose X hx hsize using fun i => one_coordinate h ht (hS i) (hs i)
  refine glue hd X hx (fun i => (hsize i).2.le) ?_
  intro γ hg
  obtain ⟨i, hi⟩ := hun γ hg
  exact ⟨i, hi.trans (hsize i).1⟩

end Galvin

