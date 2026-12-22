module

public import Palette

@[expose] public section

open Cardinal SimpleGraph

universe u

namespace Galvin

variable {V I : Type u} {κ τ : Cardinal.{u}} {G H : SimpleGraph V}

theorem mono (hle : H ≤ G) : H.chromaticCardinal ≤ G.chromaticCardinal := by
  obtain ⟨p⟩ := palette_of_bound (G := G) (le_refl _)
  exact (palette_le (G := H) (Coloring.mk p fun h => p.valid (hle h))).trans_eq
    (mk_ord_toType _)

/-- Restrict to a set, retaining all other vertices as isolates. -/
def zone (G : SimpleGraph V) (s : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ s ∧ y ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem zone_le (s : Set V) : zone G s ≤ G := fun _ _ h => h.1

theorem option_bound {C : Type u} (p : G.Coloring C) (s : Set V) (t : Set C)
    (ht : ∀ x ∈ s, p x ∈ t) : (zone G s).chromaticCardinal ≤ #t + 1 := by
  classical
  let f (x : V) : Option t := if h : x ∈ s then some ⟨p x, ht x h⟩ else none
  have good {x y : V} (h : (zone G s).Adj x y) : f x ≠ f y := by
    intro he
    simp only [f, dite_eq_left h.2.1, dite_eq_left h.2.2, Option.some.injEq, Subtype.mk.injEq] at he
    exact p.valid h.1 he
  exact (palette_le (G := zone G s) (Coloring.mk f good)).trans_eq mk_option

theorem byClass (G : SimpleGraph V) (f : V → I)
    (h : ∀ i, (zone G {x | f x = i}).chromaticCardinal ≤ κ) :
    G.chromaticCardinal ≤ #I * κ := by
  let p (i : I) := (palette_of_bound (h i)).some
  let c (x : V) := (f x, p (f x) x)
  have hc {x y : V} (adj : G.Adj x y) : c x ≠ c y := by
    intro he
    have e : f x = f y := congrArg Prod.fst he
    have e' : p (f x) x = p (f y) y := congrArg Prod.snd he
    rw [← e] at e'
    exact (p (f x)).valid ⟨adj, rfl, e.symm⟩ e'
  simpa only [mk_prod, lift_id, mk_ord_toType] using
    (palette_le (G := G) (Coloring.mk c hc))

/-- Many disjoint induced pieces each of full successor chromatic number. -/
theorem split (hτ : ℵ₀ ≤ τ) (hG : G.chromaticCardinal = Order.succ τ)
    (hi : #I ≤ Order.succ τ) :
    ∃ S : I → Set V, (∀ i, (zone G (S i)).chromaticCardinal = Order.succ τ) ∧
      ∀ i j x, x ∈ S i → x ∈ S j → i = j := by
  classical
  obtain ⟨p⟩ := palette_of_bound hG.le
  let J := Idx (Order.succ τ)
  have ht := hτ.trans (Order.le_succ τ)
  have hc (b : J) : Nonempty (Set.Iio b ↪ Idx τ) := by
    change #(Set.Iio b) ≤ #τ.ord.ToType
    rw [mk_ord_toType]
    exact Order.lt_succ_iff.mp (earlier b)
  let e (b : J) := (hc b).some
  let f (a : J) (x : V) : Option (Idx τ) :=
    if h : a < p x then some (e (p x) ⟨a, h⟩) else none
  have hx (a : J) : ∃ s, (zone G {x | f a x = some s}).chromaticCardinal =
      Order.succ τ := by
    by_contra! h
    have hb (z : Option (Idx τ)) : (zone G {x | f a x = z}).chromaticCardinal ≤ τ := by
      cases z with
      | none =>
        have low (x : V) (hx : f a x = none) : p x ∈ Set.Iic a := by
          simpa [f] using hx
        have h1 := (one_lt_aleph0.trans_le hτ).le
        exact (option_bound p _ (Set.Iic a) low).trans
          ((add_le_add (Order.lt_succ_iff.mp (initial ht a)) h1).trans_eq (add_eq_self hτ))
      | some z =>
        have he := (mono (G := G) (zone_le {x | f a x = some z})).trans_eq hG
        exact Order.lt_succ_iff.mp (lt_of_le_of_ne he (h z))
    have hm := byClass G _ hb
    have one : (1 : Cardinal.{u}) ≤ τ := (one_lt_aleph0.trans_le hτ).le
    rw [mk_option, mk_ord_toType, hG] at hm
    have hle : τ + 1 ≤ τ := (add_le_add (le_refl τ) one).trans_eq (add_eq_self hτ)
    exact (Order.lt_succ τ).not_ge (hm.trans ((mul_le_mul_left hle τ).trans_eq (mul_eq_self hτ)))
  choose s hs using hx
  have hj : #J = Order.succ τ := mk_ord_toType _
  have small : #(Idx τ) < (#J).ord.cof := by
    rw [hj, (isRegular_succ hτ).cof_ord, mk_ord_toType]
    exact Order.lt_succ τ
  obtain ⟨r, hr⟩ := infinite_pigeonhole s (ht.trans_eq hj.symm) small
  have hu : Nonempty (I ↪ (s ⁻¹' {r})) :=
    show #I ≤ #(s ⁻¹' {r}) from hi.trans_eq (hr.trans hj).symm
  let u := hu.some
  refine ⟨fun i => {x | f (u i).val x = some r}, fun i => ?_, ?_⟩
  · have eq : s (u i).val = r := (u i).property
    simpa only [eq] using hs (u i).val
  intro i j x hxi hxj
  have ok (a : J) (h : f a x = some r) : ∃ h' : a < p x, e (p x) ⟨a, h'⟩ = r := by
    unfold f at h
    split at h
    · exact ⟨by assumption, Option.some.inj h⟩
    · contradiction
  obtain ⟨_, ei⟩ := ok _ hxi
  obtain ⟨_, ej⟩ := ok _ hxj
  exact u.injective (Subtype.ext (congrArg (fun t : Set.Iio (p x) => t.val)
    ((e (p x)).injective (ei.trans ej.symm))))


/-- Glue a collection of spanning subgraphs, supported on disjoint vertex sets. -/
theorem glue {S : I → Set V} [Nonempty I]
    (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (X : I → SimpleGraph V) (hs : ∀ i, X i ≤ zone G (S i))
    (hu : ∀ i, (X i).chromaticCardinal ≤ τ)
    (hl : ∀ γ < τ, ∃ i, γ < (X i).chromaticCardinal) :
    ∃ H ≤ G, H.chromaticCardinal = τ := by
  classical
  let B : SimpleGraph V := {
    Adj := fun x y => ∃ i, (X i).Adj x y
    symm := ⟨fun _ _ h => by obtain ⟨i, hi⟩ := h; exact ⟨i, hi.symm⟩⟩
    loopless := ⟨fun _ h => by obtain ⟨i, hi⟩ := h; exact hi.ne rfl⟩ }
  have le : B ≤ G := by
    intro x y h
    obtain ⟨i, hi⟩ := h
    exact (hs i hi).1
  let own (x : V) : I :=
    if h : ∃ i, x ∈ S i then Classical.choose h else Classical.arbitrary I
  have own_eq (x : V) (i : I) (h : x ∈ S i) : own x = i := by
    have hex : ∃ j, x ∈ S j := ⟨i, h⟩
    unfold own
    rw [dite_eq_left hex]
    exact hd _ _ x (Classical.choose_spec hex) h
  let p (i : I) := (palette_of_bound (hu i)).some
  let c (x : V) := p (own x) x
  have good {x y : V} (h : B.Adj x y) : c x ≠ c y := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨_, hx, hy⟩ := hs i hi
    unfold c
    rw [own_eq _ _ hx, own_eq _ _ hy]
    exact (p i).valid hi
  refine ⟨B, le, le_antisymm ?_ ?_⟩
  · exact (palette_le (G := B) (Coloring.mk c good)).trans_eq (mk_ord_toType _)
  · apply le_of_not_gt
    intro hlt
    obtain ⟨i, hi⟩ := hl _ hlt
    have hle : X i ≤ B := fun _ _ h => ⟨i, h⟩
    exact hi.not_ge (mono hle)

end Galvin

