/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Tower

/-! # Chart count in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.LogRank
open Finset

section
variable {G Q : Type} [DecidableEq Q] (f : G → Q)

open Classical in
/-- The elements of a finite set with a specified quotient value. -/
def fibre (X : Finset G) (x : Q) := X.filter (fun y => f y = x)
open Classical in
/-- The quotient values whose fibres have cardinality at least `n`. -/
def layer (X : Finset G) (n : ℕ) := (X.image f).filter (fun x => n ≤ (fibre f X x).card)

open Classical in
theorem mem_layer {X : Finset G} {x : Q} {n : ℕ} (hn : 0 < n) :
    x ∈ layer f X n ↔ n ≤ (fibre f X x).card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨y, hy⟩ := card_pos.mp (hn.trans_le h)
  exact mem_image.mpr ⟨y, mem_filter.mp hy⟩

open Classical in
theorem layer_sum (X : Finset G) (n m : ℕ) :
    (∑ j ∈ range n, (layer f X (m * (j + 1))).card) =
      ∑ x ∈ X.image f, ((range n).filter (fun j => m * (j + 1) ≤ (fibre f X x).card)).card := by
  simp only [layer, card_filter]
  exact sum_comm

open Classical in
theorem count_layers (X : Finset G) :
    X.card = ∑ j ∈ range X.card, (layer f X (j + 1)).card := by
  have e := layer_sum f X X.card 1
  simp only [one_mul] at e
  rw [e]
  apply (card_eq_sum_card_image f X).trans
  apply sum_congr rfl
  intro x _
  have sub : (fibre f X x).card ≤ X.card := card_filter_le _ _
  have he : (range X.card).filter (fun j => j + 1 ≤ (fibre f X x).card) =
      range (fibre f X x).card := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [he, card_range]
  rfl

open Classical in
theorem layer_bound (Y : Finset G) (n : ℕ) :
    2 * (∑ j ∈ range n, (layer f Y (2 * (j + 1))).card) ≤ Y.card := by
  rw [layer_sum, Finset.mul_sum]
  apply le_trans _ (card_eq_sum_card_image f Y).ge
  apply sum_le_sum
  intro y _
  let d := (fibre f Y y).card
  have e : (range n).filter (fun j => 2 * (j + 1) ≤ d) ⊆ range (d / 2) := by
    intro j hj
    exact mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
  have := card_le_card e
  rw [card_range] at this
  exact (Nat.mul_le_mul_left 2 this).trans (by change 2 * (d / 2) ≤ d; omega)

end

end BGT.LogRank

namespace BGT.Local.Chart
open Finset LogRank
variable {G : Type} {L : Local G} {C : Chart L}

namespace Direction
variable (U : C.Direction)

open Classical in
theorem shift_inj {x : G} {j k : ℤ} (hx : C.d x ≤ 1 / 1000)
    (hj : C.bill U.u j ≤ 1 / 10) (hk : C.bill U.u k ≤ 1 / 10)
    (e : L.total x (L.zpower U.u j) = L.total x (L.zpower U.u k)) : j = k := by
  have a := C.power_le (hj.trans (by norm_num))
  have b := C.power_le (hk.trans (by norm_num))
  have m := C.binary (x := x) (y := L.zpower U.u j) (by linarith)
  rw [e] at m
  have h := C.cancel.1 _ trivial _ trivial _ trivial _ trivial m (C.binary (by linarith))
  have d := C.power_dist hj hk
  rw [h, (C.dist_zero (by linarith) (by linarith)).mpr rfl] at d
  by_contra ne
  have w := C.bill_ge (show - j + k ≠ 0 by omega) U.u
  linarith only [w, U.pos, d]

open Classical in
theorem shift_mul {x y : G} {j k : ℤ} (hx : C.d x ≤ 1 / 1000) (hy : C.d y ≤ 1 / 1000)
    (hj : C.bill U.u j ≤ 1 / 100) (hk : C.bill U.u k ≤ 1 / 100) :
    L.total (L.total x (L.zpower U.u j)) (L.total y (L.zpower U.u k)) =
    L.total (L.total x y) (L.zpower U.u (j + k)) := by
  have a := C.power_le (hj.trans (by norm_num))
  have b := C.power_le (hk.trans (by norm_num))
  have c := C.total_le (x := x) (y := y) (by linarith)
  have d := C.total_le (x := x) (y := L.zpower U.u j) (by linarith)
  rw [← C.assoc (by linarith), C.assoc (x := x) (by linarith), U.power_central hj hy,
    ← C.assoc (by linarith), C.assoc (x := L.total x y) (by linarith), C.power_add (by linarith)]

open Classical in
/-- An exponent relating a small element to the chosen quotient representative. -/
def offset (x : G) : ℤ :=
  if h : C.d x ≤ 1 / 10000 then (U.rep_related h).choose else 0

open Classical in
theorem data {x : G} (hx : C.d x ≤ 1 / 1000000) :
    C.d (U.rep (U.pi x)) ≤ 1 / 1000000 ∧ C.bill U.u (U.offset x) ≤ 1 / 100000 ∧
    L.total (U.rep (U.pi x)) (L.zpower U.u (U.offset x)) = x := by
  have sm : C.d x ≤ 1 / 10000 := by linarith
  have a := U.shortest_rep sm
  rw [offset, dite_eq_left sm]
  obtain ⟨le, e⟩ := (U.rep_related sm).choose_spec
  exact ⟨a.trans hx, (U.related_cost (by linarith) (by linarith) (by linarith) e).trans
    (by linarith), e⟩

open Classical in
theorem offset_inj {x y : G} (hx : C.d x ≤ 1 / 1000000) (hy : C.d y ≤ 1 / 1000000)
    (e : U.pi x = U.pi y) (o : U.offset x = U.offset y) : x = y := by
  have b := (U.data hx).2.2
  rw [e, o, (U.data hy).2.2] at b
  exact b.symm

end Direction

open Classical in
/-- The left-associated product of three local elements. -/
def product3 (L : Local G) (x y z : G) := L.total (L.total x y) z

open Classical in
theorem triple_size (C : Chart L) {x y z : G} (hx : C.d x ≤ 1 / 1000000)
    (hy : C.d y ≤ 1 / 1000000) (hz : C.d z ≤ 1 / 1000000) :
    C.d (product3 L x y z) ≤ 1 / 10000 := by
  have b := C.total_le (x := x) (y := y) (by linarith)
  exact (C.total_le (by linarith)).trans (by linarith)

namespace Direction
variable (U : C.Direction)

open Classical in
theorem triple_pi {x y z : G} (hx : C.d x ≤ 1 / 1000000)
    (hy : C.d y ≤ 1 / 1000000) (hz : C.d z ≤ 1 / 1000000) :
    product3 U.quotient (U.pi x) (U.pi y) (U.pi z) = U.pi (product3 L x y z) := by
  have b := C.total_le (x := x) (y := y) (by linarith)
  unfold product3
  rw [U.pi_mul (by linarith) (by linarith) (by linarith),
    U.pi_mul (by linarith) (by linarith) (triple_size C hx hy hz)]

open Classical in
theorem triple_data {x y z : G} (hx : C.d x ≤ 1 / 1000000)
    (hy : C.d y ≤ 1 / 1000000) (hz : C.d z ≤ 1 / 1000000) :
    let b := product3 L (U.rep (U.pi x)) (U.rep (U.pi y)) (U.rep (U.pi z))
    C.d b ≤ 1 / 1000 ∧ C.bill U.u (U.offset x + U.offset y + U.offset z) ≤ 1 / 10 ∧
    L.total b (L.zpower U.u (U.offset x + U.offset y + U.offset z)) = product3 L x y z := by
  obtain ⟨a, i, e⟩ := U.data hx
  obtain ⟨b, j, f⟩ := U.data hy
  obtain ⟨c, k, g⟩ := U.data hz
  have ij := (C.bill_add _ _ _).trans (add_le_add i j)
  refine ⟨(triple_size C a b c).trans (by norm_num),
    (C.bill_add _ _ _).trans ((add_le_add ij k).trans (by norm_num)),?_⟩
  have ab := C.total_le (x := U.rep (U.pi x)) (y := U.rep (U.pi y)) (by linarith)
  dsimp only [product3]
  rw [← U.shift_mul (by linarith) (by linarith) (by linarith) (by linarith),
    ← U.shift_mul (by linarith) (by linarith) (by linarith) (by linarith), e, f, g]

open Classical in
theorem offsets {x y z a b c : G}
    (hx : C.d x ≤ 1 / 1000000) (hy : C.d y ≤ 1 / 1000000) (hz : C.d z ≤ 1 / 1000000)
    (ha : C.d a ≤ 1 / 1000000) (hb : C.d b ≤ 1 / 1000000) (hc : C.d c ≤ 1 / 1000000)
    (e : U.pi x = U.pi a) (f : U.pi y = U.pi b) (g : U.pi z = U.pi c)
    (he : product3 L x y z = product3 L a b c) :
    U.offset x + U.offset y + U.offset z = U.offset a + U.offset b + U.offset c := by
  obtain ⟨_, i, l⟩ := U.triple_data hx hy hz
  obtain ⟨h, j, r⟩ := U.triple_data ha hb hc
  rw [e, f, g, he] at l
  exact U.shift_inj h i j (l.trans r.symm)

open Classical in
theorem two_fibres {X Y F : Finset G} {a b u v : G}
    (hx : ∀ x ∈ X, C.d x ≤ 1 / 1000000 ∧ U.pi x = U.pi a)
    (hy : ∀ y ∈ Y, C.d y ≤ 1 / 1000000 ∧ U.pi y = U.pi b)
    (ma : a ∈ X) (mb : b ∈ Y)
    (hu : C.d u ≤ 1 / 1000000) (hv : C.d v ≤ 1 / 1000000)
    (e : U.pi u = U.pi v) (lt : U.offset u < U.offset v)
    (out : ∀ x ∈ X, ∀ y ∈ Y, product3 L x y u ∈ F ∧ product3 L x y v ∈ F) :
    X.card + Y.card ≤ F.card := by
  obtain ⟨x, mx, large⟩ := exists_max_image X U.offset ⟨a, ma⟩
  obtain ⟨y, my, small⟩ := exists_min_image Y U.offset ⟨b, mb⟩
  let f := fun t => product3 L t y u
  let g := fun t => product3 L x t v
  have left : Set.InjOn f X := by
    intro i hi j hj eq
    have d := (hx _ hi).2.trans (hx _ hj).2.symm
    have r := U.offsets (hx _ hi).1 (hy _ my).1 hu (hx _ hj).1 (hy _ my).1 hu
      d rfl rfl eq
    exact U.offset_inj (hx _ hi).1 (hx _ hj).1 d (by omega)
  have right : Set.InjOn g Y := by
    intro i hi j hj eq
    have d := (hy _ hi).2.trans (hy _ hj).2.symm
    have r := U.offsets (hx _ mx).1 (hy _ hi).1 hv (hx _ mx).1 (hy _ hj).1 hv
      rfl d rfl eq
    exact U.offset_inj (hy _ hi).1 (hy _ hj).1 d (by omega)
  have dis : Disjoint (X.image f) (Y.image g) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, eq⟩ := mem_image.mp h
    have r := U.offsets (hx _ hi).1 (hy _ my).1 hu (hx _ mx).1 (hy _ hj).1 hv
      ((hx _ hi).2.trans (hx _ mx).2.symm) ((hy _ my).2.trans (hy _ hj).2.symm) e eq.symm
    have := large i hi
    have := small j hj
    omega
  rw [← card_image_iff.mpr left, ← card_image_iff.mpr right, ← card_union_of_disjoint dis]
  exact card_le_card (union_subset (image_subset_iff.mpr (fun z hz => (out z hz y my).1))
    (image_subset_iff.mpr (fun z hz => (out x mx z hz).2)))

variable {α : Type} [Fintype α] {M : ℕ} {a b δ : ℝ}

open Classical in
theorem repeat_colour (col : G → α) (hc : Fintype.card α ≤ M)
    (hu : C.d U.u ≤ δ) (small : b ≤ 1 / 1000000) (room : (M + 1 : ℝ) * δ ≤ b / 10) :
    ∃ f : U.Q → α, ∀ q, U.nextChart.d q ≤ b / 10 →
      ∃ u v, C.d u ≤ b ∧ C.d v ≤ b ∧ U.pi u = q ∧ U.pi v = q ∧
        U.offset u < U.offset v ∧ col u = f q ∧ col v = f q := by
  suffices ∀ q : U.Q, ∃ t : α, U.nextChart.d q ≤ b / 10 →
      ∃ u v, C.d u ≤ b ∧ C.d v ≤ b ∧ U.pi u = q ∧ U.pi v = q ∧
        U.offset u < U.offset v ∧ col u = t ∧ col v = t by
    choose f hf using this
    exact ⟨f, hf⟩
  intro q
  by_cases h : U.nextChart.d q ≤ b / 10
  swap
  · exact ⟨col L.e, fun e => (h e).elim⟩
  let z := fun i : Fin (M + 1) => L.total (U.rep q) (L.zpower U.u i.val)
  have size : C.d (U.rep q) ≤ b / 10 := by
    change U.norm q ≤ _ at h
    linarith only [U.norm_lower q, h, C.nn (U.rep q)]
  have step (i : Fin (M + 1)) : C.bill U.u i.val ≤ b / 10 := by
    rw [bill, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_trans _ room
    exact mul_le_mul (by exact_mod_cast i.isLt.le) hu (C.nn _) (by positivity)
  have spec (i : Fin (M + 1)) : C.d (z i) ≤ b ∧ U.pi (z i) = q := by
    have e := step i
    have l := C.power_le (e.trans (by linarith))
    exact ⟨(C.total_le (by linarith)).trans (by linarith [C.nn (U.rep q)]), U.lift_pi (by linarith)⟩
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => col (z i))
    (by rw [Fintype.card_fin]; omega)
  have hi := spec i
  have hj := spec j
  have d : U.offset (z i) ≠ U.offset (z j) := by
    intro he
    have eq := U.offset_inj (hi.1.trans small) (hj.1.trans small) (hi.2.trans hj.2.symm) he
    have le : b / 10 ≤ 1 / 10 := by linarith
    have t := U.shift_inj (size.trans (by linarith)) ((step i).trans le) ((step j).trans le) eq
    exact ne (Fin.ext (by exact_mod_cast t))
  refine ⟨col (z i), fun _ => ?_⟩
  rcases lt_or_gt_of_ne d with lt|lt
  · exact ⟨_, _, hi.1, hj.1, hi.2, hj.2, lt, rfl, e.symm⟩
  exact ⟨_, _, hj.1, hi.1, hj.2, hi.2, lt, e.symm, rfl⟩

end Direction

open Classical in
/-- The expansion inequality for short sets after inserting a set in the specified colour. -/
def Expands {α : Type} (C : Chart L) (a b : ℝ) (col : G → α) (j : α) (n : ℕ) :=
  ∀ X Y : Finset G, (∀ x ∈ X, C.d x ≤ a) →
    (∀ x ∈ X, ∀ y ∈ X, ∀ z, C.d z ≤ b → col z = j → product3 L x (L.inv y) z ∈ Y) →
    2 ^ n * X.card ≤ Y.card

variable {α : Type} {a b δ : ℝ} {M n : ℕ}

open Classical in
theorem Direction.expand_step (U : C.Direction) {col : G → α} {f : U.Q → α} {j : α}
    (lift : ∀ q, U.nextChart.d q ≤ b / 10 →
      ∃ u v, C.d u ≤ b ∧ C.d v ≤ b ∧ U.pi u = q ∧ U.pi v = q ∧
        U.offset u < U.offset v ∧ col u = f q ∧ col v = f q)
    (ha : a ≤ 1 / 1000000) (hb : b ≤ 1 / 1000000)
    (next : Expands U.nextChart (10000000000 * a) (b / 10) f j n) :
    Expands C a b col j (n + 1) := by
  intro X Y tiny prod
  rw [pow_succ', mul_assoc]
  apply le_trans _ (layer_bound U.pi Y X.card)
  apply Nat.mul_le_mul_left
  conv_lhs => rhs; rw [count_layers U.pi X]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro l _
  apply next
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    have e := tiny v hv
    exact (U.norm_pi (e.trans (by linarith))).trans (by linarith [C.nn v])
  intro x hx y hy z hz eq
  obtain ⟨u, v, du, dv, eu, ev, lt, cu, cv⟩ := lift z hz
  obtain ⟨a, ma, ea⟩ := mem_image.mp (mem_filter.mp hx).1
  obtain ⟨b, mb, eb⟩ := mem_image.mp (mem_filter.mp hy).1
  apply (mem_layer U.pi (by omega)).mpr
  rw [two_mul]
  apply (Nat.add_le_add (mem_filter.mp hx).2 (mem_filter.mp hy).2).trans
  have inj : Function.Injective L.inv := Function.LeftInverse.injective
    (show Function.LeftInverse L.inv L.inv from fun x => inverse_of_left (L.rightInv x))
  have flip (q : G) (mq : q ∈ X) :
      U.pi (L.inv q) = U.quotient.inv (U.pi q) :=
    (U.flip_pi ((tiny q mq).trans (ha.trans (by norm_num)))).symm
  have inv (q : G) (mq : q ∈ X) : C.d (L.inv q) ≤ 1 / 1000000 := by
    rw [C.inv]; exact (tiny q mq).trans ha
  rw [← card_image_of_injective (fibre U.pi X y) inj]
  apply U.two_fibres (a := a) (b := L.inv b) _ _ (mem_filter.mpr ⟨ma, ea⟩)
    (mem_image_of_mem L.inv (mem_filter.mpr ⟨mb, eb⟩)) (du.trans hb) (dv.trans hb) (eu.trans
        ev.symm) lt
  · intro p hp w hw
    obtain ⟨mp, ep⟩ := mem_filter.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
    obtain ⟨mq, eq'⟩ := mem_filter.mp hq
    have aux := fun {w} (dw : C.d w ≤ _) => U.triple_pi
      ((tiny p mp).trans ha) (inv q mq) (dw.trans hb)
    exact ⟨mem_filter.mpr ⟨prod p mp q mq _ du (cu.trans eq),
      by rw [← aux du, ep, flip q mq, eq', eu]⟩, mem_filter.mpr ⟨prod p mp q mq _ dv (cv.trans eq),
      by rw [← aux dv, ep, flip q mq, eq', ev]⟩⟩
  · exact fun p hp => ⟨(tiny p (mem_filter.mp hp).1).trans ha, (mem_filter.mp hp).2.trans ea.symm⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨mq, eq'⟩ := mem_filter.mp hq
    exact ⟨inv q mq, by rw [flip q mq, flip b mb, eq', eb]⟩


open Classical in
/-- Either there is a short tower, or one colour witnesses exponential
expansion simultaneously on every subset of the input ball. -/
theorem expand_or_stop [Fintype α] (n : ℕ) (col : G → α) (hc : Fintype.card α ≤ M)
    (pa : 0 < a) (pb : 0 < b) (pd : 0 < δ) (cut : δ ≤ 1 / 10000)
    (ha : growth n * a ≤ 1 / 1000000) (hb : b ≤ 1 / 1000000)
    (room : (M + 1 : ℝ) * δ * 10 ^ n ≤ b) :
    (∃ r < n, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S) ∨ ∃ j, Expands C a b col j n := by
  induction n generalizing G a b with
  | zero =>
    right
    refine ⟨col L.e,?_⟩
    intro X Y tiny out
    rw [pow_zero, one_mul]
    by_cases h : X.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨z, hz⟩ := h
    let f := fun x => L.total x (L.inv z)
    have sub : X.image f ⊆ Y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      simpa only [product3, L.total_eq (L.right _)] using out x hx z hz L.e
        (C.unit.le.trans pb.le) rfl
    have inj : Set.InjOn f X := by
      intro x hx y hy e
      have le : a ≤ 1 / 1000000 := by simpa [growth] using ha
      have m := C.binary (x := x) (y := L.inv z) (by rw [C.inv]; linarith [tiny x hx, tiny z hz])
      unfold f at e
      rw [e] at m
      exact C.cancel.2.1 _ trivial _ trivial _ trivial _ trivial m
        (C.binary (by rw [C.inv]; linarith [tiny y hy, tiny z hz]))
    exact (card_image_iff.mpr inj).ge.trans (card_le_card sub)
  | succ n ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact .inl ⟨0, by omega, _, _, _, Tower.stop C done⟩
    push Not at done
    obtain ⟨x, hx, ne⟩ := done
    obtain ⟨U, hu⟩ := direction_of_small C ne (hx.trans cut)
    rw [pow_succ, ← mul_assoc] at room
    have step : (M + 1 : ℝ) * δ * 10 ^ n ≤ b / 10 := by linarith
    have d := (le_mul_of_one_le_right (by positivity : 0 ≤ (M + 1 : ℝ) * δ)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (n := n))).trans step
    obtain ⟨f, lift⟩ := U.repeat_colour col hc (hu.trans hx) hb d
    have bound := (le_mul_of_one_le_left pa.le (growth_one _)).trans ha
    rw [growth_succ] at ha
    rcases ih (C := U.nextChart) f (a := 10000000000 * a) (b := b / 10)
        (by positivity) (by positivity) (by linarith) (by linarith) step with
      ⟨r, lt, g, m, S, t⟩|⟨j, h⟩
    · exact .inl ⟨r + 1, by omega, _, _, _, Tower.step U (hu.trans hx) t⟩
    exact .inr ⟨j, U.expand_step lift bound hb h⟩

end BGT.Local.Chart
