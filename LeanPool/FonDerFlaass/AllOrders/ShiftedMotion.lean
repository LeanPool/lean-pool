/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.MinBoundary
public import LeanPool.FonDerFlaass.AllOrders.ShiftedCore
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordScale

/-!
# Strict increase at a rational point of the copy segment

An integer denominator d is represented by d independent twins. In k
of those layers the label y is replaced by x. The score is recovered
from the two full copies and the original graph by quadratic interpolation.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2
variable {V : Type}

open scoped Classical in
private theorem copy_range_sum (k d : ℕ) (h : k ≤ d) (a b : ℤ) :
    (∑ i ∈ range d, if i < k then a else b) = k * a + ((d : ℤ) - k) * b := by
  have H : (range d).filter (fun i => i < k) = range k := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  have hsum : (∑ i ∈ range d, if i < k then a - b else 0) = k * (a - b) := by
    rw [← sum_filter, H, sum_const, card_range, nsmul_eq_mul]
  calc
    _ = ∑ i ∈ range d, ((if i < k then a - b else 0) + b) := by
        refine sum_congr rfl fun i _ => ?_
        split <;> ring
    _ = _ := by rw [sum_add_distrib, hsum, sum_const, card_range, nsmul_eq_mul]; ring

open scoped Classical in
private theorem copy_two_sum (x y : V) (hxy : x ≠ y) (k d : ℕ) (hk : k ≤ d) (f : V → ℤ) :
    (∑ z ∈ ({x, y} : Finset V) ×ˢ range d, f (movingLabel x y k z)) =
      ((d : ℤ) + k) * f x + ((d : ℤ) - k) * f y := by
  have hne : x ∉ ({y} : Finset V) := by simpa using hxy
  rw [sum_product, sum_insert hne, sum_singleton]
  have hx : (∑ i ∈ range d, f (movingLabel x y k (x, i))) = d * f x := by
    simp [movingLabel, coordCopy, hxy]
  have hy : (∑ i ∈ range d, f (movingLabel x y k (y, i))) =
      k * f x + ((d : ℤ) - k) * f y := by
    rw [← copy_range_sum k d hk]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i < k <;> simp [movingLabel, coordCopy, h]
  rw [hx, hy]
  ring

open scoped Classical in
private theorem lift_contribution (G : V → V → Prop) (O : Finset V)
    (n : ℤ) (z : V × ℕ) (d : ℕ) :
    coordContribution (coordLift G) (O ×ˢ range d) (n * d) z =
      (d : ℤ) ^ 2 * coordContribution G O n z.1 := by
  have ht : coordTriAt (adj (coordLift G)) (O ×ˢ range d) z =
      (d : ℤ) ^ 2 * coordTriAt (adj G) O z.1 := by
    let f := fun u v => coordTri (adj G) u v z.1
    change (∑ u ∈ O ×ˢ range d, ∑ v ∈ O ×ˢ range d, f u.1 v.1) = _
    simp_rw [lift_sum O (range d) (f _)]
    rw [← mul_sum, lift_sum O (range d) (fun u => ∑ v ∈ O, f u v), card_range]
    unfold coordTriAt f
    ring
  rw [coordContribution, ht, lift_adj, lift_deg, card_range, coordContribution]
  ring

open scoped Classical in
private def layerTwo (G : V → V → Prop) (O : Finset V) (n : ℤ)
    (x y : V) (k d : ℤ) : ℤ :=
  3 * d * (∑ z ∈ O, (d * deg (adj G) O z +
    ((d + k) * bit (adj G z x) + (d - k) * bit (adj G z y))) ^ 2)
  -6 * d ^ 3 * n * arcs G O - 2 * d ^ 3 * tri6 (adj G) O - 6 * d ^ 3 * n ^ 3 +
  d ^ 2 * ((d + k) * coordContribution G O n x + (d - k) * coordContribution G O n y)

open scoped Classical in
private theorem layerTwo_identity (G : V → V → Prop) (O : Finset V) (n : ℤ)
    (x y : V) (k d : ℤ) :
    2 * layerTwo G O n x y k d =
      2 * d ^ 3 * coordTwo G O n x y +
      d * k * (d - k) * (coordTwo G O n x x - coordTwo G O n y y) +
      2 * d * k ^ 2 * (coordTwo G O n x x - coordTwo G O n x y) := by
  let f (a b z : V) := (deg (adj G) O z+ (bit (adj G z a) + bit (adj G z b))) ^ 2
  have hs : (∑ z ∈ O, 2 * (d * deg (adj G) O z+
      ((d + k) * bit (adj G z x) + (d - k) * bit (adj G z y))) ^ 2) =
      ∑ z ∈ O, (2 * d ^ 2 * f x y z + k * (d - k) * (f x x z - f y y z)+
        2 * k ^ 2 * (f x x z - f x y z)) := by
    refine sum_congr rfl fun z _ => ?_
    unfold f
    ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  unfold layerTwo coordTwo
  unfold f at hs
  linarith only [congrArg (fun m : ℤ => 3 * d * m) hs]

open scoped Classical in
private theorem movingGraph_layer {G : V → V → Prop} (ho : oriented G)
    (O : Finset V) (n : ℤ) {x y : V} (hxy : x ≠ y) (hna : ¬adj G x y)
    (hd : Disjoint ({x, y} : Finset V) O) (k d : ℕ) (hk : k ≤ d) :
    h3 (movingGraph G x y k) ((({x, y} : Finset V) ∪ O) ×ˢ range d) (n * d) =
      layerTwo G O n x y k d := by
  let _ : DecidableEq (V × ℕ) := fun a b => Classical.propDecidable (a = b)
  let U : Finset V := {x, y}
  let D := U ×ˢ range d
  let T := O ×ˢ range d
  let f := fun z : V × ℕ => (movingLabel x y k z, z.2)
  have hd' : Disjoint D T := by
    exact disjoint_left.mpr fun z hz ht => disjoint_left.mp hd
      (mem_product.mp hz).1 (mem_product.mp ht).1
  have hfix : ∀ z ∈ T, f z = z := by
    intro z hz
    have hne : z.1 ≠ y := by
      intro h
      exact disjoint_left.mp hd (by simp [h]) (mem_product.mp hz).1
    simp [f, movingLabel, coordCopy, hne]
  have hf (z : V × ℕ) (hz : z ∈ D) : (f z).1 ∈ U := by
    have hx : x ∈ U := by simp [U]
    have hh := (mem_product.mp hz).1
    simp only [f, movingLabel, coordCopy]
    split_ifs <;> assumption
  have hD : ∀ u ∈ D, ∀ v ∈ D, ¬adj (coordLift G) (f u) (f v) := by
    intro u hu v hv
    have h1 := hf u hu
    have h2 := hf v hv
    change ¬adj G (f u).1 (f v).1
    have hrev : ¬adj G y x := fun h => hna (Or.symm h)
    simp only [U, mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
      rw [h1, h2] <;> first | assumption | exact (adj_symm0 ho).1 _
  have hm := coord_move_h3 (lift_oriented ho) f (n * d) D T hd' hfix hD
  have hu : (({x, y} : Finset V) ∪ O) ×ˢ range d = D ∪ T := by
    ext z
    simp only [D, T, U, mem_union, mem_product]
    tauto
  rw [hu]
  change h3 (coordRemap (coordLift G) f) (D ∪ T) _ = _
  refine hm.trans ?_
  have hcont : (∑ z ∈ D, coordContribution (coordLift G) T (n * d) (f z)) =
      (d : ℤ) ^ 2 * (((d : ℤ) + k) * coordContribution G O n x+
        ((d : ℤ) - k) * coordContribution G O n y) := by
    rw [← copy_two_sum x y hxy k d hk (coordContribution G O n), mul_sum]
    exact sum_congr rfl fun z _ => lift_contribution G O n (f z) d
  have hbits (z : V × ℕ) : (∑ v ∈ D, bit (adj (coordLift G) z (f v))) =
      ((d : ℤ) + k) * bit (adj G z.1 x) + ((d : ℤ) - k) * bit (adj G z.1 y) :=
    copy_two_sum x y hxy k d hk (fun a => bit (adj G z.1 a))
  rw [hcont]
  simp_rw [hbits]
  dsimp only [T]
  simp_rw [lift_adj, lift_deg, card_range]
  rw [lift_arcs, lift_tri6, card_range]
  rw [lift_sum O (range d) (fun z => ((d : ℤ) * deg (adj G) O z+
    (((d : ℤ) + k) * bit (adj G z x) + ((d : ℤ) - k) * bit (adj G z y))) ^ 2), card_range]
  unfold layerTwo
  ring

open scoped Classical in
private theorem copy_values {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (n : ℤ) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hna : ¬adj G x y) :
    let O := S \ {x, y}
    h3 G S n = coordTwo G O n x y ∧
    h3 (coordRemap G (coordCopy x y)) S n = coordTwo G O n x x ∧
    h3 (coordRemap G (coordCopy y x)) S n = coordTwo G O n y y := by
  let U : Finset V := {x, y}
  let O := S \ U
  have hd : Disjoint U O := sdiff_disjoint.symm
  have hu : U ∪ O = S := union_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy))
  have hi : ∀ u ∈ U, ∀ v ∈ U, ¬adj G u v := by
    have hrev : ¬adj G y x := fun h => hna (Or.symm h)
    intro u h1 v h2
    simp only [U, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | assumption | exact (adj_symm0 ho).1 _
  have he (f : V → V) (hf : ∀ u ∈ O, f u = u) (hU : ∀ u ∈ U, f u ∈ U) :
      h3 (coordRemap G f) S n = coordTwo G O n (f x) (f y) := by
    have h := coord_move_h3 ho f n U O hd hf (fun u h1 v h2 => hi _ (hU u h1) _ (hU v h2))
    rw [hu] at h
    have hne : x ∉ ({y}:Finset V) := by simpa using hxy
    simp only [U, sum_insert hne, sum_singleton] at h
    exact h
  have hxU : x ∈ U := by simp [U]
  have hyU : y ∈ U := by simp [U]
  have hfix (a b : V) (hb : b ∈ U) : ∀ u ∈ O, coordCopy a b u = u := by
    intro u h
    have hne : u ≠ b := by rintro rfl; exact (mem_sdiff.mp h).2 hb
    simp [coordCopy, hne]
  have hins (a b : V) (ha : a ∈ U) : ∀ u ∈ U, coordCopy a b u ∈ U := by
    intro u h
    unfold coordCopy
    split <;> assumption
  refine ⟨he id (fun _ _ => rfl) (fun _ h => h), ?_, ?_⟩
  · simpa [coordCopy, hxy] using he _ (hfix x y hyU) (hins x y hxU)
  · simpa [coordCopy, Ne.symm hxy] using he _ (hfix y x hxU) (hins y x hyU)

open scoped Classical in
theorem shiftedH3_moving_identity {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hna : ¬adj G x y) {k d : ℕ} (hk : k ≤ d) :
    2 * shiftedH3 (movingGraph G x y k) (S ×ˢ range d) (t * d) (s * d) =
      2 * (d : ℤ) ^ 3 * shiftedH3 G S t s +
      (d : ℤ) * k * (d - k) * (shiftedH3 (coordRemap G (coordCopy x y)) S t s -
        shiftedH3 (coordRemap G (coordCopy y x)) S t s) +
      2 * (d : ℤ) * k ^ 2 * (shiftedH3 (coordRemap G (coordCopy x y)) S t s -
        shiftedH3 G S t s) := by
  let O := S \ {x, y}
  have hd : Disjoint ({x, y} : Finset V) O := sdiff_disjoint.symm
  have hu : ({x, y} : Finset V) ∪ O = S := union_sdiff_of_subset (insert_subset hx
    (singleton_subset_iff.mpr hy))
  have hm := movingGraph_layer ho O (t + s) hxy hna hd k d hk
  rw [hu] at hm
  obtain ⟨h1, h2, h3'⟩ := copy_values ho S (t + s) hx hy hxy hna
  unfold shiftedH3
  rw [← add_mul, hm, h1, h2, h3']
  have h := layerTwo_identity G O (t + s) x y k d
  dsimp only [O] at h ⊢
  linarith only [h]

open scoped Classical in
theorem shiftedH3_moving_pos {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hna : ¬adj G x y) {k d : ℕ} (hk : 0 < k) (hkd : k < d)
    (h0 : 0 ≤ shiftedH3 G S t s)
    (h1 : shiftedH3 G S t s < shiftedH3 (coordRemap G (coordCopy x y)) S t s)
    (h2 : shiftedH3 (coordRemap G (coordCopy y x)) S t s ≤
      shiftedH3 (coordRemap G (coordCopy x y)) S t s) :
    0 < shiftedH3 (movingGraph G x y k) (S ×ˢ range d) (t * d) (s * d) := by
  have hc := shiftedH3_moving_identity ho S t s hx hy hxy hna hkd.le
  have hd : 0 < (d : ℤ) := by omega
  have hk' : 0 < (k : ℤ) := by omega
  have hs0 := mul_nonneg (show 0 ≤ 2 * (d : ℤ) ^ 3 by positivity) h0
  have hs1 := mul_nonneg (show 0 ≤ (d : ℤ) * k * (d - k) from
      mul_nonneg (mul_nonneg hd.le hk'.le) (by omega)) (sub_nonneg.mpr h2)
  have hs2 := mul_pos (show 0 < 2 * (d : ℤ) * k ^ 2 by positivity) (sub_pos.mpr h1)
  linarith only [hc, hs0, hs1, hs2]


open scoped Classical in
/-- The two opposed copies have a strict combined gain whenever the
nonadjacent vertices have different shadow neighborhoods. -/
theorem shiftedH3_best_move {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (hn : ¬coordFlat G S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬adj G x y ∧
      shiftedH3 G S t s < shiftedH3 (coordRemap G (coordCopy x y)) S t s ∧
      shiftedH3 (coordRemap G (coordCopy y x)) S t s ≤
        shiftedH3 (coordRemap G (coordCopy x y)) S t s := by
  unfold coordFlat at hn
  simp only [not_forall] at hn
  obtain ⟨x, hx, y, hy, hna, z, hz, hz'⟩ := hn
  have hxy : x ≠ y := by rintro rfl; exact hz' Iff.rfl
  have hzX : z ≠ x := by
    rintro rfl
    exact hz' (iff_of_false ((adj_symm0 ho).1 _) (fun hh => hna (Or.symm hh)))
  have hzY : z ≠ y := by
    rintro rfl
    exact hz' (iff_of_false hna ((adj_symm0 ho).1 _))
  let O := S \ {x, y}
  have hzo : z ∈ O := mem_sdiff.mpr ⟨hz, by simp [hzX, hzY]⟩
  have hp : 0 < (bit (adj G z x) - bit (adj G z y)) ^ 2 := by
    rw [show adj G z x = adj G x z from propext or_comm,
        show adj G z y = adj G y z from propext or_comm]
    by_cases ha : adj G x z <;> by_cases hb : adj G y z <;>
      simp [Fdf.bit, ha, hb] at hz' ⊢
  have hs := hp.trans_le (single_le_sum
    (f:=fun w => (bit (adj G w x) - bit (adj G w y)) ^ 2)
    (fun _ _ => sq_nonneg _) hzo)
  have hlt : 2 * shiftedH3 G S t s < shiftedH3 (coordRemap G (coordCopy x y)) S t s +
      shiftedH3 (coordRemap G (coordCopy y x)) S t s := by
    obtain ⟨h1, h2, h3'⟩ := copy_values ho S (t + s) hx hy hxy hna
    unfold shiftedH3
    rw [h1, h2, h3']
    have hcv := coord_two_convex G O (t + s) x y
    dsimp only [O] at hs hcv
    linarith only [hs, hcv]
  rcases le_total (shiftedH3 (coordRemap G (coordCopy y x)) S t s)
      (shiftedH3 (coordRemap G (coordCopy x y)) S t s) with h|h
  · exact ⟨x, hx, y, hy, hxy, hna, by omega, h⟩
  · exact ⟨y, hy, x, hx, hxy.symm, fun h => hna (Or.symm h), by omega, h⟩

end FonDerFlaassV2
