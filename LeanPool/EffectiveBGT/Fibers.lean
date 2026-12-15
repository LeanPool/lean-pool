/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Regular

/-! # Fibers in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)
include h

open Classical in
theorem inner_finite (a : ℝ) : (R.inner a).Finite :=
  (R.toTests.ball_finite h 1).subset (fun _ hx => hx.1)

open Classical in
theorem mul4 {a b : G} {r s : ℝ} (ha : a ∈ R.inner r) (hb : b ∈ R.inner s) :
    L.total a b ∈ R.toTests.ball 4 :=
  R.toTests.ball_mono (by norm_num : (1 : ℝ) + 1 ≤ 4) (R.toTests.binary h ha.1 hb.1 (by norm_num))

open Classical in
theorem vec_mul_zero {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) (e : R.t y = 0) : R.v z = R.v x := by
  funext i
  have b := R.coord (pad h hy.1 (by decide) (by decide)) i
  rw [e] at b
  have d := R.error hx hy m i
  rw [abs_nonpos_iff.mp b, e, mul_zero, zero_div, sub_zero] at d
  exact sub_eq_zero.mp (abs_nonpos_iff.mp d)

open Classical in
theorem zero_mul_vec {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.toTests.ball 4)
    (m : L.mul x y z) (e : R.t x = 0) : R.v z = R.v y := by
  funext i
  have b := R.coord (pad h hx.1 (by decide) (by decide)) i
  rw [e] at b
  have d := R.error hx hy m i
  rw [abs_nonpos_iff.mp b, e, zero_mul, zero_div, sub_zero] at d
  exact sub_eq_zero.mp (abs_nonpos_iff.mp d)

open Classical in
omit h in
theorem length_congr {x y : G} (hx : x ∈ L.power A 12) (hy : y ∈ L.power A 12)
    (e : R.v x = R.v y) : R.t x = R.t y := by
  apply le_antisymm
  · exact R.sup (R.nn hy) (fun i => by rw [e]; exact R.coord hy i)
  exact R.sup (R.nn hx) (fun i => by rw [← e]; exact R.coord hx i)

open Classical in
theorem zero_iff {a : G} {r : ℝ} (ha : a ∈ R.inner r) :
    a ∈ R.inner 0 ↔ R.t a = 0 :=
  ⟨fun z => le_antisymm z.2 (R.nn (R.near h ha)), fun e => ⟨ha.1, e.le⟩⟩

open Classical in
theorem small_of_vec {x y : G} (hx : x ∈ R.toTests.ball 4)
    (hy : y ∈ R.inner 1) (e : R.v x = R.v y) : x ∈ R.inner 1 := by
  have t := (R.length_congr (pad h hx.1 (by decide) (by decide)) (R.near h hy) e).le.trans hy.2
  exact ⟨⟨hx.1, by linarith only [R.lower hx, t]⟩, t⟩

open Classical in
theorem kernel_difference {x y z : G} (hx : x ∈ R.toTests.ball 4) (hy : y ∈ R.inner 1)
    (m : L.mul x y z ∨ L.mul y x z) (e : R.v z = R.v y) : x ∈ R.inner 0 := by
  have p := R.nn (pad h hx.1 (by decide) (by decide))
  have b : R.t x ≤ R.t x / 1000000 := by
    apply R.sup (by positivity)
    intro i
    have d : |R.v x i| ≤ R.t x * R.t y / 1000000 := by
      rcases m with m|m
      · have d := R.error hx (R.four hy) m i
        rwa [e, sub_right_comm, sub_self, zero_sub, abs_neg] at d
      have d := R.error (R.four hy) hx m i
      rwa [e, sub_self, zero_sub, abs_neg, mul_comm (R.t y)] at d
    exact d.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right p hy.2) (by norm_num))
  exact ⟨⟨hx.1, by linarith only [R.lower hx, b]⟩, by linarith⟩

open Classical in
theorem cancel_right {x y : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4) :
    L.mul (L.total x (L.inv y)) y x := by
  have z := total_mul h hx (inverse_power h hy (by decide)) (by decide)
  have m := total_mul h (joined h hx (inverse_power h hy (by decide)) (by decide) z) hy (by decide)
  rwa [undo_total h hy hx] at m

open Classical in
theorem cancel_left {x y : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4) :
    L.mul y (L.total (L.inv y) x) x := by
  have z := total_mul h (inverse_power h hy (by decide)) hx (by decide)
  have m := total_mul h hy (joined h (inverse_power h hy (by decide)) hx (by decide) z) (by decide)
  rwa [← L.assoc (L.rightInv y) z (L.left _) m] at m

open Classical in
theorem diff_iff {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1) :
    R.v x = R.v y ↔ L.total x (L.inv y) ∈ R.inner 0 := by
  have m := cancel_right h hx.1.1 hy.1.1
  have p := R.mul4 h hx (R.inverse h hy)
  exact ⟨R.kernel_difference h p hy (.inl m), fun z =>
    R.zero_mul_vec h p (R.four hy) m ((R.zero_iff h z).mp z)⟩

open Classical in
theorem inv_congr {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (e : R.v x = R.v y) : R.v (L.inv x) = R.v (L.inv y) := by
  apply (R.diff_iff h (R.inverse h hx) (R.inverse h hy)).mpr
  rw [inverse_of_left (L.rightInv y)]
  exact R.kernel_difference h (R.mul4 h (R.inverse h hx) hy) hx
    (.inr (cancel_left h hy.1.1 hx.1.1)) e.symm

open Classical in
theorem mul_congr {x y a b : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (ha : a ∈ R.inner 1) (hb : b ∈ R.inner 1)
    (ex : R.v x = R.v a) (ey : R.v y = R.v b) :
    R.v (L.total x y) = R.v (L.total a b) := by
  have u := (R.diff_iff h hx ha).mp ex
  have v := R.kernel_difference h (R.mul4 h (R.inverse h hb) hy) hb
    (.inr (cancel_left h hy.1.1 hb.1.1)) ey
  have l := R.zero_mul_vec h (R.four u) (R.mul4 h ha hy)
    (total_mul h u.1.1 (R.mul4 h ha hy).1 (by decide)) ((R.zero_iff h u).mp u)
  rw [← near_assoc h u.1.1 ha.1.1 hy.1.1, undo_total h ha.1.1 hx.1.1] at l
  have r := R.vec_mul_zero h (R.mul4 h ha hb) (R.four v)
    (total_mul h (R.mul4 h ha hb).1 v.1.1 (by decide)) ((R.zero_iff h v).mp v)
  rw [near_assoc h ha.1.1 hb.1.1 v.1.1, L.total_eq (cancel_left h hy.1.1 hb.1.1)] at r
  exact l.trans r

open Classical in
theorem kernel_group : L.Subgroup (R.inner 0) := by
  refine ⟨R.symm h le_rfl,?_⟩
  intro x hx y hy
  have m := total_mul h hx.1.1 hy.1.1 (by decide)
  exact ⟨_, R.combine h hx hy m (by norm_num) (by norm_num), m⟩

open Classical in
theorem saturated :
    L.pair (R.inner 1) (R.inner 0) = R.inner 1 ∧
    L.pair (R.inner 0) (R.inner 1) = R.inner 1 := by
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, hx, _, hy, m⟩
      exact R.combine h hx hy m (by norm_num) (by norm_num)
    exact fun x hx => ⟨x, hx, L.e, R.unit h le_rfl, L.right x⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨_, hx, _, hy, m⟩
    exact R.combine h hx hy m (by norm_num) (by norm_num)
  exact fun x hx => ⟨L.e, R.unit h le_rfl, x, hx, L.left x⟩

open Classical in
theorem kernel_normal {a x z : G} (ha : a ∈ R.inner 20) (hx : x ∈ R.inner 0)
    (prod : L.Product [a, x, L.inv a] z) : z ∈ R.inner 0 := by
  have p := R.toTests.conj_bound h (R.four ha) (R.four hx)
  obtain ⟨v, b, hv, hb, m⟩ := prod.cut L [a, x] [L.inv a] rfl
  have e : L.total a x = v := by
    have eq := product_val hv
    change L.total a (L.total x L.e) = v at eq
    rwa [L.total_eq (L.right _)] at eq
  have eq : conjugate L a x = z := by
    rw [conjugate, e, ← hb.single L]
    exact L.total_eq m
  have zero := R.normal (R.four hx) (R.four ha) ((R.zero_iff h hx).mp hx)
  rw [← eq]
  exact ⟨⟨p.1, zero.le.trans zero_le_one⟩,
    (R.upper (pad h p.1 (by decide) (by decide))).trans_eq (by rw [zero, mul_zero])⟩

end BGT.Local.Paths.Regular
