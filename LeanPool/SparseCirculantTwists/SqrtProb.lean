/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Additive

/-!
# A product estimate for failure of a single Fourier mode

Replacing each tent by an arbitrary convex combination of itself and 1 / 4
can only decrease total mass. The exponential tangent inequality transfers
that estimate to a product of penalties on a chosen subset of coordinates.
The other coordinates still contribute through their exact mode weights.
-/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Real
variable {n : ℕ} [NeZero n]

theorem modeWeight_quad (k a : ZMod n) :
    4 * rho (k * a) ^ 2 ≤ modeWeight k a := by
  unfold modeWeight twist
  split <;> nlinarith [chord_lower (k * a)]

/-- Multiplication by a jump as a homomorphism of the cyclic group. -/
def step (a : ZMod n) : ZMod n →+ ZMod n where
  toFun k := k * a
  map_zero' := zero_mul _
  map_add' := fun x y => add_mul x y a

/-- A single convex combination of the tent and its common mass lower bound. -/
private def blend (β A : ℝ) := (1 - β) * A + β / 4

private theorem blend_nonneg {β A : ℝ} (hb : 0 ≤ β ∧ β ≤ 1) (ha : 0 ≤ A) :
    0 ≤ blend β A :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) ha) (div_nonneg hb.1 (by norm_num))

private def mixed (t : ℝ) (s : Finset (ZMod n)) (β : ZMod n → ℝ) (p : ZMod n) :=
  ∏ a ∈ s, blend (β a) (tent t (step a p))

omit [NeZero n] in
private theorem mixed_nonneg {β : ZMod n → ℝ} (hb : ∀ a, 0 ≤ β a ∧ β a ≤ 1)
    (t : ℝ) (s : Finset (ZMod n)) (p : ZMod n) : 0 ≤ mixed t s β p :=
  Finset.prod_nonneg fun a _ => blend_nonneg (hb a) (le_max_right _ _)

private theorem mixed_kernel {β : ZMod n → ℝ} (hb : ∀ a, 0 ≤ β a ∧ β a ≤ 1)
    {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) (s : Finset (ZMod n)) :
    PosKernel (mixed t s β) ∧ PosKernel (fun p => weight step t s p - mixed t s β p) := by
  have ht0 : 0 < t := by linarith
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · rw [show mixed t ∅ β = fun _ => 1 from funext (fun _ => Finset.prod_empty)]
      exact posKernel_one (P := ZMod n)
    · simp [mixed, weight, PosKernel]
  | @insert a s ha ih =>
    have hA := ih.1.mul_tent (step a) ht0 ht'
    have hB := (ih.1.mul_tent_sub (step a) ht0 ht').add (ih.1.scale (sub_nonneg.mpr ht))
    constructor
    · convert (hA.scale (sub_nonneg.mpr (hb a).2)).add
        (ih.1.scale (div_nonneg (hb a).1 (by norm_num : (0 : ℝ) ≤ 4))) using 1
      funext p
      simp only [mixed, Finset.prod_insert ha]
      unfold blend
      ring
    · convert (ih.2.mul_tent (step a) ht0 ht').add (hB.scale (hb a).1) using 1
      funext p
      simp only [weight, mixed, Finset.prod_insert ha]
      unfold blend
      ring

private theorem mixed_mass {β : ZMod n → ℝ} (hb : ∀ a, 0 ≤ β a ∧ β a ≤ 1)
    {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) (s : Finset (ZMod n)) :
    (∑ p, mixed t s β p) ≤ ∑ p, weight step t s p := by
  have h := (mixed_kernel hb ht ht' s).2.sum_nonneg
  rwa [Finset.sum_sub_distrib, sub_nonneg] at h

/-- The estimate with no decimal rounding of the angular loss. -/
private theorem tent_cos_exact {t ε : ℝ} (he : 0 < ε) (ht : t = 1 / 4 + ε)
    {y : ZMod n} (hy : 0 < tent t y) :
    tent t y ≤ cos (angle y) + 2 * π * ε := by
  have ht0 : 0 < t := by linarith
  have hz : 0 < 1 - rho y / t := by simpa [tent] using hy
  rw [tent, max_eq_left hz.le]
  have h1 : 1 - rho y / t ≤ 4 * (t - rho y) := by
    have h : 4 * t * (1 - rho y / t) = 4 * (t - rho y) := by field_simp
    nlinarith
  rw [← cos_rho, ← Real.sin_pi_div_two_sub]
  have hp := Real.pi_pos
  have hy' := mul_nonneg Real.pi_pos.le (rho_nn y)
  have hp' := Real.pi_gt_three
  rcases le_total (rho y) (1 / 4) with h|h
  · have hx : 0 ≤ π / 2 - 2 * π * rho y := by nlinarith
    have hu := Real.mul_le_sin hx (by linarith)
    rw [show 2 / π * (π / 2 - 2 * π * rho y) = 1 - 4 * rho y by field_simp; ring] at hu
    nlinarith only [hu, h1, ht, mul_nonneg (show 0 ≤ 2 * π - 4 by linarith) he.le]
  · have hx : 0 ≤ -(π / 2 - 2 * π * rho y) := by nlinarith
    have hu := Real.sin_le hx
    rw [Real.sin_neg] at hu
    have hlt : rho y < t := (div_lt_one ht0).mp (by linarith)
    nlinarith only [hu, h1, ht, congrArg (fun v => π * v) ht,
      mul_nonneg (show 0 ≤ 2 * π - 4 by linarith) (sub_nonneg.mpr hlt.le)]

/-- Unretained coordinates have no multiplicative penalty. -/
private theorem blend_exp {β A : ℝ} (hb : 0 ≤ β ∧ β ≤ 1) (ha : 0 ≤ A) :
    A ≤ blend β A * exp (β * (4 * A - 1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (blend_nonneg hb ha))
  have h := mul_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2)) (sq_nonneg (4 * A - 1))
  unfold blend
  linarith only [h]

private theorem coord_exp {u A w : ℝ} (hu : 0 < u) (hu' : 4 * u ≤ 2)
    (ha : 0 ≤ A) (hw : 0 ≤ w ∧ w ≤ 2) (P : Prop) [Decidable P] (hpos : P → 0 < w) :
    A ≤ ((if P then 4 * u / w else 1) * blend (if P then 1 else w / 2) A) *
      exp (w * A / u - (if P then 1 else w / 2)) := by
  by_cases h : P
  · have hwp := hpos h
    simp only [ite_eq_left h, blend, sub_self, zero_mul, zero_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    rw [sub_add_cancel]
    apply le_of_eq
    field_simp
  · simp only [ite_eq_right h, one_mul]
    have hb : 0 ≤ w / 2 ∧ w / 2 ≤ 1 := by constructor <;> linarith [hw.1, hw.2]
    refine (blend_exp hb ha).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (blend_nonneg hb ha))
    rw [le_sub_iff_add_le, le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left hu' (mul_nonneg hw.1 ha)]

private def frac (J : Finset (ZMod n)) (k a : ZMod n) :=
  if a ∈ J then (1 : ℝ) else modeWeight k a / 2

omit [NeZero n] in
private theorem frac_bounds (J : Finset (ZMod n)) (k a : ZMod n) :
    (0 ≤ frac J k a ∧ frac J k a ≤ 1) ∧ modeWeight k a / 2 ≤ frac J k a := by
  obtain ⟨h, h'⟩ := modeWeight_bounds k a
  unfold frac
  split <;> constructor <;> first | constructor <;> linarith | linarith

private theorem exp_loss {t ε : ℝ} (he : 0 < ε) (ht : t = 1 / 4 + ε)
    {T : Finset (ZMod n)} (J : Finset (ZMod n)) {p k : ZMod n}
    (hp : 0 < weight step t (reps T) p) (hbad : modeSum T p k ≤ 0) :
    (∑ a ∈ reps T, (modeWeight k a * tent t (step a p) / (4 * π * ε) - frac J k a)) ≤ 0 := by
  rw [half_mode] at hbad
  have hl (a : ZMod n) (ha : a ∈ reps T) :
      modeWeight k a * tent t (step a p) / (4 * π * ε) - frac J k a ≤
      modeWeight k a * cos (angle (p * a)) / (4 * π * ε) := by
    have hz : 0 < tent t (p * a) := by
      apply lt_of_le_of_ne (le_max_right _ _)
      intro h
      exact hp.ne' (Finset.prod_eq_zero ha (show tent t (step a p) = 0 from h.symm))
    have h := mul_le_mul_of_nonneg_left (tent_cos_exact he ht hz) (modeWeight_bounds k a).1
    have hπ : 0 < 4 * π * ε := by positivity
    change modeWeight k a * tent t (p * a) / (4 * π * ε) - frac J k a ≤ _
    rw [sub_le_iff_le_add, div_le_iff₀ hπ, add_mul, div_mul_cancel₀ _ hπ.ne']
    linarith only [h, mul_le_mul_of_nonneg_right (frac_bounds J k a).2 hπ.le]
  refine (Finset.sum_le_sum hl).trans ?_
  rw [← Finset.sum_div]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private theorem pointwise_loss {t ε : ℝ} (he : 0 < ε) (ht : t = 1 / 4 + ε)
    (hc : 16 * π * ε ≤ 2) {T J : Finset (ZMod n)} (hJ : J ⊆ reps T) {p k : ZMod n}
    (hw : ∀ a ∈ J, 0 < modeWeight k a) (hbad : modeSum T p k ≤ 0) :
    weight step t (reps T) p ≤ (∏ a ∈ J, 16 * π * ε / modeWeight k a) *
        mixed t (reps T) (frac J k) p := by
  have hb (a : ZMod n) := (frac_bounds J k a).1
  have hn := mul_nonneg
    (show 0 ≤ ∏ a ∈ J, 16 * π * ε / modeWeight k a from
      Finset.prod_nonneg fun a ha => div_nonneg (by positivity) (hw a ha).le)
    (mixed_nonneg hb t (reps T) p)
  by_cases hp : 0 < weight step t (reps T) p
  · let z (a : ZMod n) := modeWeight k a * tent t (step a p) / (4 * π * ε) - frac J k a
    have hl (a : ZMod n) (_ : a ∈ reps T) :
        tent t (step a p) ≤ ((if a ∈ J then 16 * π * ε / modeWeight k a else 1) *
        blend (frac J k a) (tent t (step a p))) * exp (z a) := by
      rw [show 16 * π * ε = 4 * (4 * π * ε) by ring]
      exact coord_exp (u := 4 * π * ε) (by positivity) (by linarith)
        (le_max_right _ _) (modeWeight_bounds k a) (a ∈ J) (hw a)
    refine (Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) hl).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.inter_eq_right.mpr hJ, ← Real.exp_sum]
    exact mul_le_of_le_one_right hn (Real.exp_le_one_iff.mpr (exp_loss he ht J hp hbad))
  · exact (le_of_not_gt hp).trans hn

/-- A nonpositive mode costs at most the product over any chosen positive
weights. Both sums use the unnormalized product weight. -/
theorem failure_mass {T : Finset (ZMod n)} {ε : ℝ} (he : 0 < ε) (het : ε < 1 / 4)
    (hc : 16 * π * ε ≤ 2) {J : Finset (ZMod n)} {k : ZMod n} (hJ : J ⊆ reps T)
    (hw : ∀ a ∈ J, 0 < modeWeight k a) :
    (∑ p with modeSum T p k ≤ 0, weight step (1 / 4 + ε) (reps T) p) ≤
    (∏ a ∈ J, 16 * π * ε / modeWeight k a) * ∑ p, weight step (1 / 4 + ε) (reps T) p := by
  have hb (a : ZMod n) := (frac_bounds J k a).1
  have hn : 0 ≤ ∏ a ∈ J, 16 * π * ε / modeWeight k a :=
    Finset.prod_nonneg fun a ha => div_nonneg (by positivity) (hw a ha).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mixed_mass hb (show 1 / 4 ≤ 1 / 4 + ε by linarith) (by linarith) (reps T)) hn)
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  split
  next h => exact pointwise_loss he rfl hc hJ hw h
  next => exact mul_nonneg hn (mixed_nonneg hb _ _ _)

/-- Absence of stable nonzero twists makes the bad events cover all but the
origin. That single point has weight one. -/
private theorem cover_mass {T : Finset (ZMod n)} (hns : ∀ p, p ≠ 0 → ¬ Stable T p)
    (t : ℝ) :
    (∑ p, weight step t (reps T) p) ≤ 1 +
      ∑ k ∈ Finset.univ.erase (0 : ZMod n),
        ∑ p with modeSum T p k ≤ 0, weight step t (reps T) p := by
  let f := weight step t (reps T)
  let K := Finset.univ.erase (0 : ZMod n)
  have le (p : ZMod n) : f p ≤ (if p = 0 then f p else 0) +
      ∑ k ∈ K, if modeSum T p k ≤ 0 then f p else 0 := by
    have hp : 0 ≤ f p := weight_nonneg step _ _ _
    have hn (k : ZMod n) (_ : k ∈ K) :
        0 ≤ if modeSum T p k ≤ 0 then f p else 0 := ite_nonneg hp le_rfl
    by_cases h : p = 0
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
    · rw [ite_eq_right h, zero_add]
      have hh := mt stable_iff_modes.mpr (hns p h)
      push Not at hh
      obtain ⟨k, hk, hbad⟩ := hh
      have ht := Finset.single_le_sum hn (show k ∈ K from
        Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
      rwa [ite_eq_left hbad] at ht
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun p _ => le p)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := K)]
  simp only [← Finset.sum_filter, show (Finset.univ.filter fun p : ZMod n => p = 0) = {0}
    by ext; simp, Finset.sum_singleton, f, weight_zero, K]
  exact le_rfl

/-- A product estimate summed over nonzero modes forces the total-mass
bound in the absence of any strictly stable nonzero twist. -/
theorem mass_bound {T : Finset (ZMod n)} (hns : ∀ p, p ≠ 0 → ¬ Stable T p)
    {ε : ℝ} (he : 0 < ε) (het : ε < 1 / 4) (hc : 16 * Real.pi * ε ≤ 2)
    (J : ZMod n → Finset (ZMod n)) (hJ : ∀ k : ZMod n, k ≠ 0 → J k ⊆ reps T)
    (hw : ∀ k : ZMod n, k ≠ 0 → ∀ a ∈ J k, 0 < modeWeight k a)
    (hsum : (∑ k ∈ Finset.univ.erase (0 : ZMod n),
      ∏ a ∈ J k, (16 * Real.pi * ε / modeWeight k a)) ≤ 1 / 3) :
    (n : ℝ) * (1 / 4 + ε) ^ (reps T).card ≤ 3 / 2 := by
  let t := 1 / 4 + ε
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 / 2 := by unfold t; linarith
  have ml := mass_lower step ht ht' (reps T)
  rw [ZMod.card] at ml
  have htot := mul_le_mul_of_nonneg_right hsum (mass_pos step ht ht' (reps T)).le
  rw [Finset.sum_mul] at htot
  have hm := Finset.sum_le_sum (s := Finset.univ.erase (0 : ZMod n)) fun k hk =>
    failure_mass he het hc (hJ k (Finset.mem_erase.mp hk).1) (hw k (Finset.mem_erase.mp hk).1)
  have hi := (cover_mass hns t).trans (add_le_add le_rfl (hm.trans htot))
  refine ml.trans ?_
  linarith only [hi]

end Twist.RootGap
