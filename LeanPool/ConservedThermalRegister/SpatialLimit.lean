/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.IntegerOriginBound

/-! # Spatial Limit -/

@[expose] public section

namespace C200.Physical
open Finset U3 Filter
open scoped ENNReal Topology
noncomputable section

/--
In a binary fiber, conditional bit entropy cannot exceed its total mass (one bit per atom). -/
theorem fiber_ceiling (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : binaryFiber x y ≤ x + y :=
  by
  have sym (u v : ℝ) : binaryFiber u v = binaryFiber v u := by
    unfold binaryFiber
    rw [add_comm u v, add_comm (bitTerm u)]
  have two : bitTerm 2 = -2 := by
    unfold bitTerm Real.negMulLog
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have one : binaryFiber 1 1 = 2 := by
    norm_num [binaryFiber, show bitTerm 1 = 0 by simp [bitTerm], two]
  have diag : binaryFiber (x + y) (x + y) = (x + y) * 2 := by
    simpa [one] using binaryFiber_scale (x + y) 1 1
  have h := binaryFiber_superadditive x y y x hx hy hy hx
  rw [sym y x, add_comm y x, diag] at h; linarith

/-- Conditional entropy of the lift after the full charge is seen, expressed on the
original native group using its half-period involution. -/
def halfEquivocation (d : ℕ) (p : G (d + 1) → ℝ) :=
  (∑ x, binaryFiber (p x) (p (x + ((2 : ℤ) ^ d : ℤ)))) / 2

/-- Each two-point entropy fiber occurs twice in the half-shift expression. -/
theorem equivocation_eq (d : ℕ) (p : G (d + 1) → ℝ) :
    halfEquivocation d p = Hfin p - Hfin (pushLaw p (nativeDrop d)) := by
  classical
  rw [dropEntropySplit, add_sub_cancel_left]
  unfold halfEquivocation
  rw [← (dyadicPair d).sum_comp, Fintype.sum_prod_type]
  have point (a : G d) :
    (∑ b : Bool,
        binaryFiber (p (dyadicPair d (a, b))) (p (dyadicPair d (a, b) + ((2 : ℤ) ^ d : ℤ)))) =
      2 * binaryFiber (p (dyadicPair d (a, false))) (p (dyadicPair d (a, true))) :=
    by
    have h := dyadicPair_shift d a
    have back : dyadicPair d (a, true) + ((2 : ℤ) ^ d : ℤ) = dyadicPair d (a, false) := by
      rw [h, add_assoc, native_half_twice, add_zero]
    rw [Fintype.sum_bool, back, ← h]; unfold binaryFiber
    rw [add_comm (p (dyadicPair d (a, true))) (p (dyadicPair d (a, false)))]; ring
  simp_rw [point]
  rw [← mul_sum]; ring

/-- A finite mixture of pairs has at least its summed binary fiber entropy. -/
theorem mix_fiber {I : Type*} (s : Finset I) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, binaryFiber (a i) (b i) ≤ binaryFiber (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
    induction s using Finset.induction_on with
  | empty => simp [binaryFiber, bitTerm]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    have h :=
      binaryFiber_superadditive (a i) (b i) (∑ j ∈ s, a j) (∑ j ∈ s, b j) (ha i) (hb i)
        (sum_nonneg (fun j _ => ha j)) (sum_nonneg (fun j _ => hb j))
    exact le_trans (add_le_add le_rfl ih) h

/-- Independent append-and-convolve cannot reduce two-lift equivocation.
The kernel can be any probability; in particular, the last rotor can have infinite original support.
-/
theorem append_fiber {Z H : Type*} [Fintype Z] [Fintype H] [AddCommGroup Z] [AddCommGroup H]
    (ι : Z →+ H) (p : Z → ℝ) (r : H → ℝ) (t : Z) (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (rn : ∑ x, r x = 1) :
    (∑ g, binaryFiber (p g) (p (g + t))) ≤
      ∑ y, binaryFiber (appendLaw ι p r y) (appendLaw ι p r (y + ι t)) :=
  by
  classical
  have shift (y : H) : appendLaw ι p r (y + ι t) = ∑ g, p (g + t) * r (y - ι g) :=
    by
    unfold appendLaw
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun g => p g * r (y + ι t - ι g))]
    apply sum_congr rfl; intro g _
    change p (g + t) * r (y + ι t - ι (g + t)) = _
    rw [map_add, show y + ι t - (ι g + ι t) = y - ι g by abel]
  have point (y : H) :
    (∑ g, r (y - ι g) * binaryFiber (p g) (p (g + t))) ≤
      binaryFiber (appendLaw ι p r y) (appendLaw ι p r (y + ι t)) :=
    by
    rw [shift]; unfold appendLaw
    have h :=
      mix_fiber univ (fun g => r (y - ι g) * p g) (fun g => r (y - ι g) * p (g + t))
        (fun g => mul_nonneg (hr _) (hp _)) (fun g => mul_nonneg (hr _) (hp _))
    simp only [binaryFiber_scale] at h
    simpa only [mul_comm (r _) _] using h
  calc
    _ = ∑ y, ∑ g, r (y - ι g) * binaryFiber (p g) (p (g + t)) :=
      by
      rw [sum_comm]; apply sum_congr rfl; intro g _
      rw [← sum_mul,
        show (∑ y : H, r (y - ι g)) = ∑ y, r y from Equiv.sum_comp (Equiv.subRight (ι g)) r,
        rn, one_mul]
    _ ≤ _ := sum_le_sum (fun y _ => point y)

/-- Conditional entropy of a native lift is at most one bit at any depth. -/
theorem equivocation_le_one (d : ℕ) (p : G (d + 1) → ℝ) (hp : ∀ g, 0 ≤ p g)
    (pn : ∑ g, p g = 1) : halfEquivocation d p ≤ 1 :=
  by
  unfold halfEquivocation
  have h :=
    sum_le_sum (s := univ)
      (fun g _ => fiber_ceiling (p g) (p (g + ((2 : ℤ) ^ d : ℤ))) (hp _) (hp _))
  rw [sum_add_distrib,
    show (∑ g : G (d + 1), p (g + ((2 : ℤ) ^ d : ℤ))) = ∑ g, p g from
      Equiv.sum_comp (Equiv.addRight (((2 : ℤ) ^ d : ℤ) : G (d + 1))) p,
    pn] at h
  linarith

/-- The actual binary conditional entropies increase under each independent site append. -/
theorem equivocation_mono (p : (d : ℕ) → G d → ℝ) (hp : ∀ d g, 0 ≤ p d g)
    (r : (d : ℕ) → G (d + 1) → ℝ) (hr : ∀ d x, 0 ≤ r d x) (rn : ∀ d, ∑ x, r d x = 1)
    (app : ∀ d, p (d + 1) = appendLaw (doubleLift d) (p d) (r d)) :
    Monotone (fun d => halfEquivocation d (p (d + 1))) :=
  by
  apply monotone_nat_of_le_succ; intro d
  unfold halfEquivocation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [app (d + 1), ← doubleLift_half]
  exact append_fiber _ _ _ _ (hp _) (hr _) (rn _)

/-- Spatial capacity in bits per site: the infimum of the true native information
increments. Its equivalence to one minus the asymptotic entropy per site is proved below. -/
def integerCapacity (w : ℤ → ℝ≥0∞) : ℝ :=
  ⨅ d : ℕ, 1 - halfEquivocation d (chargeMass w (d + 1))

/-- The genuine full-integer spatial charge has an entropy rate at all normalized
one-site laws; its value equals one minus the infimum of the native information increments. -/
theorem integer_spatial_limit (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) :
    0 ≤ integerCapacity w ∧
      Tendsto (fun n : ℕ => Hfin (chargeMass w n) / n) atTop (𝓝 (1 - integerCapacity w)) :=
  by
  let p := chargeMass w
  let r := fun (d : ℕ) (y : G (d + 1)) => (siteContribution w d y).toReal
  have hp (d) (x) : 0 ≤ p d x := ENNReal.toReal_nonneg
  have pn (d) : ∑ g, p d g = 1 := toReal_norm _ (integerCharge_norm w hw d)
  have app (n) : p (n + 1) = appendLaw (doubleLift n) (p n) (r n) :=
    by
    funext y; dsimp [p, r, chargeMass, appendLaw]
    rw [integerCharge_append, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · intro g _;
      exact
        ENNReal.mul_ne_top (finite_atom _ (integerCharge_norm w hw n) _)
          (finite_atom _ (site_norm w hw n) _)
  have proj (n) : pushLaw (p (n + 1)) (nativeDrop n) = p n :=
    by
    funext x;
    change pushLaw (fun z => (integerCharge w (n + 1) z).toReal) (nativeDrop n) x = _
    rw [← epush_real _ (integerCharge_norm w hw (n + 1)), integerCharge_drop w hw]; rfl
  let b := fun d => 1 - halfEquivocation d (p (d + 1))
  have bm : Antitone b := by
    intro i j hij
    exact
      sub_le_sub_left
        ((equivocation_mono p hp r (fun _ _ => ENNReal.toReal_nonneg)
            (fun d => toReal_norm _ (site_norm w hw d)) app)
          hij)
        _
  have bp (d) : 0 ≤ b d := sub_nonneg.mpr (equivocation_le_one _ _ (hp _) (pn _))
  have bd : BddBelow (Set.range b) := ⟨0, by rintro x ⟨i, rfl⟩; exact bp i⟩
  refine ⟨le_ciInf bp, ?_⟩
  have L :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, b i) atTop (𝓝 (integerCapacity w)) :=
    (tendsto_atTop_ciInf bm bd).cesaro
  apply ((tendsto_const_nhds (x := (1 : ℝ))).sub L).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have diff (i) : b i = 1 + Hfin (p i) - Hfin (p (i + 1)) := by
    dsimp only [b]
    rw [equivocation_eq, proj]; ring
  simp only [diff, increments_sum (fun i => Hfin (p i)) (entropy_at_zero _ (pn 0))]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  change 1 - (n : ℝ)⁻¹ * ((n : ℝ) - Hfin (p n)) = Hfin (p n) / n
  field_simp; ring

/-- Whole-origin recovery upper half of the sample-complexity law with no
spatial-limit assumption: both the defining entropy rate and uniform discrimination
are proved from the normalized iid integer-rotor law on the original native charges. -/
theorem integer_origin_capacity_bound (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (K d : ℕ) :
    experiment K (chargeMass w d)
        (fun g y => chargeLoss g (originDecoder K d (chargeMass w d) y)) ≤
      d * (Real.sqrt (1 - (integerCapacity w) ^ 2) ^ K / 2) :=
  integer_origin_upper w hw (integer_spatial_limit w hw).1 (integer_spatial_limit w hw).2 K d

end
end C200.Physical
