/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzmTimingMeasures

/-! Supports the binary-movie formalization, beginning with `timedPair`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped NNReal ENNReal
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
/-- Stationary mixture of forward and reverse exit-time laws conditioned on the same center
state. -/
def timedPair (u v : ℝ) (w y : X → ℝ) : Measure (ℝ×ℝ) :=
  ∑ x : Inside (opp b),ENNReal.ofReal (C.π x) •
    (clockSlice u (fun p => exitD C (opp b) y p x)).prod
    (clockSlice v (fun a => exitD (reversedRival C) (opp b) w a x))
theorem exitD_nn {C : Rival X} {d : X → Bool} {y : X → ℝ} (hy : ∀ x,
    y x ∈ Icc 0 1) (x : Inside d) (t : ℝ) (ht : 0 ≤ t) :
    0≤exitD C d y t x := by rw [exitD_point];exact (success_le_exit _ _ (fun _ e => hy e) _ ht).1
theorem paired_slab {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (w y : X → ℝ)
    (hw : ∀ x, w x ∈ Icc 0 1) (hy : ∀ x, y x ∈ Icc 0 1) :
    timedPair C b u v w y (diagonalStrip u v) = ENNReal.ofReal (slab C b u v w y) := by
  let A := opp b
  let f (x : Inside A) (t : ℝ) := exitD C A y t x
  let g (x : Inside A) (t : ℝ) := exitD (reversedRival C) A w t x
  let H (x : Inside A) (p : ℝ) := f x p * (∫ a in (u - p)..(v - p), g x a)
  have c (x : Inside A) : Continuous (H x) :=
    (exitD_cont C A y x).mul (moving_cont (exitD_cont (reversedRival C) A w x) u v)
  have wgt (x : Inside A) :
    ((clockSlice u (f x)).prod (clockSlice v (g x))) (diagonalStrip u v) =
      ENNReal.ofReal (∫ p in 0..u, H x p) :=
    product_strip hu hv (exitD_cont C A y x) (exitD_cont (reversedRival C) A w x)
      (exitD_nn hy x) (exitD_nn hw x)
  have pos (x : Inside A) : 0 ≤ C.π x * (∫ p in 0..u, H x p) := by
    apply mul_nonneg (C.positive _).le; apply intervalIntegral.integral_nonneg hu; intro p hp
    apply mul_nonneg (exitD_nn hy x p hp.1);
    apply intervalIntegral.integral_nonneg (by linarith); intro t ht
    exact exitD_nn hw x t (by linarith [ht.1, hp.2])
  simp only [timedPair, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  change
    (∑ x : Inside A,
        ENNReal.ofReal (C.π x) *
          ((clockSlice u (f x)).prod (clockSlice v (g x))) (diagonalStrip u v)) =
      _
  simp_rw [wgt, ← ENNReal.ofReal_mul (C.positive _).le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => pos x)]
  congr 1; unfold slab
  have inner (p : ℝ) :
    (∫ a in (u - p)..(v - p), ∑ x : Inside A, C.π x * g x a * f x p) =
      ∑ x : Inside A, C.π x * H x p := by
    rw [intervalIntegral.integral_finsetSum (f := fun (x : Inside A) a =>
        C.π x * g x a * f x p)
        (fun x _ =>
          ((continuous_const.mul (exitD_cont (reversedRival C) A w x)).mul
                continuous_const).intervalIntegrable
            ..)]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, H]
    apply Finset.sum_congr rfl; intro x _; ring
  change _ = ∫ p in 0..u, ∫ a in (u - p)..(v - p), ∑ x : Inside A, C.π x * g x a * f x p
  simp_rw [inner];
  rw [intervalIntegral.integral_finsetSum (f := fun (x : Inside A) p => C.π x * H x p)
      (fun x _ => (continuous_const.mul (c x)).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul]
/-- Named conditional intermediate, independent of the diagonal age+residual cut.
It specifies a complete bivariate first-timing measure, not the directed mass. -/
def matchesHalves (P : Measure Film) (k : ℕ) (u v z L R l r : ℝ) : Prop :=
  filteredTimes P k u v z L R (times l r)=timedPair C b u v (farGate (reversedRival C) b u v z k)
    (visit C b l r (nearGate C b u v z k))
theorem native_window_of_halves (P : Measure Film) (k : ℕ) {u v z L R l r : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (hL : 0 ≤ L) (hR : 0 ≤ R) (hl : 0 ≤ l) (hr : l ≤ r)
    (matchH : matchesHalves C b P k u v z L R l r) :
    (P.map (readWindow id (-L) (L+R))) (windowTest k u v z L R (times l r))=
      ENNReal.ofReal (u*(∫ t in l..r,successDensity (palmPass C b (fun j _ => nearGate
        (reversedRival C) b u v z k j)
        (fun j _ => near_bounds (reversedRival C) b hu hv hz k j)) (fun _ e => nearGate C b u v z k
          e) t)) := by
  rw [measured_halves _ _ _ _ _ _ _ (times_meas
    ..) hL hR,matchH,paired_slab C b hu hv _ _ (far_bounds (reversedRival C) b hu hv hz k)
    (visit_bounds C b hl hr (near_bounds C b hu hv hz k)),slab_native C b hu hv hz k]
end A62U12.Ideal
