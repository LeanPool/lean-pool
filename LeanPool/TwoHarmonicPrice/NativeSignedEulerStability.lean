/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedLiftEuler
public import LeanPool.TwoHarmonicPrice.NativeAdaptedGridL2
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Same-driver signed Euler stability on an actual refinement cell
The old left states and the current refined-date states are allowed to
differ. Both physical Euler segments use the identical fresh original
Brownian increment; non-diagonal coefficients and sign are retained. -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- Drift of the signed original lift at a supplied state. Writing this
once keeps the same reversible drift in both sign choices. -/
def nativeLiftSignedDrift {d : Type*} (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ)
    (x : d → ℝ) (i : d) : ℝ :=
  β x i + sign.value * v x i

/-- Recenter the update at the current fine-grid state U while evaluating
both coefficients at that same Euler segment's own earlier left state. -/
def nativeSignedLiftEulerRecenter {d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (U left : d → ℝ) (h : ℝ) (dW : m → ℝ)
    (i : d) : ℝ :=
  U i + h * nativeLiftSignedDrift sign β v left i + Real.sqrt 2 * ∑ j, σ left i j * dW j

/-- Exact readback from the already constructed physical signed Euler
segment at any two dates in that same segment. No new simulator or
independent error is introduced by placing the old segment on a fine grid. -/
theorem native_signed_euler_segment_recenter {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (k : ℕ) (s t : ℝ) (ω : Ω) :
    nativeSignedLiftEulerSegment sign β v σ T W Y k t ω =
      nativeSignedLiftEulerRecenter sign β v σ
        (nativeSignedLiftEulerSegment sign β v σ T W Y k s ω)
        (nativeSignedLiftEulerNode sign β v σ T W Y k ω) (t - s)
        (fun j => W t ω j - W s ω j) := by
  funext i
  simp only [nativeSignedLiftEulerSegment, nativeSignedLiftEulerStep,
    nativeSignedLiftEulerRecenter, nativeLiftSignedDrift]
  simp only [mul_sub, sum_sub_distrib]
  ring

private theorem cell_young (x y h : ℝ) (hp : 0 ≤ h) :
    (x + h * y) ^ 2 ≤ (1 + h) * (x ^ 2 + h * y ^ 2) := by
  nlinarith only [mul_nonneg hp (sq_nonneg (x - y))]

private theorem shifted_driver_cell_square {Ω m : Type*} [M : MeasurableSpace Ω] [Fintype m]
    (P : Measure Ω) [IsFiniteMeasure P] (F : MeasurableSpace Ω) (sub : F ≤ M)
    (A dW : m → Ω → ℝ) (Z : Ω → ℝ) (K h : ℝ) (Kp : 0 ≤ K)
    (Am : ∀ j, @Measurable Ω ℝ F _ (A j)) (Zm : @Measurable Ω ℝ F _ Z)
    (Zi : Integrable (fun ω => (Z ω) ^ 2) P) (Ac : ∀ j ω, ‖A j ω‖ ≤ K)
    (dm : ∀ j, @Measurable Ω ℝ M _ (dW j))
    (fresh : Indep F ((inferInstance : MeasurableSpace (m → ℝ)).comap (fun ω j => dW j ω)) P)
    (axes : iIndepFun dW P) (di : ∀ j, Integrable (dW j) P) (dz : ∀ j, (∫ ω, dW j ω ∂P) = 0)
    (ds : ∀ j, Integrable (fun ω => (dW j ω) ^ 2) P) (dv : ∀ j, (∫ ω, (dW j ω) ^ 2 ∂P) = h) :
    Integrable (fun ω => (Z ω + Real.sqrt 2 * nativeAdaptedCell A dW ω) ^ 2) P ∧
      (∫ ω, (Z ω + Real.sqrt 2 * nativeAdaptedCell A dW ω) ^ 2 ∂P) =
        (∫ ω, (Z ω) ^ 2 ∂P) + 2 * h * (∫ ω, ∑ j, (A j ω) ^ 2 ∂P) := by
  classical
  let : MeasurableSpace Ω := M
  let Q := nativeAdaptedCell A dW
  have Z1 : Integrable Z P :=
    (((memLp_two_iff_integrable_sq (Zm.mono sub le_rfl).aestronglyMeasurable).2 Zi).integrable
      (by norm_num))
  have test := native_adapted_cell_test_zero P F sub A dW Z K Am Zm Z1 Ac dm fresh di dz
  have pay := native_adapted_cell_square P F sub A dW K h Kp Am Ac dm fresh axes di dz ds dv
  have R : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  let cross (ω : Ω) := (2 * Real.sqrt 2) * (Z ω * Q ω)
  let qsq (ω : Ω) := 2 * (Q ω) ^ 2
  let zsq (ω : Ω) := (Z ω) ^ 2
  have ci : Integrable cross P := test.1.const_mul _
  have qi : Integrable qsq P := pay.1.const_mul _
  have eq : (fun ω => (Z ω + Real.sqrt 2 * Q ω) ^ 2) = fun ω => zsq ω + cross ω + qsq ω := by
    funext ω
    dsimp only [zsq, cross, qsq]
    calc
      _ = (Z ω) ^ 2 + (2 * Real.sqrt 2) * (Z ω * Q ω) + (Real.sqrt 2) ^ 2 * (Q ω) ^ 2 := by
        ring
      _ = _ := by rw [R]
  change
    Integrable (fun ω => (Z ω + Real.sqrt 2 * Q ω) ^ 2) P ∧
      (∫ ω, (Z ω + Real.sqrt 2 * Q ω) ^ 2 ∂P) = _
  rw [eq]
  refine ⟨(Zi.add ci).add qi, ?_⟩
  have e1 : (∫ ω, zsq ω + cross ω + qsq ω ∂P) = (∫ ω, zsq ω + cross ω ∂P) + (∫ ω, qsq ω ∂P) :=
    integral_add (Zi.add ci) qi
  have e2 : (∫ ω, zsq ω + cross ω ∂P) = (∫ ω, zsq ω ∂P) + (∫ ω, cross ω ∂P) :=
    integral_add Zi ci
  have ec : (∫ ω, cross ω ∂P) = 0 := by
    unfold cross
    rw [integral_const_mul, test.2, mul_zero]
  have eq' : (∫ ω, qsq ω ∂P) = 2 * h * (∫ ω, ∑ j, (A j ω) ^ 2 ∂P) := by
    unfold qsq
    change (∫ ω, 2 * (nativeAdaptedCell A dW ω) ^ 2 ∂P) = _
    rw [integral_const_mul, pay.2, mul_assoc]
  rw [e1, e2, ec, eq', add_zero]

/-- On the actual common fine cell two old signed Euler segments pay the
difference of their complete rectangular mobility factors, with the
physical factor two and exact fine duration h. Both current-date and
own-old-left state differences are preserved in this bound. -/
theorem native_same_driver_signed_euler_recenter_stability {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m] (P : Measure Ω)
    [IsFiniteMeasure P] (F : MeasurableSpace Ω) (sub : F ≤ M) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (x y xL yL : Ω → d → ℝ) (dW : m → Ω → ℝ)
    (h C Lb Ls : ℝ) (hp : 0 ≤ h) (Cp : 0 ≤ C) (xm : @Measurable Ω (d → ℝ) F _ x)
    (ym : @Measurable Ω (d → ℝ) F _ y) (xlm : @Measurable Ω (d → ℝ) F _ xL)
    (ylm : @Measurable Ω (d → ℝ) F _ yL)
    (bm : ∀ i, Measurable (fun z => nativeLiftSignedDrift sign β v z i))
    (sm : ∀ i j, Measurable (fun z => σ z i j)) (sb : ∀ z i j, ‖σ z i j‖ ≤ C)
    (bLip :
      ∀ p q,
        (∑ i, (nativeLiftSignedDrift sign β v p i - nativeLiftSignedDrift sign β v q i) ^ 2) ≤
          Lb ^ 2 * ∑ i, (p i - q i) ^ 2)
    (sLip : ∀ p q, (∑ i, ∑ j, (σ p i j - σ q i j) ^ 2) ≤ Ls ^ 2 * ∑ i, (p i - q i) ^ 2)
    (xi : Integrable (fun ω => ∑ i, (x ω i - y ω i) ^ 2) P)
    (li : Integrable (fun ω => ∑ i, (xL ω i - yL ω i) ^ 2) P)
    (dm : ∀ j, @Measurable Ω ℝ M _ (dW j))
    (fresh : Indep F ((inferInstance : MeasurableSpace (m → ℝ)).comap (fun ω j => dW j ω)) P)
    (axes : iIndepFun dW P) (di : ∀ j, Integrable (dW j) P) (dz : ∀ j, (∫ ω, dW j ω ∂P) = 0)
    (ds : ∀ j, Integrable (fun ω => (dW j ω) ^ 2) P) (dv : ∀ j, (∫ ω, (dW j ω) ^ 2 ∂P) = h) :
    let x' ω := nativeSignedLiftEulerRecenter sign β v σ (x ω) (xL ω) h (fun j => dW j ω)
    let y' ω := nativeSignedLiftEulerRecenter sign β v σ (y ω) (yL ω) h (fun j => dW j ω)
    Integrable (fun ω => ∑ i, (x' ω i - y' ω i) ^ 2) P ∧
      (∫ ω, ∑ i, (x' ω i - y' ω i) ^ 2 ∂P) ≤
        (1 + h) * (∫ ω, ∑ i, (x ω i - y ω i) ^ 2 ∂P) +
          h * ((1 + h) * Lb ^ 2 + 2 * Ls ^ 2) * (∫ ω, ∑ i, (xL ω i - yL ω i) ^ 2 ∂P) := by
  classical
  let : MeasurableSpace Ω := M
  let X (ω : Ω) := ∑ i, (x ω i - y ω i) ^ 2
  let L (ω : Ω) := ∑ i, (xL ω i - yL ω i) ^ 2
  let a (i j) (ω : Ω) := σ (xL ω) i j - σ (yL ω) i j
  let b (i) (ω : Ω) :=
    nativeLiftSignedDrift sign β v (xL ω) i - nativeLiftSignedDrift sign β v (yL ω) i
  let z (i) (ω : Ω) := x ω i - y ω i + h * b i ω
  let Q i ω := z i ω + Real.sqrt 2 * nativeAdaptedCell (a i) dW ω
  have dx (i : d) (ω : Ω) : (x ω i - y ω i) ^ 2 ≤ X ω :=
    single_le_sum (fun j _ => sq_nonneg (x ω j - y ω j)) (mem_univ i)
  have db (i : d) (ω : Ω) : (b i ω) ^ 2 ≤ Lb ^ 2 * L ω :=
    (single_le_sum (fun j _ => sq_nonneg (b j ω)) (mem_univ i)).trans (bLip (xL ω) (yL ω))
  have zm (i : d) : @Measurable Ω ℝ F _ (z i) :=
    (((measurable_pi_apply i).comp xm).sub ((measurable_pi_apply i).comp ym)).add
      (measurable_const.mul (((bm i).comp xlm).sub ((bm i).comp ylm)))
  have negh : 0 ≤ 1 + h := by positivity
  have zi (i : d) : Integrable (fun ω => (z i ω) ^ 2) P := by
    refine
      ((xi.add (li.const_mul (h * Lb ^ 2))).const_mul (1 + h)).mono'
        (((zm i).mono sub le_rfl).pow_const 2).aestronglyMeasurable ?_
    exact
      Filter.Eventually.of_forall fun ω => by
        change ‖(z i ω) ^ 2‖ ≤ (1 + h) * (X ω + (h * Lb ^ 2) * L ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact
          (cell_young (x ω i - y ω i) (b i ω) h hp).trans
            (mul_le_mul_of_nonneg_left
              (by
                rw [mul_assoc]
                exact add_le_add (dx i ω) (mul_le_mul_of_nonneg_left (db i ω) hp))
              negh)
  have am (i : d) (j : m) : @Measurable Ω ℝ F _ (a i j) :=
    ((sm i j).comp xlm).sub ((sm i j).comp ylm)
  have ac (i : d) (j : m) (ω : Ω) : ‖a i j ω‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (sb _ _ _) (sb _ _ _))
  have cell (i : d) :=
    shifted_driver_cell_square P F sub (a i) dW (z i) (C + C) h (add_nonneg Cp Cp) (am i)
      (zm i) (zi i) (ac i) dm fresh axes di dz ds dv
  have si (i : d) : Integrable (fun ω => ∑ j, (a i j ω) ^ 2) P := by
    apply integrable_finsetSum
    intro j _
    refine
      (integrable_const ((C + C) ^ 2)).mono'
        (((am i j).mono sub le_rfl).pow_const 2).aestronglyMeasurable ?_
    exact
      Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have q := ac i j ω
        rw [Real.norm_eq_abs] at q
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (add_nonneg Cp Cp)).mpr q
  have expanded (ω : Ω) (i : d) :
    nativeSignedLiftEulerRecenter sign β v σ (x ω) (xL ω) h (fun j => dW j ω) i -
        nativeSignedLiftEulerRecenter sign β v σ (y ω) (yL ω) h (fun j => dW j ω) i =
      Q i ω := by
    simp only [nativeSignedLiftEulerRecenter, nativeAdaptedCell, Q, z, b, a, sub_mul,
      sum_sub_distrib]
    ring
  simp_rw [expanded]
  refine ⟨integrable_finsetSum _ (fun i _ => (cell i).1), ?_⟩
  have eval :
    (∫ ω, ∑ i, (Q i ω) ^ 2 ∂P) =
      (∫ ω, ∑ i, (z i ω) ^ 2 ∂P) + 2 * h * (∫ ω, ∑ i, ∑ j, (a i j ω) ^ 2 ∂P) := by
    rw [integral_finsetSum _ (fun i _ => (cell i).1), integral_finsetSum _ (fun i _ => zi i),
      integral_finsetSum _ (fun i _ => si i), mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (cell i).2
  rw [eval]
  have bu (ω : Ω) : (∑ i, (z i ω) ^ 2) ≤ (1 + h) * (X ω + (h * Lb ^ 2) * L ω) := by
    calc
      _ ≤ ∑ i, (1 + h) * ((x ω i - y ω i) ^ 2 + h * (b i ω) ^ 2) :=
        sum_le_sum fun i _ => cell_young _ _ _ hp
      _ = (1 + h) * ∑ i, ((x ω i - y ω i) ^ 2 + h * (b i ω) ^ 2) := (mul_sum _ _ _).symm
      _ = (1 + h) * (X ω + h * ∑ i, (b i ω) ^ 2) := by rw [sum_add_distrib, ← mul_sum]
      _ ≤ _ := by
        rw [mul_assoc h]
        exact
          mul_le_mul_of_nonneg_left
            (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (bLip (xL ω) (yL ω)) hp)) negh
  have bi :=
    integral_mono (integrable_finsetSum _ (fun i _ => zi i))
      ((xi.add (li.const_mul (h * Lb ^ 2))).const_mul (1 + h)) bu
  have ai :=
    integral_mono (integrable_finsetSum _ (fun i _ => si i)) (li.const_mul (Ls ^ 2))
      (fun ω => sLip (xL ω) (yL ω))
  have E :
    (∫ ω, (1 + h) * (X ω + (h * Lb ^ 2) * L ω) ∂P) =
      (1 + h) * ((∫ ω, X ω ∂P) + (h * Lb ^ 2) * (∫ ω, L ω ∂P)) := by
    rw [integral_const_mul, integral_add xi (li.const_mul (h * Lb ^ 2)), integral_const_mul]
  have E' : (∫ ω, Ls ^ 2 * L ω ∂P) = Ls ^ 2 * (∫ ω, L ω ∂P) := integral_const_mul _ _
  change (∫ ω, ∑ i, (z i ω) ^ 2 ∂P) ≤ (∫ ω, (1 + h) * (X ω + (h * Lb ^ 2) * L ω) ∂P) at bi
  change (∫ ω, ∑ i, ∑ j, (a i j ω) ^ 2 ∂P) ≤ (∫ ω, Ls ^ 2 * L ω ∂P) at ai
  rw [E] at bi
  rw [E'] at ai
  change _ ≤ (1 + h) * (∫ ω, X ω ∂P) + h * ((1 + h) * Lb ^ 2 + 2 * Ls ^ 2) * (∫ ω, L ω ∂P)
  exact (add_le_add bi (mul_le_mul_of_nonneg_left ai (by positivity))).trans_eq (by ring)

end C201.AppendixB.Path
