/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine transport of the planar line-incidence excess

In the chart `x + m*y = b`, a diagonal stretch `(x,y) ↦ (s*x,S*y)` sends
`(m,b)` to `((s/S)*m,s*b)`. The chart omits the single direction with
normal `(0,1)`. Its Euclidean line density is the derivative of `arctan m`
times the derivative of the unit-normal offset `b / sqrt (1+m^2)`.
Two one-dimensional Haar substitutions give the distortion bound, with no
measurability or finiteness assumptions on the extended lower integrals.
The Crofton identity identifying those integrals with rectifiable length
and the rotational invariance needed to put an arbitrary map in principal
coordinates are separate steps.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OpaqueSets

/-- The inverse-transpose norm of a unit vector in principal coordinates. -/
theorem inverseNormalBound {s S x y : ℝ} (hs : 0 < s) (horder : s ≤ S)
    (hunit : x ^ 2 + y ^ 2 = 1) :
    Real.sqrt ((x / s) ^ 2 + (y / S) ^ 2) ≤ 1 / s := by
  have hS := hs.trans_le horder
  have hrec := one_div_le_one_div_of_le hs horder
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1 / S by positivity) hrec 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    (x / s) ^ 2 + (y / S) ^ 2 = x ^ 2 * (1 / s) ^ 2 + y ^ 2 * (1 / S) ^ 2 := by ring
    _ ≤ x ^ 2 * (1 / s) ^ 2 + y ^ 2 * (1 / s) ^ 2 := by gcongr
    _ = (1 / s) ^ 2 := by rw [← add_mul, hunit, one_mul]

/-- The unit-normal line Jacobian is bounded below by `s²/S`. -/
theorem lineJacobianBound {s S q det : ℝ} (hs : 0 < s) (hS : 0 < S)
    (hq : 0 < q) (hmax : q ≤ 1 / s) (hdet : det = s * S) :
    s ^ 2 / S ≤ 1 / (det * q ^ 3) := by
  subst det
  calc
    s ^ 2 / S = 1 / ((s * S) * (1 / s) ^ 3) := by field_simp [hs.ne', hS.ne']
    _ ≤ 1 / ((s * S) * q ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hmax 3) (by positivity)

/-- Product of the angular derivative and the intercept derivative. -/
theorem slopeWeight_derivatives (m b : ℝ) :
    HasDerivAt Real.arctan (1 / (1 + m ^ 2)) m ∧
    HasDerivAt (fun t : ℝ => t / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) b ∧
    (1 / (1 + m ^ 2)) * (1 / Real.sqrt (1 + m ^ 2)) = slopeWeight m := by
  exact ⟨Real.hasDerivAt_arctan m, (hasDerivAt_id b).div_const _, by simp [slopeWeight,
    div_eq_mul_inv, mul_comm]⟩

private theorem slopeWeight_contract {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (m : ℝ) :
    slopeWeight m ≤ slopeWeight (r * m) := by
  have hs : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr hr1 2
  have hm : (r * m) ^ 2 ≤ m ^ 2 := by
    simpa [mul_pow] using mul_le_mul_of_nonneg_right hs (sq_nonneg m)
  have hb : 1 + (r * m) ^ 2 ≤ 1 + m ^ 2 := by linarith
  apply one_div_le_one_div_of_le (by positivity : 0 < (1 + (r * m) ^ 2) * Real.sqrt (1 +
    (r * m) ^ 2))
  exact mul_le_mul hb (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (by positivity)

private theorem scaleLowerIntegral (g : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    (∫⁻ y : ℝ, g y) = ENNReal.ofReal a * ∫⁻ x : ℝ, g (a * x) := by
  have step (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
      (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
    calc
      _ = ∫⁻ x : ℝ, f x ∂Measure.map (fun y : ℝ => r • y) volume :=
        (lintegral_map_equiv f (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv).symm
      _ = _ := by
        rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure]
        simp [Module.finrank_self, abs_of_pos (inv_pos.mpr hr), smul_eq_mul]
  simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, inv_inv] using
    step (fun y => g (a * y)) a⁻¹ (inv_pos.mpr ha)

/-- Lower bound after pushing any nonnegative line score through a stretch. -/
theorem lineMass_stretch {s S : ℝ} (hs : 0 < s) (horder : s ≤ S)
    (f g : ℝ → ℝ → ℝ≥0∞) (htrans : ∀ m b, g ((s / S) * m) (s * b) = f m b) :
    ENNReal.ofReal (s ^ 2 / S) * lineMass f ≤ lineMass g := by
  let r := s / S
  have hS := hs.trans_le horder
  have hr : 0 < r := div_pos hs hS
  have hr1 : r ≤ 1 := (div_le_one hS).mpr horder
  have hinner (m : ℝ) : (∫⁻ b : ℝ, g (r * m) b) = ENNReal.ofReal s * ∫⁻ b : ℝ, f m b := by
    rw [scaleLowerIntegral (g (r * m)) hs]
    simp only [r, htrans]
  have heq : lineMass g = ENNReal.ofReal r * ENNReal.ofReal s *
      ∫⁻ m : ℝ, ENNReal.ofReal (slopeWeight (r * m)) * ∫⁻ b : ℝ, f m b := by
    calc
      _ = ENNReal.ofReal r * ∫⁻ m : ℝ,
          ENNReal.ofReal (slopeWeight (r * m)) * ∫⁻ b : ℝ, g (r * m) b :=
        scaleLowerIntegral (fun m => ENNReal.ofReal (slopeWeight m) * ∫⁻ b : ℝ, g m b) hr
      _ = ENNReal.ofReal r * ∫⁻ m : ℝ, ENNReal.ofReal s *
          (ENNReal.ofReal (slopeWeight (r * m)) * ∫⁻ b : ℝ, f m b) := by
        apply congrArg (ENNReal.ofReal r * ·)
        exact lintegral_congr (fun m => by rw [hinner]; ac_rfl)
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ac_rfl
  have hc : s ^ 2 / S = r * s := by dsimp [r]; ring
  rw [heq, hc, ENNReal.ofReal_mul hr.le]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  apply lintegral_mono
  intro m
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (slopeWeight_contract hr.le hr1 m))
    bot_le

private theorem stretch_injective {s S : ℝ} (hs : s ≠ 0) (hS : S ≠ 0) :
    Function.Injective (stretchPoint s S) := by
  intro p q h
  exact Prod.ext (mul_left_cancel₀ hs (congrArg Prod.fst h))
    (mul_left_cancel₀ hS (congrArg Prod.snd h))

private theorem stretch_mem_line {s S : ℝ} (hs : s ≠ 0) (hS : S ≠ 0) (p : ℝ × ℝ) (m b : ℝ) :
    stretchPoint s S p ∈ slopeLine ((s / S) * m) (s * b) ↔ p ∈ slopeLine m b := by
  change s * p.1 + ((s / S) * m) * (S * p.2) = s * b ↔ p.1 + m * p.2 = b
  rw [show s * p.1 + ((s / S) * m) * (S * p.2) = s * (p.1 + m * p.2) by field_simp [hS]]
  exact mul_right_inj' hs

private theorem stretch_intersection {s S : ℝ} (hs : s ≠ 0) (hS : S ≠ 0)
    (B : Set (ℝ × ℝ)) (m b : ℝ) :
    (stretchPoint s S '' B) ∩ slopeLine ((s / S) * m) (s * b) =
      stretchPoint s S '' (B ∩ slopeLine m b) := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hline⟩
    exact ⟨q, ⟨hq, (stretch_mem_line hs hS q m b).mp hline⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hline⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (stretch_mem_line hs hS q m b).mpr hline⟩

/-- Concrete affine transport of incidence excess for *any* two planar sets.
No assumption of finite multiplicity, measurability or rectifiability occurs. -/
theorem stretchIncidenceExcess {s S : ℝ} (hs : 0 < s) (horder : s ≤ S) (K B : Set (ℝ × ℝ)) :
    ENNReal.ofReal (s ^ 2 / S) * lineMass (incidenceExcess K B) ≤
      lineMass (incidenceExcess (stretchPoint s S '' K) (stretchPoint s S '' B)) := by
  apply lineMass_stretch hs horder
  intro m b
  classical
  have hS := hs.trans_le horder
  simp only [incidenceExcess, stretch_intersection hs.ne' hS.ne', Set.image_nonempty,
    (stretch_injective hs.ne' hS.ne').encard_image]

/-- Infimum of the line-incidence excess over a given competitor class. -/
noncomputable def bestLineExcess (K : Set (ℝ × ℝ)) (competitors : Set (Set (ℝ × ℝ))) : ℝ≥0∞ :=
  ⨅ B : competitors, lineMass (incidenceExcess K B.val)

/-- Passing the stretch inequality to infima over matched competitor classes.
This works for arbitrary classes, including classes without a minimizer. -/
theorem stretchBestLineExcess {s S : ℝ} (hs : 0 < s) (horder : s ≤ S)
    (K : Set (ℝ × ℝ)) (competitors : Set (Set (ℝ × ℝ))) :
    ENNReal.ofReal (s ^ 2 / S) * bestLineExcess K competitors ≤
      bestLineExcess (stretchPoint s S '' K) ((fun A => stretchPoint s S '' A) '' competitors) := by
  unfold bestLineExcess
  apply le_iInf
  rintro ⟨_, A, hA, rfl⟩
  calc
    _ ≤ ENNReal.ofReal (s ^ 2 / S) * lineMass (incidenceExcess K A) :=
      mul_le_mul_of_nonneg_left
        (iInf_le (fun B : competitors => lineMass (incidenceExcess K B.val)) ⟨A, hA⟩) bot_le
    _ ≤ _ := stretchIncidenceExcess hs horder K A

end OpaqueSets
