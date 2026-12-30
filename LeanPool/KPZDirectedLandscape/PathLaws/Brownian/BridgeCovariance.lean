/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgePath
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! The Gaussian finite-dimensional laws of the affine Brownian bridge. -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem hasGaussianLaw_add_const {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {X : Ω → E} (hX : HasGaussianLaw X P) (c : E) :
    HasGaussianLaw (fun ω => X ω + c) P := by
  have hm : Measurable (fun z : E => z + c) := by fun_prop
  refine ⟨hm.comp_aemeasurable hX.aemeasurable, ?_⟩
  change IsGaussian (P.map ((fun z : E => z + c) ∘ X))
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX.aemeasurable]
  have := hX.isGaussian_map
  infer_instance

/-- Finite Brownian evaluations remain jointly Gaussian after coordinatewise
scaling and translation, as used for the bridge in `lem:BBest`. -/
theorem hasGaussianLaw_preBrownian_affine_eval {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hBM : IsPreBrownianReal B P)
    (τ : ι → ℝ≥0) (a m : ι → ℝ) :
    HasGaussianLaw (fun w i => a i * B (τ i) w + m i) P := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let I := Finset.univ.image τ
  let A : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      a i • ContinuousLinearMap.proj ⟨τ i, Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩
  exact hasGaussianLaw_add_const ((hBM.isGaussianProcess.hasGaussianLaw I).map_fun A) m


/-- The affine bridge in `lem:BBest` has jointly Gaussian evaluations with the
endpoint interpolant as mean and the Brownian bridge covariance. The time list
may include the endpoints or repeated times. -/
theorem hasGaussianLaw_brownianBridgePath_eval
    {ι : Type*} [Finite ι] {s t : ℝ} (h : s < t) (y x : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) (hBM : IsPreBrownianReal (fun u w => w u) P)
    (τ : ι → Set.Icc s t) :
    let X := fun (w : C(ℝ≥0, ℝ)) (i : ι) => brownianBridgePath h y x w (τ i)
    HasGaussianLaw X P ∧
      (∀ i, MemLp (fun w => X w i) 2 P ∧
        (∫ w, X w i ∂P) = y + ((τ i).val - s) / (t - s) * (x - y)) ∧
      ∀ i j, cov[fun w => X w i, fun w => X w j; P] =
        min ((τ i).val - s) ((τ j).val - s) - ((τ i).val - s) * ((τ j).val - s) / (t - s) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  dsimp only
  let L : ℝ≥0 := ⟨t - s, sub_nonneg.mpr h.le⟩
  let r (i : ι) : ℝ≥0 := ⟨(τ i).val - s, sub_nonneg.mpr (τ i).property.1⟩
  let a (i : ι) : ℝ := (r i : ℝ) / L
  let I := insert L (Finset.univ.image r)
  let proj (v : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj v
  let A : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      proj ⟨r i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ i))⟩ -
        a i • proj ⟨L, Finset.mem_insert_self _ _⟩
  let m (i : ι) : ℝ := y + a i * (x - y)
  -- Take the joint Brownian evaluations including the terminal time, then apply the affine map.
  have hGaussian : HasGaussianLaw
      (fun (w : C(ℝ≥0, ℝ)) i => brownianBridgePath h y x w (τ i)) P := by
    have hLevels := hBM.isGaussianProcess.hasGaussianLaw I
    convert hasGaussianLaw_add_const (hLevels.map_fun A) m using 1
    funext w i
    change w (r i) - a i * w L + y + a i * (x - y) =
      w (r i) - a i * w L + (y + a i * (x - y))
    ring
  have hLp (u : ℝ≥0) := (hBM.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hResidual (i : ι) : MemLp (fun w : C(ℝ≥0, ℝ) => w (r i) - a i * w L) 2 P :=
    (hLp (r i)).sub ((hLp L).const_mul (a i))
  have hLe (i : ι) : r i ≤ L := sub_le_sub_right (τ i).property.2 s
  have := hGaussian.isProbabilityMeasure
  refine ⟨hGaussian, fun i => ⟨(hGaussian.eval i).memLp_two, ?_⟩, fun i j => ?_⟩
  · -- The two Brownian evaluations are centered, leaving only the interpolant.
    change (∫ w, w (r i) - a i * w L + y + a i * (x - y) ∂P) = m i
    simp_rw [add_assoc]
    rw [integral_add ((hResidual i).integrable (by simp)) (integrable_const _),
      integral_sub (hBM.integrable_eval _) ((hBM.integrable_eval _).const_mul _),
      integral_const_mul, hBM.integral_eval, hBM.integral_eval]
    simp [m]
  · -- Expand the covariance of the residuals and use the Brownian kernel `min`.
    change cov[fun w => w (r i) - a i * w L + y + a i * (x - y),
        fun w => w (r j) - a j * w L + y + a j * (x - y); P] =
      min (r i : ℝ) (r j : ℝ) - (r i : ℝ) * (r j : ℝ) / L
    rw [covariance_add_const_left, covariance_add_const_left, covariance_add_const_right,
      covariance_add_const_right, covariance_fun_sub_fun_sub]
    · rw [covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_right,
        covariance_const_mul_left]
      simp only [hBM.covariance_fun_eval, min_eq_left (hLe i), min_eq_right (hLe j),
        min_self]
      have hL : (L : ℝ) ≠ 0 := (sub_pos.mpr h).ne'
      rw [NNReal.coe_min]
      dsimp only [a]
      field_simp
      ring
    · exact hLp (r i)
    · exact (hLp L).const_mul _
    · exact hLp (r j)
    · exact (hLp L).const_mul _
    · exact (hResidual j).integrable (by simp)
    · exact ((hResidual j).integrable (by simp)).add (integrable_const _)
    · exact (hResidual i).integrable (by simp)
    · exact ((hResidual i).integrable (by simp)).add (integrable_const _)

end PathLaws

end
