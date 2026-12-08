/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualBoostProductLocalChart
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual Boost Product Strict Chart. -/

@[expose] public section
namespace C179Cover

open Filter Set Matrix UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane Topology BigOperators
noncomputable section

private theorem c179_native_real_boost_hasStrictDerivAt :
    HasStrictDerivAt (fun a : ℝ => fun i j : Fin 3 => c179NativeRealBoostPath a i j)
      ((2 : ℝ) • (fun i j : Fin 3 => c179BoostGenerator i j)) 1 := by
  have hSq : HasStrictDerivAt (fun a : ℝ => a ^ 2) 2 1 := by
    convert (hasStrictDerivAt_id (1 : ℝ)).pow 2 using 1
    · rfl
    · norm_num [id]
  have hInvSq : HasStrictDerivAt (fun a : ℝ => (a⁻¹) ^ 2) (-2) 1 := by
    convert (hasStrictDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow 2 using 1
    norm_num
  have hPlus : HasStrictDerivAt (fun a : ℝ => (a ^ 2 + (a⁻¹) ^ 2) / 2) 0 1 := by
    convert (hSq.add hInvSq).div_const (2 : ℝ) using 1
    norm_num
  have hMinus : HasStrictDerivAt (fun a : ℝ => (a ^ 2 - (a⁻¹) ^ 2) / 2) 2 1 := by
    convert (hSq.sub hInvSq).div_const (2 : ℝ) using 1
    norm_num
  have h := ((hPlus.smul_const (fun i j : Fin 3 => c179BoostCornerDiagonal i j)).add_const
    (fun i j : Fin 3 => c179BoostMiddle i j)).add
    (hMinus.smul_const (fun i j : Fin 3 => c179BoostGenerator i j))
  convert h using 1
  · funext a i j
    simp only [c179NativeRealBoostPath, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply]
  · simp only [zero_smul, zero_add]

theorem c179_native_conj_boost_hasStrictDerivAt (p : PGL(2, ℝ)) :
    HasStrictDerivAt (fun a : ℝ => fun i j : Fin 3 => c179NativeConjBoostPath p a i j)
      (fun i j : Fin 3 => c179ActualBoostTangent p i j) 1 := by
  let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 3 → ℝ) :=
    c179TranslatedComparison (LinearMap.id : CoverMatrix →ₗ[ℝ] CoverMatrix) p p⁻¹
  have h := (LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp_hasStrictDerivAt (1 : ℝ)
    c179_native_real_boost_hasStrictDerivAt
  change HasStrictDerivAt (fun a : ℝ => fun i j : Fin 3 => c179NativeConjBoostPath p a i j)
    ((actualDeckMatrix p * ((2 : ℝ) • c179BoostGenerator) * actualDeckMatrix p⁻¹ :
      CoverMatrix) : Fin 3 → Fin 3 → ℝ) 1 at h
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  change HasStrictDerivAt _ (fun i j : Fin 3 => ((2 : ℝ) •
    (actualDeckMatrix p * c179BoostGenerator * actualDeckMatrix p⁻¹) : CoverMatrix) i j) 1
  convert h using 1

private abbrev C179BoostEntries := Fin 3 → Fin 3 → ℝ
private abbrev C179BoostParameters := Fin 3 → ℝ

private def c179EntryMul : C179BoostEntries →L[ℝ] C179BoostEntries →L[ℝ] C179BoostEntries :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := C179BoostEntries)
      (F' := C179BoostEntries)).toLinearMap.comp (LinearMap.mul ℝ CoverMatrix))

private theorem c179_entry_mul_apply (X Y : C179BoostEntries) :
    c179EntryMul X Y = LinearMap.mul ℝ CoverMatrix X Y := by
  with_unfolding_all rfl

theorem c179_actual_three_boost_chart_hasStrictFDerivAt (p : Fin 3 → PGL(2, ℝ)) :
    HasStrictFDerivAt (c179ActualThreeBoostChart p)
      (c179ActualThreeBoostChartDerivative p) (fun _ => 1) := by
  let a₀ : C179BoostParameters := fun _ => 1
  let I : C179BoostEntries := fun i j => (1 : CoverMatrix) i j
  let f (i : Fin 3) (a : C179BoostParameters) : C179BoostEntries :=
    fun j k => c179NativeConjBoostPath (p i) (a i) j k
  let d (i : Fin 3) : C179BoostEntries := fun j k => c179ActualBoostTangent (p i) j k
  let F (i : Fin 3) : C179BoostParameters →L[ℝ] C179BoostEntries :=
    (ContinuousLinearMap.toSpanSingleton ℝ (d i)).comp (ContinuousLinearMap.proj i)
  have hFi (i : Fin 3) : HasStrictFDerivAt (f i) (F i) a₀ := by
    have hf : HasStrictFDerivAt (fun a : ℝ => fun j k : Fin 3 =>
        c179NativeConjBoostPath (p i) a j k) (ContinuousLinearMap.toSpanSingleton ℝ (d i))
        (a₀ i) := (c179_native_conj_boost_hasStrictDerivAt (p i)).hasStrictFDerivAt
    exact hf.comp a₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasStrictFDerivAt)
  have hValue (i : Fin 3) : f i a₀ = I := by
    funext j k
    change c179NativeConjBoostPath (p i) 1 j k = (1 : CoverMatrix) j k
    rw [c179_conj_boost_at_one]
  have hF (i : Fin 3) (a : C179BoostParameters) : F i a = a i • d i := rfl
  let f01 (a : C179BoostParameters) := c179EntryMul (f 0 a) (f 1 a)
  let F01 := c179EntryMul.precompR C179BoostParameters (f 0 a₀) (F 1) +
    c179EntryMul.precompL C179BoostParameters (F 0) (f 1 a₀)
  have h01 : HasStrictFDerivAt f01 F01 a₀ :=
    c179EntryMul.hasStrictFDerivAt_of_bilinear (hFi 0) (hFi 1)
  have hV01 : f01 a₀ = I := by
    change c179EntryMul (f 0 a₀) (f 1 a₀) = I
    rw [hValue, hValue, c179_entry_mul_apply]
    exact one_mul (1 : CoverMatrix)
  have hF01 (a : C179BoostParameters) : F01 a = a 1 • d 1 + a 0 • d 0 := by
    simp only [F01, add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, hValue, hF, c179_entry_mul_apply]
    change LinearMap.mul ℝ CoverMatrix 1 (a 1 • d 1) + LinearMap.mul ℝ CoverMatrix (a 0 • d 0) 1 =
      a 1 • d 1 + a 0 • d 0
    congr 1
    · exact Matrix.one_mul _
    · exact Matrix.mul_one _
  let Fall := c179EntryMul.precompR C179BoostParameters (f01 a₀) (F 2) +
    c179EntryMul.precompL C179BoostParameters F01 (f 2 a₀)
  have hall : HasStrictFDerivAt (fun a => c179EntryMul (f01 a) (f 2 a)) Fall a₀ :=
    c179EntryMul.hasStrictFDerivAt_of_bilinear h01 (hFi 2)
  have hFall (a : C179BoostParameters) : Fall a = a 2 • d 2 + (a 1 • d 1 + a 0 • d 0) := by
    simp only [Fall, add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, hV01, hValue, hF01, c179_entry_mul_apply]
    change LinearMap.mul ℝ CoverMatrix 1 (a 2 • d 2) +
      LinearMap.mul ℝ CoverMatrix (a 1 • d 1 + a 0 • d 0) 1 =
      a 2 • d 2 + (a 1 • d 1 + a 0 • d 0)
    congr 1
    · exact Matrix.one_mul _
    · exact Matrix.mul_one _
  let P : C179BoostEntries →L[ℝ] C179BoostParameters :=
    LinearMap.toContinuousLinearMap c179LorentzChartProjection
  have h := P.hasStrictFDerivAt.comp a₀ hall
  have hD : P.comp Fall = c179ActualThreeBoostChartDerivative p := by
    apply ContinuousLinearMap.ext
    intro a
    change c179LorentzChartProjection (Fall a) = Fintype.linearCombination ℝ
      (fun j : Fin 3 => c179LorentzChartProjection (c179ActualBoostTangent (p j))) a
    rw [hFall, Fintype.linearCombination_apply, Fin.sum_univ_three]
    change c179LorentzChartProjection
      (a 2 • c179ActualBoostTangent (p 2) +
        (a 1 • c179ActualBoostTangent (p 1) + a 0 • c179ActualBoostTangent (p 0))) = _
    simp only [map_add, map_smul]
    ac_rfl
  rw [hD] at h
  exact h

theorem c179_actual_guest_boost_chart_open_image
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (q : PGL(2, ℝ)) :
    ∃ g : Fin 3 → Λ,
      c179ActualThreeBoostChart (fun i => (g i : PGL(2, ℝ)) * q) ''
        {a : Fin 3 → ℝ | ∀ i, 0 < a i} ∈ 𝓝 (0 : Fin 3 → ℝ) := by
  obtain ⟨g, hg⟩ := c179_original_boost_chart_has_surjective_candidate_derivative Λ hD q
  exact ⟨g, c179_native_boost_chart_positive_local_onto _
    (c179_actual_three_boost_chart_hasStrictFDerivAt _) hg⟩

end
end C179Cover
