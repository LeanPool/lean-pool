/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileIFTChart
import Mathlib.Tactic.Ring

/-! # Differentiated native two-score matching along the fixed spring -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Once the true root columns are (A) and (U+sA), the native
score-matching chart necessarily has first coordinate slope (-s),
spring slope zero, and quartic slope one. The full matched root has
first slope exactly (U). This does not invoke an optimum or any
second-order nondegeneracy. -/
theorem nativeRegularProfile_first_shear {f : NativeGraphParams → F} {g : ℝ → F}
    {χ : ℝ → NativeGraphParams} {k s : ℝ} {z : NativeGraphParams}
    {D : NativeGraphParams →L[ℝ] F} {A U : F}
    (hf : HasFDerivAt f D (χ 0)) (hχ : HasDerivAt χ z 0) (hg : HasDerivAt g U 0)
    (hA : D (nativeGraphBasis 0) = A)
    (hU : D (nativeGraphBasis 2) = U + s • A)
    (hRank : ∀ a b : ℝ, a • A+b • U = 0 → a = 0 ∧ b = 0)
    (hMatch : ∀ᶠ t in 𝓝 (0:ℝ), (χ t).2.1 = k ∧
      nativeRegularReadout A U (f (χ t)) = nativeRegularReadout A U (g t)) :
    z = (-s,0,1) ∧ HasDerivAt (fun t ↦ f (χ t)) U 0 := by
  let R := nativeRegularReadout A U
  let kcoord := (nativeGraphCoord 1 : NativeGraphParams →L[ℝ] ℝ)
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), kcoord (χ t) = k := hMatch.mono (fun _ h ↦ h.1)
  have hdk := kcoord.hasFDerivAt.comp_hasDerivAt 0 hχ
  have hConst : HasDerivAt (fun t ↦ kcoord (χ t)) 0 0 :=
    (hasDerivAt_const 0 k).congr_of_eventuallyEq hc
  have hk : nativeGraphCoord 1 z = 0 := hdk.unique hConst
  have hRoot : HasDerivAt (fun t ↦ f (χ t)) (D z) 0 := hf.comp_hasDerivAt 0 hχ
  have hOld := R.hasFDerivAt.comp_hasDerivAt 0 hRoot
  have hNew := R.hasFDerivAt.comp_hasDerivAt 0 hg
  have hm : (fun t ↦ R (f (χ t))) =ᶠ[𝓝 (0:ℝ)] (fun t ↦ R (g t)) := hMatch.mono (fun _ h ↦ h.2)
  have hR : R (D z) = R U := (hOld.congr_of_eventuallyEq hm.symm).unique hNew
  have hDiff : R (D z-U) = 0 := by rw [map_sub,hR,sub_self]
  have hX : ⟪A,D z-U⟫_ℝ = 0 := by
    have h : ⟪(2:ℝ) • A,D z-U⟫_ℝ = 0 := congrArg Prod.fst hDiff
    rw [real_inner_smul_left,mul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  have hY : ⟪U,D z-U⟫_ℝ = 0 := by
    have h : ⟪(2:ℝ) • U,D z-U⟫_ℝ = 0 := congrArg Prod.snd hDiff
    rw [real_inner_smul_left,mul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  have hvD : D z = nativeGraphCoord 0 z • A+nativeGraphCoord 2 z • (U+s • A) := by
    conv_lhs => rw [← nativeGraphBasis_expansion z]
    rw [map_sum,Fin.sum_univ_three]
    simp only [map_smul,hA,hU,hk,zero_smul,map_zero,add_zero]
  have hcombo : D z-U =
      (nativeGraphCoord 0 z+s*nativeGraphCoord 2 z) • A +
        (nativeGraphCoord 2 z-1) • U := by
    rw [hvD,smul_add,smul_smul,add_smul,sub_smul,one_smul,mul_comm s]
    abel
  have hnorm : ⟪D z-U,D z-U⟫_ℝ = 0 := by
    conv_lhs => lhs; rw [hcombo]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hX,hY,mul_zero,mul_zero,add_zero]
  have hD : D z-U = 0 := by simpa only [inner_self_eq_zero] using hnorm
  have hc' := hRank _ _ (hcombo.symm.trans hD)
  have hu : nativeGraphCoord 2 z = 1 := sub_eq_zero.mp hc'.2
  have ha : nativeGraphCoord 0 z = -s := by
    have hs := hc'.1
    rw [hu,mul_one] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hz : z = (-s,0,1) := by
    exact Prod.ext ha (Prod.ext hk hu)
  exact ⟨hz, (sub_eq_zero.mp hD) ▸ hRoot⟩

end C173.Call47
