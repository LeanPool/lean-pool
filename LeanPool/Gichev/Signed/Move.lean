/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Dimension
public import Mathlib.Topology.Instances.Matrix

/-! # Continuous motion of a linear quotient

The reference subspace is the range of an injection U. Replacing U
by U + t V is implemented by a linear endomorphism equal to the identity
at zero. Use its adjugate so the moving quotient map is defined and
continuous even at distant singular parameter values. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open Filter Topology Matrix Module

variable {A W B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
theorem move_range (U V : A →ₗ[ℝ] W) (hu : Function.Injective U)
    (L : W →ₗ[ℝ] B) (hl : ∀ w, L w = 0 ↔ w ∈ U.range) :
    ∃ R : ℝ → W →ₗ[ℝ] B, (∀ w, Continuous fun t => R t w) ∧ R 0 = L ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w, R t w = 0 ↔ w ∈ (U + t • V).range := by
  classical
  obtain ⟨P, hP⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let e := (Module.finBasis ℝ W).equivFun
  let F := (e.toLinearMap.comp (V.comp P)).comp e.symm.toLinearMap
  let D (t : ℝ) := 1 + t • F.toMatrix'
  let r := L.comp e.symm.toLinearMap
  let R (t : ℝ) := (r.comp (D t).adjugate.toLin').comp e.toLinearMap
  have hc : Continuous D := continuous_const.add (continuous_id.smul continuous_const)
  have hz : D 0 = 1 := by simp [D]
  have hm (t : ℝ) (x : A) : e ((U + t • V) x) = (D t).mulVec (e (U x)) := by
    have hx : P (U x) = x := LinearMap.congr_fun hP x
    simp [D, Matrix.add_mulVec, Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec, F, hx]
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), (D t).det ≠ 0 :=
    hc.matrix_det.continuousAt.eventually_ne (by simp [hz])
  refine ⟨R, fun w => r.continuous_of_finiteDimensional.comp
    (hc.matrix_adjugate.matrix_mulVec (continuous_const (y := e w))), ?_, ?_⟩
  · ext1 w
    simp [R, hz, r]
  filter_upwards [hd] with t ht
  intro w
  change L (e.symm ((D t).adjugate.mulVec (e w))) = 0 ↔ _
  rw [hl]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(D t).det⁻¹ • x, ?_⟩
    apply e.injective
    rw [map_smul, map_smul, hm, hx, e.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, inv_smul_smul₀ ht]
  · rintro ⟨x, rfl⟩
    refine ⟨(D t).det • x, ?_⟩
    rw [hm, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      map_smul, map_smul, e.symm_apply_apply]

theorem moving_quotient (U V : A →ₗ[ℝ] W) (hu : Function.Injective U)
    (hd : finrank ℝ (W ⧸ U.range) = finrank ℝ B) :
    ∃ R : ℝ → W →ₗ[ℝ] B, (∀ w, Continuous fun t => R t w) ∧
      Function.Surjective (R 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w, R t w = 0 ↔ w ∈ (U + t • V).range := by
  let e := LinearEquiv.ofFinrankEq _ _ hd
  let L := e.toLinearMap.comp U.range.mkQ
  have hl (w : W) : L w = 0 ↔ w ∈ U.range := by
    change e (Submodule.Quotient.mk w) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
  obtain ⟨R, hc, h₀, hr⟩ := move_range U V hu L hl
  exact ⟨R, hc, by rw [h₀]; exact e.surjective.comp U.range.mkQ_surjective, hr⟩

end ForgetDB.Harmonics.Signed
