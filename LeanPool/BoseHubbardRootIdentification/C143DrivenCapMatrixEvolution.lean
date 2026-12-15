/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenCapMatrix
public import LeanPool.BoseHubbardRootIdentification.C143PoolStoneAdapterProbe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Exact finite propagator for the common-space C143 cap

The lifted Schrödinger group on each cap vector equals the normalized finite
matrix exponential at the physical time. -/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace LinearPMap Matrix
open scoped Matrix.Norms.Operator
open AbPhLean.C143Pool

namespace AbPhLean.C143DrivenDomain
open C143OccupationHilbert C143LiteralNumberSectors C143ActualFiniteFock
  C143ActualPermittedAdjointWords

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem stoneGroup_embed {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (B : F →L[ℂ] F) (e : F →ₗᵢ[ℂ] E)
    (hdom : ∀ x, e x ∈ A.domain) (happly : ∀ x, A ⟨e x, hdom x⟩ = e (B x))
    (x : F) (t : ℝ) :
    (StoneAdapter.ofSelfAdjoint hA).group t (e x) =
      e (NormedSpace.exp (t • (Complex.I • B)) x) := by
  let W := StoneAdapter.ofSelfAdjoint hA
  let z (s : ℝ) : F := NormedSpace.exp (s • (Complex.I • B)) x
  let d (s : ℝ) : E := W.group s (e x) - e (z s)
  let xA : A.domain := ⟨e x, hdom x⟩
  have hsym : A.IsFormalAdjoint A := hA.isFormalAdjoint
  have hd (s : ℝ) : ∃ hs : d s ∈ A.domain,
      HasDerivAt d (Complex.I • A ⟨d s, hs⟩) s := by
    have hw := W.group_mem_domain xA s
    have dw := W.hasDerivAt_group xA s
    rw [← W.group_commutes xA s] at dw
    have dz : HasDerivAt z (Complex.I • B (z s)) s := by
      let eval : (F →L[ℂ] F) →L[ℝ] F := (ContinuousLinearMap.apply ℂ F x).restrictScalars ℝ
      have h := eval.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (Complex.I • B) s)
      change HasDerivAt z ((Complex.I • B * NormedSpace.exp (s • (Complex.I • B))) x) s at h
      simpa only [z, mul_apply_eq_comp, smul_apply] using h
    have de := (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s dz
    change HasDerivAt (fun s => e (z s)) (e (Complex.I • B (z s))) s at de
    refine ⟨A.domain.sub_mem hw (hdom (z s)), ?_⟩
    have hD := dw.sub de
    change HasDerivAt d
      (Complex.I • A ⟨W.group s (e x), hw⟩ - e (Complex.I • B (z s))) s at hD
    rw [map_smul, ← happly (z s), ← smul_sub, ← LinearPMap.map_sub] at hD
    exact hD
  have hnorm (s : ℝ) : HasDerivAt (fun r => ⟪d r, d r⟫_ℂ) 0 s := by
    obtain ⟨hs, hs'⟩ := hd s
    convert hs'.inner ℂ hs' using 1
    rw [inner_smul_left, inner_smul_right, (hsym ⟨d s, hs⟩ ⟨d s, hs⟩).symm, Complex.conj_I]
    ring
  have h0 : d 0 = 0 := by
    simp only [d, z, W.group.map_zero_apply, zero_smul, NormedSpace.exp_zero,
      one_apply_eq_self, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hnorm s).differentiableAt)
    (fun s => (hnorm s).deriv) t 0
  rw [h0, inner_zero_left] at hconst
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hconst : d t = 0)

/-- The common-space lifted dynamics restricted to the actual cap are the
exponential of the finite matrix of `H_G + β a† + conj β a`. -/
theorem cappedSettingPropagator_capEmbed (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (β : ℂ) (t : ℝ) (x : CapHilbert V Q) :
    cappedSettingPropagator G J U Q β t (capEmbed Q x) =
      capEmbed Q (Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ)
        (NormedSpace.exp (t • (-Complex.I • physicalCapMatrix Q G J U β))) x) := by
  let T := Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ)
  have hcont : Continuous T :=
    T.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have he (M : Mat V Q) :
      T (t • (-Complex.I • M)) = (-t) • (Complex.I • T M) := by
    have hs (c : ℂ) (A : Mat V Q) : T (c • A) = c • T A :=
      T.toAlgEquiv.toLinearEquiv.map_smul c A
    calc
      T (t • (-Complex.I • M)) = T (((t : ℂ) * (-Complex.I)) • M) := by
        rw [← Complex.coe_smul t, smul_smul]
      _ = ((t : ℂ) * (-Complex.I)) • T M := hs _ _
      _ = (-t) • (Complex.I • T M) := by
        have hscalar : (t : ℂ) * (-Complex.I) = (((-t : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_neg, neg_mul, mul_neg]
        rw [hscalar, ← smul_smul]
        exact Complex.coe_smul (-t : ℝ) (Complex.I • T M)
  change (StoneAdapter.ofSelfAdjoint (cappedHamiltonian_selfAdjoint G J U Q β)).group
      (-t) (capEmbed Q x) =
    capEmbed Q (T (NormedSpace.exp (t • (-Complex.I • physicalCapMatrix Q G J U β))) x)
  have hexp : T (NormedSpace.exp (t • (-Complex.I • physicalCapMatrix Q G J U β))) =
      NormedSpace.exp (T (t • (-Complex.I • physicalCapMatrix Q G J U β))) :=
    NormedSpace.map_exp T hcont _
  rw [hexp, he]
  exact stoneGroup_embed (cappedHamiltonian_selfAdjoint G J U Q β)
    (T (physicalCapMatrix Q G J U β)) (capEmbed Q)
    (fun y => cappedHamiltonian_capEmbed_domain Q G J U β y)
    (cappedHamiltonian_capEmbed Q G J U β) x (-t)

/-- The common-space lifted propagator carries the actual finite cap into itself. -/
theorem cappedSettingPropagator_mem_cap (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (β : ℂ) (t : ℝ) {x : Hilbert V}
    (hx : x ∈ Set.range (totalCap Q)) :
    cappedSettingPropagator G J U Q β t x ∈ Set.range (totalCap Q) := by
  rw [← range_capEmbed] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  rw [cappedSettingPropagator_capEmbed]
  exact Set.mem_range_self _

/-- The three physical constant settings of Appendix B.1. -/
def settingAmplitude (J : ℝ) : Setting → ℂ
  | .k0 => 0
  | .k1 => J
  | .k2 => Complex.I * J

theorem physicalCapMatrix_setting (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (k : Setting) :
    physicalCapMatrix Q G J U (settingAmplitude J k) = (J : ℂ) • settingMatrix Q G J U k := by
  have hJ' : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
  cases k
  · simp only [physicalCapMatrix, settingAmplitude, star_zero, zero_smul, add_zero,
      settingMatrix, smul_smul, mul_inv_cancel₀ hJ', one_smul]
  · simp only [physicalCapMatrix, settingAmplitude, settingMatrix, smul_add, smul_smul,
      mul_inv_cancel₀ hJ', one_smul, Complex.star_def, Complex.conj_ofReal]
    abel
  · have hstar : star (Complex.I * (J : ℂ)) = -((J : ℂ) * Complex.I) := by
      rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
        mul_comm Complex.I]
    simp only [physicalCapMatrix, settingAmplitude, settingMatrix]
    rw [hstar]
    simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hJ', one_smul]
    rw [mul_comm Complex.I (J : ℂ), neg_smul, sub_eq_add_neg]
    abel

/-- The finite exponential is exactly the established normalized setting
matrix exponential with argument J times the physical duration. -/
theorem cappedSettingPropagator_capEmbed_setting (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (k : Setting) (t : ℝ) (x : CapHilbert V Q) :
    cappedSettingPropagator G J U Q (settingAmplitude J k) t (capEmbed Q x) =
      capEmbed Q (Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ)
        (NormedSpace.exp ((J * t) • (-Complex.I • settingMatrix Q G J U k))) x) := by
  rw [cappedSettingPropagator_capEmbed, physicalCapMatrix_setting Q G J U hJ k]
  let K := settingMatrix Q G J U k
  have hscale : t • (-Complex.I • ((J : ℂ) • K)) = (J * t) • (-Complex.I • K) := by
    rw [smul_comm (-Complex.I : ℂ) (J : ℂ), Complex.coe_smul, ← mul_smul, mul_comm t J]
  exact congrArg (fun M : Mat V Q => capEmbed Q (Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ)
    (NormedSpace.exp M) x)) hscale


end AbPhLean.C143DrivenDomain
