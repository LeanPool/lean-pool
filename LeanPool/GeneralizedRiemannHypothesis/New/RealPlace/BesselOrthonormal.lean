/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Bessel.RealMeasures
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.BesselSystem

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! This file: the coordinates of the full function of a Bessel system are orthonormal. -/

@[expose] public section

namespace GRH

open Matrix MeasureTheory Complex Subgroup ComplexConjugate

/-- The coordinates W_i of the full function of a Bessel system are orthonormal in L²(𝐔∖G₁): the
integral of W_i times the conjugate of W_j is δ_ij. -/
lemma BesselSystem.orthonormal {𝔰 b f} (B : BesselSystem 𝔰 b f) i j :
    ∫ y, B.W .full y i * conj (B.W .full y j) ∂besselQuotMeasure = ite (i = j) 1 0 := by
  have measurableAction : MeasurableSMul₂ (↥(besselU : Subgroup 𝔰.G₁)) 𝔰.G₁ :=
    ⟨by
      change Measurable (fun x : ↥(besselU : Subgroup 𝔰.G₁) × 𝔰.G₁ ↦ (x.1 : 𝔰.G₁) * x.2)
      exact (measurable_subtypeVal.comp measurable_fst).mul measurable_snd⟩
  let W : 𝔰.G₁ → EuclideanSpace ℂ B.I := B.W .full
  have hW : IsBesselFunction B.rep W := B.tail.isBesselFunction .full
  have integrable : Integrable W besselQuotMeasure := B.tail.integrable
  have coordinateIntegrable (i j : B.I) :
      Integrable (fun y ↦ W y i * conj (W y j)) besselQuotMeasure := by
    simpa [Pi.mul_def] using (integrable.eval_piLp i).mul_of_top_left
      (hW.memLp_top.eval_piLp j).star
  have translate (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (i j : B.I) :
      ∫ y, W (embedH s * y) i * conj (W (embedH s * y) j) ∂besselQuotMeasure =
        ∫ y, W y i * conj (W y j) ∂besselQuotMeasure := by
    have invariant (u : ↥(besselU : Subgroup 𝔰.G₁)) (y : 𝔰.G₁) :
        W (u • y) i * conj (W (u • y) j) = W y i * conj (W y j) := by
      change W ((u : 𝔰.G₁) * y) i * conj (W ((u : 𝔰.G₁) * y) j) = _
      rw [hW.map_U u u.property y]
      simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
      let z := wave (simpleRootSum (u : 𝔰.G₁))
      have hz : z * conj z = 1 := by simp [z, mul_conj']
      calc
        _ = (z * conj z) * (W y i * conj (W y j)) := by ac_rfl
        _ = _ := by rw [hz, one_mul]
    have continuousW : Continuous W := (B.W .full).continuous
    exact (identDistrib_orbitMeasure_comp
      (H := ↥(besselU : Subgroup 𝔰.G₁)) (H' := ↥(besselU : Subgroup 𝔰.G₁))
      (X := 𝔰.G₁) (Y := 𝔰.G₁) (F := fun y ↦ W y i * conj (W y j))
      (measurePreserving_conj_bessel (μ := 𝔰.besselHaar) mem_besselU
        besselS_le_normalizer_besselU (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem s)))
      (measurePreserving_mul_left _ (embedH s)) (by intros; simp [smul_def, embedH, mul_assoc])
      invariant (by exact Continuous.measurable (by fun_prop))).integral_eq
  let M : Matrix B.I B.I ℂ :=
    Matrix.of fun i j ↦ ∫ y, W y i * conj (W y j) ∂besselQuotMeasure
  have commute (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : Commute M (B.rep s).val := by
    let R : Matrix B.I B.I ℂ := (B.rep s).val
    refine ((commute_unitary_iff_star_right_conjugate (SetLike.coe_mem (B.rep s))).2
      (Matrix.ext fun i j ↦ ?_)).symm
    have expand (y : 𝔰.G₁) :
        W (embedH s * y) i * conj (W (embedH s * y) j) =
          ∑ l, ∑ k, R i k * (W y k * conj (W y l)) * conj (R j l) := by
      simp only [hW.map_H, ofLp_toEuclideanCLM, mulVec_eq_sum, op_smul_eq_smul,
        Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul, map_sum, map_mul,
        mul_comm (conj (W y _)), Finset.mul_sum, Finset.sum_mul, mul_assoc, R]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ac_rfl
    calc (R * M * star R) i j
        = ∑ l, ∑ k, R i k * M k l * conj (R j l) := by
          simp [Matrix.mul_apply, Finset.sum_mul]
      _ = ∫ y, ∑ l, ∑ k, R i k * (W y k * conj (W y l)) * conj (R j l) ∂besselQuotMeasure := by
        simp (disch := fun_prop) only [M, Matrix.of_apply, integral_finsetSum, integral_mul_const,
          integral_const_mul]
      _ = M i j := by simp only [← expand, translate, M, Matrix.of_apply]
  have mass : ∫ y, ‖W y‖ ^ 2 ∂besselQuotMeasure = Fintype.card B.I := by
    have massEnorm := B.tail.lintegral_sq_full_eq
    change ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure = Fintype.card B.I at massEnorm
    rw [lintegral_enorm_sq integrable hW.memLp_top] at massEnorm
    have nonnegative : 0 ≤ ∫ y, ‖W y‖ ^ 2 ∂besselQuotMeasure :=
      integral_nonneg fun y ↦ sq_nonneg ‖W y‖
    simpa only [ENNReal.toReal_ofReal nonnegative, ENNReal.toReal_natCast] using
      congrArg ENNReal.toReal massEnorm
  have traceM : M.trace = (Fintype.card B.I : ℂ) := by
    calc
      M.trace = ∫ y, ∑ k, W y k * conj (W y k) ∂besselQuotMeasure :=
        (integral_finsetSum _ fun k _ ↦ coordinateIntegrable k k).symm
      _ = ((∫ y, ‖W y‖ ^ 2 ∂besselQuotMeasure : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        apply integral_congr_ae
        filter_upwards with y
        simp [mul_conj', PiLp.norm_sq_eq_of_L2]
      _ = _ := by exact_mod_cast mass
  obtain ⟨c, hc⟩ := B.irreducible M commute
  have scalar : c = 1 := by
    have traceScalar : (Matrix.scalar B.I c).trace = (Fintype.card B.I : ℂ) * c := by
      simp [trace, Matrix.scalar]
    have traceEquality := traceScalar.symm.trans ((congrArg Matrix.trace hc).trans traceM)
    have cardNonzero : (Fintype.card B.I : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_left_cancel₀ cardNonzero (traceEquality.trans (mul_one _).symm)
  rw [scalar] at hc
  exact (congrFun₂ hc i j).symm.trans (by simp [Matrix.scalar, diagonal_apply])

end GRH
