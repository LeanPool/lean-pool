/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Function.Holder
import LeanPool.SolaUnique.Library.Common.Flux

/-!
# The remainder actions (`eq:sc-R`)

Step 1 of the proof of Theorems `thm3.d` and `thm3.n`:
"Let `b_j(·), P_j(·)` and `b(·), P(·)` be the vector fields given by Lemma `centerlem` for
`ξ ≡ DG_j` and for `ξ ≡ DG`, respectively. By (eq:sc-P), for every measurable vector field
`Z : Ω → ℝⁿ`, the functionals defined by
`R_j[Z](φ) := ∫_Ω P_j(x, Z) · Dφ dx`, `R[Z](φ) := ∫_Ω P(x, Z) · Dφ dx` for `φ ∈ W^{1,p}(Ω)`
belong to `(W^{1,p})'`, and therefore to `V'`, with norms not exceeding `C_P ‖H‖_{L^p(Ω)}^{p−1}`;
moreover, they vanish at `φ ≡ 1`."

Both functionals have the same form, for one shift `ξ` (`ξ = DG_j` gives `R_j`, `ξ = DG` gives
`R`; in the Neumann problem `G_j = G = 0`, `H = 1`). The fixed objects are
arguments, with their defining properties as hypotheses:

* `a` is Carathéodory with (growth) (standing assumption; used by `centerlem`);
* the common majorant `H` and the shift `ξ` are measurable with `H ≥ 1` and `|ξ| ≤ H` almost
  everywhere on `Ω`, and
  `H ∈ L^p(Ω)`;
* `b, P` and the constants `ν₁, Λ₁, C_P` are as given by Lemma `centerlem` for
  `ξ` and `H`: `P` is Carathéodory, `a(x, ξ(x) + z) = b(x, z) + P(x, z)` (sc1), `b` is centered
  with `ν₁ ∈ (0, 1]`, `Λ₁ ≥ 1` (sc2, `SatisfiesCenteredStructure`, which includes that `b` is
  Carathéodory), and `|P(x, z)| ≤ C_P H(x)^{p−1}` (eq:sc-P), `C_P ≥ 1`, for a.e. `x` and all `z`;
* `Z : Ω → ℝⁿ` is measurable (Lebesgue: `AEMeasurable`).

The value is `∫_Ω P(x, Z(x)) · Dφ dx` for `φ ∈ W^{1,p}(Ω)`, a real function on `W^{1,p}(Ω)`.
That it is a bounded linear functional with norm at most `C_P ‖H‖_{L^p}^{p−1}` (in particular that
the integrand is integrable) is a fact proved elsewhere; that `C_P` depends only on `p, ν, Λ`, and
not on `j` or `Z`, is part of Lemma `centerlem`. The vanishing at `φ ≡ 1` is
`eq_sc_R.vanishes_at_one`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:sc-R`: the remainder action
`R[Z](φ) = ∫_Ω P(x, Z(x)) · Dφ dx`, `φ ∈ W^{1,p}(Ω)`, of the remainder `P` given by Lemma
`centerlem` for the shift `ξ` (`ξ = DG_j` for `R_j`, `ξ = DG` for `R`) and the common majorant `H`,
for a measurable `Z : Ω → ℝⁿ`. -/
noncomputable def remainderAction {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (H : (Fin n → ℝ) → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (_hHm : AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))))
    (_hξm : AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (_hadm : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 1 ≤ H x ∧ len (ξ x) ≤ H x)
    (_hHp : MemLp H (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (b P : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₁ Λ₁ C_P : ℝ)
    (_hcenter : IsCaratheodory Ω P ∧ 1 ≤ C_P ∧
      SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
        a x (ξ x + z) = b x z + P x z ∧ len (P x z) ≤ C_P * H x ^ (p - 1))
    (Z : (Fin n → ℝ) → (Fin n → ℝ)) (_hZ : AEMeasurable Z (volume.restrict (Ω : Set (Fin n → ℝ))))
    (φ : SobolevSpace Ω p) : ℝ :=
  ∫ x in (Ω : Set (Fin n → ℝ)), dot (P x (Z x)) (WithLp.ofLp (φ.grad x))

/-- `eq:sc-R`: each remainder action is a bounded linear functional
with norm at most `C_P ‖H‖_{L^p(Ω)}^{p-1}`, and its integrand is integrable. -/
theorem eq_sc_R.bounded {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (H : (Fin n → ℝ) → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (hHm : AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hξm : AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hadm : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 1 ≤ H x ∧ len (ξ x) ≤ H x)
    (hHp : MemLp H (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (b P : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₁ Λ₁ C_P : ℝ)
    (hcenter : IsCaratheodory Ω P ∧ 1 ≤ C_P ∧
      SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
        a x (ξ x + z) = b x z + P x z ∧ len (P x z) ≤ C_P * H x ^ (p - 1))
    (Z : (Fin n → ℝ) → (Fin n → ℝ)) (hZ : AEMeasurable Z (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ R : SobolevSpace Ω p →L[ℝ] ℝ,
      (∀ φ, R φ = remainderAction Ω p hp hpn ν Λ hν hνΛ a ha hgrowth H ξ hHm hξm hadm hHp
        b P ν₁ Λ₁ C_P hcenter Z hZ φ) ∧
      ‖R‖ ≤ C_P * lpNorm H (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ^ (p - 1) ∧
      ∀ φ : SobolevSpace Ω p,
        Integrable (fun x => dot (P x (Z x)) (WithLp.ofLp (φ.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let q := p / (p - 1)
  let E := EuclideanSpace ℝ (Fin n)
  have hp₁ : 1 < p := by linarith
  have hr : 0 < p - 1 := sub_pos.mpr hp₁
  have hpq : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp₁).symm
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hpq.ennrealOfReal
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hr).mpr (by linarith))⟩
  let F : (Fin n → ℝ) → E := fun x => WithLp.toLp 2 (P x (Z x))
  have hFm : AEStronglyMeasurable F μ :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aestronglyMeasurable_caratheodory_comp hcenter.1 hZ.aestronglyMeasurable)
  let M : (Fin n → ℝ) → ℝ := fun x => ‖H x‖ ^ (p - 1)
  have hM : MemLp M (ENNReal.ofReal q) μ := by
    have h := hHp.norm_rpow_div (ENNReal.ofReal (p - 1))
    rwa [ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_div_of_pos hr] at h
  have hC : 0 ≤ C_P := zero_le_one.trans hcenter.2.1
  have hmajorant : ∀ᵐ x ∂μ, ‖F x‖ ≤ C_P * M x := by
    filter_upwards [hadm, hcenter.2.2.2] with x hx hxP
    change ‖WithLp.toLp 2 (P x (Z x))‖ ≤ C_P * ‖H x‖ ^ (p - 1)
    rw [norm_toLp_eq_len, Real.norm_of_nonneg (zero_le_one.trans hx.1)]
    exact (hxP (Z x)).2
  have hCM : MemLp (C_P • M) (ENNReal.ofReal q) μ := hM.const_smul C_P
  have hF : MemLp F (ENNReal.ofReal q) μ :=
    hCM.of_le hFm (hmajorant.mono fun _ hx => hx.trans (Real.le_norm_self _))
  have hq_mul : ENNReal.ofReal q * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hpq.pos.le]
    exact congrArg ENNReal.ofReal (div_mul_cancel₀ p hr.ne')
  have hF_norm : ‖hF.toLp F‖ ≤ C_P * lpNorm H (ENNReal.ofReal p) μ ^ (p - 1) := by
    rw [Lp.norm_toLp]
    calc
      (eLpNorm F (ENNReal.ofReal q) μ).toReal ≤ lpNorm (C_P • M) (ENNReal.ofReal q) μ :=
        ENNReal.toReal_mono hCM.eLpNorm_ne_top (eLpNorm_mono_ae_real hFm hmajorant)
      _ = C_P * lpNorm H (ENNReal.ofReal p) μ ^ (p - 1) := by
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]
        simp only [← toReal_eLpNorm, M]
        rw [eLpNorm_norm_rpow H hHp.aestronglyMeasurable hr, hq_mul, ← ENNReal.toReal_rpow]
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let D : SobolevSpace Ω p →L[ℝ] Lp E (ENNReal.ofReal p) μ :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule Ω p).subtypeL)
  let f := hF.toLp F
  let R := (B.lpPairing μ (ENNReal.ofReal q) (ENNReal.ofReal p) f).comp D
  have hpair (φ : SobolevSpace Ω p) : (fun x => B (f x) (φ.grad x)) =ᵐ[μ]
      fun x => dot (P x (Z x)) (WithLp.ofLp (φ.grad x)) := by
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
    change inner ℝ (F x) (φ.grad x) = _
    rw [PiLp.inner_apply, dot]
    exact Finset.sum_congr rfl fun i _ => Real.inner_apply _ _
  refine ⟨R, fun φ => ?_, ?_, fun φ => ?_⟩
  · change B.lpPairing μ (ENNReal.ofReal q) (ENNReal.ofReal p) f φ.grad = _
    rw [B.lpPairing_eq_integral, remainderAction]
    exact integral_congr_ae (hpair φ)
  · refine R.opNorm_le_bound (mul_nonneg hC (Real.rpow_nonneg lpNorm_nonneg _)) fun φ => ?_
    have hgrad : ‖φ.grad‖ ≤ ‖φ‖ := WithLp.norm_snd_le (x := φ.1)
    have hB : ‖B‖ ≤ 1 := norm_innerSL_le ℝ
    calc
      ‖R φ‖ = ‖L1.integral (B.holder 1 f φ.grad)‖ := by
        rw [L1.integral_eq' ℝ]
        rfl
      _ ≤ ‖B.holder 1 f φ.grad‖ := L1.norm_integral_le _
      _ ≤ ‖B‖ * ‖f‖ * ‖φ.grad‖ := B.norm_holder_apply_apply_le f φ.grad
      _ ≤ ‖f‖ * ‖φ.grad‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB (norm_nonneg f)) (norm_nonneg φ.grad)
      _ ≤ (C_P * lpNorm H (ENNReal.ofReal p) μ ^ (p - 1)) * ‖φ‖ :=
        mul_le_mul hF_norm hgrad (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg lpNorm_nonneg _))
  · exact (memLp_one_iff_integrable.mp
      (B.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp φ.grad))).congr (hpair φ)

/-- `eq:sc-R`: the remainder actions vanish at `φ ≡ 1`. -/
theorem eq_sc_R.vanishes_at_one {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (H : (Fin n → ℝ) → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (hHm : AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hξm : AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hadm : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 1 ≤ H x ∧ len (ξ x) ≤ H x)
    (hHp : MemLp H (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (b P : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₁ Λ₁ C_P : ℝ)
    (hcenter : IsCaratheodory Ω P ∧ 1 ≤ C_P ∧
      SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
        a x (ξ x + z) = b x z + P x z ∧ len (P x z) ≤ C_P * H x ^ (p - 1))
    (Z : (Fin n → ℝ) → (Fin n → ℝ)) (hZ : AEMeasurable Z (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    remainderAction Ω p hp hpn ν Λ hν hνΛ a ha hgrowth H ξ hHm hξm hadm hHp b P ν₁ Λ₁ C_P
      hcenter Z hZ (oneSobolev Ω hΩb p) = 0 := by
  have hgrad : (oneSobolev Ω hΩb p).grad = 0 := rfl
  have hzero : (fun x => dot (P x (Z x)) (WithLp.ofLp ((oneSobolev Ω hΩb p).grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun _ => (0 : ℝ) := by
    rw [hgrad]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
    rw [hx]
    simp [dot]
  unfold remainderAction
  rw [integral_congr_ae hzero, integral_zero]

end PLaplace.Paper

end
