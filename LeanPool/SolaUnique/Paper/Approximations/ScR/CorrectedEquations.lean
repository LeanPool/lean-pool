/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.ScR.TraceRemoval
public import LeanPool.SolaUnique.Paper.Approximations.ScR
public import LeanPool.SolaUnique.Paper.Prelim.Centerlem
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import Mathlib.MeasureTheory.Function.Holder

/-! # Sc R: Corrected Equations -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem remainder_load_convergence {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (F : ℕ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
    (f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) (M : (Fin n → ℝ) → ℝ)
    (hM : MemLp M (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hFm : ∀ j, AEStronglyMeasurable (F j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), (∀ j, ‖F j x‖ ≤ M x) ∧ ‖f x‖ ≤ M x)
    (ht : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let q := ENNReal.ofReal (p / (p - 1))
    let action (A : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :=
      ∀ φ : P.testSubmodule Ω p,
        Integrable (fun x => dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad
            x))) μ ∧
        R φ = ∫ x, dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ
    (∀ j, MemLp (F j) q μ) ∧ MemLp f q μ ∧
    Tendsto (fun j => eLpNorm (F j - f) q μ) atTop (𝓝 0) ∧
    ∃ (R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
      (Rs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      action f R ∧ (∀ j, action (F j) (Rs j)) ∧ Tendsto Rs atTop (𝓝 R) := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let E := EuclideanSpace ℝ (Fin n)
  let r := p / (p - 1)
  let q := ENNReal.ofReal r
  have hr : r.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : ENNReal.HolderConjugate q (ENNReal.ofReal p) := hr.ennrealOfReal
  have hq : 1 ≤ r := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  have : Fact (1 ≤ r) := ⟨hq⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hFL (j : ℕ) : MemLp (F j) q μ :=
    hM.of_le (hFm j) (hb.mono fun x hx => (hx.1 j).trans (Real.le_norm_self _))
  have hfL : MemLp f q μ :=
    hM.of_le hfm (hb.mono fun x hx => hx.2.trans (Real.le_norm_self _))
  have haes := (ae_all_iff (μ := μ)).2 fun j => (hFL j).coeFn_toLp
  have hconv : Tendsto (fun j => (hFL j).toLp (F j)) atTop (𝓝 (hfL.toLp f)) := by
    refine tendsto_Lp_of_dominated (r := r) _ _ (hM.toLp M) ?_ ?_
    · filter_upwards [haes, hfL.coeFn_toLp, hM.coeFn_toLp, hb] with x hFx hfx hMx hx
      simp only [hFx, hfx, hMx]
      exact hx
    · filter_upwards [haes, hfL.coeFn_toLp, ht] with x hFx hfx hx
      simpa only [hFx, hfx] using hx
  let D : ↥(P.testSubmodule Ω p) →L[ℝ] Lp E (ENNReal.ofReal p) μ :=
    ((ContinuousLinearMap.snd ℝ (Lp ℝ (ENNReal.ofReal p) μ) (Lp E (ENNReal.ofReal p) μ)).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule Ω p).subtypeL)).comp (P.testSubmodule Ω p).subtypeL
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let K (f : Lp E q μ) : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ :=
    (B.lpPairing μ q (ENNReal.ofReal p) f).comp D
  have hK : Continuous K := (B.lpPairing μ q (ENNReal.ofReal p)).continuous.clm_comp_const D
  have haction (A : (Fin n → ℝ) → E) (hA : MemLp A q μ) (φ : P.testSubmodule Ω p) :
      Integrable (fun x => dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad
          x))) μ ∧
      K (hA.toLp A) φ =
        ∫ x, dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ := by
    have hpair : (fun x => B ((hA.toLp A) x) ((φ : SobolevSpace Ω p).grad x)) =ᵐ[μ]
        fun x => dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) := by
      filter_upwards [hA.coeFn_toLp] with x hx
      rw [hx]
      change inner ℝ (A x) ((φ : SobolevSpace Ω p).grad x) = _
      rw [PiLp.inner_apply, dot]
      exact Finset.sum_congr rfl fun i _ => Real.inner_apply _ _
    refine ⟨(memLp_one_iff_integrable.mp
      (B.memLp_of_bilin 1 (Lp.memLp (hA.toLp A)) (Lp.memLp (φ : SobolevSpace Ω p).grad))).congr
          hpair, ?_⟩
    change B.lpPairing μ q (ENNReal.ofReal p) (hA.toLp A) (φ : SobolevSpace Ω p).grad = _
    rw [B.lpPairing_eq_integral]
    exact integral_congr_ae hpair
  exact ⟨hFL, hfL, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hFL f hfL).1 hconv,
    K (hfL.toLp f), (fun j => K ((hFL j).toLp (F j))), haction f hfL,
    (fun j => haction (F j) (hFL j)), hK.continuousAt.tendsto.comp hconv⟩

private theorem remainder_flux_convergence {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (Rfield : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Ps : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {C_P : ℝ} (H : (Fin n → ℝ) → ℝ)
    (v : ℕ → SobolevSpace Ω p) (Dv₀ : (Fin n → ℝ) → (Fin n → ℝ)) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    MemLp H (ENNReal.ofReal p) μ → (∀ᵐ x ∂μ, 1 ≤ H x) →
    AEMeasurable Dv₀ μ →
    (∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop (𝓝 (Dv₀ x))) →
    (IsCaratheodory Ω Rfield ∧ ∀ᵐ x ∂μ, ∀ z, len (Rfield x z) ≤ C_P * H x ^ (p - 1)) →
    (∀ j, IsCaratheodory Ω (Ps j) ∧ ∀ᵐ x ∂μ, ∀ z, len (Ps j x z) ≤ C_P * H x ^ (p - 1)) →
    (∀ᵐ x ∂μ, ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
      Tendsto (fun j => Ps j x (zs j)) atTop (𝓝 (Rfield x z))) →
    let q := ENNReal.ofReal (p / (p - 1))
    let Fs := fun j x => WithLp.toLp 2 (Ps j x (WithLp.ofLp ((v j).grad x)))
    let F := fun x => WithLp.toLp 2 (Rfield x (Dv₀ x))
    MemLp (fun x => C_P * H x ^ (p - 1)) q μ ∧
    (∀ j, MemLp (Fs j) q μ) ∧ MemLp F q μ ∧
    Tendsto (fun j => eLpNorm (Fs j - F) q μ) atTop (𝓝 0) ∧
    ∃ (R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (Rs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      (∀ φ : P.testSubmodule Ω p,
        Integrable (fun x => dot (Rfield x (Dv₀ x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad
            x))) μ ∧
        R φ = ∫ x, dot (Rfield x (Dv₀ x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ) ∧
      (∀ j (φ : P.testSubmodule Ω p),
        Integrable (fun x => dot (Ps j x (WithLp.ofLp ((v j).grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) μ ∧
        Rs j φ = ∫ x, dot (Ps j x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((φ : SobolevSpace
            Ω p).grad x)) ∂μ) ∧
      Tendsto Rs atTop (𝓝 R) := by
  dsimp only
  intro hH hH₁ hDv₀ hDv hcent hcentj hcont
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let Fs := fun j x => WithLp.toLp 2 (Ps j x (WithLp.ofLp ((v j).grad x)))
  let F := fun x => WithLp.toLp 2 (Rfield x (Dv₀ x))
  let M := fun x => C_P * H x ^ (p - 1)
  have hr : 0 < (p - 1) := by linarith
  have hM : MemLp M (ENNReal.ofReal (p / (p - 1))) μ := by
    have hpow := hH.norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_div_of_pos hr] at hpow
    have hmajor : MemLp (C_P • fun x => ‖H x‖ ^ (p - 1))
        (ENNReal.ofReal (p / (p - 1))) μ := hpow.const_smul C_P
    refine MemLp.ae_eq ?_ hmajor
    filter_upwards [hH₁] with x hx
    change C_P * ‖H x‖ ^ (p - 1) = C_P * H x ^ (p - 1)
    rw [Real.norm_of_nonneg (zero_le_one.trans hx)]
  have hFm (j : ℕ) : AEStronglyMeasurable (Fs j) μ :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aestronglyMeasurable_caratheodory_comp (hcentj j).1
        ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (v j).grad)))
  have hfm : AEStronglyMeasurable F μ :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aestronglyMeasurable_caratheodory_comp hcent.1 hDv₀.aestronglyMeasurable)
  have hbound : ∀ᵐ x ∂μ, (∀ j, ‖Fs j x‖ ≤ M x) ∧ ‖F x‖ ≤ M x := by
    filter_upwards [hcent.2, (ae_all_iff (μ := μ)).2 fun j => (hcentj j).2] with x h hx
    exact ⟨fun j => by simpa only [Fs, M, norm_toLp_eq_len] using hx j _,
      by simpa only [F, M, norm_toLp_eq_len] using h _⟩
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => Fs j x) atTop (𝓝 (F x)) := by
    filter_upwards [hDv, hcont] with x hx hc
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (hc _ _ hx)
  exact ⟨hM, remainder_load_convergence P Ω p (by linarith) Fs F M hM hFm hfm hbound hlim⟩

private theorem shifted_energy_equation {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a b Rfield : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (U G : SobolevSpace Ω p) (lam : SignedMeasure ↥(P.carrier Ω))
    (ℒ R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hU : SatisfiesEnergyEquation P Ω hΩb hΩL p a lam ℒ U)
    (hsplit : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z,
      a x (WithLp.ofLp (G.grad x) + z) = b x z + Rfield x z)
    (hR : ∀ φ : P.testSubmodule Ω p,
      Integrable (fun x => dot (Rfield x (WithLp.ofLp ((U - G).grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      R φ = ∫ x in (Ω : Set (Fin n → ℝ)), dot (Rfield x (WithLp.ofLp ((U - G).grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) :
    SatisfiesEnergyEquation P Ω hΩb hΩL p b lam (ℒ - R) (U - G) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨L, hL, henergy⟩ := hU
  refine ⟨L, hL, fun φ => ?_⟩
  have hf : (fun x => dot (b x (WithLp.ofLp ((U - G).grad x)))
      (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) =ᵐ[μ] fun x =>
        dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) -
        dot (Rfield x (WithLp.ofLp ((U - G).grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad
            x)) := by
    have hg : (U - G).grad = U.grad - G.grad := rfl
    filter_upwards [hsplit, Lp.coeFn_sub U.grad G.grad] with x hx he
    simp only [hg, he, Pi.sub_apply, WithLp.ofLp_sub]
    have h := hx (WithLp.ofLp (U.grad x) - WithLp.ofLp (G.grad x))
    rw [add_sub_cancel] at h
    rw [eq_sub_of_add_eq h.symm, dot_sub_left]
  refine ⟨((henergy φ).1.sub (hR φ).1).congr hf.symm, ?_⟩
  rw [integral_congr_ae hf, integral_sub (henergy φ).1 (hR φ).1, (henergy φ).2,
    ← (hR φ).2, sub_apply]
  ring

private theorem gradient_action_at_one {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((oneSobolev Ω hΩb p).grad x)) = 0 := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  have hg : (oneSobolev Ω hΩb p).grad = 0 := rfl
  simp only [hg]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ] with x hx
  change dot (F x) (WithLp.ofLp ((0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ) x)) = 0
  rw [hx, Pi.zero_apply, WithLp.ofLp_zero, dot_zero]

private theorem corrected_neumann_balance {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (lam : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (L R : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hbal : IsNeumannBalanced Ω hΩb p lam L)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hR : ∀ φ : Problem.neumann.testSubmodule Ω p, R φ =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) :
    let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    (L - R) one = L one ∧ L one = -lam Set.univ := by
  dsimp only
  let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
  have hzero : R one = 0 := (hR one).trans (gradient_action_at_one Ω hΩb p F)
  change lam Set.univ + L one = 0 at hbal
  exact ⟨by change (L - R) one = L one; rw [sub_apply, hzero, sub_zero], by linarith⟩

private theorem dual_difference_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F G : ℕ → V →L[ℝ] ℝ) (f g : V →L[ℝ] ℝ)
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun j => F j - G j) atTop (𝓝 (f - g)) :=
  hF.sub hG

/-- `eq:sc-R#corrected-equations`. Along the extracted sequence the
remainder fluxes converge in the conjugate Lebesgue space and the corrected loads converge in
the dual norm. Subtracting the remainder gives the centered energy equations. -/
theorem eq_sc_R.corrected_equations {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν₁ Λ₁ C_P : ℝ)
    (a b Rfield : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (bs Ps : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → ℝ) (G : SobolevSpace Ω p)
    (Gs U : ℕ → SobolevSpace Ω p) (Dv₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hU : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p a (lams j) (ℒs j) (U j)) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let v := fun j => U j - Gs j
    let cent (X : SobolevSpace Ω p) (b₀ P₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
      IsCaratheodory Ω P₀ ∧ SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b₀ ∧
      (∀ᵐ x ∂μ, ∀ z, a x (WithLp.ofLp (X.grad x) + z) = b₀ x z + P₀ x z ∧
        len (P₀ x z) ≤ C_P * H x ^ (p - 1))
    MemLp H (ENNReal.ofReal p) μ → (∀ᵐ x ∂μ, 1 ≤ H x) →
    AEMeasurable Dv₀ μ →
    (∀ j, v j ∈ P.testSubmodule Ω p) →
    (∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop (𝓝 (Dv₀ x))) →
    (match P, lams, ℒs with
      | .dirichlet, _, _ => True
      | .neumann, lams, ℒs => (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
        ∀ j, ∫ x, (v j).value x ∂μ = 0) →
    cent G b Rfield → (∀ j, cent (Gs j) (bs j) (Ps j)) →
    (∀ᵐ x ∂μ, ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
      Tendsto (fun j => Ps j x (zs j)) atTop (𝓝 (Rfield x z))) →
    let q := ENNReal.ofReal (p / (p - 1))
    let Fs := fun j x => WithLp.toLp 2 (Ps j x (WithLp.ofLp ((v j).grad x)))
    let F := fun x => WithLp.toLp 2 (Rfield x (Dv₀ x))
    MemLp (fun x => C_P * H x ^ (p - 1)) q μ ∧
    (∀ j, MemLp (Fs j) q μ) ∧ MemLp F q μ ∧
    Tendsto (fun j => eLpNorm (Fs j - F) q μ) atTop (𝓝 0) ∧
    ∃ (R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (Rs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      (∀ φ : P.testSubmodule Ω p, R φ =
        ∫ x, dot (Rfield x (Dv₀ x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ) ∧
      (∀ j (φ : P.testSubmodule Ω p), Rs j φ =
        ∫ x, dot (Ps j x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad
            x)) ∂μ) ∧
      Tendsto (fun j => ℒs j - Rs j) atTop (𝓝 (ℒ - R)) ∧
      (∀ j, v j ∈ P.testSubmodule Ω p ∧
        SatisfiesEnergyEquation P Ω hΩb hΩL p (bs j) (lams j) (ℒs j - Rs j) (v j)) ∧
      (match P, lams, ℒs, Rs with
        | .dirichlet, _, _, _ => True
        | .neumann, lams, ℒs, Rs =>
          (∀ j, ∫ x, (v j).value x ∂μ = 0) ∧
          ∀ j,
            let one : ↥(Problem.neumann.testSubmodule Ω p) :=
              ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
            (ℒs j - Rs j) one = ℒs j one ∧ ℒs j one = -lams j Set.univ) := by
  intro μ v cent hH hH₁ hDv₀ hV hDv hbal hcent hcentj hcont q Fs F
  obtain ⟨hM, hFs, hF, hconv, R, Rs, hR, hRs, hRt⟩ :=
    remainder_flux_convergence P Ω p hp Rfield Ps H v Dv₀ hH hH₁ hDv₀ hDv
      ⟨hcent.1, hcent.2.2.mono fun _ hx z => (hx z).2⟩
      (fun j => ⟨(hcentj j).1, (hcentj j).2.2.mono fun _ hx z => (hx z).2⟩) hcont
  have hsub := @dual_difference_limit ↥(P.testSubmodule Ω p)
    (Submodule.normedAddCommGroup (P.testSubmodule Ω p)) (Submodule.normedSpace (P.testSubmodule
        Ω p))
    ℒs Rs ℒ R hℒ hRt
  refine ⟨hM, hFs, hF, hconv, R, Rs, fun φ => (hR φ).2, fun j φ => (hRs j φ).2, hsub, ?_, ?_⟩
  · exact fun j => ⟨hV j, shifted_energy_equation P Ω hΩb hΩL p a (bs j) (Ps j)
      (U j) (Gs j) (lams j) (ℒs j) (Rs j) (hU j)
      ((hcentj j).2.2.mono fun _ hx z => (hx z).1) (hRs j)⟩
  · cases P with
    | dirichlet => trivial
    | neumann =>
      exact ⟨hbal.2, fun j => corrected_neumann_balance Ω hΩb p (lams j) (ℒs j) (Rs j)
        (hbal.1 j) _ (fun φ => (hRs j φ).2)⟩

end PLaplace.Paper

end
