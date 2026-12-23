/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.LoadGraphEmbedding
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Library.Classical.SobolevDual.Full

import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Dual
import LeanPool.SolaUnique.Library.Classical.SobolevDual.Gradient

/-! # Sharp: Step1 -/

public section

open MeasureTheory

namespace PLaplace.Paper.lem_sharp

/-- `lem:sharp#step1`. On either test space each load is the sum of an
`Lᵖ'` value pairing and an `Lᵖ'` gradient pairing. The Dirichlet value density is zero. -/
theorem step1 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ))
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let q := ENNReal.ofReal (p / (p - 1))
    ∃ (f : Lp ℝ q μ) (G : Lp (EuclideanSpace ℝ (Fin n)) q μ),
      (∀ v : ↥(P.testSubmodule Ω p),
        Integrable (fun x => f x * (v : SobolevSpace Ω p).value x +
          dot (WithLp.ofLp (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) μ ∧
        L v = ∫ x, (f x * (v : SobolevSpace Ω p).value x +
          dot (WithLp.ofLp (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) ∂μ) ∧
      (P = .dirichlet → f = 0) := by
  intro μ q
  have hp1 : 1 < p := one_lt_two.trans hp
  have : NeZero n := ⟨by
    intro hn
    rw [hn, Nat.cast_zero] at hpn
    linarith⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have : ENNReal.HolderConjugate q (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hpair (f : Lp ℝ q μ) (G : Lp (EuclideanSpace ℝ (Fin n)) q μ) (w : SobolevSpace Ω p) :
      Integrable (fun x => f x * w.value x + inner ℝ (G x) (w.grad x)) μ := by
    exact ((Lp.memLp f).integrable_mul (Lp.memLp w.value)).add (N3_integrable_inner G w.grad)
  cases P with
  | dirichlet =>
    obtain ⟨G, hG, _⟩ := exists_gradient_density_norm_eq Ω hΩb hp1 L
    refine ⟨0, G, fun v => ?_, fun _ => rfl⟩
    have ha : (fun x => (0 : Lp ℝ q μ) x * (v : SobolevSpace Ω p).value x +
        dot (WithLp.ofLp (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) =ᵐ[μ]
        fun x => inner ℝ (G x) ((v : SobolevSpace Ω p).grad x) := by
      filter_upwards [Lp.coeFn_zero ℝ q μ] with x hx
      rw [hx, Pi.zero_apply, zero_mul, zero_add, ← DMOP.DL2_inner_toLp, WithLp.toLp_ofLp]
    exact ⟨(N3_integrable_inner G (v : SobolevSpace Ω p).grad).congr ha.symm,
      (hG v).trans (integral_congr_ae ha).symm⟩
  | neumann =>
    have htop : Problem.neumann.testSubmodule Ω p = ⊤ := rfl
    let e := LinearIsometryEquiv.ofTop (SobolevSpace Ω p) (Problem.neumann.testSubmodule Ω p) htop
    let L' := L.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨D, hD, htransport⟩ := load_graph_embedding Ω p
    obtain ⟨F, hF⟩ := htransport L'
    obtain ⟨E, hE, _⟩ := exists_extension_norm_eq (LinearMap.range D.toLinearMap) F
    let C := WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ
      (Lp ℝ (ENNReal.ofReal p) μ)
      (Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ)
    let Lf := (E.comp C.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inl ℝ _ _)
    let LG := (E.comp C.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ _ _)
    obtain ⟨f, hf, _⟩ := exists_lp_inner_density_norm_eq hp1 Lf
    obtain ⟨G, hG, _⟩ := exists_lp_inner_density_norm_eq hp1 LG
    refine ⟨f, G, fun v => ?_, fun h => Problem.noConfusion h⟩
    let w : SobolevSpace Ω p := v
    have hsplit : E (D w) = Lf w.value + LG w.grad := by
      rw [hD]
      simp only [Lf, LG, C, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_symm_apply, ← map_add, ← WithLp.toLp_add,
        Prod.mk_add_mk, add_zero, zero_add]
    have hL : L v = E (D w) := by
      calc
        L v = L' (e v) := (congrArg L (e.symm_apply_apply v)).symm
        _ = F (D.equivRange w) := (hF w).symm
        _ = E (D w) := (hE (D.equivRange w)).symm
    have heq : (fun x => f x * w.value x +
        dot (WithLp.ofLp (G x)) (WithLp.ofLp (w.grad x))) =
        (fun x => f x * w.value x + inner ℝ (G x) (w.grad x)) := by
      funext x
      rw [← DMOP.DL2_inner_toLp, WithLp.toLp_ofLp]
    change Integrable _ μ ∧ L v = _
    rw [heq]
    refine ⟨hpair f G w, ?_⟩
    rw [hL, hsplit, hf, hG, ← integral_add (N3_integrable_inner f w.value)
      (N3_integrable_inner G w.grad)]
    simp only [Real.inner_apply]

end PLaplace.Paper.lem_sharp

end
