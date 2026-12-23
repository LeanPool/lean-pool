/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Bdry
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspaceIsClosed
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Paper.Prelim.Coercive.LowerBound
public import LeanPool.SolaUnique.Paper.Prelim.Finite
public import LeanPool.SolaUnique.Paper.Intro.R3.TraceTruncation
public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.HasTruncatedTraces
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail
public import LeanPool.SolaUnique.Library.DMOP.Products.Full
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation

/-! # prop:lift#step1

The flux of the energy lift itself represents the load. With this choice the reference
boundary action vanishes. Fatou's lemma for the truncation gradients gives the limiting
Sobolev jet directly, and dominated convergence then gives the strong limit.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

private theorem rep_of_qc (hp : 1 < p)
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {w : SobolevSpace Ω p} {f : (Fin n → ℝ) → ℝ}
    (hq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f)
    (he : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) :
    IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w f := by
  refine ⟨hq, he, fun W F hw hF => ?_⟩
  exact Capacity.qe_eq_of_ae_eq hp Ω hq (DMOP.DR1_qc_mono hF.1 (Set.subset_univ _))
    (he.trans (hw.symm.trans (ae_restrict_of_ae hF.2.symm)))

private theorem boundary_estimate
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (u₀ : SobolevSpace Ω p)
    (h₀ : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = ℒ φ)
    (hF : MemLp (fun x => a x (WithLp.ofLp (u₀.grad x)))
      (ENNReal.ofReal (conjExponent n p hp hpn)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (hα : IsEnergyMeasure .dirichlet Ω hΩb p α)
    (U : SobolevSpace Ω p)
    (hU : SatisfiesEnergyEquation .dirichlet Ω hΩb hΩL p a α ℒ U)
    (htr : (Submodule.Quotient.mk u₀ : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U)
    (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p)
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |w.value x| ≤ k) :
    let I := fun x => dot (a x (WithLp.ofLp (U.grad x)) - a x (WithLp.ofLp (u₀.grad x)))
      (WithLp.ofLp (w.grad x))
    Integrable I (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), I x ≤ 2 * k * α.totalVariation.real Set.univ := by
  let F := fun x => a x (WithLp.ofLp (u₀.grad x))
  have hFeq (φ : ↥(Problem.dirichlet.testSubmodule Ω p)) := (h₀ φ).2.symm
  have hw' : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ‖w.value x‖ ≤ k := by
    simpa only [Real.norm_eq_abs] using hw
  have hb := memLp_top_of_bound (Lp.aestronglyMeasurable _) k hw'
  have hz : IsEnergyMeasure .dirichlet Ω hΩb p 0 := by
    obtain ⟨c, hc⟩ := hα
    refine ⟨0, fun φ hφ => ?_⟩
    obtain ⟨z, hv, -⟩ := hc φ hφ
    exact ⟨z, hv, VectorMeasure.Integrable.zero_vectorMeasure, by simp⟩
  have hu : SatisfiesEnergyEquation .dirichlet Ω hΩb hΩL p a 0 ℒ u₀ := by
    obtain ⟨L, hL, -⟩ := hU
    refine ⟨0, fun φ hφ => ?_, fun φ => ⟨(h₀ φ).1, by simpa using (h₀ φ).2⟩⟩
    obtain ⟨z, hv, -⟩ := hL φ hφ
    exact ⟨z, hv, VectorMeasure.Integrable.zero_vectorMeasure, by simp⟩
  obtain ⟨d, hd⟩ := eq_DU.exists_value Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ F hF hFeq
    α hα U hU w hb
  obtain ⟨f, hf⟩ := hd.2.1
  have hrep : IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (f x)) := by
    refine rep_of_qc (one_lt_two.trans hp)
      (DMOP.DR1_qc_comp (T4_lipschitzWith_trunc k hk).continuous hf.1) ?_
    filter_upwards [hf.2.1, hw] with x hx h
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [hx, trunc, min_eq_left hr, max_eq_right hl]
  have hzero : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ F hF hFeq
      0 hz u₀ hu w hb 0 := by
    refine ⟨?_, ⟨f, hf⟩, fun _ _ => ⟨VectorMeasure.Integrable.zero_vectorMeasure, ?_⟩⟩ <;>
      simp [F, dot]
  have hcomp := (lem_bdry Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ F hF hFeq
    α hα U hU).2.2 0 hz u₀ hu htr w hb d 0 hd hzero
  rw [sub_zero, sub_zero] at hcomp
  have hk' : (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal ≤ k := by
    rw [eLpNorm_exponent_top hb.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hk.le (eLpNormEssSup_le_of_ae_bound hw')
  have hdle := (le_abs_self d).trans (hcomp.trans (mul_le_mul_of_nonneg_right hk'
    ENNReal.toReal_nonneg))
  have hm := Radon.R2_abs_integral_le α (f := fun x => trunc k hk (f x)) hk.le
    (fun x => DMOP.DF1_abs_trunc_le hk _)
  have he := (hd.2.2 _ hrep).2
  refine ⟨hd.1, ?_⟩
  change (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (U.grad x)) - F x)
    (WithLp.ofLp (w.grad x))) ≤ _
  rw [measureReal_def] at hm ⊢
  linarith only [hdle, (le_abs_self _).trans hm, he]

private theorem uniform_energy
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (u₀ : SobolevSpace Ω p)
    (h₀ : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = ℒ φ)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hM : BddAbove (Set.range fun j => (α j).totalVariation.real Set.univ))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, 0 < j → IsEnergyMeasure .dirichlet Ω hΩb p (α j) ∧
      IsEnergyDirichletSolution Ω hΩb hΩL p a (α j) ℒ (Submodule.Quotient.mk u₀) (U j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ) (hk : 0 < k) (j : ℕ), 0 < j →
      ∀ w : SobolevSpace Ω p, IsTruncationOf k hk (U j) w →
        ‖w.grad‖ ^ p ≤ C * (1 + k) := by
  let V := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure V := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let F := fun x => a x (WithLp.ofLp (u₀.grad x))
  have hp1 := one_lt_two.trans hp
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have hF : MemLp F (ENNReal.ofReal (p / (p - 1))) V := by
    have hgrow : ∀ᵐ x ∂V, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) :=
      hg.mono fun _ hx z => (hx z z z).1
    have h := memLp_flux hp1 ha.1 ha.2 (memLp_const (μ := V) (1 : ℝ)) hgrow (Lp.memLp u₀.grad)
    exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' h
  obtain ⟨C₀, hC₀, hlow⟩ := lem_coercive.lower_bound p hp ν Λ hν hνΛ
  obtain ⟨K, hK, hY⟩ := young_mul_le_with_constant hpq (show 0 < ν / 4 by positivity)
  let E := fun x => C₀ + K * len (F x) ^ (p / (p - 1))
  have hE : Integrable E V := by
    have hq := hpq.symm.pos
    have hi := (DMOP.DR1_memLp_len hF).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)] at hi
    exact (integrable_const _).add (hi.const_mul _)
  obtain ⟨M, hM⟩ := hM
  let A := ∫ x, E x ∂V
  refine ⟨(1 + |A| + 2 * |M|) / (ν / 4), by positivity, ?_⟩
  intro k hk j hj w hw
  obtain ⟨hα, hsol, htr⟩ := hU j hj
  obtain ⟨hi, hI⟩ := boundary_estimate hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg ℒ u₀ h₀
    hF (α j) hα (U j) hsol htr.symm k hk w
    (hw.1.mono fun x hx => hx.symm ▸ DMOP.DF1_abs_trunc_le hk _)
  let I := fun x => dot (a x (WithLp.ofLp ((U j).grad x)) - F x) (WithLp.ofLp (w.grad x))
  have hle : ∀ᵐ x ∂V, ν / 4 * ‖w.grad x‖ ^ p ≤ I x + E x := by
    filter_upwards [hlow hpn Ω a ha hg, hw.2] with x hx hgrad
    unfold I E
    rw [hgrad]
    split
    · have h := hx (WithLp.ofLp ((U j).grad x))
      have hd := dot_le (F x) (WithLp.ofLp ((U j).grad x))
      have hy := hY ‖(U j).grad x‖ (len (F x)) (norm_nonneg _) (len_nonneg _)
      rw [len_eq_euclideanNorm] at h
      rw [len_eq_euclideanNorm (WithLp.ofLp ((U j).grad x))] at hd
      rw [dot_sub_left]
      change ν / 2 * ‖(U j).grad x‖ ^ p - C₀ ≤ _ at h
      change _ ≤ len (F x) * ‖(U j).grad x‖ at hd
      linarith only [h, hd, hy]
    · have hC : 0 ≤ C₀ := zero_le_one.trans hC₀
      have hlen := len_nonneg (F x)
      simp only [norm_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero,
        WithLp.ofLp_zero, dot, Pi.zero_apply, Finset.sum_const_zero, zero_add]
      positivity
  have hbd : ν / 4 * ‖w.grad‖ ^ p ≤ 2 * k * M + A := by
    have ht := integral_mono_ae ((integrable_norm_rpow w.grad).const_mul _) (hi.add hE) hle
    simp only [Pi.add_apply, integral_const_mul, integral_Lp_norm_rpow, integral_add hi hE] at ht
    exact ht.trans (add_le_add (hI.trans
      (mul_le_mul_of_nonneg_left (hM ⟨j, rfl⟩) (by positivity))) le_rfl)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < ν / 4)]
  have hkm := mul_le_mul_of_nonneg_left (le_abs_self M) hk.le
  nlinarith only [hbd, hkm, hk, abs_nonneg M, abs_nonneg A, le_abs_self A,
    mul_nonneg hk.le (abs_nonneg A)]

private theorem lifted_gradient
    (u₀ U : SobolevSpace Ω p) (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (m : ℝ) (hm : 0 < m)
    (hu : U.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u₀.value x + trunc m hm (v x))
    (hv : ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc m hm (v x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |v x| < m}.indicator G) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      WithLp.ofLp (U.grad x) =
        WithLp.ofLp (u₀.grad x) + (if |v x| < m then G x else 0) := by
  obtain ⟨w, -, hw, hgw⟩ := hv
  have he : U.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (u₀ + w).value := by
    change _ =ᵐ[_] ⇑(u₀.value + w.value)
    filter_upwards [hu, hw, Lp.coeFn_add u₀.value w.value] with x hx hy hz
    rw [hx, hz, Pi.add_apply, hy]
  filter_upwards [sobolev_grad_ae_eq he, Lp.coeFn_add u₀.grad w.grad, hgw] with x hx hy hz
  rw [hx, show (u₀ + w).grad = u₀.grad + w.grad from rfl, hy, Pi.add_apply, WithLp.ofLp_add, hz]
  rfl

private theorem fixed_limit
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (u₀ : SobolevSpace Ω p) (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (U : ℕ → SobolevSpace Ω p)
    (hu : ∀ (j : ℕ) (hj : 0 < j), (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u₀.value x + trunc j (Nat.cast_pos.mpr hj) (v x))
    (hg : ∀ (j : ℕ), 0 < j → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      WithLp.ofLp ((U j).grad x) =
        WithLp.ofLp (u₀.grad x) + (if |v x| < j then G x else 0))
    (k : ℝ) (hk : 0 < k) (W : ℕ → SobolevSpace Ω p)
    (hW : ∀ j, IsTruncationOf k hk (U j) (W j))
    (C : ℝ) (hC : ∀ j, 0 < j → ‖(W j).grad‖ ^ p ≤ C) :
    ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc k hk (u₀.value x + v x)) ∧
      ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u₀.value x + v x| < k}.indicator (fun x => WithLp.ofLp (u₀.grad x) + G x)) ∧
      Tendsto W atTop (𝓝 z) ∧ ‖z.grad‖ ^ p ≤ C := by
  let V := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure V := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let f := fun x => trunc k hk (u₀.value x + v x)
  let D := fun x => WithLp.toLp 2 ({x | |u₀.value x + v x| < k}.indicator
    (fun x => WithLp.ofLp (u₀.grad x) + G x) x)
  have he (j : ℕ) : ∀ᵐ x ∂V,
      (|v x| < (↑(j+1 : ℕ) : ℝ) → (W (j+1)).value x = f x ∧ (W (j+1)).grad x = D x) ∧
      ‖(W (j+1)).grad x‖ ≤ ‖u₀.grad x‖ + ‖D x‖ := by
    filter_upwards [hu (j+1) (Nat.succ_pos j), hg (j+1) (Nat.succ_pos j), (hW (j+1)).1,
      (hW (j+1)).2] with x hx hy hz ht
    by_cases h : |v x| < (↑(j+1 : ℕ) : ℝ)
    · rw [DMOP.DF1_trunc_of_abs_lt _ h] at hx
      rw [ite_eq_left h] at hy
      have hD : (W (j+1)).grad x = D x := by
        apply WithLp.ofLp_injective
        rw [ht, hx]
        unfold D
        simp only [Set.indicator, Set.mem_ofPred_eq]
        split <;> simp only [hy, WithLp.ofLp_zero]
      exact ⟨fun _ => ⟨by rw [hz, hx], hD⟩,
        hD.symm ▸ le_add_of_nonneg_left (norm_nonneg _)⟩
    · rw [ite_eq_right h, add_zero] at hy
      have hgrad := WithLp.ofLp_injective 2 hy
      refine ⟨fun h' => (h h').elim, ?_⟩
      rw [ht, hgrad]
      split
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · rw [norm_zero]
        positivity
  have ha := ae_all_iff.mpr he
  have hl : ∀ᵐ x ∂V, Tendsto (fun j : ℕ => (W (j+1)).value x) atTop (𝓝 (f x)) ∧
      Tendsto (fun j : ℕ => (W (j+1)).grad x) atTop (𝓝 (D x)) := by
    filter_upwards [ha] with x hx
    have ht : ∀ᶠ j : ℕ in atTop, |v x| < (↑(j+1 : ℕ) : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
        (eventually_gt_atTop _)
    exact ⟨tendsto_const_nhds.congr' (ht.mono fun j hj => ((hx j).1 hj).1.symm),
      tendsto_const_nhds.congr' (ht.mono fun j hj => ((hx j).1 hj).2.symm)⟩
  have hfm : AEStronglyMeasurable f V := aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun j : ℕ => ⇑(W (j+1)).value) (fun _ => Lp.aestronglyMeasurable _) (hl.mono fun _ h
        => h.1)
  have hDm : AEStronglyMeasurable D V := aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun j : ℕ => ⇑(W (j+1)).grad) (fun _ => Lp.aestronglyMeasurable _) (hl.mono fun _ h =>
        h.2)
  have hf : MemLp f (ENNReal.ofReal p) V := (memLp_const k).of_le hfm
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hk.le]
      exact DMOP.DF1_abs_trunc_le hk _)
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  have hD : MemLp D (ENNReal.ofReal p) V := by
    refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto (f := fun j : ℕ => ⇑(W (j+1)).grad)
      (C := ENNReal.ofReal (C ^ p⁻¹)) ?_ (fun _ => Lp.aestronglyMeasurable _) hDm
      (hl.mono fun _ h => h.2)) ENNReal.ofReal_lt_top
    refine Eventually.of_forall fun j => ?_
    rw [← Lp.eNorm_def, ← ofReal_norm]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (hC (j+1) (Nat.succ_pos j))
      (inv_nonneg.mpr hp.le)
    rw [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at h
    exact ENNReal.ofReal_le_ofReal h
  have hv : Tendsto (fun j => (W j).value) atTop (𝓝 (hf.toLp f)) := by
    have hb : MemLp (fun _ => k) (ENNReal.ofReal p) V := memLp_const k
    refine tendsto_Lp_of_dominated _ _ (hb.toLp _) ?_ ?_
    · filter_upwards [hb.coeFn_toLp, hf.coeFn_toLp, ae_all_iff.mpr fun j => (hW j).1]
        with x hx hy hz
      rw [hx, hy]
      exact ⟨fun j => by rw [hz, Real.norm_eq_abs]; exact DMOP.DF1_abs_trunc_le hk _,
        by rw [Real.norm_eq_abs]; exact DMOP.DF1_abs_trunc_le hk _⟩
    · filter_upwards [hl, hf.coeFn_toLp] with x hx hy
      rw [hy]
      exact (tendsto_add_atTop_iff_nat 1).mp hx.1
  have hd : Tendsto (fun j => (W j).grad) atTop (𝓝 (hD.toLp D)) := by
    have hb := (Lp.memLp u₀.grad).norm.add hD.norm
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine tendsto_Lp_of_dominated _ _ (hb.toLp _) ?_ ?_
    · filter_upwards [ha, hb.coeFn_toLp, hD.coeFn_toLp] with x hx hy hz
      rw [hy, hz]
      exact ⟨fun j => (hx j).2, le_add_of_nonneg_left (norm_nonneg _)⟩
    · filter_upwards [hl, hD.coeFn_toLp] with x hx hy
      rw [hy]
      exact hx.2
  have hlim : Tendsto (fun j => (W j).val) atTop
      (𝓝 (WithLp.toLp (ENNReal.ofReal p) (hf.toLp f, hD.toLp D))) := by
    rw [(WithLp.homeomorphProd _ _ _).isInducing.tendsto_nhds_iff]
    exact hv.prodMk_nhds hd
  let z : SobolevSpace Ω p := ⟨_, (W1_isClosed_sobolevSubmodule Ω p).mem_of_tendsto hlim
    (Eventually.of_forall fun j => (W j).property)⟩
  refine ⟨z, hf.coeFn_toLp, ?_, tendsto_of_sobolev_components hv hd, ?_⟩
  · exact hD.coeFn_toLp.mono fun x hx => congrArg WithLp.ofLp hx
  · exact le_of_tendsto (hd.norm.rpow_const (by exact .inr hp.le))
      ((eventually_gt_atTop 0).mono hC)

private theorem finite_rep
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (u : (Fin n → ℝ) → ℝ)
    (hi : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (C : ℝ) (hw : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      (w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
        ‖w.grad‖ ^ p ≤ C * (1 + k)) :
    ∃ ut : (Fin n → ℝ) → ℝ, ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)) := by
  obtain ⟨U, hU, hfin⟩ := (lem_finite p hp hpn).1 Ω hΩb hΩc hΩL u hi
    (fun k hk => (hw k hk).imp fun _ h => h.1)
  have hq := (hfin ⟨C, fun k hk _ w he => by
    obtain ⟨z, hz, hbound⟩ := hw k hk
    rw [integral_Lp_norm_rpow, Lp.ext (sobolev_grad_ae_eq (he.trans hz.symm))]
    exact hbound⟩).2
  refine ⟨fun x => (U x).toReal, fun k hk w he => ?_⟩
  have hp1 := one_lt_two.trans hp
  have hrep := hU k hk w he
  let f := fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal
  have heq : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
      (fun x => f x = trunc k hk (U x).toReal) := by
    refine isPolar_of_subset hq ?_
    rintro x ⟨hx, hne⟩
    refine ⟨subset_closure hx, fun h => hne ?_⟩
    exact (congrArg (fun e => (max ((-k : ℝ) : EReal) (min (k : EReal) e)).toReal)
      (EReal.coe_toReal h.1 h.2).symm).trans (DMOP.DR1_clamp_coe k hk _)
  refine rep_of_qc hp1 (DMOP.DR1_qc_congr hp1
    (DMOP.DR1_qc_mono hrep.1 subset_closure) heq) ?_
  refine EventuallyEq.trans (EventuallyEq.symm ?_) hrep.2.1
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet,
    Set.inter_comm]
  exact le_antisymm ((Capacity.volume_le_wholeCap hp1 _).trans_eq heq) bot_le

private theorem eq_of_value {v w : SobolevSpace Ω p}
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) : v = w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

private theorem limit_trace
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (g : TraceSpace Ω hΩb hΩL p)
    (U : ℕ → SobolevSpace Ω p) (htr : ∀ j, 0 < j → Submodule.Quotient.mk (U j) = g)
    (k : ℝ) (hk : 0 < k) (W : ℕ → SobolevSpace Ω p)
    (hW : ∀ j, IsTruncationOf k hk (U j) (W j)) (z : SobolevSpace Ω p)
    (hz : Tendsto W atTop (𝓝 z)) (G : SobolevSpace Ω p) (hG : Submodule.Quotient.mk G = g) :
    ∃ w : ↥(zeroTraceSubspace Ω p), (w : SobolevSpace Ω p).value
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => z.value x - trunc k hk (G.value x) := by
  obtain ⟨Z, hZ⟩ := (exists_truncation k hk G).exists
  have hmem : z - Z ∈ zeroTraceSubspace Ω p := by
    refine (zeroTraceSubspace_isClosed Ω p).mem_of_tendsto (hz.sub_const Z) ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    obtain ⟨w, hw⟩ := (R3.trace_truncation Ω hΩb hΩc hΩL p hp hpn k hk g
      (U j) G (htr j hj) hG).2
    have he : W j - Z = (w : SobolevSpace Ω p) := by
      apply eq_of_value
      exact (Lp.coeFn_sub (W j).value Z.value).trans (((hW j).1.sub hZ.1).trans hw.symm)
    exact he.symm ▸ w.property
  exact ⟨⟨z - Z, hmem⟩, (Lp.coeFn_sub z.value Z.value).trans
    ((EventuallyEq.refl _ _).sub hZ.1)⟩

/-- prop:lift#step1. For the approximations of the shifted lemma,
absolute truncations have a uniform linear energy bound, converge strongly at each
fixed height, and have the prescribed limiting trace. The limiting gradient in (R1)
is the one from (sh3), and there is a real compatible representative as in (R2). -/
theorem step1
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (u₀ : SobolevSpace Ω p)
    (h₀ : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = ℒ φ)
    (g : TraceSpace Ω hΩb hΩL p) (htr : Submodule.Quotient.mk u₀ = g)
    (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : ∀ (m : ℝ) (hm : 0 < m), ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc m hm (v x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |v x| < m}.indicator G)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hM : BddAbove (Set.range fun j => (α j).totalVariation.real Set.univ))
    (U : ℕ → SobolevSpace Ω p)
    (hu : ∀ (j : ℕ) (hj : 0 < j), (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u₀.value x + trunc j (Nat.cast_pos.mpr hj) (v x))
    (hU : ∀ j, 0 < j → IsEnergyMeasure .dirichlet Ω hΩb p (α j) ∧
      IsEnergyDirichletSolution Ω hΩb hΩL p a (α j) ℒ g (U j))
    (hs : ∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      MemSobolev Ω s hs (fun x => u₀.value x + v x) (fun x => WithLp.ofLp (u₀.grad x) + G x)) :
    let u := fun x => u₀.value x + v x
    let D := fun x => WithLp.ofLp (u₀.grad x) + G x
    (∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ) (hk : 0 < k),
      (∀ j : ℕ, 0 < j → ∀ w : SobolevSpace Ω p, IsTruncationOf k hk (U j) w →
        ∫ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p ≤ C * (1 + k)) ∧
      ∃ z : SobolevSpace Ω p,
        (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
        ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          {x | |u x| < k}.indicator D) ∧
        (∀ W : ℕ → SobolevSpace Ω p, (∀ j, IsTruncationOf k hk (U j) (W j)) →
          Tendsto W atTop (𝓝 z)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤ C * (1 + k)) ∧
    HasTruncatedTraces Ω hΩb hΩL p u g ∧
    AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) → MemSobolev Ω s hs u D) ∧
    (∃ ut : (Fin n → ℝ) → ℝ, ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x))) ∧
    (∀ j : ℕ, 0 < j → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      WithLp.ofLp ((U j).grad x) = WithLp.ofLp (u₀.grad x) + (if |v x| < j then G x else 0)) := by
  intro u D
  subst g
  obtain ⟨C, hC, hbound⟩ := uniform_energy hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg ℒ u₀ h₀ α hM U hU
  have hgrad := fun j hj => lifted_gradient u₀ (U j) v G j (Nat.cast_pos.mpr hj)
    (hu j hj) (hv _ _)
  have hs₁ : 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
    nlinarith only [mul_pos (by linarith : 0 < (n : ℝ)) (sub_pos.mpr hp)]
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hi : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hs 1 le_rfl hs₁).1.integrable (by simp)
  have hex (k : ℝ) (hk : 0 < k) :
      ∃ z : SobolevSpace Ω p,
        (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
        ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          {x | |u x| < k}.indicator D) ∧
        (∀ W : ℕ → SobolevSpace Ω p, (∀ j, IsTruncationOf k hk (U j) (W j)) →
          Tendsto W atTop (𝓝 z)) ∧ ‖z.grad‖ ^ p ≤ C * (1 + k) := by
    choose W hW using fun j => (exists_truncation k hk (U j)).exists
    obtain ⟨z, hz, hd, ht, hb⟩ := fixed_limit hΩb u₀ v G U hu hgrad k hk W hW (C * (1 + k))
      (fun j hj => hbound k hk j hj _ (hW j))
    refine ⟨z, hz, hd, fun W' hW' => ?_, hb⟩
    exact ht.congr fun j => eq_of_value ((hW j).1.trans (hW' j).1.symm)
  refine ⟨⟨C, hC, fun k hk => ⟨?_, ?_⟩⟩, ?_, hi.aemeasurable, hs, ?_, hgrad⟩
  · intro j hj w hw
    rw [integral_Lp_norm_rpow]
    exact hbound k hk j hj w hw
  · obtain ⟨z, hz, hd, ht, hb⟩ := hex k hk
    exact ⟨z, hz, hd, ht, by rwa [integral_Lp_norm_rpow]⟩
  · intro k hk H hH
    choose W hW using fun j => (exists_truncation k hk (U j)).exists
    obtain ⟨z, hz, -, ht, -⟩ := hex k hk
    obtain ⟨w, hw⟩ := limit_trace hΩb hΩc hΩL hp hpn (Submodule.Quotient.mk u₀) U
      (fun j hj => (hU j hj).2.2) k hk W hW z (ht W hW) H hH
    exact ⟨w, hw.trans (hz.sub (EventuallyEq.refl _ _))⟩
  · exact finite_rep hΩb hΩc hΩL hp hpn u hi C
      (fun k hk => (hex k hk).imp fun _ h => ⟨h.1, h.2.2.2⟩)

end PLaplace.Paper.prop_lift

end
