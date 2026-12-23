/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module


public import LeanPool.SolaUnique.Paper.Existence.Lift.BoundaryFlux
public import LeanPool.SolaUnique.Paper.Existence.Bdry
public import LeanPool.SolaUnique.Library.DMOP.Products.Bands
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage

/-! # prop:lift#step6

A boundary multiplier gives a representative of the same trace supported in the
tube of the preceding estimate. The error in the comparison is uniform in height.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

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


private theorem tube_estimate (hp : 1 < p)
    (U : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : AEStronglyMeasurable F (volume.restrict (Ω : Set (Fin n → ℝ))))
    {B : ENNReal} (hB : B < ⊤)
    (hF : eLpNorm F (ENNReal.ofReal (p / (p - 1)))
      ((volume.restrict (Ω : Set (Fin n → ℝ))).restrict U) ≤ B)
    (w : SobolevSpace Ω p)
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ U → w.value x = 0)
    (hi : Integrable (fun x => dot (F x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    |∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (w.grad x))| ≤
      (n : ℝ) * B.toReal * ‖w‖ := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have he : ∀ᵐ x ∂m, x ∉ U → dot (F x) (WithLp.ofLp (w.grad x)) = 0 := by
    filter_upwards [hw, grad_zero_on_null_preimage Fact.out
      (memSobolevLoc_of_sobolevSpace Fact.out w) (measure_singleton (0 : ℝ))] with x hx hy hx'
    have h : WithLp.ofLp (w.grad x) = 0 := hy (hx hx')
    rw [h, dot_zero]
  let D := fun x => WithLp.ofLp (w.grad x)
  have hd : MemLp D (ENNReal.ofReal p) m :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp w.grad
  have hD : eLpNorm D (ENNReal.ofReal p) (m.restrict U) ≤ eLpNorm (⇑w.grad) (ENNReal.ofReal p) m
      := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_mono_ae hd.aestronglyMeasurable (Eventually.of_forall fun x => ?_))
    rw [norm_ofLp_eq_len (w.grad x)]
    exact norm_le_len _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero he, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp_rw [ofReal_norm]
  rw [← eLpNorm_one_eq_lintegral_eNorm (hi.restrict (s := U)).aestronglyMeasurable]
  have hle := (eLpNorm_dot_le (p := ENNReal.ofReal (p / (p - 1))) (q := ENNReal.ofReal p)
    (hf.restrict (s := U)) hd.aestronglyMeasurable.restrict).trans
      (mul_le_mul' (mul_le_mul' le_rfl hF) hD)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.ne)
    (Lp.memLp w.grad).eLpNorm_ne_top) hle).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_natCast,
    ← Lp.norm_def]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ w.1) (by positivity)

private theorem boundary_multiplier (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hΓ : frontier (Ω : Set (Fin n → ℝ)) ⊆ U) :
    ∃ (χ : (Fin n → ℝ) → ℝ) (M : SobolevSpace Ω p →L[ℝ] SobolevSpace Ω p),
      Continuous χ ∧ (∀ x ∉ U, χ x = 0) ∧
      ∀ w : SobolevSpace Ω p,
        ((M w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => χ x * w.value x) ∧
        (Submodule.Quotient.mk w : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk (M w) ∧
        (MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          MemLp (M w).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) := by
  have hc : IsCompact (frontier (Ω : Set (Fin n → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (hΩb.closure.subset
        frontier_subset_closure)
  obtain ⟨χ, hχ, hsc, hs, -, V, hV, hΓV, -, h1⟩ := exists_smooth_cutoff_eq_one hU hc hΓ
  have hχ' : MemLp χ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hχ.continuous.memLp_of_hasCompactSupport (μ := volume) hsc).restrict _
  have hG : MemLp (fun x => WithLp.ofLp (smoothGradient χ x)) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (((continuous_smoothGradient hχ).memLp_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_smoothGradient hsc)).restrict _)
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) hχ' hG
    (hasWeakGradient_smooth_compactSupport hχ hsc)
  refine ⟨χ, M, hχ.continuous, fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), ?_⟩
  intro w
  refine ⟨(hM w).1, (Submodule.Quotient.eq _).mpr ?_, fun hw =>
    MemLp.ae_eq (hM w).1.symm (hχ'.mul hw)⟩
  let K := closure (Ω : Set (Fin n → ℝ)) \ V
  have hK : IsCompact K := hΩb.isCompact_closure.diff hV
  have hKΩ : K ⊆ (Ω : Set (Fin n → ℝ)) := by
    intro x hx
    by_contra h
    exact hx.2 (hΓV ⟨hx.1, fun h' => h (interior_subset h')⟩)
  apply mem_zeroTraceSubspace_of_isCompact _ hK hKΩ
  have hw : (w - M w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => w.value x - (M w).value x := Lp.coeFn_sub _ _
  filter_upwards [hw, (hM w).1, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hy hxΩ hx'
  have hxV : x ∈ V := of_not_not fun h => hx' ⟨subset_closure hxΩ, h⟩
  rw [hx, hy, h1 x hxV, one_mul, sub_self]

private theorem localized_action
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (g : TraceSpace Ω hΩb hΩL p)
    (γ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hγ : IsEnergyMeasure .dirichlet Ω hΩb p γ)
    (Y : SobolevSpace Ω p)
    (hY : IsEnergyDirichletSolution Ω hΩb hΩL p a γ ℒ g Y)
    (T : Set (Fin n → ℝ))
    (hs : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂γ.variation, (x : Fin n → ℝ) ∉ T)
    {B : ENNReal} (hB : B < ⊤)
    (hF : eLpNorm (fun x => a x (WithLp.ofLp (Y.grad x)) - Gℒ x)
      (ENNReal.ofReal (conjExponent n p hp hpn))
      ((volume.restrict (Ω : Set (Fin n → ℝ))).restrict T) ≤ B)
    (χ : (Fin n → ℝ) → ℝ) (hχ : Continuous χ) (hχ0 : ∀ x ∉ T, χ x = 0)
    (w z : SobolevSpace Ω p)
    (hw : MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hz : MemLp z.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (he : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => χ x * w.value x)
    (ht : (Submodule.Quotient.mk w : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk z)
    (d : ℝ) (hd : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
      γ hγ Y hY.1 w hw d) :
    |d| ≤ (n : ℝ) * B.toReal * ‖z‖ := by
  obtain ⟨e, he'⟩ := eq_DU.exists_value Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
    γ hγ Y hY.1 z hz
  have hde := (lem_bdry Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
    γ hγ Y hY.1).2.1 w hw z hz ht d e hd he'
  have hp1 := one_lt_two.trans hp
  obtain ⟨wt, hwt⟩ := hd.2.1
  have hzt : IsQuasiRepOn p .dirichlet Ω hΩb hΩL z (fun x => χ x * wt x) := by
    refine rep_of_qc hp1 (DMOP.DR1_qc_comp₂ hp1 (F := fun x y => x * y) continuous_mul
      (DMOP.DR1_qc_of_continuousOn hp1 hχ.continuousOn) hwt.1) ?_
    filter_upwards [he, hwt.2.1] with x hx hy
    rw [hx, hy]
  have hzero : (fun x : ↥(Problem.dirichlet.carrier Ω) => χ x * wt x) =ᵐ[γ.variation] fun _ => 0 :=
    hs.mono fun x hx => by dsimp; rw [hχ0 x hx, zero_mul]
  rw [hde, (he'.2.2 _ hzt).2, VectorMeasure.integral_congr_ae hzero, VectorMeasure.integral_zero,
    sub_zero]
  have hf := (aestronglyMeasurable_comp_of_caratheodory ha.1 ha.2
    ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable Y.grad))).sub hGℒ.aestronglyMeasurable
  exact tube_estimate hp1 T _ hf hB hF z (he.mono fun x hx hx' => by
    simp only [hx, hχ0 x hx', zero_mul]) he'.1

private theorem uniform_zero (d : ℝ → ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ N : ℝ, 0 < N → ∀ j : ℕ, |d N (j+1)| ≤ ε + f N) :
    (∀ N : ℝ, 0 < N → BddAbove (Set.range fun j : ℕ => |d N (j+1)|)) ∧
    Tendsto (fun N => ⨆ j : ℕ, |d N (j+1)|) atTop (𝓝 0) := by
  obtain ⟨f, -, hf⟩ := h 1 zero_lt_one
  have hb (N) (hN : 0 < N) : BddAbove (Set.range fun j : ℕ => |d N (j+1)|) :=
    ⟨1 + f N, by rintro _ ⟨j, rfl⟩; exact hf N hN j⟩
  refine ⟨hb, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨g, hg, hgb⟩ := h (ε / 2) (by positivity)
  filter_upwards [eventually_gt_atTop 0, hg.eventually (gt_mem_nhds (half_pos hε))] with N hN h
  have hn := (abs_nonneg _).trans (le_ciSup (hb N hN) 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (ciSup_le (hgb N hN)).trans_lt (by linarith)

/-- prop:lift#step6. For either sign and any realization of the
vanishing lift ramps of Step 5, the boundary actions tend to zero uniformly in the
positive integer level. The supremum is bounded at each positive height. -/
theorem step6
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (g : TraceSpace Ω hΩb hΩL p)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hM : ∃ M : ENNReal, M < ⊤ ∧ ∀ j : ℕ, 0 < j → (α j).totalVariation Set.univ ≤ M)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set ↥(Problem.dirichlet.carrier Ω), IsCompact K ∧
      ∀ j : ℕ, 0 < j → (α j).totalVariation Kᶜ ≤ ENNReal.ofReal ε)
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, 0 < j → IsEnergyMeasure .dirichlet Ω hΩb p (α j) ∧
      IsEnergyDirichletSolution Ω hΩb hΩL p a (α j) ℒ g (U j))
    (u₀ : SobolevSpace Ω p) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (R : ℝ → SobolevSpace Ω p)
    (hR : ∀ N : ℝ, 0 < N → (R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => σ * DMOP.DF3_ramp σ N (u₀.value x))
    (hb : ∀ N : ℝ, 0 < N → MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ht : Tendsto R atTop (𝓝 0)) :
    ∃ d : ℝ → ℕ → ℝ, (∀ (N : ℝ) (hN : 0 < N) (j : ℕ) (hj : 0 < j),
      IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
        (α j) (hU j hj).1 (U j) (hU j hj).2.1 (R N) (hb N hN) (d N j)) ∧
    (∀ N : ℝ, 0 < N → BddAbove (Set.range fun j : ℕ => |d N (j+1)|)) ∧
    Tendsto (fun N => ⨆ j : ℕ, |d N (j+1)|) atTop (𝓝 0) := by
  have hex := fun (N : ℝ) (hN : 0 < N) (j : ℕ) (hj : 0 < j) =>
    eq_DU.exists_value Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
      (α j) (hU j hj).1 (U j) (hU j hj).2.1 (R N) (hb N hN)
  choose! d hd using hex
  refine ⟨d, hd, uniform_zero d ?_⟩
  intro ε hε
  obtain ⟨K, θ, γ, -, -, -, -, -, -, -, hγ, T, Y, B, ho, hΓ, hdis, hB, hY⟩ :=
    boundary_flux hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq g α hM htight
      (fun j hj => by
        obtain ⟨L, hL, -⟩ := (hU j hj).2.1
        exact ⟨L, hL⟩) ε hε
  obtain ⟨χ, M, hc, h0, hM⟩ := boundary_multiplier (p := p) hΩb hΩL T ho hΓ
  refine ⟨fun N => (n : ℝ) * B.toReal * ‖M (R N)‖, ?_, ?_⟩
  · have hl := (((M.continuous.tendsto _).comp ht).norm.const_mul ((n : ℝ) * B.toReal))
    rw [map_zero, norm_zero, mul_zero] at hl
    exact hl
  intro N hN j
  have hj := Nat.succ_pos j
  obtain ⟨-, hγm, -, hs, hcut⟩ := hγ j
  obtain ⟨hy, hF⟩ := hY j
  obtain ⟨e, he⟩ := eq_DU.exists_value Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
    (γ j) hγm (Y j) hy.1 (R N) (hb N hN)
  have hc' := (lem_bdry Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
    (α (j+1)) (hU _ hj).1 (U (j+1)) (hU _ hj).2.1).2.2 (γ j) hγm (Y j) hy.1
    (hy.2.trans (hU _ hj).2.2.symm) (R N) (hb N hN) (d N (j+1)) e (hd N hN _ hj) he
  have hnorm : (eLpNorm (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal ≤ 1 := by
    rw [eLpNorm_exponent_top (hb N hN).aestronglyMeasurable]
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hR N hN] with x hx
    rw [hx, Real.norm_eq_abs, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num,
      one_mul]
    exact DMOP.DF3_abs_ramp_le _ _ _
  have hsmall : |d N (j+1) - e| ≤ ε := hc'.trans
    ((mul_le_mul hnorm (ENNReal.toReal_le_of_le_ofReal hε.le hcut) ENNReal.toReal_nonneg
      zero_le_one).trans (one_mul ε).le)
  have hsup : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂(γ j).variation, (x : Fin n → ℝ) ∉ T := by
    rw [SignedMeasure.totalVariation_eq_variation] at hs
    have hh : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂(γ j).variation, (x : Fin n → ℝ) ∈
        tsupport θ :=
      ae_iff.mpr hs
    exact hh.mono fun _ hx hx' => Set.disjoint_left.mp hdis hx' hx
  obtain ⟨hm, htr, hmb⟩ := hM (R N)
  have he' := localized_action hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
    g (γ j) hγm (Y j) hy T hsup hB hF χ hc h0 (R N) (M (R N)) (hb N hN)
    (hmb (hb N hN)) hm htr e he
  linarith only [abs_sub_abs_le_abs_sub (d N (j+1)) e, hsmall, he']

end PLaplace.Paper.prop_lift

end
