/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module


public import LeanPool.SolaUnique.Paper.Existence.Lift.Step6
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step5
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Calculus
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Kernel
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator

/-! # prop:lift#step7

At a fixed ramp height the gradient of an approximant is either the limiting gradient
or the gradient of the lift. This gives integrable majorants for both bulk pairings.
The measure terms are treated on the diffuse strip and the two good sets separately.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

variable {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
  {u ut : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
  {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {σ N : ℝ}

private theorem rep_of_qc (hp : 1 < p)
    {w : SobolevSpace Ω p} {f : (Fin n → ℝ) → ℝ}
    (hq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f)
    (he : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) :
    IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w f := by
  refine ⟨hq, he, fun W F hw hF => ?_⟩
  exact Capacity.qe_eq_of_ae_eq hp Ω hq (DMOP.DR1_qc_mono hF.1 (Set.subset_univ _))
    (he.trans (hw.symm.trans (ae_restrict_of_ae hF.2.symm)))


include hΩb hΩL in
private theorem trace_comp (hn : 2 ≤ n) {K : NNReal} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    {w z W Z : SobolevSpace Ω p}
    (hw : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => f (w.value x)))
    (hz : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => f (z.value x)))
    (he : (Submodule.Quotient.mk w : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk z) :
    (Submodule.Quotient.mk W : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk Z := by
  obtain ⟨T, hT, -⟩ := existsUnique_trace hn Ω hΩb hΩL p
  have hk := ker_trace hn Ω hΩb hΩL p T hT
  have ht := (Submodule.Quotient.eq _).mp he
  rw [← hk, LinearMap.mem_ker, map_sub, sub_eq_zero] at ht
  change T w = T z at ht
  apply (Submodule.Quotient.eq _).mpr
  rw [← hk, LinearMap.mem_ker, map_sub, sub_eq_zero]
  have hw' := trace_lipschitz_comp hn Ω hΩb hΩL p T hT hf w W hw
  have hz' := trace_lipschitz_comp hn Ω hΩb hΩL p T hT hf z Z hz
  rw [ht] at hw'
  exact Lp.ext (hw'.trans hz'.symm)

omit [Fact (1 ≤ p)] in
private theorem pair (hp : 1 < p)
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p) :
    Integrable (fun x => dot (F x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  exact integrable_dot hF ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp w.grad)

omit [Fact (1 ≤ p)] in
private theorem flux_mem
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (w : SobolevSpace Ω p) :
    MemLp (fun x => a x (WithLp.ofLp (w.grad x))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hgrow : ∀ᵐ x ∂m, ∀ y, len (a x y) ≤ Λ * (1 + len y ^ (p - 1)) :=
    hg.mono fun _ hx y => (hx y y y).1
  have hB := memLp_flux (one_lt_two.trans hp) ha.1 ha.2 (memLp_const (μ := m) (1 : ℝ))
    hgrow (Lp.memLp w.grad)
  exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hB

omit [Fact (1 ≤ p)] in
private theorem band_pair {F : (Fin n → ℝ) → (Fin n → ℝ)} (hN : 0 < N)
    (w : SobolevSpace Ω p)
    (hw : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x)
    (hi : Integrable (fun x => dot (F x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    let B := {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun y => dot (F y) (D y))
    Integrable B (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), B x) =
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (w.grad x)) := by
  intro B
  have he : B =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => N * dot (F x) (WithLp.ofLp (w.grad x)) := by
    filter_upwards [hw] with x hx
    rw [hx, DMOP.DF3_dot_smul, mul_inv_cancel_left₀ hN.ne']
    unfold B
    by_cases h : x ∈ {y | N < σ * u y ∧ σ * u y < 2 * N}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, dot_zero]
  exact ⟨(hi.const_mul N).congr he.symm, by rw [integral_congr_ae he, integral_const_mul,
    inv_mul_cancel_left₀ hN.ne']⟩

omit [Fact (1 ≤ p)] in
private theorem bulk_limit
    (u₀ : SobolevSpace Ω p) (v : (Fin n → ℝ) → ℝ)
    (U : ℕ → SobolevSpace Ω p)
    (happrox : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (|v x| < (j : ℝ) → (U j).value x = u x ∧ WithLp.ofLp ((U j).grad x) = D x) ∧
      (¬ |v x| < (j : ℝ) → WithLp.ofLp ((U j).grad x) = WithLp.ofLp (u₀.grad x)))
    (σ N : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hi : Integrable (fun x => F x (WithLp.ofLp (u₀.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    let B := {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun y => F y (D y))
    let A := fun j : ℕ => {y | N < σ * (U j).value y ∧ σ * (U j).value y < 2 * N}.indicator
      (fun y => F y (WithLp.ofLp ((U j).grad y)))
    Integrable B (volume.restrict (Ω : Set (Fin n → ℝ))) →
    (∀ j : ℕ, 0 < j → Integrable (A j) (volume.restrict (Ω : Set (Fin n → ℝ)))) →
    Tendsto (fun j => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), A j x)
      atTop (𝓝 (N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), B x)) := by
  intro B A hB hA
  have hh (j : ℕ) (hj : 0 < j) : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (|v x| < (j : ℝ) → A j x = B x) ∧
      ‖A j x‖ ≤ ‖B x‖ + ‖F x (WithLp.ofLp (u₀.grad x))‖ := by
    filter_upwards [happrox j hj] with x hx
    have he (h : |v x| < (j : ℝ)) : A j x = B x := by
      simp only [A, B, Set.indicator, Set.mem_ofPred_eq, (hx.1 h).1, (hx.1 h).2]
      split_ifs <;> rfl
    refine ⟨he, ?_⟩
    by_cases h : |v x| < (j : ℝ)
    · rw [he h]
      exact le_add_of_nonneg_right (norm_nonneg _)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [hx.2 h]
    exact le_add_of_nonneg_left (norm_nonneg _)
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖B x‖ + ‖F x (WithLp.ofLp (u₀.grad x))‖)
    ((eventually_gt_atTop 0).mono fun j hj => (hA j hj).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun j hj => (hh j hj).mono fun _ h => h.2) (hB.norm.add
        hi.norm) ?_
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hh j))] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop |v x|)] with j hj hj'
  exact ((hx j hj).1 hj').symm

private theorem abs_ramp (hσ : σ = 1 ∨ σ = -1) (N t : ℝ) :
    |σ * DMOP.df3Ramp σ N t| ≤ 1 := by
  rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
  exact DMOP.DF3_abs_ramp_le _ _ _

private theorem level_mass {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (β : ℕ → FiniteMeasure X) (b : FiniteMeasure X)
    (hb : Tendsto β atTop (𝓝 b)) (E : ℕ → Set X) (hE : ∀ j, MeasurableSet (E j))
    (ht : Tendsto (fun j => (β j : Measure X) (E j)ᶜ) atTop (𝓝 0))
    (w : ℕ → X → ℝ) (c : ℝ) (hw : ∀ j x, |w j x| ≤ 1)
    (hi : ∀ᶠ j in atTop, Integrable (w j) (β j : Measure X))
    (he : ∀ᶠ j in atTop, ∀ᵐ x ∂(β j : Measure X), x ∈ E j → w j x = c) :
    Tendsto (fun j => ∫ x, w j x ∂(β j : Measure X)) atTop
      (𝓝 (c * (b : Measure X).real Set.univ)) := by
  have hh := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).mul_const (1 + ‖c‖)
  rw [ENNReal.toReal_zero, zero_mul] at hh
  have hz : Tendsto (fun j => (∫ x, w j x ∂(β j : Measure X)) -
      ∫ _x, c ∂(β j : Measure X)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hi, he] with j hj h
    have hφ := integrable_const (μ := (β j : Measure X)) c
    rw [← integral_sub hj hφ]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 := (integrable_const (μ := (β j : Measure X)) (1 + ‖c‖)).indicator (hE j).compl
    refine (integral_mono_ae (hj.sub hφ).norm h1 ?_).trans ?_
    · filter_upwards [h] with x hx
      by_cases hx' : x ∈ E j
      · rw [Set.indicator_of_notMem (not_not.mpr hx'), Pi.sub_apply, hx hx', sub_self, norm_zero]
      rw [Set.indicator_of_mem (show x ∈ (E j)ᶜ from hx')]
      exact (norm_sub_le _ _).trans (add_le_add (by rw [Real.norm_eq_abs]; exact hw j x) le_rfl)
    · rw [integral_indicator_const _ (hE j).compl, smul_eq_mul]
      exact le_rfl
  have hl : Tendsto (fun j => ∫ _x, c ∂(β j : Measure X)) atTop
      (𝓝 (c * (b : Measure X).real Set.univ)) := by
    simp only [integral_const, smul_eq_mul, ← Radon.R5_mass_real]
    rw [mul_comm c]
    exact ((NNReal.continuous_coe.tendsto _).comp hb.mass).mul_const c
  simpa only [sub_add_cancel, zero_add] using hz.add hl

private theorem diffuse_mass {X : Type} [MeasurableSpace X] (μ : SignedMeasure X)
    (w : ℕ → X → ℝ) (u : X → ℝ) (S : ℕ → Set X) (hS : ∀ j, MeasurableSet (S j))
    (h : ∀ᵐ x ∂μ.variation, ∀ᶠ j in atTop, x ∈ S j ∧ w j x = u x)
    (hm : ∀ j : ℕ, 0 < j → AEMeasurable (w j) μ.variation)
    (hσ : σ = 1 ∨ σ = -1) (N : ℝ) :
    let H := fun s => σ * DMOP.df3Ramp σ N s
    (∀ j : ℕ, 0 < j → (μ.restrict (S j)).Integrable (fun x => H (w j x))) ∧
    μ.Integrable (fun x => H (u x)) ∧
    Tendsto (fun j => ∫ᵛ x, H (w j x) ∂<•(μ.restrict (S j))) atTop
      (𝓝 (∫ᵛ x, H (u x) ∂<•μ)) := by
  intro H
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hc : Continuous H := continuous_const.mul (DMOP.DF3_continuous_ramp σ N)
  have hi {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ} (hf : AEMeasurable f m) :
      Integrable (fun x => H (f x)) m :=
    (integrable_const 1).mono' (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_ramp hσ N _)
  have hu : AEMeasurable u μ.variation :=
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hm _ (Nat.succ_pos j)).aestronglyMeasurable)
      (h.mono fun x hx => tendsto_const_nhds.congr' ((tendsto_add_atTop_nat 1).eventually
        (hx.mono fun _ hy => hy.2.symm)))).aemeasurable
  refine ⟨fun j hj => ?_, hi hu, ?_⟩
  · change Integrable _ (μ.restrict (S j)).variation
    rw [VectorMeasure.variation_restrict (hS j)]
    exact (hi (hm j hj)).restrict
  let f := fun j => (S j).indicator (fun x => H (w j x))
  have hmf : ∀ᶠ j in atTop, AEStronglyMeasurable (f j) μ.variation :=
    (eventually_gt_atTop 0).mono fun j hj => (hi (hm j hj)).aestronglyMeasurable.indicator (hS j)
  have ht := VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) hmf
    ⟨1, Eventually.of_forall fun j => Eventually.of_forall fun x =>
      (norm_indicator_le_norm_self _ _).trans (by rw [Real.norm_eq_abs]; exact abs_ramp hσ N _)⟩
    (f := fun x => H (u x)) (h.mono fun x hx => tendsto_const_nhds.congr'
      (hx.mono fun j hj => by simp only [f, Set.indicator_of_mem hj.1, hj.2]))
  exact ht.congr fun j => VectorMeasure.integral_indicator (hS j)

private theorem vanishing_diffuse {X : Type} [MeasurableSpace X] (μ : SignedMeasure X)
    (u : X → ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hi : ∀ N : ℝ, 0 < N → μ.Integrable (fun x => σ * DMOP.df3Ramp σ N (u x))) :
    Tendsto (fun N => ∫ᵛ x, σ * DMOP.df3Ramp σ N (u x) ∂<•μ) atTop (𝓝 0) := by
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have h := VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
    (μ := μ) (f := fun _ => 0) (l := (atTop : Filter ℝ))
    ((eventually_gt_atTop 0).mono fun t ht => (hi t ht).aestronglyMeasurable)
    ⟨1, Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_ramp hσ t _⟩
    (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop |u x|] with t ht
      rw [DMOP.DF3_ramp_eq_zero_of_abs hσ ((abs_nonneg _).trans_lt ht) ht.le, mul_zero]))
  rwa [VectorMeasure.integral_zero] at h

private theorem measure_limit {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (μd : SignedMeasure X) (μp μm : FiniteMeasure X)
    (βp βm : ℝ → FiniteMeasure X)
    (hpβ : Tendsto βp atTop (𝓝 μp)) (hmβ : Tendsto βm atTop (𝓝 μm))
    (α : ℕ → SignedMeasure X)
    (S : ℕ → Set X) (hS : ∀ j, MeasurableSet (S j))
    (hα : ∀ j : ℕ, α j = μd.restrict (S j) + (βp j : Measure X).toSignedMeasure -
      (βm j : Measure X).toSignedMeasure)
    (w : ℕ → X → ℝ) (u : X → ℝ)
    (hm : ∀ j : ℕ, 0 < j → AEMeasurable (w j) μd.variation ∧
      AEMeasurable (w j) (βp j : Measure X) ∧ AEMeasurable (w j) (βm j : Measure X))
    (h : ∀ᵐ x ∂μd.variation, ∀ᶠ j in atTop, x ∈ S j ∧ w j x = u x)
    (Ep Em : ℕ → Set X) (hEp : ∀ j, MeasurableSet (Ep j)) (hEm : ∀ j, MeasurableSet (Em j))
    (hlp : Tendsto (fun j : ℕ => (βp j : Measure X) (Ep j)ᶜ) atTop (𝓝 0))
    (hlm : Tendsto (fun j : ℕ => (βm j : Measure X) (Em j)ᶜ) atTop (𝓝 0))
    (hgp : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂(βp j : Measure X), x ∈ Ep j → (j : ℝ) / 2 < w j x)
    (hgm : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂(βm j : Measure X), x ∈ Em j → (j : ℝ) / 2 < -w j x)
    (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) :
    let H := fun s => σ * DMOP.df3Ramp σ N s
    let b := if σ = 1 then μp else μm
    μd.Integrable (fun x => H (u x)) ∧
    Tendsto (fun j => ∫ᵛ x, H (w j x) ∂<•(α j)) atTop
      (𝓝 ((b : Measure X).real Set.univ + ∫ᵛ x, H (u x) ∂<•μd)) := by
  intro H b
  obtain ⟨hiD, hd, ld⟩ := diffuse_mass μd w u S hS h (fun j hj => (hm j hj).1) hσ N
  have hc : Continuous H := continuous_const.mul (DMOP.DF3_continuous_ramp σ N)
  have hi {m : Measure X} [IsFiniteMeasure m] {j : ℕ} (hj : AEMeasurable (w j) m) :
      Integrable (fun x => H (w j x)) m :=
    (integrable_const 1).mono' (hc.comp_aestronglyMeasurable hj.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_ramp hσ N _)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (4 * N))
  have lp := level_mass (fun j => βp j) μp (hpβ.comp tendsto_natCast_atTop_atTop)
    Ep hEp hlp (fun j x => H (w j x)) (σ * ((1 + σ) / 2)) (fun _ _ => abs_ramp hσ N _)
    ((eventually_gt_atTop 0).mono fun j hj => hi (hm j hj).2.1) (by
      filter_upwards [ht, eventually_gt_atTop 0] with j hj hj'
      filter_upwards [hgp j hj'] with x hx hx'
      unfold H
      rw [DMOP.DF3_ramp_of_gt hσ hN (s := w j x) (by linarith only [hj, hx hx'])])
  have lm := level_mass (fun j => βm j) μm (hmβ.comp tendsto_natCast_atTop_atTop)
    Em hEm hlm (fun j x => H (w j x)) (σ * ((1 - σ) / 2)) (fun _ _ => abs_ramp hσ N _)
    ((eventually_gt_atTop 0).mono fun j hj => hi (hm j hj).2.2) (by
      filter_upwards [ht, eventually_gt_atTop 0] with j hj hj'
      filter_upwards [hgm j hj'] with x hx hx'
      unfold H
      rw [DMOP.DF3_ramp_of_lt hσ hN (s := w j x) (by linarith only [hj, hx hx'])])
  have he : σ * ((1 + σ) / 2) * (μp : Measure X).real Set.univ -
      σ * ((1 - σ) / 2) * (μm : Measure X).real Set.univ = (b : Measure X).real Set.univ := by
    unfold b
    rcases hσ with rfl | rfl <;> norm_num
  have hl := (lp.sub lm).add ld
  rw [he] at hl
  refine ⟨hd, hl.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hs {m : Measure X} [IsFiniteMeasure m] (h' : AEMeasurable (w j) m) :
      m.toSignedMeasure.Integrable (fun x => H (w j x)) := by
    change Integrable _ m.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact hi h'
  have hip := hs (hm j hj).2.1
  have him := hs (hm j hj).2.2
  rw [hα, VectorMeasure.integral_sub_vectorMeasure ((hiD j hj).add_vectorMeasure hip) him,
    VectorMeasure.integral_add_vectorMeasure (hiD j hj) hip, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  unfold H
  ring

private theorem load_limit (hp : 1 < p)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLp G (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (R : ℝ → SobolevSpace Ω p) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun t => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (G x) (WithLp.ofLp ((R t).grad x))) atTop (𝓝 0) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have ht := hR.norm.const_mul ((n : ℝ) * (eLpNorm G (ENNReal.ofReal (p / (p - 1))) m).toReal)
  rw [norm_zero, mul_zero] at ht
  refine squeeze_zero_norm (fun t => ?_) ht
  have hi := pair hp hG (R t)
  let D := fun x => WithLp.ofLp ((R t).grad x)
  have hd : MemLp D (ENNReal.ofReal p) m :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp (R t).grad
  have hD : eLpNorm D (ENNReal.ofReal p) m ≤ eLpNorm (⇑(R t).grad) (ENNReal.ofReal p) m := by
    refine eLpNorm_mono_ae hd.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_ofLp_eq_len ((R t).grad x)]
    exact norm_le_len _
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp_rw [ofReal_norm]
  rw [← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  have hle := (eLpNorm_dot_le (p := ENNReal.ofReal (p / (p - 1))) (q := ENNReal.ofReal p)
    hG.aestronglyMeasurable hd.aestronglyMeasurable).trans (mul_le_mul' le_rfl hD)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hG.eLpNorm_ne_top)
    (Lp.memLp (R t).grad).eLpNorm_ne_top) hle).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_natCast,
    ← Lp.norm_def]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ (R t).val) (by positivity)

private theorem mass_id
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
    (u₀ : SobolevSpace Ω p) (h₀ : Submodule.Quotient.mk u₀ = g)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (hα : IsEnergyMeasure .dirichlet Ω hΩb p α)
    (U : SobolevSpace Ω p) (hU : IsEnergyDirichletSolution Ω hΩb hΩL p a α ℒ g U)
    (Ut : (Fin n → ℝ) → ℝ) (hUt : IsQuasiRepOn p .dirichlet Ω hΩb hΩL U Ut)
    (hN : 0 < N) {K : NNReal} (hK : LipschitzWith K (fun t => σ * DMOP.df3Ramp σ N t))
    (W R : SobolevSpace Ω p)
    (hw : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => σ * DMOP.df3Ramp σ N (U.value x))
    (hwb : MemLp W.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hwg : (fun x => WithLp.ofLp (W.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => N⁻¹ • {y | N < σ * U.value y ∧ σ * U.value y < 2 * N}.indicator
        (fun y => WithLp.ofLp (U.grad y)) x)
    (hr : R.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => σ * DMOP.df3Ramp σ N (u₀.value x))
    (hb : MemLp R.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (d : ℝ) (hd : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq α hα U
        hU.1 R hb d) :
    let B := {y | N < σ * U.value y ∧ σ * U.value y < 2 * N}.indicator
      (fun y => dot (a y (WithLp.ofLp (U.grad y))) (WithLp.ofLp (U.grad y)))
    Integrable B (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    α.Integrable (fun x => σ * DMOP.df3Ramp σ N (Ut (x : Fin n → ℝ))) ∧
    Integrable (fun x => dot (Gℒ x) (WithLp.ofLp (W.grad x))) (volume.restrict (Ω : Set (Fin n →
        ℝ))) ∧
    N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), B x) =
      (∫ᵛ x, σ * DMOP.df3Ramp σ N (Ut (x : Fin n → ℝ)) ∂<•α) +
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (Gℒ x) (WithLp.ofLp (W.grad x))) + d := by
  intro B
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp1 := one_lt_two.trans hp
  have htr := trace_comp (hΩb := hΩb) (hΩL := hΩL) hn hK hw hr (hU.2.trans h₀.symm)
  obtain ⟨e, he⟩ := eq_DU.exists_value Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
    α hα U hU.1 W hwb
  have hed := (lem_bdry Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
    α hα U hU.1).2.1 W hwb R hb htr e d he hd
  have ht : IsQuasiRepOn p .dirichlet Ω hΩb hΩL W
      (fun x => σ * DMOP.df3Ramp σ N (Ut x)) := by
    refine rep_of_qc hp1 (DMOP.DR1_qc_comp (F := fun t => σ * DMOP.df3Ramp σ N t) hK.continuous
        hUt.1) ?_
    filter_upwards [hUt.2.1, hw] with x hx hy
    rw [hx, hy]
  obtain ⟨hi, hI⟩ := he.2.2 _ ht
  have hA := pair hp1 (flux_mem hΩb hp hpn ha hg U) W
  have hG := pair hp1 (F := Gℒ) hGℒ W
  obtain ⟨hB, heq⟩ := band_pair hN W hwg hA
  refine ⟨hB, hi, hG, ?_⟩
  simp_rw [dot_sub_left] at hI
  rw [integral_sub hA hG] at hI
  rw [heq, ← hed, hI]
  ring

private theorem two_limits (d : ℝ → ℕ → ℝ)
    (hs : (∀ N : ℝ, 0 < N → BddAbove (Set.range fun j : ℕ => |d N (j+1)|)) ∧
    Tendsto (fun N => ⨆ j : ℕ, |d N (j+1)|) atTop (𝓝 0))
    (I M L : ℝ → ℝ) (c : ℝ)
    (hM : Tendsto M atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 0))
    (h : ∀ t : ℝ, 0 < t → Tendsto (d t) atTop (𝓝 (I t - (c + M t) - L t))) :
    (∃ Δ : ℝ → ℝ, (∀ t : ℝ, 0 < t → Tendsto (d t) atTop (𝓝 (Δ t)) ∧
      I t = c + M t + L t + Δ t) ∧ Tendsto Δ atTop (𝓝 0)) ∧
    Tendsto I atTop (𝓝 c) := by
  let Δ := fun t => I t - (c + M t) - L t
  have he (t : ℝ) : I t = c + M t + L t + Δ t := by unfold Δ; ring
  have ht : Tendsto Δ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs.2
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs]
    exact le_of_tendsto ((h t ht).abs.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun j => le_ciSup (hs.1 t ht) j)
  refine ⟨⟨Δ, fun t ht => ⟨h t ht, he t⟩, ht⟩, ?_⟩
  have hl := (((tendsto_const_nhds (x := c)).add hM).add hL).add ht
  simp only [add_zero] at hl
  exact hl.congr fun t => (he t).symm

omit [Fact (1 ≤ p)] in
private theorem load_inner_limit (hp : 1 < p)
    (u₀ : SobolevSpace Ω p) (v : (Fin n → ℝ) → ℝ)
    (U : ℕ → SobolevSpace Ω p)
    (happrox : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (|v x| < (j : ℝ) → (U j).value x = u x ∧ WithLp.ofLp ((U j).grad x) = D x) ∧
      (¬ |v x| < (j : ℝ) → WithLp.ofLp ((U j).grad x) = WithLp.ofLp (u₀.grad x)))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : MemLp G (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hN : 0 < N) (R : SobolevSpace Ω p) (W : ℕ → SobolevSpace Ω p)
    (hr : (fun x => WithLp.ofLp (R.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x)
    (hw : ∀ j : ℕ, 0 < j →
      (fun x => WithLp.ofLp ((W j).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * (U j).value y ∧ σ * (U j).value y < 2 * N}.indicator
          (fun y => WithLp.ofLp ((U j).grad y)) x) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), dot (G x) (WithLp.ofLp ((W j).grad x))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (G x) (WithLp.ofLp (R.grad x)))) := by
  obtain ⟨hi, he⟩ := band_pair hN R hr (pair hp hG R)
  have hj := fun j hj => band_pair hN (W j) (hw j hj) (pair hp hG (W j))
  have hl := bulk_limit u₀ v U happrox σ N (fun x z => dot (G x) z)
    (pair hp hG u₀) hi (fun j h => (hj j h).1)
  rw [← he]
  exact hl.congr' ((eventually_gt_atTop 0).mono fun j h => (hj j h).2)

/-- prop:lift#step7. The fixed-height mass identity, the limit of
the boundary actions, the identity for the limiting ramp, and convergence of the
total masses. Here `S` denotes the diffuse strips and `Ep`, `Em` the good level sets.
The hypotheses on these sets record exactly the properties used in the two limits. -/
theorem step7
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
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (μp μm : FiniteMeasure
        ↥(Problem.dirichlet.carrier Ω))
    (βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hpβ : Tendsto βp atTop (𝓝 μp)) (hmβ : Tendsto βm atTop (𝓝 μm))
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (S : ℕ → Set ↥(Problem.dirichlet.carrier Ω)) (hS : ∀ j, MeasurableSet (S j))
    (hα : ∀ j : ℕ, α j = μd.restrict (S j) + (βp j : Measure ↥(Problem.dirichlet.carrier
        Ω)).toSignedMeasure -
      (βm j : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure)
    (Ut : ℕ → (Fin n → ℝ) → ℝ) (ut : (Fin n → ℝ) → ℝ)
    (hm : ∀ j : ℕ, 0 < j → AEMeasurable (fun x : ↥(Problem.dirichlet.carrier Ω) => Ut j x)
        μd.variation ∧
      AEMeasurable (fun x : ↥(Problem.dirichlet.carrier Ω) => Ut j x) (βp j : Measure
          ↥(Problem.dirichlet.carrier Ω)) ∧ AEMeasurable (fun x : ↥(Problem.dirichlet.carrier Ω)
          => Ut j x) (βm j : Measure ↥(Problem.dirichlet.carrier Ω)))
    (h : ∀ᵐ x ∂μd.variation, ∀ᶠ j in atTop, x ∈ S j ∧ Ut j x = ut x)
    (Ep Em : ℕ → Set ↥(Problem.dirichlet.carrier Ω)) (hEp : ∀ j, MeasurableSet (Ep j)) (hEm : ∀
        j, MeasurableSet (Em j))
    (hlp : Tendsto (fun j : ℕ => (βp j : Measure ↥(Problem.dirichlet.carrier Ω)) (Ep j)ᶜ) atTop
        (𝓝 0))
    (hlm : Tendsto (fun j : ℕ => (βm j : Measure ↥(Problem.dirichlet.carrier Ω)) (Em j)ᶜ) atTop
        (𝓝 0))
    (hgp : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂(βp j : Measure ↥(Problem.dirichlet.carrier Ω)), x ∈ Ep j → (j
        : ℝ) / 2 < Ut j x)
    (hgm : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂(βm j : Measure ↥(Problem.dirichlet.carrier Ω)), x ∈ Em j → (j
        : ℝ) / 2 < -Ut j x)
    (u₀ : SobolevSpace Ω p) (v : (Fin n → ℝ) → ℝ)
    (U : ℕ → SobolevSpace Ω p)
    (happrox : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (|v x| < (j : ℝ) → (U j).value x = u x ∧ WithLp.ofLp ((U j).grad x) = D x) ∧
      (¬ |v x| < (j : ℝ) → WithLp.ofLp ((U j).grad x) = WithLp.ofLp (u₀.grad x)))
    (hU : ∀ j, 0 < j → IsEnergyMeasure .dirichlet Ω hΩb p (α j) ∧
      IsEnergyDirichletSolution Ω hΩb hΩL p a (α j) ℒ g (U j))
    (h₀ : Submodule.Quotient.mk u₀ = g)
    (hUt : ∀ j : ℕ, 0 < j → IsQuasiRepOn p .dirichlet Ω hΩb hΩL (U j) (Ut j))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hLip : ∀ N : ℝ, 0 < N → ∃ K : NNReal, LipschitzWith K (fun t => σ * DMOP.df3Ramp σ N t))
    (R : ℝ → SobolevSpace Ω p) (hR : (∀ N : ℝ, 0 < N →
      ((R N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N (u x)) ∧
      MemLp (R N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((R N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator D x))
    (ht : Tendsto R atTop (𝓝 0))
    (W : ℕ → ℝ → SobolevSpace Ω p) (hW : ∀ j : ℕ, (∀ N : ℝ, 0 < N →
      ((W j N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => σ * DMOP.df3Ramp σ N ((U j).value x)) ∧
      MemLp (W j N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp ((W j N).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => N⁻¹ • {y | N < σ * (U j).value y ∧ σ * (U j).value y < 2 * N}.indicator (fun y
            => WithLp.ofLp ((U j).grad y)) x))
    (R₀ : ℝ → SobolevSpace Ω p)
    (hr : ∀ N : ℝ, 0 < N → (R₀ N).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => σ * DMOP.df3Ramp σ N (u₀.value x))
    (hb : ∀ N : ℝ, 0 < N → MemLp (R₀ N).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (d : ℝ → ℕ → ℝ) (hd : (∀ (N : ℝ) (hN : 0 < N) (j : ℕ) (hj : 0 < j),
      IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq
        (α j) (hU j hj).1 (U j) (hU j hj).2.1 (R₀ N) (hb N hN) (d N j)))
    (hs : (∀ N : ℝ, 0 < N → BddAbove (Set.range fun j : ℕ => |d N (j+1)|)) ∧
    Tendsto (fun N => ⨆ j : ℕ, |d N (j+1)|) atTop (𝓝 0)) :
    let B := fun N : ℝ => {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator
      (fun y => dot (a y (D y)) (D y))
    (∀ N : ℝ, 0 < N → Integrable (B N) (volume.restrict (Ω : Set (Fin n → ℝ)))) →
    let b := if σ = 1 then μp else μm
    let I := fun N => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), B N x
    let M := fun N => ∫ᵛ x, σ * DMOP.df3Ramp σ N (ut (x : Fin n → ℝ)) ∂<•μd
    let L := fun N => ∫ x in (Ω : Set (Fin n → ℝ)), dot (Gℒ x) (WithLp.ofLp ((R N).grad x))
    (∀ N : ℝ, 0 < N → ∀ j : ℕ, 0 < j →
    let B := {y | N < σ * (U j).value y ∧ σ * (U j).value y < 2 * N}.indicator
      (fun y => dot (a y (WithLp.ofLp ((U j).grad y))) (WithLp.ofLp ((U j).grad y)))
    Integrable B (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (α j).Integrable (fun x => σ * DMOP.df3Ramp σ N (Ut j (x : Fin n → ℝ))) ∧
    Integrable (fun x => dot (Gℒ x) (WithLp.ofLp ((W j N).grad x))) (volume.restrict (Ω : Set
        (Fin n → ℝ))) ∧
    N⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), B x) =
      (∫ᵛ x, σ * DMOP.df3Ramp σ N (Ut j (x : Fin n → ℝ)) ∂<•(α j)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (Gℒ x) (WithLp.ofLp ((W j N).grad x))) + d N j) ∧
    (∀ N : ℝ, 0 < N → μd.Integrable (fun x => σ * DMOP.df3Ramp σ N (ut (x : Fin n → ℝ))) ∧
      Integrable (fun x => dot (Gℒ x) (WithLp.ofLp ((R N).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    (∃ Δ : ℝ → ℝ, (∀ N : ℝ, 0 < N → Tendsto (d N) atTop (𝓝 (Δ N)) ∧
      I N = (b : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ + M N + L N + Δ N) ∧
      Tendsto Δ atTop (𝓝 0)) ∧
    Tendsto I atTop (𝓝 ((b : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ)) := by
  intro B hB b I M L
  have hp1 := one_lt_two.trans hp
  have hG : MemLp Gℒ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := hGℒ
  have hmeas := fun t (ht : 0 < t) => measure_limit μd μp μm βp βm hpβ hmβ α S hS hα
    (fun j x => Ut j x) (fun x => ut x) hm h Ep Em hEp hEm hlp hlm hgp hgm hσ ht
  have hi := fun (t : ℝ) (ht : 0 < t) (j : ℕ) (hj : 0 < j) =>
    mass_id hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq g u₀ h₀
      (α j) (hU j hj).1 (U j) (hU j hj).2 (Ut j) (hUt j hj) ht (hLip t ht).choose_spec
      (W j t) (R₀ t) (hW j t ht).1 (hW j t ht).2.1 (hW j t ht).2.2 (hr t ht) (hb t ht)
      (d t j) (hd t ht j hj)
  refine ⟨hi, fun t ht => ⟨(hmeas t ht).1, pair hp1 hG (R t)⟩,
    two_limits d hs I M L _ (vanishing_diffuse μd (fun x => ut x) hσ
      (fun t ht => (hmeas t ht).1)) (load_limit hp1 hG R ht) ?_⟩
  intro t ht
  have hlim := bulk_limit u₀ v U happrox σ t (fun x z => dot (a x z) z)
    (pair hp1 (flux_mem hΩb hp hpn ha hg u₀) u₀) (hB t ht) (fun j hj => (hi t ht j hj).1)
  have hload := load_inner_limit hp1 u₀ v U happrox Gℒ hG ht (R t) (fun j => W j t)
    (hR t ht).2.2 (fun j _ => (hW j t ht).2.2)
  refine ((hlim.sub (hmeas t ht).2).sub hload).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have he := (hi t ht j hj).2.2.2
  rw [he]
  ring

end PLaplace.Paper.prop_lift

end
