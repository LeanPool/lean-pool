/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Lift.LevelWeight
public import LeanPool.SolaUnique.Paper.Existence.Lift.WeightedLevelCompactness
public import LeanPool.SolaUnique.Paper.Prelim.DMOPStructure
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.AwayCarrierEnergy
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.MeasureTests
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampLimits
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests

/-! # prop:lift#step3

The two weighted levels cancel on smooth tests. Domination by mutually singular limits
then forces every common subsequential limit to vanish.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

private theorem cancel_limits
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (bp bm wp wm : ℕ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hsing : (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ⟂ₘ (μm : Measure
        ↥(Problem.dirichlet.carrier Ω)))
    (hp : Tendsto bp atTop (𝓝 μp)) (hm : Tendsto bm atTop (𝓝 μm))
    (hpw : ∀ j, (wp j : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ (bp j : Measure
        ↥(Problem.dirichlet.carrier Ω)))
    (hmw : ∀ j, (wm j : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ (bm j : Measure
        ↥(Problem.dirichlet.carrier Ω)))
    (he : ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ (Ω : Set (Fin n → ℝ)) →
      Tendsto (fun j => (∫ x, η (x : Fin n → ℝ) ∂(wp j : Measure ↥(Problem.dirichlet.carrier Ω))) -
        ∫ x, η (x : Fin n → ℝ) ∂(wm j : Measure ↥(Problem.dirichlet.carrier Ω))) atTop (𝓝 0)) :
    Tendsto (fun j => ((wp j).mass, (wm j).mass)) atTop (𝓝 (0, 0)) := by
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) := Ω.isOpen.locallyCompactSpace
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨k, P, M, hk, hP, hM, hPm, hMm, hple, hmle⟩ :=
    weighted_level_compactness (bp ∘ s) (bm ∘ s) (wp ∘ s) (wm ∘ s) μp μm
      (hp.comp hs) (hm.comp hs) (fun j => hpw _) (fun j => hmw _) id strictMono_id
  have heq : (P : Measure ↥(Problem.dirichlet.carrier Ω)) = (M : Measure
      ↥(Problem.dirichlet.carrier Ω)) := by
    refine Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
      (DMOP.DL1_ext_of_tests hΩb _ _ ?_)
    intro η hη hc hsupp
    rw [VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
    obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hc
    let ψ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ :=
      ⟨⟨fun x => η x, hη.continuous.comp continuous_subtype_val⟩,
        ⟨C + C, fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hC _) (hC _))⟩⟩
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hP ψ).sub
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hM ψ))
      ((he η hη hc hsupp).comp (hs.comp hk.tendsto_atTop)))
  have hz : (P : Measure ↥(Problem.dirichlet.carrier Ω)) = 0 := by
    rw [← Measure.MutuallySingular.self_iff]
    exact hsing.mono hple (heq.le.trans hmle)
  have hp0 : P.mass = 0 := by
    rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_mass, hz, Measure.coe_zero, Pi.zero_apply]
  have hm0 : M.mass = 0 := by
    rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_mass, ← heq, hz, Measure.coe_zero,
      Pi.zero_apply]
  rw [hp0] at hPm
  rw [hm0] at hMm
  exact ⟨k, hPm.prodMk_nhds hMm⟩

private theorem weighted_integral {X : Type} [MeasurableSpace X] (β θ : FiniteMeasure X)
    (ζ : X → ℝ) (hζ : Measurable ζ) (h0 : ∀ x, 0 ≤ ζ x)
    (hθ : (θ : Measure X) = (β : Measure X).withDensity (fun x => ENNReal.ofReal (ζ x)))
    (η : X → ℝ) :
    (∫ x, η x ∂(θ : Measure X)) = ∫ x, η x * ζ x ∂(β : Measure X) := by
  rw [hθ, integral_withDensity_eq_integral_toReal_smul₀ hζ.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul, mul_comm]

private theorem weighted_tail {X : Type} [MeasurableSpace X] (β θ : ℕ → FiniteMeasure X)
    (ζ : ℕ → X → ℝ) (hζ : ∀ j, Measurable (ζ j)) (h0 : ∀ j x, 0 ≤ ζ j x)
    (hθ : ∀ j, (θ j : Measure X) = (β j : Measure X).withDensity
      (fun x => ENNReal.ofReal (ζ j x)))
    (hlim : Tendsto (fun j => (θ j).mass) atTop (𝓝 0)) (A : ℕ → Set X)
    (hAm : ∀ j, MeasurableSet (A j)) (hA : ∀ j, 0 < j → ∀ x ∈ A j, ζ j x = 1) :
    Tendsto (fun j => ∫ x, ζ j x ∂(β j : Measure X)) atTop (𝓝 0) ∧
    Tendsto (fun j => (β j : Measure X) (A j)) atTop (𝓝 0) := by
  constructor
  · have h := (NNReal.continuous_coe.tendsto _).comp hlim
    rw [NNReal.coe_zero] at h
    refine h.congr fun j => ?_
    have he := weighted_integral (β j) (θ j) (ζ j) (hζ j) (h0 j) (hθ j) (fun _ => 1)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at he
    exact (Radon.R5_mass_real (θ j)).trans he
  · have h := ENNReal.tendsto_coe.mpr hlim
    simp only [FiniteMeasure.ennreal_mass, ENNReal.coe_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [hθ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (show (β j : Measure X) (A j) ≤ ∫⁻ _ in A j, (1 : ENNReal) ∂(β j : Measure X)
      by simp).trans (le_trans ?_ (setLIntegral_le_lintegral (A j) _))
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (hAm j)] with x hx
    rw [hA j hj x hx, ENNReal.ofReal_one]

private theorem flux_bound (hp : 2 < p) (hpn : p < n)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {ν Λ : ℝ} {κ : (Fin n → ℝ) → ℝ}
    (ha : SatisfiesDMOPStructure Ω p hp hpn a ν Λ κ)
    (w z : SobolevSpace Ω p)
    (hi : Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ‖∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x))‖ ≤
    ‖Λ‖ * ((eLpNorm κ (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal + ‖w.grad‖ ^ (p - 1)) * ‖z.grad‖ := by
  have hp1 : 1 < p := by linarith
  let q := ENNReal.ofReal (p / (p - 1))
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : q.HolderConjugate (ENNReal.ofReal p) :=
    ((Real.HolderConjugate.conjExponent hp1).symm).ennrealOfReal
  let A := fun x => len (a x (WithLp.ofLp (w.grad x)))
  have hb : eLpNorm A q m ≤ ‖Λ‖ₑ * (eLpNorm κ q m + ENNReal.ofReal (‖w.grad‖ ^ (p - 1))) :=
    DMOP.DE1_flux_eLpNorm_le hp1 ha.1
      (ha.2.2.2.2.mono fun _ hx => ⟨hx.1, fun z => (hx.2.1 z).2⟩) w
  have hk := ha.2.2.2.1.eLpNorm_ne_top
  have ht := ENNReal.mul_ne_top (show ‖Λ‖ₑ ≠ ⊤ from eNorm_ne_top) (ENNReal.add_ne_top.mpr
    ⟨hk, ENNReal.ofReal_ne_top (r := ‖w.grad‖ ^ (p - 1))⟩)
  have he := ENNReal.mul_ne_top ht (Lp.memLp z.grad).eLpNorm_ne_top
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp_rw [ofReal_norm]
  rw [← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  refine (ENNReal.toReal_mono he (le_trans ?_ (mul_le_mul_left hb _))).trans ?_
  · refine (eLpNorm_mono_ae hi.aestronglyMeasurable
      (g := A • (⇑z.grad)) (Eventually.of_forall fun x => ?_)).trans
      (eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one)
    change _ ≤ ‖A x • z.grad x‖
    rw [norm_smul, Real.norm_of_nonneg (len_nonneg _), Real.norm_eq_abs]
    have h := abs_dot_le (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x))
    rw [len_eq_euclideanNorm (WithLp.ofLp (z.grad x))] at h
    exact h
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm,
      ENNReal.toReal_add hk ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      Lp.norm_def]
    exact le_rfl

omit [Fact (1 ≤ p)] in
private theorem decay (hp : 1 < p) (L K B D : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j : ℕ => L * (K + ((j : ℝ) * B) ^ ((p - 1) / p)) * (D / j))
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have h := (tendsto_rpow_neg_atTop (one_div_pos.mpr hp0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := (tendsto_const_nhds (x := L * K * D) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add
      (h.const_mul (L * B ^ ((p - 1) / p) * D))
  rw [mul_zero, add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  dsimp only [Function.comp_apply]
  rw [show -(1 / p) = (p - 1) / p - 1 by field_simp; ring,
    Real.rpow_sub_one hj'.ne', Real.mul_rpow hj'.le hB]
  ring

private theorem diffuse_limit {X : Type} [MeasurableSpace X] (μ : SignedMeasure X)
    (η t : X → ℝ) (hη : Measurable η) (ht : Measurable t) {C : ℝ} (hb : ∀ x, ‖η x‖ ≤ C)
    (E : ℕ → Set X) (hE : ∀ j, MeasurableSet (E j)) :
    Tendsto (fun j : ℕ => ∫ᵛ x, η x * min 1 (2 * |t x| / j) ∂<•(μ.restrict (E j)))
      atTop (𝓝 0) := by
  let F := fun j : ℕ => (E j).indicator (fun x => η x * min 1 (2 * |t x| / j))
  have hb' (j : ℕ) (x : X) : |F j x| ≤ ‖η x‖ * (2 * |t x| / j) ∧ |F j x| ≤ C := by
    have hh := hb x
    have hC := (norm_nonneg _).trans hh
    by_cases hx : x ∈ E j
    · simp only [F, Set.indicator_of_mem hx, abs_mul, abs_of_nonneg
        (show 0 ≤ min 1 (2 * |t x| / (j : ℝ)) by positivity)]
      rw [← Real.norm_eq_abs (η x)]
      exact ⟨mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _),
        (mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)).trans hh⟩
    · simp only [F, Set.indicator_of_notMem hx, abs_zero]
      exact ⟨by positivity, hC⟩
  have h := DMOP.DL1_tendsto_vint μ (F := F) (f := fun _ => 0)
    (fun j => (hη.mul (measurable_const.min
      ((measurable_const.mul (continuous_abs.measurable.comp ht)).div_const _))).indicator (hE j))
    (fun j x => (hb' j x).2) (fun x => by
      have h := ((tendsto_const_nhds (x := 2 * |t x|)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ‖η x‖
      rw [mul_zero] at h
      exact squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact (hb' j x).1) h)
  rw [VectorMeasure.integral_zero] at h
  exact h.congr fun j => VectorMeasure.integral_indicator (hE j)

variable {hn : 2 ≤ n} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
  {hp1 : 1 < p}
  {a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
  {V : (Fin n → ℝ) → EReal}
  {μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
  {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
  {βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
  {u₀ : SobolevSpace Ω p} {u₀t ut : (Fin n → ℝ) → ℝ}

private theorem energy_rate (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {κ : (Fin n → ℝ) → ℝ}
    (ha : SatisfiesDMOPStructure Ω p hp hpn a₀ ν Λ κ)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm)
    (hT : DMOP.TruncationRep hn Ω hΩb p hp1 v G V)
    (hLL : DMOP.LevelLaws hn Ω hΩb p hp1 a₀ μd μp μm v G V βp βm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, 0 < j → ∃ w : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |v x| < (j : ℝ)}.indicator G ∧
      ‖w.grad‖ ^ (p - 1) ≤ ((j : ℝ) * B) ^ ((p - 1) / p) := by
  have hν := ha.2.1
  have : IsFiniteMeasure μd.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hdiff := hd.2.1
  rw [SignedMeasure.totalVariation_eq_variation] at hdiff
  have mass {β : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
      {b : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)} (hb : Tendsto β atTop (𝓝 b)) :
      Tendsto (fun j : ℕ => (β j : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ)
        atTop (𝓝 (b.mass : ℝ)) := by
    simp_rw [← Radon.R5_mass_real]
    exact (NNReal.continuous_coe.tendsto _).comp (hb.mass.comp tendsto_natCast_atTop_atTop)
  obtain ⟨B, hB⟩ := ((((tendsto_const_nhds (x := μd.variation.real Set.univ)).add
    (mass hLL.2.2.1)).add (mass hLL.2.2.2.1)).div_const ν).bddAbove_range
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro j hj
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  obtain ⟨w, hw, hv, hG, hq⟩ := hT.2.2.2.2 _ hj'
  refine ⟨w, hG, ?_⟩
  have he := DMOP.DR1_energy hp1 hLL
    (ha.2.2.2.2.mono fun _ hx z => (hx.2.1 z).1) hdiff hj' hw hv hG hq
  have he' : ‖w.grad‖ ^ p ≤ j * max B 0 := by
    rw [mul_comm ν] at he
    have hh := (le_div_iff₀ hν).mpr he
    rw [mul_div_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ((hB (Set.mem_range_self j)).trans
      (le_max_left _ _)) hj'.le)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) he' (by have := hp1; positivity))
  rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by linarith : p ≠ 0)]

private theorem cancel_tests
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {κ : (Fin n → ℝ) → ℝ}
    (ha : SatisfiesDMOPStructure Ω p hp hpn a₀ ν Λ κ)
    (hz : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a₀ x 0 = 0)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm)
    (hT : DMOP.TruncationRep hn Ω hΩb p hp1 v G V)
    (hLL : DMOP.LevelLaws hn Ω hΩb p hp1 a₀ μd μp μm v G V βp βm)
    (h₀ : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL u₀ u₀t)
    (hm : Measurable u₀t)
    (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ (Ω : Set (Fin n → ℝ))) :
    Tendsto (fun j : ℕ =>
      (∫ x, η (x : Fin n → ℝ) * min 1 (2 * |u₀t x| / j)
        ∂(βp j : Measure ↥(Problem.dirichlet.carrier Ω))) -
      ∫ x, η (x : Fin n → ℝ) * min 1 (2 * |u₀t x| / j)
        ∂(βm j : Measure ↥(Problem.dirichlet.carrier Ω))) atTop (𝓝 0) := by
  let E := fun j : ℕ => {x : ↥(Problem.dirichlet.carrier Ω) |
    ((-(j : ℝ) : ℝ) : EReal) < V x ∧ V x < ((j : ℝ) : EReal)}
  obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hc
  have hlim := diffuse_limit μd (fun x => η x) (fun x => u₀t x)
    (hη.continuous.measurable.comp measurable_subtype_coe) (hm.comp measurable_subtype_coe)
    (fun x => hC x) E (fun j => (measurableSet_lt measurable_const hLL.1).inter
      (measurableSet_lt hLL.1 measurable_const))
  obtain ⟨B, hB, he⟩ := energy_rate hp hpn ha hd hT hLL
  have hη' : MemLp η ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hη.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict _
  have hH : MemLp (fun x => WithLp.ofLp (smoothGradient η x)) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (((continuous_smoothGradient hη).memLp_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_smoothGradient hc)).restrict _)
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) hη' hH
    (hasWeakGradient_smooth_compactSupport hη hc)
  let K := (eLpNorm κ (ENNReal.ofReal (p / (p - 1)))
    (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
  have ht := decay hp1 ‖Λ‖ K B (‖M‖ * (2 * ‖u₀‖)) hB
  suffices hh : Tendsto (fun j : ℕ =>
      (∫ᵛ x, η (x : Fin n → ℝ) * min 1 (2 * |u₀t x| / j) ∂<•(μd.restrict (E j))) +
      ((∫ x, η (x : Fin n → ℝ) * min 1 (2 * |u₀t x| / j)
        ∂(βp j : Measure ↥(Problem.dirichlet.carrier Ω))) -
      ∫ x, η (x : Fin n → ℝ) * min 1 (2 * |u₀t x| / j)
        ∂(βm j : Measure ↥(Problem.dirichlet.carrier Ω)))) atTop (𝓝 0) by
    simpa only [add_sub_cancel_left, sub_zero] using hh.sub hlim
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  obtain ⟨w, hw, hwg⟩ := he j hj
  obtain ⟨z, -, hzb, hzn, hzq, -, -⟩ := level_weight hp1 hΩb hΩL u₀ u₀t h₀ _ hj'
  have hzero := mem_zeroTraceSubspace_of_isCompact (M z) hc hs
    ((hM z).1.mono fun x hx hx' => by simp only [hx, image_eq_zero_of_notMem_tsupport hx',
        zero_mul])
  have hmb : MemLp (M z).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    MemLp.ae_eq (hM z).1.symm (hη'.mul hzb)
  have hq := DMOP.DR1_qc_comp₂ hp1 (F := fun a b => a * b) continuous_mul
    (DMOP.DR1_qc_of_continuousOn hp1 hη.continuous.continuousOn) hzq.1
  obtain ⟨hi, -, -, -, hx⟩ := hLL.2.2.2.2 _ hj' _ hzero hmb _ hq
    (by filter_upwards [hzq.2.1, (hM z).1] with x hx hy; rw [hy, hx])
  have hEq : {x | |v x| < (j : ℝ)}.indicator
      (fun x => dot (a₀ x (G x)) (WithLp.ofLp ((M z).grad x))) =ᵐ[
        volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => dot (a₀ x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((M z).grad x))) := by
    filter_upwards [hw, hz] with x hx hy
    rw [hx]
    by_cases h : x ∈ {x | |v x| < (j : ℝ)}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, hy]
      simp [dot]
  rw [← add_sub_assoc, ← hx, integral_congr_ae hEq]
  refine (flux_bound hp hpn ha w (M z) (hi.congr hEq)).trans ?_
  have hgrad : ‖(M z).grad‖ ≤ ‖M‖ * (2 * ‖u₀‖) / j :=
    calc
      _ ≤ ‖M z‖ := WithLp.norm_snd_le _ (M z).1
      _ ≤ ‖M‖ * ‖z‖ := M.le_opNorm z
      _ ≤ ‖M‖ * (2 / j * ‖u₀‖) := mul_le_mul_of_nonneg_left hzn M.opNorm_nonneg
      _ = _ := by ring
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hwg K) (norm_nonneg _))
    hgrad (norm_nonneg _) (by unfold K; positivity)

private theorem good_tail {X : Type} [MeasurableSpace X] (β : ℕ → Measure X)
    (A B : ℕ → Set X) (h : Tendsto (fun j => β j (A j)) atTop (𝓝 0))
    (hb : ∀ j, 0 < j → β j (B j)ᶜ = 0) :
    Tendsto (fun j => β j (B j ∩ (A j)ᶜ)ᶜ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [Set.compl_inter, compl_compl]
  exact (measure_union_le _ _).trans (by rw [hb j hj, zero_add])

private theorem weights (β : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (h₀ : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL u₀ u₀t) (hp : 1 < p) :
    ∃ θ : ℕ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω), ∀ j : ℕ,
      (θ j : Measure ↥(Problem.dirichlet.carrier Ω)) =
        (β j : Measure ↥(Problem.dirichlet.carrier Ω)).withDensity
          (fun x => ENNReal.ofReal (min 1 (2 * |u₀t x| / j))) ∧
      (θ j : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ (β j : Measure
          ↥(Problem.dirichlet.carrier Ω)) := by
  have hex : ∀ j : ℕ, ∃ θ : FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
      (θ : Measure ↥(Problem.dirichlet.carrier Ω)) =
        (β j : Measure ↥(Problem.dirichlet.carrier Ω)).withDensity
          (fun x => ENNReal.ofReal (min 1 (2 * |u₀t x| / j))) ∧
      (θ : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ (β j : Measure ↥(Problem.dirichlet.carrier
          Ω)) := by
    intro j
    by_cases hj : 0 < j
    · obtain ⟨_, -, -, -, -, -, h⟩ := level_weight hp hΩb hΩL u₀ u₀t h₀ _ (Nat.cast_pos.mpr hj)
      exact h _
    · have : j = 0 := by omega
      subst j
      exact ⟨0, by simp, (show (0 : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ _ from bot_le)⟩
  choose θ hθ using hex
  exact ⟨θ, hθ⟩

/-- prop:lift#step3. The common weight has vanishing integral for both
signs. The exceptional pieces have vanishing mass and the two lifts agree on the good
pieces. The shifted representative is written in the extended-real notation of (D-c). -/
theorem step3
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {κ : (Fin n → ℝ) → ℝ}
    (ha : SatisfiesDMOPStructure Ω p hp hpn a₀ ν Λ κ)
    (hz : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a₀ x 0 = 0)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm)
    (hT : DMOP.TruncationRep hn Ω hΩb p hp1 v G V)
    (hLL : DMOP.LevelLaws hn Ω hΩb p hp1 a₀ μd μp μm v G V βp βm)
    (h₀ : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL u₀ u₀t)
    (hm : Measurable u₀t)
    (Ut : ℕ → (Fin n → ℝ) → ℝ)
    (hU : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ∀ j : ℕ, ∀ hj : 0 < j,
      Ut j x = u₀t x + trunc j (Nat.cast_pos.mpr hj) (V x).toReal))
    (hu : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ut x = u₀t x + (V x).toReal)) :
    let ζ := fun (j : ℕ) (x : ↥(Problem.dirichlet.carrier Ω)) => min 1 (2 * |u₀t x| / j)
    let bad := fun j : ℕ => {x : ↥(Problem.dirichlet.carrier Ω) | (j : ℝ) / 2 ≤ |u₀t x|}
    let good := fun (σ : ℝ) (j : ℕ) => {x : ↥(Problem.dirichlet.carrier Ω) |
      V x = ((σ * j : ℝ) : EReal) ∧ |u₀t x| < (j : ℝ) / 2}
    (Tendsto (fun j : ℕ => ∫ x, ζ j x ∂(βp j : Measure ↥(Problem.dirichlet.carrier Ω)))
      atTop (𝓝 0) ∧
     Tendsto (fun j : ℕ => ∫ x, ζ j x ∂(βm j : Measure ↥(Problem.dirichlet.carrier Ω)))
      atTop (𝓝 0)) ∧
    (Tendsto (fun j : ℕ => (βp j : Measure ↥(Problem.dirichlet.carrier Ω)) (bad j))
      atTop (𝓝 0) ∧
     Tendsto (fun j : ℕ => (βm j : Measure ↥(Problem.dirichlet.carrier Ω)) (bad j))
      atTop (𝓝 0)) ∧
    (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j : ℕ, 0 < j →
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x =>
        V x = ((σ * j : ℝ) : EReal) → |u₀t x| < (j : ℝ) / 2 →
        Ut j x = ut x ∧ ut x = u₀t x + σ * j ∧ (j : ℝ) / 2 < σ * ut x)) ∧
    Tendsto (fun j : ℕ => (βp j : Measure ↥(Problem.dirichlet.carrier Ω)) (good 1 j)ᶜ)
      atTop (𝓝 0) ∧
    Tendsto (fun j : ℕ => (βm j : Measure ↥(Problem.dirichlet.carrier Ω)) (good (-1) j)ᶜ)
      atTop (𝓝 0) := by
  intro ζ bad good
  obtain ⟨P, hP⟩ := weights βp h₀ hp1
  obtain ⟨M, hM⟩ := weights βm h₀ hp1
  have he := continuous_abs.measurable.comp (hm.comp
    (measurable_subtype_coe (p := fun x => x ∈ Problem.dirichlet.carrier Ω)))
  have hζ (j : ℕ) : Measurable (ζ j) :=
    measurable_const.min ((measurable_const.mul he).div_const _)
  have h0 (j : ℕ) (x) : 0 ≤ ζ j x := by unfold ζ; positivity
  have hlim := cancel_limits hΩb (fun j => βp j) (fun j => βm j) P M μp μm hd.2.2.1
    (hLL.2.2.1.comp tendsto_natCast_atTop_atTop)
    (hLL.2.2.2.1.comp tendsto_natCast_atTop_atTop)
    (fun j => (hP j).2) (fun j => (hM j).2) (by
      intro η hη hc hs
      refine (cancel_tests hp hpn ha hz hd hT hLL h₀ hm η hη hc hs).congr fun j => ?_
      rw [weighted_integral _ _ _ (hζ j) (h0 j) (hP j).1,
          weighted_integral _ _ _ (hζ j) (h0 j) (hM j).1])
  have hb (j) : MeasurableSet (bad j) := measurableSet_le measurable_const he
  have h1 (j : ℕ) (hj : 0 < j) : ∀ x ∈ bad j, ζ j x = 1 := by
    intro x hx
    change (j : ℝ) / 2 ≤ |u₀t x| at hx
    exact min_eq_left ((le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr (by linarith))
  obtain ⟨hp', bp⟩ := weighted_tail (fun j => βp j) P ζ hζ h0 (fun j => (hP j).1)
    ((continuous_fst.tendsto _).comp hlim) bad hb h1
  obtain ⟨hm', bm⟩ := weighted_tail (fun j => βm j) M ζ hζ h0 (fun j => (hM j).1)
    ((continuous_snd.tendsto _).comp hlim) bad hb h1
  refine ⟨⟨hp', hm'⟩, ⟨bp, bm⟩, ?_, ?_, ?_⟩
  · intro σ hσ j hj
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    refine isPolar_of_subset (isPolar_union hp1 hU hu) ?_
    rintro x ⟨hx, hbad⟩
    by_contra h
    obtain ⟨hUx, hux⟩ := not_or.mp h
    have h₁ := (of_not_not fun hne => hUx ⟨hx, hne⟩) j hj
    have h₂ := of_not_not fun hne => hux ⟨hx, hne⟩
    apply hbad
    intro hv hsmall
    rw [hv, EReal.toReal_coe] at h₁ h₂
    rw [h₁, h₂]
    obtain ⟨hl, hr⟩ := abs_lt.mp hsmall
    rcases hσ with rfl | rfl
    · simp [trunc]
      linarith
    · simp [trunc]
      linarith
  · simpa only [good, one_mul, bad, Set.compl_ofPred, not_le, Set.ofPred_and] using
      good_tail (fun j => (βp j : Measure ↥(Problem.dirichlet.carrier Ω))) bad (fun j => {x :
          ↥(Problem.dirichlet.carrier Ω) | V x = ((j : ℝ) : EReal)}) bp
        (fun j hj => (hLL.2.1 _ (Nat.cast_pos.mpr hj)).2.1)
  · simpa only [good, neg_one_mul, bad, Set.compl_ofPred, not_le, Set.ofPred_and] using
      good_tail (fun j => (βm j : Measure ↥(Problem.dirichlet.carrier Ω))) bad (fun j => {x :
          ↥(Problem.dirichlet.carrier Ω) | V x = ((-(j : ℝ) : ℝ) : EReal)}) bm
        (fun j hj => (hLL.2.1 _ (Nat.cast_pos.mpr hj)).2.2)

end PLaplace.Paper.prop_lift

end
