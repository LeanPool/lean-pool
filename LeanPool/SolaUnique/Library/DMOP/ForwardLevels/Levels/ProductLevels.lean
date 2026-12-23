/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.ExactLevel
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityEnergy
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague

/-!
# Narrow limits and the product-to-level implication

Narrow convergence of the level measures and quasi-everywhere finiteness
complete the implication from products to exact levels.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

open scoped ZeroAtInfty NNReal CompactlySupported BoundedContinuousFunction

/-! ### Narrow limits -/

/-- Finite measures `β t` converge narrowly to `m` as `t → ∞` when their masses converge to that
of `m` and every compactly supported continuous test is uniformly approximated by bounded
continuous tests along which the integrals converge: vague convergence by an `ε/3` argument, then
`PLaplace.Radon.narrow_of_vague_mass`. -/
theorem DL1_narrow {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (β : ℝ → FiniteMeasure X) (m : FiniteMeasure X)
    (happrox : ∀ φ : C_c(X, ℝ), ∀ δ : ℝ, 0 < δ → ∃ ψ : X →ᵇ ℝ, (∀ x, |φ x - ψ x| ≤ δ) ∧
      Tendsto (fun t => ∫ x, ψ x ∂(β t : Measure X)) atTop (𝓝 (∫ x, ψ x ∂(m : Measure X))))
    (hmass : Tendsto (fun t => (β t : Measure X).real Set.univ) atTop
      (𝓝 ((m : Measure X).real Set.univ))) :
    Tendsto β atTop (𝓝 m) := by
  have hmr : ∀ μ' : FiniteMeasure X, (μ'.mass : ℝ) = (μ' : Measure X).real Set.univ :=
    fun μ' => by rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hmassβ : Tendsto (fun t => (β t).mass) atTop (𝓝 m.mass) := by
    rw [← NNReal.tendsto_coe, hmr m]
    exact hmass.congr fun t => (hmr (β t)).symm
  refine Radon.narrow_of_vague_mass (fun φ => ?_) hmassβ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := (m : Measure X).real Set.univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hδ : 0 < ε / (3 * (M + 2)) := by positivity
  obtain ⟨ψ, hψ, hψt⟩ := happrox φ _ hδ
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  filter_upwards [Metric.tendsto_nhds.1 hψt (ε / 3) (by positivity),
    hmass.eventually (gt_mem_nhds (show M < M + 1 by linarith))] with t h1 h2
  have hφi : Integrable (fun x => φ x) (β t : Measure X) :=
    (integrable_const Cφ).mono' φ.continuous.aestronglyMeasurable (Eventually.of_forall hCφ)
  have hψi : Integrable (fun x => ψ x) (β t : Measure X) :=
    (integrable_const ‖ψ‖).mono' ψ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ψ.norm_coe_le_norm x)
  have hφm : Integrable (fun x => φ x) (m : Measure X) :=
    (integrable_const Cφ).mono' φ.continuous.aestronglyMeasurable (Eventually.of_forall hCφ)
  have hψm : Integrable (fun x => ψ x) (m : Measure X) :=
    (integrable_const ‖ψ‖).mono' ψ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ψ.norm_coe_le_norm x)
  have e1 : |∫ x, φ x ∂(β t : Measure X) - ∫ x, ψ x ∂(β t : Measure X)| ≤
      ε / (3 * (M + 2)) * (M + 1) := by
    rw [← integral_sub hφi hψi]
    have h := norm_integral_le_of_norm_le_const (μ := (β t : Measure X))
      (f := fun x => φ x - ψ x) (C := ε / (3 * (M + 2)))
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψ x)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left h2.le hδ.le)
  have e2 : |∫ x, ψ x ∂(m : Measure X) - ∫ x, φ x ∂(m : Measure X)| ≤
      ε / (3 * (M + 2)) * M := by
    rw [← integral_sub hψm hφm]
    have h := norm_integral_le_of_norm_le_const (μ := (m : Measure X))
      (f := fun x => ψ x - φ x) (C := ε / (3 * (M + 2)))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hψ x)
    rwa [Real.norm_eq_abs] at h
  have e3 : ε / (3 * (M + 2)) * (M + 1) + ε / (3 * (M + 2)) * M < 2 * ε / 3 := by
    rw [← mul_add, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.dist_eq] at h1 ⊢
  have t1 := abs_sub_le (∫ x, φ x ∂(β t : Measure X)) (∫ x, ψ x ∂(β t : Measure X))
    (∫ x, φ x ∂(m : Measure X))
  have t2 := abs_sub_le (∫ x, ψ x ∂(β t : Measure X)) (∫ x, ψ x ∂(m : Measure X))
    (∫ x, φ x ∂(m : Measure X))
  linarith

theorem DL1_ev_not_le_top {e : EReal} (he : e ≠ ⊤) :
    ∀ᶠ k : ℝ in atTop, ¬ ((k : EReal) ≤ e) := by
  induction e using EReal.rec with
  | bot => exact Eventually.of_forall fun k h => (not_le.2 (EReal.bot_lt_coe k)) h
  | top => exact absurd rfl he
  | coe t =>
    exact (eventually_gt_atTop t).mono fun k hk h => (not_le.2 hk) (EReal.coe_le_coe_iff.1 h)

theorem DL1_ev_not_le_bot {e : EReal} (he : e ≠ ⊥) :
    ∀ᶠ k : ℝ in atTop, ¬ (e ≤ ((-k : ℝ) : EReal)) := by
  induction e using EReal.rec with
  | bot => exact absurd rfl he
  | top => exact Eventually.of_forall fun k h => (not_le.2 (EReal.coe_lt_top _)) h
  | coe t =>
    exact (eventually_gt_atTop (-t)).mono fun k hk h => by
      have := EReal.coe_le_coe_iff.1 h
      linarith

/-- `∫_{U ≥ k} g dν → 0` as `k → ∞` when `U < ∞` `|ν|`-a.e. and `g` is bounded measurable. -/
theorem DL1_lim_up_set {X : Type*} [MeasurableSpace X] (ν : SignedMeasure X) {V : X → EReal}
    (hV : Measurable V) (hfin : ∀ᵐ x ∂ν.variation, V x ≠ ⊤) {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun k : ℝ => ∫ᵛ x, {x | (k : EReal) ≤ V x}.indicator g x ∂<•ν) atTop (𝓝 0) := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have h : Tendsto (fun k : ℝ => ∫ᵛ x, {x | (k : EReal) ≤ V x}.indicator g x ∂<•ν) atTop
      (𝓝 (∫ᵛ _x, (0 : ℝ) ∂<•ν)) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun k =>
        (hg.indicator (measurableSet_le measurable_const hV)).aestronglyMeasurable)
      ⟨C, Eventually.of_forall fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        by_cases hx : (k : EReal) ≤ V x
        · rw [Set.indicator_of_mem (show x ∈ {x | (k : EReal) ≤ V x} from hx)]
          exact hC x
        · rw [Set.indicator_of_notMem (show x ∉ {x | (k : EReal) ≤ V x} from hx), abs_zero]
          exact (abs_nonneg _).trans (hC x)⟩
      (hfin.mono fun x hx => tendsto_const_nhds.congr'
        ((DL1_ev_not_le_top hx).mono fun k hk => by
          change (0 : ℝ) = {x | (k : EReal) ≤ V x}.indicator g x
          rw [Set.indicator_of_notMem (show x ∉ {x | (k : EReal) ≤ V x} from hk)]))
  rwa [VectorMeasure.integral_zero] at h

/-- `∫_{U ≤ -k} g dν → 0` as `k → ∞` when `U > -∞` `|ν|`-a.e. and `g` is bounded measurable. -/
theorem DL1_lim_dn_set {X : Type*} [MeasurableSpace X] (ν : SignedMeasure X) {V : X → EReal}
    (hV : Measurable V) (hfin : ∀ᵐ x ∂ν.variation, V x ≠ ⊥) {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun k : ℝ => ∫ᵛ x, {x | V x ≤ ((-k : ℝ) : EReal)}.indicator g x ∂<•ν) atTop
      (𝓝 0) := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have h : Tendsto (fun k : ℝ => ∫ᵛ x, {x | V x ≤ ((-k : ℝ) : EReal)}.indicator g x ∂<•ν)
      atTop (𝓝 (∫ᵛ _x, (0 : ℝ) ∂<•ν)) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun k =>
        (hg.indicator (measurableSet_le hV measurable_const)).aestronglyMeasurable)
      ⟨C, Eventually.of_forall fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        by_cases hx : V x ≤ ((-k : ℝ) : EReal)
        · rw [Set.indicator_of_mem (show x ∈ {x | V x ≤ ((-k : ℝ) : EReal)} from hx)]
          exact hC x
        · rw [Set.indicator_of_notMem (show x ∉ {x | V x ≤ ((-k : ℝ) : EReal)} from hx),
            abs_zero]
          exact (abs_nonneg _).trans (hC x)⟩
      (hfin.mono fun x hx => tendsto_const_nhds.congr'
        ((DL1_ev_not_le_bot hx).mono fun k hk => by
          change (0 : ℝ) = {x | V x ≤ ((-k : ℝ) : EReal)}.indicator g x
          rw [Set.indicator_of_notMem (show x ∉ {x | V x ≤ ((-k : ℝ) : EReal)} from hk)]))
  rwa [VectorMeasure.integral_zero] at h

/-- `∫_{u ≥ k} f → 0` as `k → ∞` for integrable `f` and real-valued a.e.-measurable `u`. -/
theorem DL1_lim_u_up {n : ℕ} {μ : Measure (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hum : AEMeasurable u μ) {f : (Fin n → ℝ) → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k : ℝ => ∫ x, {x | k ≤ u x}.indicator f x ∂μ) atTop (𝓝 0) := by
  have hpt : ∀ k : ℝ, (fun x => {x | k ≤ u x}.indicator f x) =
      fun x => (Set.Ici k).indicator (fun _ => (1 : ℝ)) (u x) * f x := fun k => funext fun x => by
    by_cases hx : k ≤ u x
    · rw [Set.indicator_of_mem (show x ∈ {x | k ≤ u x} from hx),
        Set.indicator_of_mem (show u x ∈ Set.Ici k from hx), one_mul]
    · rw [Set.indicator_of_notMem (show x ∉ {x | k ≤ u x} from hx),
        Set.indicator_of_notMem (show u x ∉ Set.Ici k from hx), zero_mul]
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := μ)
    (F := fun (k : ℝ) x => (Set.Ici k).indicator (fun _ => (1 : ℝ)) (u x) * f x)
    (f := fun _ => (0 : ℝ)) (fun x => ‖f x‖)
    (Eventually.of_forall fun k => (((measurable_const.indicator
        measurableSet_Ici).comp_aemeasurable
      hum).aestronglyMeasurable).mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x => by
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases hx : u x ∈ Set.Ici k
      · rw [Set.indicator_of_mem hx, norm_one]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact zero_le_one)
    hf.norm
    (Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((eventually_gt_atTop (u x)).mono fun k hk => by
        change (0 : ℝ) = (Set.Ici k).indicator (fun _ => (1 : ℝ)) (u x) * f x
        rw [Set.indicator_of_notMem (show u x ∉ Set.Ici k from fun h => absurd h (not_le.2 hk)),
          zero_mul]))
  rw [integral_zero] at h
  exact h.congr fun k => by rw [hpt k]

/-- `∫_{u ≤ -k} f → 0` as `k → ∞` for integrable `f` and real-valued a.e.-measurable `u`. -/
theorem DL1_lim_u_dn {n : ℕ} {μ : Measure (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hum : AEMeasurable u μ) {f : (Fin n → ℝ) → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k : ℝ => ∫ x, {x | u x ≤ -k}.indicator f x ∂μ) atTop (𝓝 0) := by
  have h := DL1_lim_u_up hum.neg hf
  refine h.congr fun k => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : (k ≤ -u x) ↔ (u x ≤ -k) := by constructor <;> intro h <;> linarith
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.neg_apply, e]

/-! ### `U` is finite quasi everywhere (product branch) -/

/-- Every `w ∈ W^{1,p}_0(Ω)` has a zero extension `wExt ∈ W^{1,p}(ℝⁿ)` with a quasi continuous
representative `f`, which is a quasi continuous version of `w` on `Ω`. -/
theorem DL1_exists_qcExt {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (w : zeroTraceSubspace Ω p) :
    ∃ (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
      (f : (Fin n → ℝ) → ℝ),
      wExt.value =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value ∧
      IsQuasiContinuousRep p wExt f ∧ IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value := by
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  obtain ⟨f, -, hf, -⟩ := Capacity.exists_preciseRep hn hp (Z w)
  refine ⟨Z w, f, (hZ w).1, hf, fun ε hε => ?_, ?_⟩
  · obtain ⟨G, hG, hGc, hc⟩ := hf.1 ε hε
    exact ⟨G, hG, hGc, hc.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _))⟩
  · have h1 : f =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value :=
      hf.2.trans (hZ w).1
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, Set.indicator_of_mem hxΩ]

/-- The truncation energy bound of a product solution: the product identity with `h = T_k` and
the factor `1` gives `ν ∫_Ω |D T_k u|^p ≤ k (|μd|(Ω) + μp(Ω) + μm(Ω))`. -/
theorem DL1_energy {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ}
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (v : SobolevSpace Ω p) (hv0 : v ∈ zeroTraceSubspace Ω p)
    (hvv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) :
    ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤
      k * (μd.variation.real Set.univ +
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ +
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨v', -, hv'v, hv'g, -⟩ := hP.1.2.2.2.2 k hk
  have hDv : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G := by
    filter_upwards [sobolev_grad_ae_eq_of_isBounded hΩ v v' (hvv.trans hv'v.symm), hv'g] with x
        h1 h2
    rw [h1]
    exact h2
  have hM : ∀ t : ℝ, k ≤ t → trunc k hk t = trunc k hk k := fun t ht => by
    unfold trunc
    rw [min_eq_right ht, min_self]
  have hm : ∀ t : ℝ, t ≤ -k → trunc k hk t = trunc k hk (-k) := fun t ht => by
    unfold trunc
    rw [min_eq_left (by linarith), max_eq_left ht, min_eq_left (by linarith), max_self]
  have hkk : trunc k hk k = k := by
    unfold trunc
    rw [min_self, max_eq_right (by linarith)]
  have hkk' : trunc k hk (-k) = -k := by
    unfold trunc
    rw [min_eq_left (by linarith), max_self]
  obtain ⟨hJ, -, -, hE⟩ := DL1_prod_apply hP hk (DL1_lipschitz_trunc hk) hM hm
    (ψ := fun _ => (1 : ℝ)) contDiff_const (C := 1) (fun _ => by simp) (fun _ => by simp)
    ⟨v, hv0, hvv.mono fun x hx => by
      rw [hx]
      simp only [mul_one]⟩
  have hz : (∫ x in (Ω : Set (Fin n → ℝ)), trunc k hk (u x) * dot (a x (G x))
      (fun i => fderiv ℝ (fun _ : Fin n → ℝ => (1 : ℝ)) x (Pi.single i 1))) = 0 := by
    simp [dot]
  rw [hz, add_zero, hkk, hkk'] at hE
  simp only [integral_const, smul_eq_mul, mul_one] at hE
  -- the left side
  have hlen : Integrable (fun x => len (WithLp.ofLp (v.grad x)) ^ p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (Lp.memLp v.grad).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    simpa only [← norm_ofLp_eq_len] using h
  have hleft : ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), deriv (trunc k hk) (u x) * 1 * dot (a x (G x)) (G x) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hlen.const_mul ν) hJ ?_
    filter_upwards [hcoer, hDv] with x hc hx
    rw [hx]
    by_cases hux : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hux)]
      have hd : deriv (trunc k hk) (u x) = 1 := by
        obtain ⟨h1, h2⟩ := abs_lt.1 hux
        have hev : trunc k hk =ᶠ[𝓝 (u x)] fun t => t := by
          filter_upwards [Ioo_mem_nhds h1 h2] with s hs
          exact DL1_trunc_of_abs_lt hk (abs_lt.2 hs)
        exact ((hasDerivAt_id (u x)).congr_of_eventuallyEq hev).deriv
      rw [hd, one_mul, one_mul]
      exact hc (G x)
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hux),
        deriv_eq_zero_of_constOutside hM hm (not_lt.1 hux)]
      simp [len, dot, Real.zero_rpow hp0.ne']
  -- the right side
  have hright : ∫ᵛ x, trunc k hk ((max ((-k : ℝ) : EReal) (min (k : EReal)
      (U (x : Fin n → ℝ)))).toReal) * 1 ∂<•μd ≤ k * μd.variation.real Set.univ := by
    refine (le_abs_self _).trans (DL1_abs_vint_le μd hk.le fun x => ?_)
    rw [mul_one]
    exact DL1_abs_trunc_le hk _
  simp only [mul_one] at hleft hright
  linarith

/-- A product solution has `U` finite quasi everywhere on `Ω`: by the energy bound the condenser
capacity of `{U = ±∞}` is at most `C k^{1-p} → 0`. -/
theorem DL1_qe_finite {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U x ≠ ⊥ ∧ U x ≠ ⊤) := by
  have hn0 : 0 < n := by omega
  have hrep := hP.1.2.2.2.2
  have hlev : ∀ e : EReal, (e = ⊤ ∨ e = ⊥) →
      IsPolar p {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ U x = e} := by
    intro e he
    refine isPolar_of_zeroTrace_levels hn0 hp Ω hΩ (fun x hx => hx.1)
      (M := μd.variation.real Set.univ +
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ +
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ) hν fun k hk => ?_
    obtain ⟨v, hv, hval, -, hqe⟩ := hrep k hk
    refine ⟨v, hv, DL1_energy hcoer hP hk v hv hval, if e = ⊤ then k else -k, ?_,
      fun vt hvt hvtae => ?_⟩
    · split_ifs
      · exact abs_of_pos hk
      · rw [abs_neg, abs_of_pos hk]
    · refine isPolar_of_subset (hqe vt hvt hvtae) ?_
      rintro x ⟨⟨hxΩ, hxe⟩, hx⟩
      refine ⟨hxΩ, fun h => hx ?_⟩
      change vt x = if e = ⊤ then k else -k
      rw [show vt x = _ from h, hxe]
      rcases he with rfl | rfl
      · rw [min_eq_left le_top, max_eq_right (EReal.coe_le_coe_iff.2 (by linarith)),
          EReal.toReal_coe]
        simp
      · rw [min_eq_right bot_le, max_eq_left bot_le, EReal.toReal_coe]
        simp
  refine isPolar_of_subset (isPolar_union hp (hlev ⊤ (Or.inl rfl)) (hlev ⊥ (Or.inr rfl))) ?_
  rintro x ⟨hxΩ, hx⟩
  by_cases hbot : U x = ⊥
  · exact Or.inr ⟨hxΩ, hbot⟩
  · refine Or.inl ⟨hxΩ, ?_⟩
    by_contra htop
    exact hx ⟨hbot, htop⟩

/-- The product formulation, with `U` finite quasi everywhere on `Ω`, gives the level formulation
(route steps 3–6): the level measures of `DL1_level` at every height, and their narrow limits
from the formulas on smooth tests by density and convergence of the masses. -/
theorem DL1_isLevel_of_isProduct {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U)
    (hfin : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U x ≠ ⊥ ∧ U x ≠ ⊤)) :
    IsLevel hn Ω hΩ p hp a μd μp μm u G U := by
  have hlev := fun (k : ℝ) (hk : 0 < k) => DL1_level ha hν hk₀ hfield hP hk
  choose! βp βm hβ using hlev
  have hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) := hP.1.1
  have hUX : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => U (x : Fin n → ℝ)) :=
    hP.1.2.2.1.comp measurable_subtype_coe
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
    show LocallyCompactSpace ↥(Ω : Set (Fin n → ℝ)) from Ω.isOpen.locallyCompactSpace
  -- `U` is finite `|μd|`-a.e.
  have hfinae : ∀ᵐ x : ↥(Problem.dirichlet.carrier Ω) ∂μd.variation,
      U (x : Fin n → ℝ) ≠ ⊥ ∧ U (x : Fin n → ℝ) ≠ ⊤ := by
    have hset : Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ (U (x : Fin n → ℝ) ≠ ⊥ ∧ U (x : Fin n → ℝ) ≠ ⊤)} =
        {y | y ∈ (Ω : Set (Fin n → ℝ)) ∧ ¬ (U y ≠ ⊥ ∧ U y ≠ ⊤)} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hy, hne⟩
        exact ⟨⟨y, hy⟩, hne, rfl⟩
    have hq : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ (U (x : Fin n → ℝ) ≠ ⊥ ∧ U (x : Fin n → ℝ) ≠ ⊤)}) := by
      rw [hset]
      exact hfin
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact ae_of_isPolar_exception hd.2.1 hq
  -- the full flux against a smooth test is integrable
  have hfull : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro ψ h1 h2 h3
    obtain ⟨v, -, hvv, hvg, -⟩ := hP.1.2.2.2.2 1 one_pos
    obtain ⟨Cψ, hψC, hDψC⟩ := DL1_bounds h1 h2
    have hc1 : LipschitzWith 0 (fun _ : ℝ => (1 : ℝ)) := LipschitzWith.const 1
    obtain ⟨w, hw0, -, hwv, -⟩ := DL1_test hΩ one_pos v hvv hvg hc1 h1 h2 h3
    obtain ⟨-, hI2, -, -⟩ := DL1_prod_apply hP one_pos hc1 (fun _ _ => rfl) (fun _ _ => rfl) h1
      hψC hDψC ⟨w, hw0, hwv⟩
    exact hI2.congr (Eventually.of_forall fun x => one_mul _)
  -- the approximation of compactly supported tests by smooth tests
  have happ : ∀ (β : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
      (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)),
      (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        Tendsto (fun t => ∫ x, φ (x : Fin n → ℝ) ∂(β t : Measure ↥(Problem.dirichlet.carrier Ω)))
          atTop (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂(m : Measure ↥(Problem.dirichlet.carrier Ω))))) →
      ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ), ∀ δ : ℝ, 0 < δ →
        ∃ ψ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ, (∀ x, |φ x - ψ x| ≤ δ) ∧
          Tendsto (fun t => ∫ x, ψ x ∂(β t : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
            (𝓝 (∫ x, ψ x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
    intro β m hS φ δ hδ
    let φ₀ : ZeroAtInftyContinuousMap ↥(Problem.dirichlet.carrier Ω) ℝ :=
      ⟨φ.toContinuousMap, ZeroAtInftyContinuousMapClass.zero_at_infty φ⟩
    obtain ⟨ψ, hψS, hψd⟩ := (dense_smooth_testSpace Problem.dirichlet Ω hΩ).exists_dist_lt φ₀ hδ
    obtain ⟨φ', hφ', hφ'x⟩ := DL1_span_tests hΩ ψ hψS
    refine ⟨ψ.toBCF, fun x => ?_, ?_⟩
    · have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := φ₀.toBCF) (g := ψ.toBCF) x
      rw [ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, Real.dist_eq] at h1
      exact h1.trans hψd.le
    · have e : (fun x : ↥(Problem.dirichlet.carrier Ω) => ψ.toBCF x) =
          fun x : ↥(Problem.dirichlet.carrier Ω) => φ' x := funext fun x => hφ'x x
      rw [e]
      exact hS φ' hφ'.1 hφ'.2.1 hφ'.2.2
  -- the masses of the indicator of a set
  have hmeasS : ∀ S : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet S →
      ∫ᵛ x, S.indicator (fun _ => (1 : ℝ)) x ∂<•μd = μd S := fun S hS => by
    have : IsFiniteMeasure (μd.variation.restrict S) := by
      have : IsFiniteMeasure μd.variation := by
        rw [← SignedMeasure.totalVariation_eq_variation]
        infer_instance
      infer_instance
    rw [VectorMeasure.integral_indicator_const _ hS]
    simp
  refine ⟨hP.1, hP.2.1, βp, βm, hUX, fun k hk => ?_, ?_, ?_, fun k hk => (hβ k hk).2.2.2.1⟩
  · obtain ⟨hdiff, hcp, hcm, -⟩ := hβ k hk
    exact ⟨hdiff, hcp, hcm⟩
  · -- `βp k → μp`
    refine DL1_narrow βp μp (happ βp μp fun φ h1 h2 h3 => ?_) ?_
    · obtain ⟨Cφ, hφC, -⟩ := DL1_bounds h1 h2
      have hA := DL1_lim_up_set μd hUX (hfinae.mono fun x hx => hx.2)
        (h1.continuous.measurable.comp measurable_subtype_coe) (C := Cφ) (fun x => hφC x)
      have hB := DL1_lim_u_up hum (hfull φ h1 h2 h3)
      have hlim := (hA.add_const (∫ x, φ (x : Fin n → ℝ)
        ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)))).sub hB
      simp only [zero_add, sub_zero] at hlim
      refine hlim.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
      beta_reduce
      exact ((hβ k hk).2.2.2.2.1 φ h1 h2 h3).symm
    · have hA := DL1_lim_up_set μd hUX (hfinae.mono fun x hx => hx.2)
        (g := fun _ => (1 : ℝ)) measurable_const (C := 1) (fun x => by simp)
      have hlim := hA.add_const ((μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ)
      simp only [zero_add] at hlim
      refine hlim.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
      beta_reduce
      rw [(hβ k hk).2.2.2.2.2.2.1, hmeasS _ (measurableSet_le measurable_const hUX)]
  · -- `βm k → μm`
    refine DL1_narrow βm μm (happ βm μm fun φ h1 h2 h3 => ?_) ?_
    · obtain ⟨Cφ, hφC, -⟩ := DL1_bounds h1 h2
      have hA := DL1_lim_dn_set μd hUX (hfinae.mono fun x hx => hx.1)
        (h1.continuous.measurable.comp measurable_subtype_coe) (C := Cφ) (fun x => hφC x)
      have hB := DL1_lim_u_dn hum (hfull φ h1 h2 h3)
      have hlim := (hA.neg.add_const (∫ x, φ (x : Fin n → ℝ)
        ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))).add hB
      simp only [neg_zero, zero_add, add_zero] at hlim
      refine hlim.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
      beta_reduce
      exact ((hβ k hk).2.2.2.2.2.1 φ h1 h2 h3).symm
    · have hA := DL1_lim_dn_set μd hUX (hfinae.mono fun x hx => hx.1)
        (g := fun _ => (1 : ℝ)) measurable_const (C := 1) (fun x => by simp)
      have hlim := hA.neg.add_const ((μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ)
      simp only [neg_zero, zero_add] at hlim
      refine hlim.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
      beta_reduce
      rw [(hβ k hk).2.2.2.2.2.2.2, hmeasS _ (measurableSet_le hUX measurable_const)]

end PLaplace.DMOP
