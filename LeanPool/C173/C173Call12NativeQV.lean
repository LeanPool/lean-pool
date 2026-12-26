/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PastIncrement
public import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # Centered predictable weighted quadratic variation of native C173 drivers -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators

namespace C173.Call12

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- Restrict the given physical past to the nonnegative time axis of Brownian motion. -/
def physicalFiltration (path : GibbsQuarticPath P K g h T) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) where
  seq t := path.past (t : ℝ)
  mono' := fun _ _ hst ↦ path.past_mono (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    (NNReal.coe_le_coe.mpr hst)
  le' := fun t ↦ path.past_le (t : ℝ) (NNReal.coe_nonneg _)

/-- Choose a version at each fixed endpoint using the physical integrated state equation,
not a pathwise assumption of measurability of the raw driver. -/
theorem exists_filtered_driver (path : GibbsQuarticPath P K g h T) (hT : 0 < T) (i : ι) :
    ∃ W : ℝ≥0 → Ω → ℝ,
      TauCeti.Probability.IsFilteredPreBrownianReal (physicalFiltration path) W P ∧
      ∀ s, path.noise i s =ᵐ[P] W s := by
  classical
  let F := physicalFiltration path
  have hprob := ((path.brownian i).hasLaw_eval 0).isProbabilityMeasure
  have hsv (s : ℝ≥0) :
      ∃ v : Ω → ℝ, Measurable[F s] v ∧ path.noise i s =ᵐ[P] v := by
    by_cases hs : s = 0
    · subst s
      exact ⟨fun _ ↦ 0, measurable_const, (path.brownian i).eval_zero_ae_eq_zero⟩
    · obtain ⟨V, hV, hraw⟩ := Call01.raw_increment_has_past_version path hT
        (pos_iff_ne_zero.mpr hs : (0 : ℝ≥0) < s)
      refine ⟨fun ω ↦ V ω i, (measurable_pi_apply i).comp hV, ?_⟩
      filter_upwards [hraw, (path.brownian i).eval_zero_ae_eq_zero] with ω hw hz
      have hh := congrFun hw i
      change path.noise i s ω - path.noise i 0 ω = V ω i at hh
      simpa only [hz, sub_zero] using hh
  choose W hW heq using hsv
  refine ⟨W, ⟨(path.brownian i).congr heq, hW, ?_⟩, heq⟩
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hs
  · have hz : W s - W s = (fun _ ↦ 0) := by ext ω; simp
    rw [hz, MeasurableSpace.comap_const]
    exact indep_bot_left (F s) (μ := P)
  · let rs : ℝ := s
    let rt : ℝ := t
    have hpos : 0 < rt - rs := sub_pos.mpr (by exact_mod_cast hs)
    have htime : rs + (rt-rs) = rt := by ring
    have hv : Indep (F s) (.comap (Call01.rawIncrement path s t) inferInstance) P := by
      have hbase := Call01.independent_native_increment path hT
        (t := rs) (s := rt-rs) (NNReal.coe_nonneg s) hpos
      change Indep (path.past (s : ℝ)) (.comap
        (fun ω j ↦ path.noise j t ω - path.noise j s ω) inferInstance) P
      simpa only [htime, rs, rt, Real.toNNReal_coe] using hbase
    have hind : Indep (F s) (.comap (path.noise i t - path.noise i s) inferInstance) P := by
      apply indep_of_indep_of_le_right hv
      exact MeasurableSpace.comap_le_comap_of_eq_comp
        (fun x : ι → ℝ ↦ x i) (measurable_pi_apply i) rfl
    have hind' : @IndepFun Ω Ω ℝ _ (F s) _ id (path.noise i t - path.noise i s) P := by
      simpa [IndepFun_iff_Indep] using hind
    have hev : path.noise i t - path.noise i s =ᵐ[P] W t - W s := by
      filter_upwards [heq t, heq s] with ω hωt hωs
      simp only [Pi.sub_apply, hωt, hωs]
    have := hind'.congr Filter.EventuallyEq.rfl hev
    simpa [IndepFun_iff_Indep] using this.symm

/-- The centered weighted sum with the literal raw driver and real physical durations. -/
def rawQV (path : GibbsQuarticPath P K g h T) (i : ι)
    (t : ℕ → ℝ≥0) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range n, w j ω *
    ((path.noise i (t (j+1)) ω - path.noise i (t j) ω)^2 - ((t (j+1) : ℝ) - t j))

/-- The exact second moment and square integrability under the native reference measure.
The only weight requirements are left-past measurability and square integrability. -/
theorem native_weighted_qv_exact (path : GibbsQuarticPath P K g h T) (hT : 0 < T) (i : ι)
    {n : ℕ} {t : ℕ → ℝ≥0} {w : ℕ → Ω → ℝ} (ht : MonotoneOn t (Set.Iic n))
    (hw : ∀ j < n, Measurable[path.past (t j : ℝ)] (w j))
    (hwi : ∀ j < n, MemLp (w j) 2 P) :
    MemLp (rawQV path i t w n) 2 P ∧
      (∫ ω, rawQV path i t w n ω ^ 2 ∂P) =
        2 * ∑ j ∈ range n, (∫ ω, w j ω ^ 2 ∂P) * ((t (j+1) : ℝ) - t j)^2 := by
  obtain ⟨W, hW, hWV⟩ := exists_filtered_driver path hT i
  let Q : Ω → ℝ := fun ω ↦ ∑ j ∈ range n, w j ω *
    ((W (t (j+1)) ω - W (t j) ω)^2 - ((t (j+1) : ℝ) - t j))
  have hAE : rawQV path i t w n =ᵐ[P] Q := by
    filter_upwards [ae_all_iff.mpr (fun j : ℕ ↦ hWV (t j))] with ω hh
    simp only [rawQV, Q, hh]
  constructor
  · rw [memLp_congr_ae hAE]
    apply memLp_finsetSum
    intro j hj
    have hjn := mem_range.1 hj
    exact hW.memLp_mul_sq_sub_sub (ht hjn.le hjn (Nat.le_succ j)) (hw j hjn) (hwi j hjn)
  · have hi : (∫ ω, rawQV path i t w n ω ^ 2 ∂P) = ∫ ω, Q ω ^ 2 ∂P :=
      integral_congr_ae (hAE.mono fun _ he ↦ congrArg (fun x : ℝ ↦ x ^ 2) he)
    rw [hi]
    exact hW.integral_sq_sum_mul_sq_sub_sub ht hw hwi

/-- The exact deterministic mesh bound, for a uniform essential bound C on the weights.
Set C = R² for the stopped weights, and use the actual elapsed time of the grid. -/
theorem native_weighted_qv_bound (path : GibbsQuarticPath P K g h T) (hT : 0 < T) (i : ι)
    {n : ℕ} {t : ℕ → ℝ≥0} {w : ℕ → Ω → ℝ} {C δ : ℝ}
    (hC : 0 ≤ C) (ht : MonotoneOn t (Set.Iic n))
    (hw : ∀ j < n, Measurable[path.past (t j : ℝ)] (w j))
    (hb : ∀ j < n, ∀ᵐ ω ∂P, |w j ω| ≤ C)
    (hmesh : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) :
    MemLp (rawQV path i t w n) 2 P ∧
      (∫ ω, rawQV path i t w n ω^2 ∂P) ≤ 2*C^2*((t n : ℝ) - t 0)*δ := by
  have := ((path.brownian i).hasLaw_eval 0).isProbabilityMeasure
  have hwi (j : ℕ) (hj : j < n) : MemLp (w j) 2 P := by
    apply MemLp.of_bound
      (((hw j hj).mono (path.past_le (t j : ℝ)
        (NNReal.coe_nonneg _)) le_rfl).aestronglyMeasurable) C
    simpa only [Real.norm_eq_abs] using hb j hj
  obtain ⟨hL2, he⟩ := native_weighted_qv_exact path hT i ht hw hwi
  refine ⟨hL2, ?_⟩
  rw [he]
  have hsum : ∑ j ∈ range n, (∫ ω, w j ω^2 ∂P) * ((t (j+1) : ℝ) - t j)^2 ≤
      C^2 * δ * ∑ j ∈ range n, ((t (j+1) : ℝ) - t j) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hjn := mem_range.1 hj
    have hd : 0 ≤ (t (j+1) : ℝ) - t j :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht hjn.le hjn (Nat.le_succ j)))
    have hb' : (∫ ω, w j ω^2 ∂P) ≤ C^2 := by
      calc
        _ ≤ ∫ _ : Ω, C^2 ∂P := integral_mono_ae (hwi j hjn).integrable_sq
          (integrable_const _) (by
            filter_upwards [hb j hjn] with ω hω
            simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).2 hω)
        _ = C^2 := by simp
    calc
      _ ≤ C^2 * (δ * ((t (j+1) : ℝ) - t j)) :=
        mul_le_mul hb' (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr (hmesh j hjn))])
          (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  rw [sum_range_sub (fun j ↦ (t j : ℝ))] at hsum
  nlinarith

/-- Mean-square decay gives convergence in measure through the ordinary real Markov bound. -/
theorem tendstoInMeasure_zero_of_integral_sq {A : Type*} [IsFiniteMeasure P]
    {l : Filter A} {q : A → Ω → ℝ} (hL2 : ∀ a, MemLp (q a) 2 P)
    (hlim : Tendsto (fun a ↦ ∫ ω, q a ω ^ 2 ∂P) l (𝓝 0)) :
    TendstoInMeasure P q l (fun _ ↦ 0) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  have hpos : 0 < ε^2 := by positivity
  have huv (a : A) :
      P.real {ω | ε ≤ ‖q a ω - 0‖} ≤ (∫ ω, q a ω^2 ∂P) / ε^2 := by
    apply (le_div_iff₀ hpos).2
    rw [mul_comm]
    have hm := mul_meas_ge_le_integral_of_nonneg
      (μ := P) (f := fun ω ↦ q a ω^2)
      (Eventually.of_forall fun ω ↦ sq_nonneg (q a ω)) (hL2 a).integrable_sq (ε^2)
    have hset : {ω | ε ≤ ‖q a ω - 0‖} = {ω | ε^2 ≤ q a ω^2} := by
      ext ω
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
      rw [← sq_abs (q a ω), sq_le_sq₀ hε.le (abs_nonneg _)]
    simpa only [hset] using hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.div_const (ε^2)) (fun _ ↦ by positivity) huv

/-- On bounded physical horizons, any deterministic vanishing meshes give convergence
in measure for uniformly bounded predictable weights, which may vary with the grid. -/
theorem native_weighted_qv_tendsto (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    (i : ι) {A : Type*} {l : Filter A} {n : A → ℕ} {t : A → ℕ → ℝ≥0}
    {w : A → ℕ → Ω → ℝ} {C τ : ℝ} {δ : A → ℝ}
    (hC : 0 ≤ C) (ht : ∀ a, MonotoneOn (t a) (Set.Iic (n a)))
    (hw : ∀ a j, j < n a → Measurable[path.past (t a j : ℝ)] (w a j))
    (hb : ∀ a j, j < n a → ∀ᵐ ω ∂P, |w a j ω| ≤ C)
    (hτ : ∀ a, (t a (n a) : ℝ) - t a 0 ≤ τ)
    (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun a ↦ rawQV path i (t a) (w a) (n a)) l (fun _ ↦ 0) := by
  have := ((path.brownian i).hasLaw_eval 0).isProbabilityMeasure
  have hh (a : A) := native_weighted_qv_bound path hT i hC (ht a) (hw a) (hb a) (hm a)
  apply tendstoInMeasure_zero_of_integral_sq (fun a ↦ (hh a).1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.const_mul (2*C^2*τ)) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  intro a
  refine (hh a).2.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hτ a) (by positivity)) (hδ a)

end C173.Call12
