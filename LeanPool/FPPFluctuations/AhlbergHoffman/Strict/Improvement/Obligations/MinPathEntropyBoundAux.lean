/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MinPathEntropyBoundAuxBasic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic

/-!
# Measure-theoretic lemmas for `minPath_entropy_bound`

Bounded measurable functions, the entropy bound `Ent_μ(f) ≤ ∫ f log (f/c) - f + c`, the invariance
of a product measure under the resampling of one coordinate, and the measurability and bounds of the
minimum of the path sums of clipped weights.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.MinPathEntropy

/-- A measurable real function with a uniform bound. -/
def Bdd {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

namespace Bdd
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f g : α → ℝ}

theorem const (c : ℝ) : Bdd (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem comp (hf : Bdd f) {k : β → α} (hk : Measurable k) : Bdd (fun x => f (k x)) :=
  ⟨hf.1.comp hk, hf.2.imp fun _ h x => h (k x)⟩

theorem add (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C + D, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, |C| * |D|, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hC x).trans (le_abs_self _)) ((hD x).trans (le_abs_self _))
    (norm_nonneg _) (abs_nonneg _)

theorem integrable (hf : Bdd f) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem of_bounds (hf : Measurable f) {a b : ℝ} (h : ∀ x, a ≤ f x ∧ f x ≤ b) : Bdd f := by
  refine ⟨hf, max |a| |b|, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨((neg_abs_le a).trans (h x).1).trans' (neg_le_neg (le_max_left _ _)),
    (h x).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩

theorem log (hf : Bdd f) {a : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) :
    Bdd (fun x => Real.log (f x)) := by
  obtain ⟨C, hC⟩ := hf.2
  apply of_bounds (Real.measurable_log.comp hf.1)
    (a := Real.log a) (b := Real.log (max a C))
  intro x
  have hx := ha.trans_le (hfa x)
  exact ⟨Real.log_le_log ha (hfa x), Real.log_le_log hx
    ((le_abs_self (f x)).trans ((hC x).trans (le_max_right _ _)))⟩

theorem exp (hf : Bdd f) : Bdd (fun x => Real.exp (f x)) := by
  obtain ⟨C, hC⟩ := hf.2
  refine of_bounds (Real.measurable_exp.comp hf.1) (a := 0) (b := Real.exp C) fun x => ⟨?_, ?_⟩
  · exact (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))

theorem integral_right {f : α × β → ℝ} (hf : Bdd f) (ν : Measure β)
    [IsProbabilityMeasure ν] : Bdd (fun x => ∫ y, f (x, y) ∂ν) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hf.1.stronglyMeasurable.integral_prod_right'.measurable, |C|, fun x => ?_⟩
  calc
    ‖∫ y, f (x, y) ∂ν‖ ≤ ∫ y, ‖f (x, y)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : β, |C| ∂ν := integral_mono
      ((hf.comp measurable_prodMk_left).integrable ν).norm (integrable_const _)
      (fun y => (hC (x, y)).trans (le_abs_self C))
    _ = |C| := by simp

end Bdd

/-- The entropy of a bounded function is at most `∫ f log (f/c) - f + c` for every `c > 0`. -/
theorem ent_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Bdd f) {a : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) {c : ℝ} (hc : 0 < c) :
    (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) ≤
      ∫ x, (f x * Real.log (f x) - f x * Real.log c - f x + c) ∂μ := by
  have hm : a ≤ ∫ x, f x ∂μ := by
    simpa using integral_mono (integrable_const a) (hf.integrable μ) hfa
  have hm0 : 0 < ∫ x, f x ∂μ := ha.trans_le hm
  have h1 : Integrable (fun x => f x * Real.log (f x)) μ := (hf.mul (hf.log ha hfa)).integrable μ
  have h2 : Integrable (fun x => f x * Real.log c) μ :=
    (hf.mul (Bdd.const (Real.log c))).integrable μ
  have h3 : Integrable f μ := hf.integrable μ
  have h4 : Integrable (fun _ : α => c) μ := integrable_const c
  have h12 : Integrable (fun x => f x * Real.log (f x) - f x * Real.log c) μ := h1.sub h2
  have h123 : Integrable (fun x => f x * Real.log (f x) - f x * Real.log c - f x) μ := h12.sub h3
  have e1 : ∫ x, (f x * Real.log (f x) - f x * Real.log c - f x + c) ∂μ =
      (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ) * Real.log c - (∫ x, f x ∂μ) + c := by
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2, integral_mul_const]
    simp
  rw [e1]
  set m := ∫ x, f x ∂μ with hm_def
  have hlog := Real.log_le_sub_one_of_pos (div_pos hc hm0)
  rw [Real.log_div hc.ne' hm0.ne'] at hlog
  have := mul_le_mul_of_nonneg_left hlog hm0.le
  have e : m * (c / m - 1) = c - m := by field_simp
  rw [e] at this
  nlinarith [this]

section Update

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Resampling coordinate `e` from `ν e` preserves the product measure. -/
theorem measurePreserving_update (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)] (e : E) :
    MeasurePreserving (fun p : (E → ℝ) × ℝ => Function.update p.1 e p.2)
      ((Measure.pi ν).prod (ν e)) (Measure.pi ν) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (E → ℝ) × ℝ => Function.update p.1 e p.2) ⁻¹' (Set.pi univ s) =
      (Set.pi univ (Function.update s e univ)) ×ˢ s e := by
    ext ⟨w, y⟩
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h e⟩
      by_cases hi : i = e
      · subst hi
        simp
      · have := h i
        simpa [Function.update_of_ne hi] using this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = e
      · subst hi
        simpa using h2
      · have := h1 i
        simpa [Function.update_of_ne hi] using this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i => ν i (s i)) (Finset.mem_univ e),
    ← Finset.mul_prod_erase Finset.univ (fun i => ν i (Function.update s e univ i))
      (Finset.mem_univ e)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Averaging over a resampled coordinate and then over the product measure gives the integral
over the product measure. -/
theorem integral_integral_update (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)] (e : E)
    {g : (E → ℝ) → ℝ} (hg : Bdd g) :
    ∫ w, ∫ y, g (Function.update w e y) ∂(ν e) ∂(Measure.pi ν) = ∫ w, g w ∂(Measure.pi ν) := by
  have hp := measurePreserving_update ν e
  have hint : Integrable (fun p : (E → ℝ) × ℝ => g (Function.update p.1 e p.2))
      ((Measure.pi ν).prod (ν e)) := (hg.comp measurable_update').integrable _
  calc ∫ w, ∫ y, g (Function.update w e y) ∂(ν e) ∂(Measure.pi ν)
      = ∫ p : (E → ℝ) × ℝ, g (Function.update p.1 e p.2) ∂((Measure.pi ν).prod (ν e)) :=
        (integral_prod _ hint).symm
    _ = ∫ w, g w ∂(Measure.map (fun p : (E → ℝ) × ℝ => Function.update p.1 e p.2)
        ((Measure.pi ν).prod (ν e))) :=
        (integral_map hp.measurable.aemeasurable hg.1.aestronglyMeasurable).symm
    _ = ∫ w, g w ∂(Measure.pi ν) := by rw [hp.map_eq]

omit [Fintype E] in
/-- The coordinate entropy of a bounded function bounded below, as a bounded function. -/
theorem bdd_coordEnt (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {Z : (E → ℝ) → ℝ} (hZ : Bdd Z) {a : ℝ} (ha : 0 < a) (hZa : ∀ w, a ≤ Z w) (e : E) :
    Bdd (fun w => (∫ y, Z (Function.update w e y) * Real.log (Z (Function.update w e y)) ∂(ν e)) -
      (∫ y, Z (Function.update w e y) ∂(ν e)) *
        Real.log (∫ y, Z (Function.update w e y) ∂(ν e))) := by
  have hZu : Bdd (fun p : (E → ℝ) × ℝ => Z (Function.update p.1 e p.2)) :=
    hZ.comp measurable_update'
  have hlow : ∀ w, a ≤ ∫ y, Z (Function.update w e y) ∂(ν e) := fun w => by
    simpa using integral_mono (integrable_const a)
      ((hZ.comp (measurable_update (f := w))).integrable (ν e))
      (fun y => hZa (Function.update w e y))
  have h1 := (hZu.mul (hZu.log ha (fun p => hZa _))).integral_right (ν e)
  have h2 := hZu.integral_right (ν e)
  exact h1.sub (h2.mul (h2.log ha hlow))

end Update

section Clipped

variable {E : Type} (M : ℝ) (fam : Finset (Finset E)) (hfam : fam.Nonempty)

/-- The minimum of the path sums of the weights clipped to `[0, M]`. -/
noncomputable def Fc (w : E → ℝ) : ℝ := pathMin fam hfam (fun e => clip M (w e))

theorem clip_update [DecidableEq E] (w : E → ℝ) (e : E) (y : ℝ) :
    (fun i => clip M (Function.update w e y i)) =
      Function.update (fun i => clip M (w i)) e (clip M y) := by
  funext i
  by_cases h : i = e
  · subst h
    simp
  · simp [Function.update_of_ne h]

include hfam

theorem Fc_measurable [Countable E] : Measurable (Fc M fam hfam) := by
  have : Continuous (Fc M fam hfam) := by
    unfold Fc pathMin
    refine Continuous.finset_inf'_apply hfam (f := fun γ (w : E → ℝ) => ∑ e ∈ γ, clip M (w e))
      fun γ _ => ?_
    refine continuous_finsetSum _ fun e _ => ?_
    exact (continuous_const.max (continuous_id.min continuous_const)).comp (continuous_apply e)
  exact this.measurable

theorem Fc_nonneg (w : E → ℝ) : 0 ≤ Fc M fam hfam w :=
  pathMin_nonneg fam hfam fun e => clip_nonneg M (w e)

theorem Fc_le (hM : 0 ≤ M) {L : ℕ} (hL : ∀ γ ∈ fam, γ.card ≤ L) (w : E → ℝ) :
    Fc M fam hfam w ≤ L * M :=
  pathMin_le fam hfam hM (fun e => clip_le hM (w e)) hL

theorem Fc_update_le [DecidableEq E] (hM : 0 ≤ M) (w : E → ℝ) (e : E) (y : ℝ) :
    Fc M fam hfam (Function.update w e y) ≤ Fc M fam hfam (Function.update w e M) := by
  unfold Fc
  apply pathMin_mono
  intro i
  by_cases h : i = e
  · subst h
    simp only [Function.update_self]
    rw [clip_self hM]
    exact clip_le hM y
  · simp only [Function.update_of_ne h, le_refl]

end Clipped

end AhlbergHoffman.Strict.Improvement.MinPathEntropy
