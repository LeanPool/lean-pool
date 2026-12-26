/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Step kernels are dense

Let `ρ` be a finite measure on a measurable space `X`. A step kernel is a function
`(x, y) ↦ A (π x) (π y)` with `π` a measurable map from `X` to a finite set.

## Main results

* `IsStepKernelLimit.of_integrable`: every integrable kernel on `X × X` is a limit in `L¹(μ)` of
  step kernels, for a finite measure `μ` on `X × X`;
* `exists_symm_step_kernel`: if `ρ` has partitions into cells of small measure, and `f` is a
  symmetric measurable kernel with `|f| ≤ M` and `∫∫ f² = v > 0`, the step kernels can be taken
  symmetric, zero on the diagonal cells, bounded by `2 M`, and with the same `∫∫ f²`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- A step kernel: a function of the cells of `x` and `y` in a finite measurable partition. -/
def IsStepKernel (k : X × X → ℝ) : Prop :=
  ∃ (n : ℕ) (π : X → Fin n) (A : Fin n → Fin n → ℝ), Measurable π ∧
    ∀ p, k p = A (π p.1) (π p.2)

namespace IsStepKernel

variable {k l : X × X → ℝ}

/-- A constant is a step kernel. -/
theorem const (c : ℝ) : IsStepKernel fun _ : X × X => c :=
  ⟨1, fun _ => 0, fun _ _ => c, measurable_const, fun _ => rfl⟩

/-- Step kernels are stable under every binary operation. -/
theorem map₂ (hk : IsStepKernel k) (hl : IsStepKernel l) (op : ℝ → ℝ → ℝ) :
    IsStepKernel fun p => op (k p) (l p) := by
  obtain ⟨n, π, A, hπ, h⟩ := hk
  obtain ⟨m, π', B, hπ', h'⟩ := hl
  refine ⟨n * m, fun x => finProdFinEquiv (π x, π' x),
    fun a b => op (A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
      (B (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2),
    (Measurable.of_discrete).comp (hπ.prodMk hπ'), fun p => by simp [h, h']⟩

/-- A step kernel is measurable. -/
theorem measurable (hk : IsStepKernel k) : Measurable k := by
  obtain ⟨n, π, A, hπ, h⟩ := hk
  have e : k = (fun q : Fin n × Fin n => A q.1 q.2) ∘ fun p : X × X => (π p.1, π p.2) :=
    funext h
  rw [e]
  exact Measurable.of_discrete.comp ((hπ.comp measurable_fst).prodMk (hπ.comp measurable_snd))

/-- The indicator of a rectangle is a step kernel. -/
theorem rect {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    IsStepKernel ((s ×ˢ t).indicator fun _ => (1 : ℝ)) := by
  classical
  have h1 : IsStepKernel fun p : X × X => if p.1 ∈ s then (1 : ℝ) else 0 :=
    ⟨2, fun x => if x ∈ s then 0 else 1, fun a _ => if a = 0 then 1 else 0,
      Measurable.ite hs measurable_const measurable_const, fun p => by by_cases h : p.1 ∈ s <;>
        simp [h]⟩
  have h2 : IsStepKernel fun p : X × X => if p.2 ∈ t then (1 : ℝ) else 0 :=
    ⟨2, fun x => if x ∈ t then 0 else 1, fun _ b => if b = 0 then 1 else 0,
      Measurable.ite ht measurable_const measurable_const, fun p => by by_cases h : p.2 ∈ t <;>
        simp [h]⟩
  convert h1.map₂ h2 (· * ·) using 1
  funext p
  by_cases h : p.1 ∈ s <;> by_cases h' : p.2 ∈ t <;> simp [indicator, h, h']

end IsStepKernel

/-- A limit of step kernels in `L¹(μ)`. -/
def IsStepKernelLimit (μ : Measure (X × X)) (f : X × X → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ k, IsStepKernel k ∧ ∫⁻ p, ‖f p - k p‖ₑ ∂μ ≤ δ

namespace IsStepKernelLimit

variable {μ : Measure (X × X)} {f g : X × X → ℝ}

/-- A step kernel is a limit of step kernels. -/
theorem of_isStepKernel (hf : IsStepKernel f) : IsStepKernelLimit μ f := fun δ _ => ⟨f, hf, by simp⟩

/-- A limit in `L¹` of limits of step kernels is a limit of step kernels. -/
theorem of_approx (hf : AEMeasurable f μ)
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ g, AEMeasurable g μ ∧ IsStepKernelLimit μ g ∧
      ∫⁻ p, ‖f p - g p‖ₑ ∂μ ≤ δ) : IsStepKernelLimit μ f := fun δ hδ => by
  obtain ⟨g, mg, hg, h1⟩ := h (δ / 2) (ENNReal.half_pos hδ).ne'
  obtain ⟨k, hk, h2⟩ := hg (δ / 2) (ENNReal.half_pos hδ).ne'
  refine ⟨k, hk, ?_⟩
  calc _ ≤ ∫⁻ p, (‖f p - g p‖ₑ + ‖g p - k p‖ₑ) ∂μ := lintegral_mono fun p => by
        rw [show f p - k p = (f p - g p) + (g p - k p) by ring]
        exact eNorm_add_le _ _
    _ = _ := lintegral_add_left' (hf.sub mg).eNorm _
    _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
    _ = δ := ENNReal.add_halves δ

/-- Stability under an operation that is `c`-Lipschitz in each variable. -/
theorem map₂ (mf : AEMeasurable f μ) (hf : IsStepKernelLimit μ f) (hg : IsStepKernelLimit μ g)
    {op : ℝ → ℝ → ℝ} {c : ℝ≥0}
    (hop : ∀ a b a' b', |op a b - op a' b'| ≤ c * (|a - a'| + |b - b'|)) :
    IsStepKernelLimit μ fun p => op (f p) (g p) := fun δ hδ => by
  have h0 : δ / (2 * (c + 1)) ≠ 0 := by simp [hδ, ENNReal.mul_eq_top]
  obtain ⟨k, hk, h1⟩ := hf _ h0
  obtain ⟨l, hl, h2⟩ := hg _ h0
  refine ⟨_, hk.map₂ hl op, ?_⟩
  calc _ ≤ ∫⁻ p, (c + 1 : ℝ≥0) * (‖f p - k p‖ₑ + ‖g p - l p‖ₑ) ∂μ := lintegral_mono fun p => by
        simp only [Real.eNorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((hop _ _ _ _).trans ?_)
        push_cast
        gcongr
        linarith
    _ = (c + 1 : ℝ≥0) * (∫⁻ p, ‖f p - k p‖ₑ ∂μ + ∫⁻ p, ‖g p - l p‖ₑ ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        congr 1
        exact lintegral_add_left' (mf.sub hk.measurable.aemeasurable).eNorm _
    _ ≤ (c + 1 : ℝ≥0) * (δ / (2 * (c + 1)) + δ / (2 * (c + 1))) := by gcongr
    _ = δ := by
        have h3 : (c + 1 : ℝ≥0∞) ≠ 0 := by simp
        have h4 : (c + 1 : ℝ≥0∞) ≠ ⊤ := by simp
        rw [← two_mul, ← mul_assoc]
        push_cast
        rw [mul_comm ((c : ℝ≥0∞) + 1) 2]
        exact ENNReal.mul_div_cancel (by simp) (ENNReal.mul_ne_top (by simp) h4)

variable [IsFiniteMeasure μ]

/-- The indicator of a measurable set is a limit of step kernels. -/
theorem indicator_one {s : Set (X × X)} (hs : MeasurableSet s) :
    IsStepKernelLimit μ (s.indicator fun _ => (1 : ℝ)) := by
  classical
  have mi : ∀ {t : Set (X × X)}, MeasurableSet t →
      AEMeasurable (t.indicator fun _ => (1 : ℝ)) μ := fun ht =>
    (measurable_const.indicator ht).aemeasurable
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod with
  | empty => simpa using of_isStepKernel (μ := μ) (IsStepKernel.const (X := X) 0)
  | basic t ht =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ht
    exact of_isStepKernel (IsStepKernel.rect ha hb)
  | compl t ht ih =>
    have h := map₂ (mi ht) ih (of_isStepKernel (IsStepKernel.const (X := X) 0))
      (op := fun a _ => 1 - a) (c := 1)
      fun a b a' b' => by
        rw [NNReal.coe_one, one_mul, show 1 - a - (1 - a') = -(a - a') by ring, abs_neg]
        exact le_add_of_nonneg_right (abs_nonneg _)
    convert h using 1
    funext p
    by_cases hp : p ∈ t <;> simp [hp]
  | iUnion F hd hF ih =>
    have mA : ∀ N, MeasurableSet (accumulate F N) := fun N =>
      MeasurableSet.biUnion (to_countable _) fun i _ => hF i
    -- finite unions
    have hfin : ∀ N, IsStepKernelLimit μ ((accumulate F N).indicator fun _ => (1 : ℝ)) := by
      intro N
      induction N with
      | zero =>
        have : accumulate F 0 = F 0 := by simp [accumulate]
        rw [this]
        exact ih 0
      | succ N hN =>
        have h := map₂ (mi (mA N)) hN (ih (N + 1)) (op := max) (c := 1)
          fun a b a' b' => by
            rw [NNReal.coe_one, one_mul]
            exact (abs_max_sub_max_le_max _ _ _ _).trans
              (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
        convert h using 1
        funext p
        rw [accumulate_succ]
        by_cases h1 : p ∈ accumulate F N <;> by_cases h2 : p ∈ F (N + 1) <;> simp [h1, h2]
    refine of_approx (mi (MeasurableSet.iUnion hF)) fun δ hδ => ?_
    have hsub : ∀ N, accumulate F N ⊆ ⋃ i, F i := fun N => accumulate_subset_iUnion N
    have ht : Tendsto (fun N => μ ((⋃ i, F i) \ accumulate F N)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ (⋃ i, F i)))
        (tendsto_measure_iUnion_accumulate (μ := μ) (s := F)) (.inl (measure_ne_top _ _))
      rw [tsub_self] at h1
      refine h1.congr fun N => ?_
      rw [measure_sdiff (hsub N) (mA N).nullMeasurableSet
        (measure_ne_top _ _)]
    obtain ⟨N, hN⟩ := ((tendsto_order.1 ht).2 δ (pos_iff_ne_zero.2 hδ)).exists
    refine ⟨_, mi (mA N), hfin N, ?_⟩
    have e : ∀ p, ‖(⋃ i, F i).indicator (fun _ => (1 : ℝ)) p -
        (accumulate F N).indicator (fun _ => (1 : ℝ)) p‖ₑ =
        ((⋃ i, F i) \ accumulate F N).indicator (fun _ => (1 : ℝ≥0∞)) p := fun p => by
      by_cases h1 : p ∈ accumulate F N
      · simp [h1, hsub N h1]
      · by_cases h2 : p ∈ ⋃ i, F i <;> simp [h1, h2]
    simp only [e]
    rw [lintegral_indicator_const ((MeasurableSet.iUnion hF).diff
      (mA N)), one_mul]
    exact hN.le

/-- **Step kernels are dense in `L¹`.** -/
theorem of_integrable (hf : Integrable f μ) : IsStepKernelLimit μ f := by
  have add : ∀ {f g : X × X → ℝ}, Integrable f μ → IsStepKernelLimit μ f → IsStepKernelLimit μ g →
      IsStepKernelLimit μ (f + g) := fun hf h1 h2 =>
    map₂ hf.aemeasurable h1 h2 (op := (· + ·)) (c := 1) fun a b a' b' => by
      rw [NNReal.coe_one, one_mul, add_sub_add_comm]
      exact abs_add_le _ _
  have cong : ∀ {f g : X × X → ℝ}, f =ᵐ[μ] g → IsStepKernelLimit μ f → IsStepKernelLimit μ g :=
    fun h h1 δ hδ => by
      obtain ⟨k, hk, h2⟩ := h1 δ hδ
      refine ⟨k, hk, (lintegral_congr_ae ?_).trans_le h2⟩
      filter_upwards [h] with p hp
      rw [hp]
  refine Integrable.induction (IsStepKernelLimit μ) (fun c s hs _ => ?_)
    (fun f g _ hf _ h1 h2 => add hf h1 h2) ?_ (fun f g h _ h1 => cong h h1) hf
  · have h := map₂ (measurable_const.indicator hs).aemeasurable (indicator_one (μ := μ) hs)
      (of_isStepKernel (IsStepKernel.const (X := X) 0)) (op := fun a _ => c * a) (c := ‖c‖₊)
      fun a b a' b' => by
        rw [coe_nnNorm, Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
    convert h using 1
    funext p
    by_cases hp : p ∈ s <;> simp [hp]
  · refine isClosed_of_closure_subset fun f hf => ?_
    refine of_approx (Lp.aestronglyMeasurable f).aemeasurable fun δ hδ => ?_
    obtain ⟨g, hg, h1⟩ := EMetric.mem_closure_iff.1 hf δ (pos_iff_ne_zero.2 hδ)
    refine ⟨g, (Lp.aestronglyMeasurable g).aemeasurable, hg, ?_⟩
    rw [Lp.edist_def, eLpNorm_one_eq_lintegral_eNorm
      ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))] at h1
    exact h1.le

end IsStepKernelLimit

/-- Approximate a bounded symmetric kernel before normalizing its squared integral. -/
theorem exists_bounded_symm_step_kernel {ρ : Measure X} [IsFiniteMeasure ρ]
    (hsmall : ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (κ : X → Fin m), Measurable κ ∧
      ∀ i, ρ.real (κ ⁻¹' {i}) ≤ η)
    {f : X × X → ℝ} (mf : Measurable f) (hs : ∀ x y, f (x, y) = f (y, x)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |f p| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (π : X → Fin n) (A : Fin n → Fin n → ℝ), Measurable π ∧ (∀ a b, A a b = A b a) ∧
      (∀ a, A a a = 0) ∧ (∀ a b, |A a b| ≤ M) ∧
      ∫ p, |f p - A (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤ δ := by
  set r := ρ.real univ with hr
  have hr0 : 0 ≤ r := measureReal_nonneg
  let η := δ / (1 + M * r)
  have hη : 0 < η := by positivity
  have iB : ∀ {g : X × X → ℝ} {B : ℝ}, Measurable g → (∀ p, |g p| ≤ B) →
      Integrable g (ρ.prod ρ) := fun mg hB => .of_bound mg.aestronglyMeasurable _ (.of_forall hB)
  have if' := iB mf hM
  obtain ⟨k, hk, h1⟩ := IsStepKernelLimit.of_integrable if' (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη).ne'
  have mk := hk.measurable
  obtain ⟨n, π, A, hπ, hkA⟩ := hk
  obtain ⟨m, κ, hκ, hκη⟩ := hsmall η hη
  -- the kernel
  let clip : ℝ → ℝ := fun t => max (-M) (min M t)
  have clipM : ∀ t, |clip t| ≤ M := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have clipL : ∀ {s t : ℝ}, |s| ≤ M → |s - clip t| ≤ |s - t| := fun {s t} hs => by
    have h3 : clip s = s := by
      simp only [clip]
      rw [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
    calc |s - clip t| = |clip s - clip t| := by rw [h3]
      _ ≤ |min M s - min M t| := by
        refine (abs_max_sub_max_le_max (-M) (min M s) (-M) (min M t)).trans ?_
        rw [sub_self, abs_zero]
        exact max_le (abs_nonneg _) le_rfl
      _ ≤ |s - t| := by
        refine (abs_min_sub_min_le_max M s M t).trans ?_
        rw [sub_self, abs_zero]
        exact max_le (abs_nonneg _) le_rfl
  let B : Fin n → Fin n → ℝ := fun a b => (clip (A a b) + clip (A b a)) / 2
  have hB : ∀ a b, |B a b| ≤ M := fun a b => by
    simp only [B]
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_add_le (clip (A a b)) (clip (A b a)), clipM (A a b), clipM (A b a)]
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let π' : X → Fin (n * m) := fun x => e (π x, κ x)
  let A' : Fin (n * m) → Fin (n * m) → ℝ := fun a b =>
    if (e.symm a).2 = (e.symm b).2 then 0 else B (e.symm a).1 (e.symm b).1
  have hA' : ∀ a b, |A' a b| ≤ M := fun a b => by
    simp only [A']
    split_ifs
    · simpa using hM0
    · exact hB _ _
  have hπ' : Measurable π' := Measurable.of_discrete.comp (hπ.prodMk hκ)
  let k' : X × X → ℝ := fun p => A' (π' p.1) (π' p.2)
  have mk' : Measurable k' := IsStepKernel.measurable ⟨_, π', A', hπ', fun _ => rfl⟩
  have hk' : ∀ p, |k' p| ≤ M := fun p => hA' _ _
  -- the distance to `f`
  have ik : Integrable (fun p => |f p - k p|) (ρ.prod ρ) := by
    refine ⟨(continuous_abs.measurable.comp (mf.sub mk)).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun p => ?_) (h1.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
  have hk1 : ∫ p, |f p - k p| ∂(ρ.prod ρ) ≤ η := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => abs_nonneg _)
      ik.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hη.le ((lintegral_mono fun p => ?_).trans h1)
    rw [Real.eNorm_eq_ofReal_abs]
  let D : Set (X × X) := {p | κ p.1 = κ p.2}
  have mD : MeasurableSet D :=
    measurableSet_eq_fun (hκ.comp measurable_fst) (hκ.comp measurable_snd)
  have hD : (ρ.prod ρ).real D ≤ η * r := by
    have h3 : (ρ.prod ρ).real D = ∫ x, ρ.real (κ ⁻¹' {κ x}) ∂ρ := by
      rw [measureReal_def, Measure.prod_apply mD, integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ => measureReal_nonneg)]
      · congr 1
        refine lintegral_congr fun x => ?_
        rw [ofReal_measureReal]
        congr 1
        ext y
        simp [D, eq_comm]
      · exact ((Measurable.of_discrete (f := fun i => ρ.real (κ ⁻¹' {i}))).comp
          hκ).aestronglyMeasurable
    rw [h3]
    refine (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg)
      (integrable_const η) (.of_forall fun x => hκη _)).trans_eq ?_
    simp [hr, mul_comm]
  have hdist : ∫ p, |f p - k' p| ∂(ρ.prod ρ) ≤ (1 + M * r) * η := by
    have ip : Integrable (fun p => (|f p - k p| + |f p.swap - k p.swap|) / 2 +
        D.indicator (fun _ => M) p) (ρ.prod ρ) :=
      ((ik.add ik.swap).div_const 2).add ((integrable_const M).indicator mD)
    refine (integral_mono (if'.sub (iB mk' hk')).abs ip fun p => ?_).trans ?_
    · obtain ⟨x, y⟩ := p
      change |f (x, y) - k' (x, y)| ≤ _
      simp only [Prod.swap_prod_mk]
      by_cases hp : κ x = κ y
      · have h3 : k' (x, y) = 0 := by simp [k', A', π', hp]
        rw [h3, indicator_of_mem (show (x, y) ∈ D from hp), sub_zero]
        exact (hM _).trans (le_add_of_nonneg_left (by positivity))
      · have h3 : k' (x, y) = (clip (k (x, y)) + clip (k (y, x))) / 2 := by
          simp [k', A', π', hp, B, hkA]
        rw [h3, indicator_of_notMem (show (x, y) ∉ D from hp), add_zero]
        have h4 := clipL (t := k (x, y)) (hM (x, y))
        have h5 := clipL (t := k (y, x)) (hM (y, x))
        rw [show f (x, y) - (clip (k (x, y)) + clip (k (y, x))) / 2 =
          ((f (x, y) - clip (k (x, y))) + (f (y, x) - clip (k (y, x)))) / 2 by rw [hs y x]; ring,
          abs_div, abs_two]
        linarith [abs_add_le (f (x, y) - clip (k (x, y))) (f (y, x) - clip (k (y, x)))]
    · have i5 : Integrable (fun p => (|f p - k p| + |f p.swap - k p.swap|) / 2) (ρ.prod ρ) :=
        (ik.add ik.swap).div_const 2
      have i6 : Integrable (fun p => |f p.swap - k p.swap|) (ρ.prod ρ) := ik.swap
      rw [integral_add i5 ((integrable_const M).indicator mD),
        integral_div, integral_add ik i6, integral_indicator_const _ mD,
        integral_prod_swap (fun p => |f p - k p|), smul_eq_mul]
      nlinarith
  refine ⟨n * m, π', A', hπ', fun a b => ?_, fun a => by simp [A'], hA', ?_⟩
  · simp only [A', B, eq_comm (a := (e.symm a).2)]
    split_ifs
    · rfl
    · ring
  · exact hdist.trans_eq (mul_div_cancel₀ _ (by positivity))

/-- Rescale a bounded approximation to recover the squared integral of the original function. -/
theorem exists_sq_integral_normalization {μ : Measure X} [IsFiniteMeasure μ]
    {f k : X → ℝ} (mf : Measurable f) (mk : Measurable k) {M : ℝ} (hM0 : 0 ≤ M)
    (hf : ∀ p, |f p| ≤ M) (hk : ∀ p, |k p| ≤ M) {v : ℝ} (hv : 0 < v)
    (h2 : ∫ p, f p ^ 2 ∂μ = v) {d : ℝ} (hd : ∫ p, |f p - k p| ∂μ ≤ d)
    (hdv : 2 * M * d ≤ v / 2) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 2 ∧ |s - 1| ≤ 4 * M / v * d ∧
      (∫ p, (s * k p) ^ 2 ∂μ) = v ∧
      ∫ p, |f p - s * k p| ∂μ ≤ (1 + 4 * M ^ 2 * μ.real univ / v) * d := by
  have iB : ∀ {g : X → ℝ} {B : ℝ}, Measurable g → (∀ p, |g p| ≤ B) → Integrable g μ :=
    fun mg hB => .of_bound mg.aestronglyMeasurable _ (.of_forall hB)
  have iD : Integrable (fun p => |f p - k p|) μ := ((iB mf hf).sub (iB mk hk)).abs
  have hd0 : 0 ≤ d := (integral_nonneg fun p => abs_nonneg (f p - k p)).trans hd
  set V := ∫ p, k p ^ 2 ∂μ with hV
  have sqB : ∀ {g : X → ℝ}, Measurable g → (∀ p, |g p| ≤ M) →
      Integrable (fun p => g p ^ 2) μ := fun mg hg =>
    iB (mg.pow_const 2) (B := M ^ 2) fun p => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg p) 2
  have hVv : |v - V| ≤ 2 * M * d := by
    rw [← h2, hV, ← integral_sub (sqB mf hf) (sqB mk hk), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (iD.const_mul (2 * M)) (.of_forall fun p => ?_)).trans ?_
    · rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hf p, hk p]))
        (abs_nonneg _)
    · rw [integral_const_mul]
      gcongr
  have hV2 : v / 2 ≤ V := by linarith [(abs_le.1 hVv).2]
  have hV0 : 0 < V := by linarith
  set s := √(v / V)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = v / V := Real.sq_sqrt (by positivity)
  have hs2 : s ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨two_pos.le, ?_⟩
    rw [div_le_iff₀ hV0]
    linarith
  have hs1 : |s - 1| ≤ 4 * M / v * d := by
    have h : |s - 1| ≤ |s ^ 2 - 1| := by
      rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, abs_mul]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine h.trans ?_
    rw [hsq, div_sub_one hV0.ne', abs_div, abs_of_pos hV0]
    calc |v - V| / V ≤ 2 * M * d / (v / 2) := by gcongr
      _ = _ := by ring
  refine ⟨s, hs0, hs2, hs1, ?_, ?_⟩
  · simp only [mul_pow]
    rw [integral_const_mul, hsq]
    exact div_mul_cancel₀ _ hV0.ne'
  · have i3 : Integrable (fun p => |f p - k p| + |s - 1| * M) μ :=
      iD.add (integrable_const _)
    refine (integral_mono ((iB mf hf).sub ((iB mk hk).const_mul s)).abs i3 fun p => ?_).trans ?_
    · change |f p - s * k p| ≤ _
      rw [show f p - s * k p = (f p - k p) - (s - 1) * k p by ring]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hk p) (abs_nonneg _)
    · rw [integral_add iD (integrable_const _), integral_const, smul_eq_mul]
      have hR : 0 ≤ μ.real univ := measureReal_nonneg
      calc _ ≤ d + μ.real univ * (4 * M / v * d * M) := by gcongr
        _ = _ := by ring

/-- **Symmetric step kernels.** A bounded symmetric kernel is a limit in `L¹` of symmetric step
kernels that vanish on the diagonal cells and have the same `L²` norm. -/
theorem exists_symm_step_kernel {ρ : Measure X} [IsFiniteMeasure ρ]
    (hsmall : ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (κ : X → Fin m), Measurable κ ∧
      ∀ i, ρ.real (κ ⁻¹' {i}) ≤ η)
    {f : X × X → ℝ} (mf : Measurable f) (hs : ∀ x y, f (x, y) = f (y, x)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |f p| ≤ M) {v : ℝ} (hv : 0 < v) (h2 : ∫ p, f p ^ 2 ∂(ρ.prod ρ) = v) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (n : ℕ) (π : X → Fin n) (A : Fin n → Fin n → ℝ), Measurable π ∧ (∀ a b, A a b = A b a) ∧
      (∀ a, A a a = 0) ∧ (∀ a b, |A a b| ≤ 2 * M) ∧
      ∫ p, A (π p.1) (π p.2) ^ 2 ∂(ρ.prod ρ) = v ∧
      ∫ p, |f p - A (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤ δ := by
  let c := 1 + 4 * M ^ 2 * (ρ.prod ρ).real univ / v
  have hc : 0 < c := by positivity
  let d := min (δ / c) (v / 2 / (2 * M + 1))
  have hd : 0 < d := by positivity
  have hdδ : c * d ≤ δ := by
    calc c * d ≤ c * (δ / c) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
      _ = δ := mul_div_cancel₀ _ hc.ne'
  have hdv : 2 * M * d ≤ v / 2 := by
    have h : 0 < 2 * M + 1 := by positivity
    calc 2 * M * d ≤ (2 * M + 1) * (v / 2 / (2 * M + 1)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) hd.le h.le
      _ = v / 2 := mul_div_cancel₀ _ h.ne'
  obtain ⟨n, π, A, hπ, hsymm, hdiag, hA, hD⟩ :=
    exists_bounded_symm_step_kernel hsmall mf hs hM0 hM hd
  have mk : Measurable (fun p : X × X => A (π p.1) (π p.2)) :=
    IsStepKernel.measurable ⟨n, π, A, hπ, fun _ => rfl⟩
  obtain ⟨s, hs0, hs2, -, hnorm, hdist⟩ :=
    exists_sq_integral_normalization mf mk hM0 hM (fun p => hA (π p.1) (π p.2)) hv h2 hD hdv
  refine ⟨n, π, fun a b => s * A a b, hπ, fun a b => congrArg (s * ·) (hsymm a b),
    fun a => by simpa only [mul_zero] using congrArg (s * ·) (hdiag a),
    fun a b => ?_, hnorm, hdist.trans hdδ⟩
  rw [abs_mul, abs_of_nonneg hs0]
  exact mul_le_mul hs2 (hA a b) (abs_nonneg _) two_pos.le

end MeasureTheory
