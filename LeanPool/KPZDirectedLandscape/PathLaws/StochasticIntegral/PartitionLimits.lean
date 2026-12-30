/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Simple
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartitionMesh
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Deterministic partition limits

Cell selection and endpoint approximations for [BI-3.4a] and [BI-4.5].
-/

@[expose] public section
namespace PathLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A partition cell selects one coefficient in any literal cell sum;
repeated partition points give empty cells; [BI-3.4a]. -/
theorem TimePartition.cellSum_eq {T : ℝ≥0} (p : TimePartition T)
    {E : Type*} [AddCommMonoid E] (c : Fin p.count → E)
    (v : Set.Iic T) (k : Fin p.count)
    (hv : p.point k.castSucc < v ∧ v ≤ p.point k.succ) :
    (∑ j : Fin p.count, (Set.Ioc (p.point j.castSucc) (p.point j.succ)).indicator
      (fun _ => c j) v) = c k := by
  classical
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_apply]
    exact ite_eq_left hv
  · intro l _ hl
    apply Set.indicator_of_notMem
    intro hv'
    rcases lt_or_gt_of_ne hl with hlk | hkl
    · have hord : l.succ ≤ k.castSucc := by exact_mod_cast hlk
      exact not_lt_of_ge (hv'.2.trans (p.monotone_point hord)) hv.1
    · have hord : k.succ ≤ l.castSucc := by exact_mod_cast hkl
      exact not_lt_of_ge (hv.2.trans (p.monotone_point hord)) hv'.1
  · exact fun hk => (hk (Finset.mem_univ _)).elim

/-- Cell sums also select time-dependent coefficients at the actual
integration variable; [BI-3.4a]. -/
theorem TimePartition.cellSum_fun_eq {T : ℝ≥0} (p : TimePartition T)
    {E : Type*} [AddCommMonoid E] (c : Fin p.count → Set.Iic T → E)
    (v : Set.Iic T) (k : Fin p.count)
    (hv : p.point k.castSucc < v ∧ v ≤ p.point k.succ) :
    (∑ j : Fin p.count, (Set.Ioc (p.point j.castSucc) (p.point j.succ)).indicator
      (c j) v) = c k v := by
  classical
  have he : (∑ j : Fin p.count, (Set.Ioc (p.point j.castSucc) (p.point j.succ)).indicator
      (c j) v) = ∑ j : Fin p.count, (Set.Ioc (p.point j.castSucc) (p.point j.succ)).indicator
        (fun _ => c j v) v := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Set.indicator_apply]
  rw [he]
  exact p.cellSum_eq (fun j => c j v) v k hv

/-- Right endpoints of the cells containing a fixed positive time tend
to that time as the mesh vanishes; [BI-3.4a]. -/
theorem TimePartition.tendsto_cell_right {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (v : Set.Iic T) (k : (n : ℕ) → Fin (p n).count)
    (hk : ∀ n, (p n).point (k n).castSucc < v ∧ v ≤ (p n).point (k n).succ) :
    Tendsto (fun n => (p n).point (k n).succ) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : Tendsto (fun n => ((p n).mesh : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hmesh
  filter_upwards [hm.eventually_lt_const hε] with n hn
  have hlow : (v.val : ℝ) ≤ (((p n).point (k n).succ).val : ℝ) := (hk n).2
  rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  have hh := Finset.le_sup (s := Finset.univ)
    (f := fun j : Fin (p n).count => ((p n).point j.succ).val - ((p n).point j.castSucc).val)
    (Finset.mem_univ (k n))
  change (((p n).point (k n).succ).val - ((p n).point (k n).castSucc).val : ℝ≥0) ≤ (p n).mesh at hh
  have hc := NNReal.coe_le_coe.mpr hh
  rw [NNReal.coe_sub ((p n).monotone_point (Fin.castSucc_le_succ (k n)))] at hc
  have hleft : ((((p n).point (k n).castSucc).val : ℝ)) ≤ (v.val : ℝ) := (hk n).1.le
  linarith only [hc, hleft, hn]

/-- Continuous real binary operations preserve convergence in probability
on a finite measure space; used in the quadratic-sum limits of [BI-3.4a]. -/
theorem tendstoInMeasure_real_binary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (f g : ℕ → Ω → ℝ) (f₀ g₀ : Ω → ℝ)
    (hmf : ∀ n, Measurable (f n)) (hmg : ∀ n, Measurable (g n))
    (hf : TendstoInMeasure P f atTop f₀) (hg : TendstoInMeasure P g atTop g₀)
    (ψ : ℝ × ℝ → ℝ) (hψ : Continuous ψ) :
    TendstoInMeasure P (fun n ω => ψ (f n ω, g n ω)) atTop
      (fun ω => ψ (f₀ ω, g₀ ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hψ.measurable.comp ((hmf n).prodMk (hmg n))).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨r, hr, ha⟩ := (hf.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨q, hq, hb⟩ := (hg.comp (hns.comp hr).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r ∘ q, hr.comp hq, ?_⟩
  filter_upwards [ha, hb] with ω haω hbω
  exact hψ.continuousAt.tendsto.comp ((haω.comp hq.tendsto_atTop).prodMk_nhds hbω)

/-- Finite sums preserve convergence in probability, including their
possibly random limits; used in [BI-3.4a]. -/
theorem tendstoInMeasure_real_sum {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsFiniteMeasure P] (f : κ → ℕ → Ω → ℝ) (g : κ → Ω → ℝ)
    (hm : ∀ k n, Measurable (f k n))
    (hf : ∀ k, TendstoInMeasure P (f k) atTop (g k)) :
    TendstoInMeasure P (fun n ω => ∑ k, f k n ω) atTop (fun ω => ∑ k, g k ω) := by
  classical
  have hs : ∀ s : Finset κ, TendstoInMeasure P (fun n ω => ∑ k ∈ s, f k n ω)
      atTop (fun ω => ∑ k ∈ s, g k ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun _ => tendsto_const_nhds)
    | @insert k s hk ih =>
      have ha := tendstoInMeasure_real_binary (f k) (fun n ω => ∑ j ∈ s, f j n ω)
        (g k) (fun ω => ∑ j ∈ s, g j ω) (hm k)
        (fun n => Finset.measurable_sum _ (fun j _ => hm j n)) (hf k) ih
        (fun z => z.1 + z.2) (by fun_prop)
      simpa only [Finset.sum_insert hk] using ha
  exact hs Finset.univ

/-- Left endpoints of cells containing a fixed time approach it as the
mesh vanishes, including repeated partition points; [BI-3.4a]. -/
theorem TimePartition.tendsto_cell_left {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (v : Set.Iic T) (k : (n : ℕ) → Fin (p n).count)
    (hk : ∀ n, (p n).point (k n).castSucc < v ∧ v ≤ (p n).point (k n).succ) :
    Tendsto (fun n => (p n).point (k n).castSucc) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : Tendsto (fun n => ((p n).mesh : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hmesh
  filter_upwards [hm.eventually_lt_const hε] with n hn
  have hleft : ((((p n).point (k n).castSucc).val : ℝ)) ≤ (v.val : ℝ) := (hk n).1.le
  rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleft)]
  have hh := Finset.le_sup (s := Finset.univ)
    (f := fun j : Fin (p n).count => ((p n).point j.succ).val - ((p n).point j.castSucc).val)
    (Finset.mem_univ (k n))
  change (((p n).point (k n).succ).val - ((p n).point (k n).castSucc).val : ℝ≥0) ≤ (p n).mesh at hh
  have hc := NNReal.coe_le_coe.mpr hh
  rw [NNReal.coe_sub ((p n).monotone_point (Fin.castSucc_le_succ (k n)))] at hc
  have hright : (v.val : ℝ) ≤ (((p n).point (k n).succ).val : ℝ) := (hk n).2
  linarith only [hc, hright, hn]

/-- A continuous coefficient sampled at left endpoints still converges
after multiplication by an interval mask, away from its two endpoints;
this is the deterministic stopped approximation in [BI-4.5]. -/
theorem TimePartition.tendsto_masked_cell_left {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (G : Set.Iic T → ℝ) (hG : Continuous G) (σ τ v : Set.Iic T)
    (hvσ : v ≠ σ) (hvτ : v ≠ τ) (k : (n : ℕ) → Fin (p n).count)
    (hk : ∀ n, (p n).point (k n).castSucc < v ∧ v ≤ (p n).point (k n).succ) :
    Tendsto (fun n => if σ < (p n).point (k n).castSucc ∧
        (p n).point (k n).castSucc ≤ τ then G ((p n).point (k n).castSucc) else 0)
      atTop (𝓝 (if σ < v ∧ v ≤ τ then G v else 0)) := by
  have hl := TimePartition.tendsto_cell_left p hmesh v k hk
  -- Each mask is eventually constant off its boundary.
  have hσ : ∀ᶠ n in atTop, (σ < (p n).point (k n).castSucc) ↔ σ < v := by
    rcases lt_or_gt_of_ne hvσ with h | h
    · filter_upwards [(tendsto_order.1 hl).2 σ h] with n hn
      exact iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge h.le)
    · filter_upwards [(tendsto_order.1 hl).1 σ h] with n hn
      exact iff_of_true hn h
  have hτ : ∀ᶠ n in atTop, ((p n).point (k n).castSucc ≤ τ) ↔ v ≤ τ := by
    rcases lt_or_gt_of_ne hvτ with h | h
    · filter_upwards [(tendsto_order.1 hl).2 τ h] with n hn
      exact iff_of_true hn.le h.le
    · filter_upwards [(tendsto_order.1 hl).1 τ h] with n hn
      exact iff_of_false (not_le_of_gt hn) (not_le_of_gt h)
  have hlim : Tendsto (fun n => if σ < v ∧ v ≤ τ then
      G ((p n).point (k n).castSucc) else 0) atTop
      (𝓝 (if σ < v ∧ v ≤ τ then G v else 0)) := by
    split_ifs
    · exact (hG.tendsto v).comp hl
    · exact tendsto_const_nhds
  apply hlim.congr'
  filter_upwards [hσ, hτ] with n hnσ hnτ
  simp only [hnσ, hnτ]

/-- Convergence in probability at finitely many coordinates permits a
measurable random choice of coordinate; used for grid-valued stops in [BI-3.4a]. -/
theorem tendstoInMeasure_finite_evaluation {Ω K : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (grid : Finset K) (τ : Ω → K)
    (hτ : ∀ ω, τ ω ∈ grid) (hmτ : ∀ r ∈ grid, MeasurableSet {ω | τ ω = r})
    (X : ℕ → K → Ω → ℝ) (Y : K → Ω → ℝ)
    (hmX : ∀ n r, Measurable (X n r))
    (hX : ∀ r, TendstoInMeasure P (fun n => X n r) atTop (Y r)) :
    TendstoInMeasure P (fun n ω => X n (τ ω) ω) atTop (fun ω => Y (τ ω) ω) := by
  classical
  have hsel (Z : K → Ω → ℝ) (ω : Ω) :
      (∑ r : {r // r ∈ grid}, {ω | τ ω = r.val}.indicator (Z r.val) ω) = Z (τ ω) ω := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    simpa only [Subtype.ext_iff] using
      Finset.sum_ite_eq_of_mem Finset.univ (⟨τ ω, hτ ω⟩ : {r // r ∈ grid})
        (fun r => Z r.val ω) (Finset.mem_univ _)
  have hsum := tendstoInMeasure_real_sum (κ := {r // r ∈ grid})
    (fun r n => {ω | τ ω = r.val}.indicator (X n r.val))
    (fun r => {ω | τ ω = r.val}.indicator (Y r.val))
    (fun r n => (hmX n r.val).indicator (hmτ r.val r.property))
    (fun r => (hX r.val).indicator {ω | τ ω = r.val})
  simpa only [hsel] using hsum

end PathLaws
end
