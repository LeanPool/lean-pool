/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.GridIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.BrownianRows
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# Brownian last passage against the grid recursion (packet PK4d, step T3)

The grid recursion driven by the increments of `−W 1, …, −W N` over the cells of `t ℕ / M`
converges, for every path, to `rbmPosition` as `M → ∞`, by uniform continuity. The array of
increments is a family of independent Gaussians of variance `t / M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology

namespace KPZIdentification.RBM.TasepToRbm

open KPZIdentification.RBM.TasepLimit

/-- The rows `−W (n + 1)` read on the grid `t ℕ / M`. -/
noncomputable def brownianRow (W : ℤ → C(ℝ, ℝ)) (t : ℝ≥0) (M n m : ℕ) : ℝ :=
  -W (n + 1 : ℕ) ((t * m / M : ℝ≥0) : ℝ)

/-- **Pathwise convergence** of the grid recursion to Brownian last passage. -/
theorem tendsto_incrementPosition_brownian (W : ℤ → C(ℝ, ℝ)) {X0 : ℕ → ℝ}
    (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ≥0} (ht : 0 < t) {N n : ℕ} (hn : n < N) :
    Tendsto (fun M => incrementPosition (fun k => X0 (k + 1))
      (rowIncrement N M (brownianRow W t M)) n) atTop
      (𝓝 (rbmPosition W X0 t.coe_nonneg (n + 1))) := by
  have ht' : (0 : ℝ) < t := ht
  have hmod (w : ℝ) (hw : 0 < w) : ∀ᶠ M : ℕ in atTop, ∀ k < N, ∀ r ∈ Set.Icc (0 : ℝ) t,
      ∀ s ∈ Set.Icc (0 : ℝ) t, |s - r| ≤ t / M → |W (k + 1 : ℕ) r - W (k + 1 : ℕ) s| ≤ w := by
    have hk (k : ℕ) : ∀ᶠ M : ℕ in atTop, ∀ r ∈ Set.Icc (0 : ℝ) t,
        ∀ s ∈ Set.Icc (0 : ℝ) t, |s - r| ≤ t / M →
          |W (k + 1 : ℕ) r - W (k + 1 : ℕ) s| ≤ w := by
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous
        (W (k + 1 : ℕ)).continuous.continuousOn (s := Set.Icc (0 : ℝ) t)
      obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.mp huc w hw
      have hlim : Tendsto (fun M : ℕ => (t : ℝ) / M) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      filter_upwards [hlim.eventually_lt_const hρ] with M hM r hr s hs hrs
      have h1 := h r hr s hs (by rw [dist_comm, Real.dist_eq]; linarith)
      rw [Real.dist_eq] at h1
      exact h1.le
    have h1 := (Finset.range N).eventually_all.mpr fun k _ => hk k
    filter_upwards [h1] with M hM k hkN
    exact hM k (Finset.mem_range.mpr hkN)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hN2 : (0 : ℝ) < N + 2 := by positivity
  set w : ℝ := ε / (4 * (N + 2)) with hwdef
  have hw : 0 < w := by positivity
  filter_upwards [hmod w hw, eventually_gt_atTop 0] with M hM hM0
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hM1 : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hM0.ne'
  let τ : ℕ → ℝ≥0 := fun m => t * m / M
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτM : τ M = t := by simp only [τ]; field_simp
  have hτc (m : ℕ) : (τ m : ℝ) = t * m / M := by simp [τ]
  have hτmono : Monotone τ := by
    intro a b hab
    have : (a : ℝ≥0) ≤ b := by exact_mod_cast hab
    simp only [τ]
    gcongr
  have key := abs_sub_rbmGridPosition_le (N := N) (M := M)
    (ξ := fun k (s : ℝ≥0) => rbmPosition W X0 s.coe_nonneg (k + 1))
    (f := fun k (s : ℝ≥0) => -W (k + 1 : ℕ) (s : ℝ)) hτmono (x := fun k => X0 (k + 1))
    (e := 0) hw.le ?_ ?_ ?_ ?_ ?_ n hn M le_rfl
  · rw [incrementPosition_rowIncrement _ _ hn, dist_comm, Real.dist_eq]
    have h1 : rbmPosition W X0 (τ M).coe_nonneg (n + 1) =
        rbmPosition W X0 t.coe_nonneg (n + 1) := by rw [hτM]
    rw [← h1]
    refine key.trans_lt ?_
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.le
    calc ((n : ℝ) + 2) * (0 + 2 * w) ≤ (N + 2) * (0 + 2 * w) := by gcongr
      _ = ε / 2 := by rw [hwdef]; field_simp; ring
      _ < ε := by linarith
  · intro k _ s s' _ hs
    have := rbmPosition_le_add_increment W X0 s.coe_nonneg (NNReal.coe_le_coe.mpr hs) k
    linarith
  · intro k _ s _
    exact rbmPosition_succ_le W X0 s.coe_nonneg k
  · intro k _ m _
    have h0 : rbmPosition W X0 (τ 0).coe_nonneg (k + 1) = X0 (k + 1) := by
      rw [← rbmPosition_zero W hX0 k]
      simp only [hτ0]
      rfl
    have hc0 : ((τ 0 : ℝ≥0) : ℝ) = 0 := by rw [hτ0]; rfl
    rcases rbmPosition_decompose W X0 (τ m).coe_nonneg k with h | ⟨k', hk', r, hr, hrs, h⟩
    · left
      rw [h0, hc0]
      linarith
    · right
      refine ⟨k', hk', ⟨r, hr⟩, by rw [hτ0]; exact zero_le, NNReal.coe_le_coe.mp hrs, ?_⟩
      have h2 : rbmPosition W X0 hr (k' + 1) +
          (-W (k + 1 : ℕ) (τ m : ℝ) - -W (k + 1 : ℕ) r) - 0 ≤
            rbmPosition W X0 (τ m).coe_nonneg (k + 1) := by linarith
      exact h2
  · intro k _
    have h0 : rbmPosition W X0 (τ 0).coe_nonneg (k + 1) = X0 (k + 1) := by
      rw [← rbmPosition_zero W hX0 k]
      simp only [hτ0]
      rfl
    rw [h0, sub_self, abs_zero]
  · intro m hm r _ hr
    have hrt : (r : ℝ) ≤ t * m / M := by rw [← hτc]; exact hr
    have hjle : ⌈(r : ℝ) * M / t⌉₊ ≤ m := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ ht']
      rw [le_div_iff₀ hM0'] at hrt
      linarith
    have h1 : (r : ℝ) ≤ τ ⌈(r : ℝ) * M / t⌉₊ := by
      rw [hτc, le_div_iff₀ hM0']
      have := Nat.le_ceil ((r : ℝ) * M / t)
      rw [div_le_iff₀ ht'] at this
      linarith
    have h2 : (τ ⌈(r : ℝ) * M / t⌉₊ : ℝ) ≤ r + t / M := by
      rw [hτc, div_le_iff₀ hM0']
      have := Nat.ceil_lt_add_one (a := (r : ℝ) * M / t) (by positivity)
      have h3 : (t : ℝ) * ⌈(r : ℝ) * M / t⌉₊ ≤ t * ((r : ℝ) * M / t + 1) := by gcongr
      refine h3.trans (le_of_eq ?_)
      field_simp
    have hmem (s : ℝ≥0) (hs : s ≤ τ M) : (s : ℝ) ∈ Set.Icc (0 : ℝ) t :=
      ⟨s.coe_nonneg, by rw [hτM] at hs; exact_mod_cast hs⟩
    refine ⟨_, hjle, NNReal.coe_le_coe.mp h1, fun k hk => ?_⟩
    have h4 := hM k hk r (hmem r (hr.trans (hτmono hm))) _ (hmem _ (hτmono (hjle.trans hm)))
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [neg_sub_neg]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℤ → Ω → C(ℝ, ℝ)}

theorem aemeasurable_brownianRow (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (t : ℝ≥0) (M n m : ℕ) : AEMeasurable (fun ω => brownianRow (fun j => W j ω) t M n m) μ :=
  ((hW (n + 1 : ℕ)).1.aemeasurable (t * m / M)).neg

/-- The array of Brownian increments consists of independent Gaussians of variance `t / M`. -/
theorem hasLaw_brownianIncrement (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) (t : ℝ≥0) (N M : ℕ) :
    HasLaw (fun ω => rowIncrement N M (brownianRow (fun j => W j ω) t M))
      (Measure.pi fun _ => gaussianReal 0 (t / M)) μ := by
  let X : Fin N → Fin M → Ω → ℝ := fun n j ω =>
    brownianRow (fun j => W j ω) t M n (j + 1) - brownianRow (fun j => W j ω) t M n j
  have hτ : Monotone fun m : ℕ => t * m / M := by
    intro a b hab
    have : (a : ℝ≥0) ≤ b := by exact_mod_cast hab
    simp only
    gcongr
  have hXm (n : Fin N) (j : Fin M) : AEMeasurable (X n j) μ :=
    (aemeasurable_brownianRow hW t M n (j + 1)).sub (aemeasurable_brownianRow hW t M n j)
  refine iIndepFun.hasLaw_pi (X := fun p : Fin N × Fin M => X p.1 p.2) (fun p => ?_) ?_
  · have h1 := (hW (p.1 + 1 : ℕ)).1.hasLaw_sub (t * p.2 / M) (t * (p.2 + 1 : ℕ) / M)
    have hvar :
        nnDist ((t * p.2 / M : ℝ≥0) : ℝ) ((t * (p.2 + 1 : ℕ) / M : ℝ≥0) : ℝ) = t / M := by
      apply NNReal.coe_injective
      rw [coe_nnDist, Real.dist_eq, abs_sub_comm]
      push_cast
      rw [show (t : ℝ) * ((p.2 : ℕ) + 1) / M - t * (p.2 : ℕ) / M = t / M by ring]
      exact abs_of_nonneg (by positivity)
    rw [← hvar]
    convert! h1 using 1
    funext ω
    simp only [X, brownianRow, Pi.sub_apply]
    ring
  · refine iIndepFun_array hXm ?_ fun n => ?_
    · have h1 : iIndepFun (fun n : Fin N => W ((n : ℕ) + 1 : ℕ)) μ :=
        hind.precomp (g := fun n : Fin N => (((n : ℕ) + 1 : ℕ) : ℤ)) fun a b hab => by
          apply Fin.ext
          simpa using hab
      exact h1.comp (fun _ (w : C(ℝ, ℝ)) (j : Fin M) =>
        -w ((t * (j + 1 : ℕ) / M : ℝ≥0) : ℝ) - -w ((t * j / M : ℝ≥0) : ℝ)) fun _ => by
          refine measurable_pi_iff.mpr fun j => ?_
          exact ((continuous_eval_const _).neg.sub (continuous_eval_const _).neg).measurable
    · have h1 := ((hW (n + 1 : ℕ)).1.hasIndepIncrements.nat hτ).precomp
        (g := fun j : Fin M => (j : ℕ)) Fin.val_injective
      have h2 := h1.comp (fun _ x => -x) fun _ => measurable_neg
      convert! h2 using 2 with j
      funext ω
      simp only [X, brownianRow, Function.comp_apply]
      push_cast
      ring

end KPZIdentification.RBM.TasepToRbm

end
