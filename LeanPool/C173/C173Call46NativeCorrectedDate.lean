/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeTargetUpdate
public import LeanPool.C173.C173StoppedRiemann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-! # Corrected native increments converge at every prescribed mesh date -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Finset Set
open scoped NNReal Topology BigOperators

namespace C173.Call46
open Call33 (deltaForce mixedStoppedHeight)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The physical extra force, with the signed matrix difference and literal
homogeneous cubic term, evaluated on the true path. -/
def extraForce (K₀ K : ι → ι → ℝ) (u : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  deltaForce K₀ K x i + u * (x i) ^ 3

private theorem corrected_increment_eq (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R τ : ℝ) (t : ℕ → ℝ≥0) (j : ℕ) (w : Ω) (i : ι) :
    mixedCorrectedIncrement path K u R τ t j w i =
      Call01.rawIncrement path (t j) (t (j + 1)) w i +
        (@ite ℝ (w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg)
          (Classical.propDecidable _)
          (extraForce K₀ K u (path.state (t j) w) i * ((t (j + 1)-t j : ℝ≥0) : ℝ)) 0) /
          Real.sqrt (2 * T) := by
  classical
  by_cases h : w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg
  · simp only [mixedCorrectedIncrement, Call01.correct, mixedStoppedHeight, ite_eq_left h,
    extraForce]
    have hσ : Real.sqrt (2 * T) ≠ 0 := by positivity
    field_simp [hσ]; ring
  · simp only [mixedCorrectedIncrement, Call01.correct, mixedStoppedHeight, ite_eq_right h,
      Pi.zero_apply, mul_zero, sub_zero, zero_div, add_zero]

/-- The physical forcing associated with the stopped correction. Off the
native continuity event the caller should select its continuous-map version. -/
def mixedCorrectedForce (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (w : Ω) (s : ℝ) (i : ι) : ℝ :=
  additiveNoise path.noise T w s i +
    ∫ v in 0..min (radiusStop path R τ w) s, extraForce K₀ K u (path.state v w) i

/-- Cumulative corrected physical increments converge at the moving grid
right endpoint of a prescribed date. The strict prefix is clipped at that
endpoint; overshoot of either the exit or query is at most one mesh. -/
theorem corrected_right_endpoint_tendsto_on_path (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : Ω) (hc : ContinuousOn (fun v ↦ path.state v w) (Icc 0 τ))
    (hnoise : ContinuousOn (additiveNoise path.noise T w) (Icc 0 τ))
    {s : ℝ} (hs : s ∈ Icc 0 τ) {n m : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, t a 0 = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hmn : ∀ a, m a ≤ n a)
    (hdate : ∀ a, (t a (m a) : ℝ) ∈ Icc s τ)
    (hdateNear : ∀ a, (t a (m a) : ℝ) - s ≤ δ a)
    (hδ : ∀ a, 0 ≤ δ a) (hmesh : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) (i : ι) (hz0 : path.noise i 0 w = 0) :
    Tendsto (fun a ↦ Real.sqrt (2 * T) *
      ∑ j ∈ range (m a), mixedCorrectedIncrement path K u R τ (t a) j w i)
      atTop (𝓝 (mixedCorrectedForce path K u R τ w s i)) := by
  classical
  let ρ := radiusStop path R τ w
  let p (a j : ℕ) : ℝ := t a j
  let k (a : ℕ) := nativeStopPrefix path R τ (t a) (n a) w
  let l (a : ℕ) := min (k a) (m a)
  let f (v : ℝ) := extraForce K₀ K u (path.state v w) i
  have hp (a : ℕ) : Monotone (p a) := fun _ _ hh ↦ by exact_mod_cast ht a hh
  have hzero (a : ℕ) : p a 0 = 0 := by simp only [p, h0, NNReal.coe_zero]
  have hρ := radiusStop_mem_Icc path hτ (R := R) w
  have hcut (a : ℕ) : k a ≤ n a ∧ (∀ j ≤ n a,
      w ∈ Call11.alive path R τ (t a j) (t a j).coe_nonneg ↔ j < k a) ∧
      ρ ≤ p a (k a) ∧ p a (k a) - ρ ≤ δ a := by
    obtain ⟨j, hj, hact, hlo, hclose⟩ := radius_stop_grid_prefix path hτ (hδ a) w hc
      (ht a) (hzero a) (hend a) (hmesh a)
    rw [show k a = j from nativeStopPrefix_eq path hj hact]
    exact ⟨hj, hact, hlo, hclose⟩
  have hMin (a : ℕ) : p a (l a) = min (p a (k a)) (p a (m a)) := by
    rcases le_total (k a) (m a) with h | h
    · simp only [l, min_eq_left h, min_eq_left (hp a h)]
    · simp only [l, min_eq_right h, min_eq_right (hp a h)]
  have hprefixEnd (a : ℕ) : p a (l a) ∈ Icc (min ρ s) τ := by
    rw [hMin]
    exact ⟨min_le_min (hcut a).2.2.1 (hdate a).1, (min_le_right _ _).trans (hdate a).2⟩
  have hnear (a : ℕ) : p a (l a) - min ρ s ≤ δ a := by
    rw [hMin]
    by_cases h : ρ ≤ s
    · rw [min_eq_left h]
      linarith only [min_le_left (p a (k a)) (p a (m a)), (hcut a).2.2.2]
    · rw [min_eq_right (le_of_not_ge h)]
      have hl : p a (m a) - s ≤ δ a := hdateNear a
      linarith only [min_le_right (p a (k a)) (p a (m a)), hl]
  have hf : ContinuousOn f (Icc 0 τ) := by
    have h : Continuous (fun x : ι → ℝ ↦ extraForce K₀ K u x i) := by
      unfold extraForce deltaForce
      fun_prop
    exact h.comp_continuousOn hc
  have hsρ : min ρ s ∈ Icc 0 τ :=
    ⟨le_min hρ.1 hs.1, (min_le_left _ _).trans hρ.2⟩
  have hrim : Tendsto (fun a ↦ ∑ j ∈ range (l a), f (p a j) * (p a (j + 1)-p a j))
      atTop (𝓝 (∫ v in 0..min ρ s, f v)) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
      stopped_left_integral_tendsto hsρ hf (continuousOn_const (c := (1 : ℝ))) p l δ hp hzero
        hprefixEnd (fun a j hj ↦ hmesh a j (hj.trans_le ((min_le_left _ _).trans (hcut a).1)))
        hnear hlim
  have hsum (a : ℕ) :
      Real.sqrt (2 * T) * (∑ j ∈ range (m a), mixedCorrectedIncrement path K u R τ (t a) j w i) =
        additiveNoise path.noise T w (p a (m a)) i +
          ∑ j ∈ range (l a), f (p a j) * (p a (j + 1)-p a j) := by
    let g (j : ℕ) := if w ∈ Call11.alive path R τ (t a j) (t a j).coe_nonneg then
      f (p a j) * ((t a (j + 1)-t a j : ℝ≥0) : ℝ) else 0
    have hrows :
        (∑ j ∈ range (m a), mixedCorrectedIncrement path K u R τ (t a) j w i) =
          ∑ j ∈ range (m a), (Call01.rawIncrement path (t a j) (t a (j + 1)) w i +
            g j / Real.sqrt (2 * T)) :=
      sum_congr rfl fun j _ ↦ corrected_increment_eq path K hT u R τ (t a) j w i
    have hraw : (∑ j ∈ range (m a), Call01.rawIncrement path (t a j) (t a (j + 1)) w i) =
        path.noise i (t a (m a)) w := by
      simp only [Call01.rawIncrement, sum_range_sub (fun j ↦ path.noise i (t a j) w),
        h0 a, hz0, sub_zero]
    have hg : (∑ j ∈ range (m a), g j) =
        ∑ j ∈ range (l a), f (p a j) * (p a (j + 1)-p a j) := by
      rw [← sum_subset (range_mono (min_le_right (k a) (m a)))]
      · apply sum_congr rfl
        intro j hj
        have hjl := mem_range.mp hj
        have hjm := hjl.trans_le (min_le_right (k a) (m a))
        have he := ((hcut a).2.1 j (hjm.le.trans (hmn a))).2
          (hjl.trans_le (min_le_left (k a) (m a)))
        simp only [g, ite_eq_left he, p, NNReal.coe_sub (ht a (Nat.le_succ j))]
      · intro j hjm hjl
        have hj := mem_range.mp hjm
        have hn : w ∉ Call11.alive path R τ (t a j) (t a j).coe_nonneg := fun ha ↦
          hjl (mem_range.mpr (lt_min (((hcut a).2.1 j (hj.le.trans (hmn a))).1 ha) hj))
        simp only [g, ite_eq_right hn]
    rw [hrows, sum_add_distrib, hraw, ← sum_div, hg]
    simp only [additiveNoise, p, Real.toNNReal_coe]
    have hσ : Real.sqrt (2 * T) ≠ 0 := by positivity
    field_simp [hσ]
  have htime : Tendsto (fun a ↦ p a (m a)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun a ↦ s + δ a)
      tendsto_const_nhds ?_ (fun a ↦ (hdate a).1) (fun a ↦ ?_)
    · simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hlim
    · have ha : p a (m a) - s ≤ δ a := hdateNear a
      linarith only [ha]
  have hpath := (continuous_apply i).comp_continuousOn hnoise
  have hleft :
      Tendsto (fun a ↦ additiveNoise path.noise T w (p a (m a)) i)
        atTop (𝓝 (additiveNoise path.noise T w s i)) :=
    (hpath s hs).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨htime, Eventually.of_forall fun a ↦ ⟨hs.1.trans (hdate a).1, (hdate a).2⟩⟩)
  change Tendsto _ atTop
    (𝓝 (additiveNoise path.noise T w s i + ∫ v in 0..min ρ s, f v))
  exact (hleft.add hrim).congr' (Eventually.of_forall fun a ↦ (hsum a).symm)

end C173.Call46
