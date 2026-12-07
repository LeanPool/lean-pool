/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.KingmanNonpos

/-!
# Kingman's subadditive ergodic theorem

Let `T` preserve the finite measure `μ` and let `g n` be integrable real functions with
`g (n + m) ≤ g n + g m ∘ T^[n]` almost everywhere, for all `n m`, such that
`(∫ g (n + 1)) / (n + 1)` is bounded below. Then `g n / n` converges almost everywhere and in
`L¹(μ)` to an integrable `T`-invariant function whose integral is
`⨅ n, (∫ g (n + 1)) / (n + 1)`. If `T` is ergodic and `μ` is a probability measure, the limit is
this constant.

## Proof

We pass to measurable versions of the `g n` and subtract the additive process
`birkhoffSum T (g 1) n`: the process `h n = g n - birkhoffSum T (g 1) n` (with `h 0 = 0`) is
subadditive and nonpositive, so `exists_tendsto_div_of_subadditive_of_nonpos` applies to it, and
Birkhoff's theorem applies to `g 1`. The limit is made exactly invariant by taking its conditional
expectation on the invariant σ-algebra (`ae_eq_condExp_invariants_of_comp_ae_eq`).

## Main statements

* `AhlbergHoffman.exists_tendsto_div_of_subadditive`: Kingman's theorem.
* `AhlbergHoffman.ae_tendsto_div_of_subadditive_of_ergodic`: the ergodic case.
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

/-- Fekete's lemma, with the limit written as an infimum over `n ≥ 1`. -/
theorem tendsto_div_iInf_of_subadditive {u : ℕ → ℝ} (hu : Subadditive u)
    (hbdd : BddBelow (range fun n : ℕ ↦ u (n + 1) / (n + 1))) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (⨅ n : ℕ, u (n + 1) / (n + 1))) := by
  have hbdd' : BddBelow (range fun n : ℕ ↦ u n / n) := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨min C 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ n =>
      have := hC ⟨n, rfl⟩
      push_cast
      exact (min_le_left _ _).trans this
  have hL := hu.tendsto_lim hbdd'
  have heq : hu.lim = ⨅ n : ℕ, u (n + 1) / (n + 1) := by
    refine le_antisymm (le_ciInf fun n ↦ ?_)
      (ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩))
    · have := hu.lim_le_div hbdd' n.succ_ne_zero
      push_cast at this
      exact this
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := ciInf_le hbdd m
      push_cast
      exact this
  rw [← heq]
  exact hL

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

theorem integral_birkhoffSum (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ)
    (n : ℕ) : ∫ x, birkhoffSum T f n x ∂μ = n * ∫ x, f x ∂μ := by
  simp only [birkhoffSum]
  rw [integral_finsetSum (f := fun k x ↦ f (T^[k] x)) _
    fun k _ ↦ (hT.iterate k).integrable_comp_of_integrable hf]
  simp [integral_comp_eq (hT.iterate _) hf.aestronglyMeasurable]

/-- Kingman's theorem for measurable processes. -/
private theorem exists_tendsto_div_of_subadditive_of_measurable [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {g : ℕ → α → ℝ} (hgm : ∀ n, Measurable (g n))
    (hgi : ∀ n, Integrable (g n) μ)
    (hsub : ∀ n m, ∀ᵐ x ∂μ, g (n + m) x ≤ g n x + g m (T^[n] x))
    (hbdd : BddBelow (Set.range fun n : ℕ ↦ (∫ x, g (n + 1) x ∂μ) / (n + 1))) :
    ∃ gLim : α → ℝ, Measurable[MeasurableSpace.invariants T] gLim ∧ Integrable gLim μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop (𝓝 (gLim x))) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ g n x / n - gLim x) 1 μ) atTop (𝓝 0) ∧
      ∫ x, gLim x ∂μ = ⨅ n : ℕ, (∫ x, g (n + 1) x ∂μ) / (n + 1) := by
  have hsubAll : ∀ᵐ x ∂μ, ∀ n m, g (n + m) x ≤ g n x + g m (T^[n] x) :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ hsub n m
  have hSm : ∀ n, Measurable (birkhoffSum T (g 1) n) :=
    measurable_birkhoffSum hT.measurable (hgm 1)
  have hSi : ∀ n, Integrable (birkhoffSum T (g 1) n) μ := integrable_birkhoffSum hT (hgi 1)
  /- The nonpositive process `h n = g n - birkhoffSum T (g 1) n`. -/
  obtain ⟨h, hh⟩ : ∃ h : ℕ → α → ℝ,
      h = fun n x ↦ if n = 0 then 0 else g n x - birkhoffSum T (g 1) n x := ⟨_, rfl⟩
  have hh0 : ∀ x, h 0 x = 0 := fun x ↦ by simp [hh]
  have hhn : ∀ n, n ≠ 0 → h n = fun x ↦ g n x - birkhoffSum T (g 1) n x := fun n hn ↦ by
    simp [hh, hn]
  have hhm : ∀ n, Measurable (h n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [show h 0 = fun _ ↦ 0 from funext hh0]
      exact measurable_const
    · rw [hhn n hn]
      exact (hgm n).sub (hSm n)
  have hhi : ∀ n, Integrable (h n) μ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [show h 0 = fun _ ↦ 0 from funext hh0]
      exact integrable_zero _ _ _
    · rw [hhn n hn]
      exact (hgi n).sub (hSi n)
  have hhsub : ∀ᵐ x ∂μ, ∀ n m, h (n + m) x ≤ h n x + h m (T^[n] x) := by
    filter_upwards [hsubAll] with x hx n m
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hh0]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hh0]
    rw [hhn _ (by omega), hhn n hn, hhn m hm]
    simp only
    rw [birkhoffSum_add_right_apply]
    linarith [hx n m]
  have hhnp : ∀ᵐ x ∂μ, ∀ n, h n x ≤ 0 := by
    filter_upwards [hsubAll] with x hx n
    have hle : ∀ n, 1 ≤ n → g n x ≤ birkhoffSum T (g 1) n x := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [birkhoffSum_succ_apply]
        linarith [hx n 1]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hh0]
    rw [hhn n hn]
    linarith [hle n (by omega)]
  have hhint : ∀ n, n ≠ 0 → ∫ x, h n x ∂μ = ∫ x, g n x ∂μ - n * ∫ x, g 1 x ∂μ := fun n hn ↦ by
    rw [hhn n hn, integral_sub (hgi n) (hSi n), integral_birkhoffSum hT (hgi 1)]
  have hdiv : ∀ n : ℕ, n ≠ 0 → (∫ x, g n x ∂μ) / n = (∫ x, h n x ∂μ) / n + ∫ x, g 1 x ∂μ :=
    fun n hn ↦ by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
      rw [hhint n hn]
      field_simp
      ring
  have hhbdd : BddBelow (Set.range fun n : ℕ ↦ (∫ x, h n x ∂μ) / n) := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨min (C - ∫ x, g 1 x ∂μ) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hC ⟨m, rfl⟩
    have h2 := hdiv (m + 1) hn
    push_cast at h2 ⊢
    simp only at h1
    exact (min_le_left _ _).trans (by linarith)
  obtain ⟨gL, hgLi, hgLT, hgLae, hgLint, hgLL1⟩ :=
    exists_tendsto_div_of_subadditive_of_nonpos hT hhm hhi hh0 hhsub hhnp hhbdd
  /- The limit before symmetrization. -/
  have hI := MeasurableSpace.invariants_le T
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ,
      F = fun x ↦ gL x + μ[g 1 | MeasurableSpace.invariants T] x := ⟨_, rfl⟩
  have hFi : Integrable F μ := hF ▸ hgLi.add integrable_condExp
  have hsplit : ∀ n : ℕ, n ≠ 0 → ∀ x, g n x / n =
      h n x / n + birkhoffAverage ℝ T (g 1) n x := fun n hn x ↦ by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [hhn n hn, birkhoffAverage, smul_eq_mul]
    field_simp
    ring
  have hFae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop (𝓝 (F x)) := by
    filter_upwards [hgLae, ae_tendsto_birkhoffAverage_condExp hT (hgi 1)] with x h1 h2
    rw [hF]
    exact (h1.add h2).congr' (eventually_atTop.2 ⟨1, fun n hn ↦
      (hsplit n (by omega) x).symm⟩)
  have hFint : ∫ x, F x ∂μ = ⨅ n : ℕ, (∫ x, g (n + 1) x ∂μ) / (n + 1) := by
    have h1 := tendsto_div_iInf_of_subadditive (subadditive_integral hT hgi hsub) hbdd
    have h2 : Tendsto (fun n : ℕ ↦ (∫ x, g n x ∂μ) / n) atTop
        (𝓝 (∫ x, gL x ∂μ + ∫ x, g 1 x ∂μ)) :=
      (hgLint.add_const _).congr' (eventually_atTop.2 ⟨1, fun n hn ↦ (hdiv n (by omega)).symm⟩)
    rw [hF, integral_add hgLi integrable_condExp, integral_condExp hI]
    exact tendsto_nhds_unique h2 h1
  have hFL1 : Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ g n x / n - F x) 1 μ) atTop (𝓝 0) := by
    have hsum := hgLL1.add (tendsto_eLpNorm_birkhoffAverage_sub_condExp hT (hgi 1))
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun n ↦ zero_le) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have heq : (fun x ↦ g n x / n - F x) = (fun x ↦ h n x / n - gL x) +
        fun x ↦ birkhoffAverage ℝ T (g 1) n x - μ[g 1 | MeasurableSpace.invariants T] x := by
      funext x
      rw [hF, Pi.add_apply, hsplit n (by omega) x]
      ring
    rw [heq]
    exact eLpNorm_add_le le_rfl
  have hFT : F ∘ T =ᵐ[μ] F := by
    filter_upwards [hgLT] with x hx
    have hc := congrFun (condExp_invariants_comp (μ := μ) (T := T) (g 1)) x
    simp only [Function.comp_apply] at hx hc
    rw [hF]
    simp only [Function.comp_apply, hx, hc]
  /- The invariant version of the limit. -/
  have hFeq := ae_eq_condExp_invariants_of_comp_ae_eq hT hFi hFT
  refine ⟨μ[F | MeasurableSpace.invariants T], stronglyMeasurable_condExp.measurable,
    integrable_condExp, ?_, ?_, ?_⟩
  · filter_upwards [hFae, hFeq] with x h1 h2
    rwa [← h2]
  · refine hFL1.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hFeq] with x hx
    rw [hx]
  · rw [integral_condExp hI, hFint]

/-- **Kingman's subadditive ergodic theorem.** Let `T` preserve the finite measure `μ` and let
`g n` be integrable functions with `g (n + m) ≤ g n + g m ∘ T^[n]` almost everywhere, for all
`n m`, such that `(∫ g (n + 1)) / (n + 1)` is bounded below. Then `g n / n` converges almost
everywhere and in `L¹(μ)` to an integrable `T`-invariant function whose integral is
`⨅ n, (∫ g (n + 1)) / (n + 1)`. -/
theorem exists_tendsto_div_of_subadditive [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {g : ℕ → α → ℝ} (hg : ∀ n, Integrable (g n) μ)
    (hsub : ∀ n m, ∀ᵐ x ∂μ, g (n + m) x ≤ g n x + g m (T^[n] x))
    (hbdd : BddBelow (Set.range fun n : ℕ ↦ (∫ x, g (n + 1) x ∂μ) / (n + 1))) :
    ∃ gLim : α → ℝ, Measurable[MeasurableSpace.invariants T] gLim ∧ Integrable gLim μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop (𝓝 (gLim x))) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ g n x / n - gLim x) 1 μ) atTop (𝓝 0) ∧
      ∫ x, gLim x ∂μ = ⨅ n : ℕ, (∫ x, g (n + 1) x ∂μ) / (n + 1) := by
  obtain ⟨g', hg'⟩ : ∃ g' : ℕ → α → ℝ, ∀ n, g' n = (hg n).aestronglyMeasurable.mk (g n) :=
    ⟨_, fun _ ↦ rfl⟩
  have hgg' : ∀ n, g n =ᵐ[μ] g' n := fun n ↦ by
    rw [hg' n]
    exact (hg n).aestronglyMeasurable.ae_eq_mk
  have hg'm : ∀ n, Measurable (g' n) := fun n ↦ by
    rw [hg' n]
    exact (hg n).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'i : ∀ n, Integrable (g' n) μ := fun n ↦ (hg n).congr (hgg' n)
  have hint : ∀ n, ∫ x, g' n x ∂μ = ∫ x, g n x ∂μ := fun n ↦ integral_congr_ae (hgg' n).symm
  have hsub' : ∀ n m, ∀ᵐ x ∂μ, g' (n + m) x ≤ g' n x + g' m (T^[n] x) := by
    intro n m
    filter_upwards [hsub n m, hgg' (n + m), hgg' n,
      (hT.iterate n).quasiMeasurePreserving.ae (hgg' m)] with x h1 h2 h3 h4
    rw [← h2, ← h3, ← h4]
    exact h1
  obtain ⟨gLim, hI, hi, hae, hL1, hint'⟩ := exists_tendsto_div_of_subadditive_of_measurable hT
    hg'm hg'i hsub' (by simpa only [hint] using hbdd)
  have hall : ∀ᵐ x ∂μ, ∀ n, g n x = g' n x := ae_all_iff.2 hgg'
  refine ⟨gLim, hI, hi, ?_, ?_, ?_⟩
  · filter_upwards [hae, hall] with x hx hx'
    simpa only [hx'] using hx
  · refine hL1.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hgg' n] with x hx
    rw [hx]
  · simpa only [hint] using hint'

/-- **Kingman's subadditive ergodic theorem, ergodic case.** If moreover `T` is ergodic and `μ` is
a probability measure, then `g n / n` converges almost everywhere to the constant
`⨅ n, (∫ g (n + 1)) / (n + 1)`. -/
theorem ae_tendsto_div_of_subadditive_of_ergodic [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {g : ℕ → α → ℝ} (hg : ∀ n, Integrable (g n) μ)
    (hsub : ∀ n m, ∀ᵐ x ∂μ, g (n + m) x ≤ g n x + g m (T^[n] x))
    (hbdd : BddBelow (Set.range fun n : ℕ ↦ (∫ x, g (n + 1) x ∂μ) / (n + 1))) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop
      (𝓝 (⨅ n : ℕ, (∫ x, g (n + 1) x ∂μ) / (n + 1))) := by
  obtain ⟨gLim, hI, -, hae, -, hint⟩ :=
    exists_tendsto_div_of_subadditive hT.toMeasurePreserving hg hsub hbdd
  obtain ⟨c, hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (hI.mono (MeasurableSpace.invariants_le T) le_rfl)
    (MeasurableSpace.comp_eq_of_measurable_invariants hI)
  have hc' : c = ⨅ n : ℕ, (∫ x, g (n + 1) x ∂μ) / (n + 1) := by
    rw [← hint, integral_congr_ae hc]
    simp
  filter_upwards [hae, hc] with x hx hcx
  rwa [hcx, Function.const_apply, hc'] at hx

end AhlbergHoffman
