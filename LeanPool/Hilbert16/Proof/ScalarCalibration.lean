/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.BoundedContinuousCalibrationRoot
public import LeanPool.Hilbert16.Proof.ApproximateCalibration
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Scalar calibration of the last Dulac multiplier

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 274–280;
the continuity-only repair is specified in `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G10_ScalarCalibration`.

The three clauses distinguish approximate calibration under continuity at zero, existence
of exact roots under continuity on a neighborhood, and the unique continuous exact branch
with a second-order logarithmic remainder under a C¹ germ. Only the first clause is needed
by the host construction. The manuscript's uniqueness and remainder do not follow from
continuity alone.

Calibration functions are represented by total real functions, with all branch conditions
restricted to the indicated open intervals. Thus `ContinuousOn τ (Set.Ioo 0 ε)` expresses
continuity of the branch, without any condition on its arbitrary values outside that interval.
All limits are taken through strictly positive scales, using `𝓝[>] (0 : ℝ)`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Hilbert16

/-- Calibration with three separate regularity hypotheses.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 274–280,
and the permitted repair in `coord/PROOF_ROUTE.md`, Section 2, item 5.
The complete argument is recorded in DAG node `G10_ScalarCalibration`.

Proof of the first clause: define `τa σ = -log (K 0) / (γ * log σ)`. Since
`log σ → -∞` as `σ → 0+`, the reciprocal-log limit gives `τa σ → 0`.
For `0 < σ < 1`, both `γ` and `log σ` are nonzero. The positive-base real-power
identity therefore gives `σ ^ (γ * τa σ) = exp (-log (K 0)) = 1 / K 0`.
Consequently the multiplier is exactly `K (τa σ) / K 0`, which tends to one
by continuity of `K` at zero and `K 0 > 0`. Continuity of the quotient defining
`τa` on `(0,1)` follows because its denominator never vanishes there. Convergence
gives eventual membership in every neighborhood `U` of zero. Intersect this with
eventual membership in `(-ν/2,ν/2)` to obtain `ν + τa σ > 0` whenever `ν > 0`.
This is precisely the input supplied by `G10_ApproximateCalibration`.

Proof of the second clause: choose `δ > 0` so that `[-δ,δ]` lies inside the
given continuity interval and `K` is positive there. Let `h = log ∘ K`. By
continuity at zero, shrink `δ` so that `|h t - h 0| < 1` on this closed interval.
Then `|h t| ≤ M`, where `M = |h 0| + 1 > 0`. Put `L σ = -γ * log σ`.
As `σ → 0+`, `L σ → +∞`; hence choose `0 < ε < 1` so that `L σ * δ > M`
for every `σ ∈ (0,ε)`. The continuous function `h t - L σ * t` is strictly
positive at `-δ` and strictly negative at `δ`. The intermediate value theorem
gives a root in the open interval. Every root in the closed interval satisfies
`L σ * |t| = |h t| ≤ M`, so `|t| ≤ M / L σ`. These are the existence and bound
of `G10_BoundedContinuousCalibrationRoot`. For any selection of the indicated
roots the same bound holds eventually, and `M / L σ → 0`; the squeeze theorem
gives the limit. No continuity or uniqueness of a selection is used or asserted.

Proof of the third clause: the C¹ germ of `K`, together with `K 0 > 0`, makes
`h = log ∘ K` C¹ at zero. `ContDiffAt.exists_lipschitzOnWith` gives a neighborhood
where `h` has a real Lipschitz constant `B ≥ 0`. Choose `δ > 0` so that the closed
interval `[-δ,δ]` lies in that neighborhood and `K` is positive there. On this
interval `|h t| ≤ |h 0| + B * δ < M`, where `M = |h 0| + B * δ + 1`.
Set `Lstar = B + M / δ + 2` and `ε = min (1/2) (exp (-Lstar / γ))`.
Then `0 < ε < 1`, and `0 < σ < ε` implies `L σ > Lstar > B + 1` and
`L σ * δ > M`. The bounded continuous root lemma gives an interior root.
For two roots `t₁,t₂` in the closed interval,
`L σ * |t₁-t₂| = |h t₁-h t₂| ≤ B * |t₁-t₂|`.
Since `L σ > B`, the roots coincide. Choose that unique root as `τ σ` for
`σ ∈ (0,ε)`, extending it arbitrarily, for example by zero, outside that interval.

The root equation is `L σ * τ σ = h (τ σ)`, and the root bound is
`|τ σ| ≤ M / L σ`. Applying the Lipschitz bound between `τ σ` and zero gives
`|τ σ - h 0 / L σ| ≤ B * |τ σ| / L σ ≤ B * M / (L σ)^2`.
Since `h 0 / L σ = -log (K 0) / (γ * log σ)`, take `C = B * M / γ^2 ≥ 0`
to obtain the stated remainder with denominator `|log σ|^2`.

To prove continuity, fix `σ₀ ∈ (0,ε)` and write `L₀ = L σ₀`, `t₀ = τ σ₀`.
Subtract the two root equations to get
`L σ * (τ σ - t₀) = h (τ σ) - h t₀ + (L₀ - L σ) * t₀`.
The Lipschitz inequality and `|t₀| < δ` yield
`(L σ - B) * |τ σ - t₀| ≤ δ * |L σ - L₀|`.
Its left coefficient exceeds one throughout `(0,ε)`, while its right side
tends to zero by continuity of log at `σ₀ > 0`. This proves continuity of the
branch there. The bound `|τ σ| ≤ M / L σ` gives convergence to zero at `0+`.
Finally positivity of `K (τ σ)` and of `σ` rewrites the multiplier as
`exp (log (K (τ σ)) + γ * τ σ * log σ) = exp 0 = 1`.

Edge cases: for constant `K = k > 0` the approximate and exact branches both
equal `-log k / (γ * log σ)` with zero remainder. In particular `K 0 = 1`
makes the approximate branch zero; uniqueness also makes the exact branch zero.
Either sign of the branch is allowed. All algebraic claims exclude `σ = 0,1`.
Uniqueness concerns only the chosen small interval. Continuity alone would not
suffice: `K t = exp (sqrt |t|)` gives roots `0` and `1 / L^2` for positive `L`.
-/
theorem scalar_calibration (γ : ℝ) (K : ℝ → ℝ) (hγ : 0 < γ) (hK : 0 < K 0) :
    (ContinuousAt K 0 →
      let τa : ℝ → ℝ := fun σ ↦ -Real.log (K 0) / (γ * Real.log σ)
      Tendsto τa (𝓝[>] 0) (𝓝 0) ∧
      ContinuousOn τa (Ioo 0 1) ∧
      (∀ σ ∈ Ioo (0 : ℝ) 1,
        K (τa σ) * σ ^ (γ * τa σ) = K (τa σ) / K 0) ∧
      Tendsto (fun σ ↦ K (τa σ) * σ ^ (γ * τa σ)) (𝓝[>] 0) (𝓝 1) ∧
      (∀ (U : Set ℝ), U ∈ 𝓝 (0 : ℝ) → ∀ ν : ℝ, 0 < ν →
        ∀ᶠ σ in 𝓝[>] (0 : ℝ), τa σ ∈ U ∧ 0 < ν + τa σ)) ∧
    ((∃ r : ℝ, 0 < r ∧ ContinuousOn K (Ioo (-r) r)) →
      ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ε < 1 ∧
        (∀ t ∈ Icc (-δ) δ, 0 < K t) ∧
        (∀ σ ∈ Ioo (0 : ℝ) ε, ∃ t ∈ Ioo (-δ) δ,
          Real.log (K t) + γ * t * Real.log σ = 0) ∧
        (∀ τ : ℝ → ℝ,
          (∀ σ ∈ Ioo (0 : ℝ) ε, τ σ ∈ Ioo (-δ) δ ∧
            Real.log (K (τ σ)) + γ * τ σ * Real.log σ = 0) →
          Tendsto τ (𝓝[>] 0) (𝓝 0))) ∧
    (ContDiffAt ℝ 1 K 0 →
      ∃ δ ε C : ℝ, ∃ τ : ℝ → ℝ,
        0 < δ ∧ 0 < ε ∧ ε < 1 ∧ 0 ≤ C ∧
        (∀ t ∈ Icc (-δ) δ, 0 < K t) ∧
        ContinuousOn τ (Ioo 0 ε) ∧
        Tendsto τ (𝓝[>] 0) (𝓝 0) ∧
        (∀ σ ∈ Ioo (0 : ℝ) ε,
          τ σ ∈ Ioo (-δ) δ ∧
          Real.log (K (τ σ)) + γ * τ σ * Real.log σ = 0 ∧
          (∀ t ∈ Ioo (-δ) δ,
            Real.log (K t) + γ * t * Real.log σ = 0 → t = τ σ) ∧
          K (τ σ) * σ ^ (γ * τ σ) = 1 ∧
          |τ σ + Real.log (K 0) / (γ * Real.log σ)| ≤ C / |Real.log σ| ^ 2)) := by
  classical
  let h : ℝ → ℝ := fun t ↦ Real.log (K t)
  let L : ℝ → ℝ := fun σ ↦ -γ * Real.log σ
  have hLtop : Tendsto L (𝓝[>] 0) atTop :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (neg_neg_of_pos hγ)
  have hscale (A : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ σ ∈ Ioo (0 : ℝ) ε, A < L σ := by
    obtain ⟨e, he, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
      (hLtop.eventually (eventually_gt_atTop A))
    refine ⟨min e (1 / 2), lt_min he (by norm_num), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · intro σ hσ
      exact hsub ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
  have hinterval (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ)) :
      ∃ δ : ℝ, 0 < δ ∧ Icc (-δ) δ ⊆ U := by
    simpa only [Real.closedBall_eq_Icc, zero_sub, zero_add] using
      Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hroots (δ : ℝ) (hδ : 0 < δ) (hc : ContinuousOn h (Icc (-δ) δ)) :
      ∃ ε M : ℝ, 0 < ε ∧ ε < 1 ∧ 0 ≤ M ∧
        (∀ σ ∈ Ioo (0 : ℝ) ε, 0 < L σ ∧
          (∃ t ∈ Ioo (-δ) δ, h t - L σ * t = 0) ∧
          (∀ t ∈ Icc (-δ) δ, h t - L σ * t = 0 → |t| ≤ M / L σ)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, hδ.le⟩)
    obtain ⟨ε, hε, hε1, hs⟩ := hscale (max 0 (M / δ))
    refine ⟨ε, M, hε, hε1, hM0, ?_⟩
    intro σ hσ
    have hp : 0 < L σ := (le_max_left _ _).trans_lt (hs σ hσ)
    have hsteep : M < L σ * δ :=
      (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt (hs σ hσ))
    exact ⟨hp, bounded_continuous_calibration_root h δ M (L σ) hδ hM0 hp hc
      (by simpa only [Real.norm_eq_abs] using hM) hsteep⟩
  have hlimit (ε M : ℝ) (hε : 0 < ε) (τ : ℝ → ℝ)
      (hb : ∀ σ ∈ Ioo (0 : ℝ) ε, |τ σ| ≤ M / L σ) :
      Tendsto τ (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero τ).mpr
    apply squeeze_zero' (Eventually.of_forall (fun σ ↦ abs_nonneg (τ σ)))
      (Filter.Eventually.mono ((nhdsGT_basis (0 : ℝ)).mem_of_mem hε) hb)
    simpa only [L, div_div] using
      Real.tendsto_log_nhdsGT_zero.const_div_atBot (M / -γ)
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    obtain ⟨ha, hb, hc, hd, _, _, _, he⟩ := approximate_calibration γ K hγ hc hK
    exact ⟨ha, hb, hc, hd, he⟩
  · rintro ⟨r, hr, hc⟩
    have hnh : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
    have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < K t :=
      continuousAt_const.eventually_lt (hc.continuousAt hnh) hK
    obtain ⟨δ, hδ, hs⟩ := hinterval (Ioo (-r) r ∩ {t | 0 < K t})
      (inter_mem hnh hp)
    have hpos : ∀ t ∈ Icc (-δ) δ, 0 < K t := fun t ht ↦ (hs ht).2
    have hh : ContinuousOn h (Icc (-δ) δ) :=
      (hc.mono (fun _ ht ↦ (hs ht).1)).log (fun t ht ↦ (hpos t ht).ne')
    obtain ⟨ε, M, hε, hε1, _, hroot⟩ := hroots δ hδ hh
    refine ⟨δ, ε, hδ, hε, hε1, hpos, ?_, ?_⟩
    · intro σ hσ
      obtain ⟨t, ht, he⟩ := (hroot σ hσ).2.1
      refine ⟨t, ht, ?_⟩
      dsimp [h, L] at he
      nlinarith [he]
    · intro τ hτ
      apply hlimit ε M hε τ
      intro σ hσ
      apply (hroot σ hσ).2.2 (τ σ) (Ioo_subset_Icc_self (hτ σ hσ).1)
      have he := (hτ σ hσ).2
      dsimp [h, L]
      nlinarith [he]
  · intro hc
    obtain ⟨B, U, hU, hLip⟩ := (hc.log hK.ne').exists_lipschitzOnWith
    have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < K t :=
      continuousAt_const.eventually_lt hc.continuousAt hK
    obtain ⟨δ, hδ, hs⟩ := hinterval (U ∩ {t | 0 < K t}) (inter_mem hU hp)
    have hpos : ∀ t ∈ Icc (-δ) δ, 0 < K t := fun t ht ↦ (hs ht).2
    have hlip : LipschitzOnWith B h (Icc (-δ) δ) :=
      hLip.mono (fun _ ht ↦ (hs ht).1)
    obtain ⟨e, M, he, he1, hM, hroot⟩ := hroots δ hδ hlip.continuousOn
    obtain ⟨e', he', _, hlarge⟩ := hscale ((B : ℝ) + 1)
    let ε := min e e'
    have hε : 0 < ε := lt_min he he'
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt he1
    have hsub : Ioo (0 : ℝ) ε ⊆ Ioo 0 e :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hbig : ∀ σ ∈ Ioo (0 : ℝ) ε, (B : ℝ) + 1 < L σ :=
      fun σ ht ↦ hlarge σ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have hex : ∀ σ : ℝ, ∃ t : ℝ, σ ∈ Ioo (0 : ℝ) ε →
        t ∈ Ioo (-δ) δ ∧ h t - L σ * t = 0 := by
      intro σ
      by_cases ht : σ ∈ Ioo (0 : ℝ) ε
      · obtain ⟨t, hmem, hzero⟩ := (hroot σ (hsub ht)).2.1
        exact ⟨t, fun _ ↦ ⟨hmem, hzero⟩⟩
      · exact ⟨0, fun ht' ↦ (ht ht').elim⟩
    choose τ hτ using hex
    have hbound : ∀ σ ∈ Ioo (0 : ℝ) ε, |τ σ| ≤ M / L σ := by
      intro σ hσ
      exact (hroot σ (hsub hσ)).2.2 (τ σ) (Ioo_subset_Icc_self (hτ σ hσ).1)
        (hτ σ hσ).2
    have hdiff : ∀ x ∈ Icc (-δ) δ, ∀ y ∈ Icc (-δ) δ,
        |h x - h y| ≤ (B : ℝ) * |x - y| := by
      intro x hx y hy
      simpa only [Real.dist_eq] using hlip.dist_le_mul x hx y hy
    have hstab : ∀ σ ∈ Ioo (0 : ℝ) ε, ∀ s ∈ Ioo (0 : ℝ) ε,
        |τ σ - τ s| ≤ δ * |L σ - L s| := by
      intro σ hσ s hs'
      have hmemσ := Ioo_subset_Icc_self (hτ σ hσ).1
      have hmems := Ioo_subset_Icc_self (hτ s hs').1
      have hdiff' := hdiff (τ σ) hmemσ (τ s) hmems
      have ht : |τ s| ≤ δ := abs_le.mpr hmems
      have hid : L σ * (τ σ - τ s) =
          (h (τ σ) - h (τ s)) + (L s - L σ) * τ s := by
        nlinarith [(hτ σ hσ).2, (hτ s hs').2]
      have ha := abs_add_le (h (τ σ) - h (τ s)) ((L s - L σ) * τ s)
      rw [← hid, abs_mul, abs_of_pos (hroot σ (hsub hσ)).1, abs_mul,
        abs_sub_comm (L s) (L σ)] at ha
      have hb := mul_le_mul_of_nonneg_left ht (abs_nonneg (L σ - L s))
      have hbig' := hbig σ hσ
      nlinarith [abs_nonneg (τ σ - τ s)]
    have hcontinuous : ContinuousOn τ (Ioo 0 ε) := by
      intro s hs'
      apply Metric.continuousWithinAt_iff.mpr
      intro η hη
      have hLc : ContinuousAt L s :=
        continuousAt_const.mul (Real.continuousAt_log hs'.1.ne')
      obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp hLc (η / δ) (div_pos hη hδ)
      refine ⟨d, hd, ?_⟩
      intro σ hσ hdist
      have ht := hclose hdist
      rw [Real.dist_eq] at ht ⊢
      apply (hstab σ hσ s hs').trans_lt
      have := (lt_div_iff₀ hδ).mp ht
      nlinarith
    refine ⟨δ, ε, (B : ℝ) * M / γ ^ 2, τ, hδ, hε, hε1,
      div_nonneg (mul_nonneg B.coe_nonneg hM) (sq_nonneg γ), hpos,
      hcontinuous, hlimit ε M hε τ hbound, ?_⟩
    intro σ hσ
    have hmem := (hτ σ hσ).1
    have hz := (hτ σ hσ).2
    have hLp : 0 < L σ := (hroot σ (hsub hσ)).1
    have heq : Real.log (K (τ σ)) + γ * τ σ * Real.log σ = 0 := by
      dsimp [h, L] at hz
      nlinarith [hz]
    refine ⟨hmem, heq, ?_, ?_, ?_⟩
    · intro t ht heqt
      have hd := hdiff t (Ioo_subset_Icc_self ht) (τ σ) (Ioo_subset_Icc_self hmem)
      have hh : h t - h (τ σ) = L σ * (t - τ σ) := by
        dsimp [h, L]
        nlinarith [heq, heqt]
      rw [hh, abs_mul, abs_of_pos hLp] at hd
      have hbig' := hbig σ hσ
      have he : |t - τ σ| = 0 := by nlinarith [abs_nonneg (t - τ σ)]
      exact sub_eq_zero.mp (abs_eq_zero.mp he)
    · rw [Real.rpow_def_of_pos hσ.1, ← Real.exp_log (hpos _ (Ioo_subset_Icc_self hmem)),
        ← Real.exp_add]
      have hexp : Real.log (K (τ σ)) + Real.log σ * (γ * τ σ) = 0 := by
        nlinarith [heq]
      rw [hexp, Real.exp_zero]
    · have hd := hdiff (τ σ) (Ioo_subset_Icc_self hmem) 0 ⟨by linarith, hδ.le⟩
      simp only [sub_zero] at hd
      have hb := mul_le_mul_of_nonneg_left (hbound σ hσ) B.coe_nonneg
      have hid : τ σ - h 0 / L σ = (h (τ σ) - h 0) / L σ := by
        apply (eq_div_iff hLp.ne').mpr
        field_simp
        nlinarith [hz]
      have hest : |τ σ - h 0 / L σ| ≤ (B : ℝ) * M / (L σ) ^ 2 := by
        rw [hid, abs_div, abs_of_pos hLp]
        apply (div_le_iff₀ hLp).mpr
        have hm : (B : ℝ) * M / L σ ^ 2 * L σ = (B : ℝ) * (M / L σ) := by
          field_simp
        rw [hm]
        exact hd.trans hb
      have hlog : Real.log σ ≠ 0 := (Real.log_neg hσ.1 (hσ.2.trans hε1)).ne
      have hleft : τ σ + Real.log (K 0) / (γ * Real.log σ) =
          τ σ - h 0 / L σ := by simp [h, L, div_neg, sub_eq_add_neg]
      rw [hleft]
      convert hest using 1
      dsimp [L]
      rw [sq_abs]
      field_simp

end Hilbert16
