/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Invariant
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.KingmanCovering

/-!
# Steele's upper estimate for nonpositive subadditive processes

Let `T` preserve the finite measure `μ` and let `h n` be measurable, subadditive along orbits
(`h (n + m) ≤ h n + h m ∘ T^[n]` almost everywhere) and nonpositive. Fix `c < 0` and `ε > 0`.
We show that for almost every `x` with `h n x < q n` infinitely often for some rational `q < c`
(that is, `liminf h n x / n < c`), eventually `h n x ≤ (c + ε) n`.

This is the core of Steele's proof of Kingman's theorem (J. M. Steele, *Kingman's subadditive
ergodic theorem*, Ann. Inst. H. Poincaré Probab. Statist. 25 (1989)). The set `E` of such points
satisfies `T⁻¹ E ⊆ E` up to a null set, hence is almost invariant. Outside the *bad* set `B N` of
points at which no block of length `k ∈ [1, N]` has `h k < c k`, the orbit is covered by such
blocks, which gives `h n x ≤ c (n - N - #{i < n : T^[i] x ∈ B N})`. Birkhoff's theorem controls the
frequency of visits to `B N` by `μ[1_{B N} | invariants T]`, whose integral over the invariant
hull of `E` tends to `0` as `N → ∞`.
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Steele's estimate.** For a nonpositive process which is subadditive along orbits, almost
every point with `liminf h n x / n < c < 0` satisfies `h n x ≤ (c + ε) n` eventually. -/
theorem ae_eventually_le_of_frequently_lt [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {h : ℕ → α → ℝ} (hm : ∀ n, Measurable (h n))
    (hsub : ∀ᵐ x ∂μ, ∀ n m, h (n + m) x ≤ h n x + h m (T^[n] x))
    (hnp : ∀ᵐ x ∂μ, ∀ n, h n x ≤ 0) {c ε : ℝ} (hc : c < 0) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, (∃ q : ℚ, (q : ℝ) < c ∧ ∃ᶠ n in atTop, h n x < q * n) →
      ∀ᶠ n in atTop, h n x ≤ (c + ε) * n := by
  classical
  have hsubO := ae_forall_iterate hT hsub
  have hnpO := ae_forall_iterate hT hnp
  have hI := MeasurableSpace.invariants_le T
  have hshift : ∀ (n : ℕ) (y : α), T^[n] (T y) = T^[n + 1] y :=
    fun n y ↦ (Function.iterate_succ_apply T n y).symm
  /- The set `E` of points with `liminf h n / n < c`. -/
  obtain ⟨E, hE⟩ : ∃ E : Set α, E =
      {x | ∃ q : ℚ, (q : ℝ) < c ∧ ∀ N : ℕ, ∃ n, N ≤ n ∧ h n x < q * n} := ⟨_, rfl⟩
  have hmemE : ∀ x, x ∈ E ↔ ∃ q : ℚ, (q : ℝ) < c ∧ ∀ N : ℕ, ∃ n, N ≤ n ∧ h n x < q * n :=
    fun x ↦ by rw [hE]; rfl
  have hEm : MeasurableSet E := by
    rw [hE, measurableSet_setOfPred]
    refine Measurable.exists fun q ↦ measurable_const.and (Measurable.forall fun N ↦
      Measurable.exists fun n ↦ measurable_const.and ?_)
    exact measurableSet_setOfPred.1 (measurableSet_lt (hm n) measurable_const)
  have hpre' : ∀ᵐ x ∂μ, T x ∈ E → x ∈ E := by
    filter_upwards [hsub, hnp] with x hsx hnx hTx
    rw [hmemE] at hTx ⊢
    obtain ⟨q, hqc, hfreq⟩ := hTx
    obtain ⟨q', hqq', hq'c⟩ := exists_rat_btwn hqc
    have hgap : (0 : ℝ) < q' - q := sub_pos.2 hqq'
    obtain ⟨N0, hN0⟩ := exists_nat_ge (|(q' : ℝ)| / (q' - q))
    refine ⟨q', hq'c, fun N ↦ ?_⟩
    obtain ⟨n, hn, hlt⟩ := hfreq (max N N0)
    refine ⟨n + 1, by omega, ?_⟩
    have h1 := hsx 1 n
    rw [add_comm 1 n, Function.iterate_one] at h1
    have h2 := hnx 1
    have hnN0 : (N0 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have h3 : |(q' : ℝ)| ≤ n * (q' - q) := by
      have := hN0.trans hnN0
      rwa [div_le_iff₀ hgap] at this
    push_cast
    linarith [neg_abs_le (q' : ℝ)]
  have hpre : T ⁻¹' E ≤ᵐ[μ] E := hpre'.mono fun x hx ↦ hx
  have hinv := ae_iterate_mem_iff_of_preimage_ae_subset hT hEm hpre
  /- The invariant hull `D` of `E`. -/
  obtain ⟨D, hD⟩ : ∃ D : Set α, D = ⋃ i : ℕ, ⋂ j : ℕ, T^[i + j] ⁻¹' E := ⟨_, rfl⟩
  have hDm : MeasurableSet D := by
    rw [hD]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iInter fun j ↦
      (hT.measurable.iterate (i + j)) hEm
  have hmemD : ∀ x, x ∈ D ↔ ∃ i, ∀ j, T^[i + j] x ∈ E := fun x ↦ by simp [hD]
  have hDinv : T ⁻¹' D = D := by
    ext x
    rw [mem_preimage, hmemD, hmemD]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i + 1, fun j ↦ ?_⟩
      have h := hi j
      rwa [hshift, show i + j + 1 = i + 1 + j by omega] at h
    · rintro ⟨i, hi⟩
      refine ⟨i, fun j ↦ ?_⟩
      rw [hshift, show i + j + 1 = i + (j + 1) by omega]
      exact hi (j + 1)
  have hDI : MeasurableSet[MeasurableSpace.invariants T] D :=
    MeasurableSpace.measurableSet_invariants.2 ⟨hDm, hDinv⟩
  have hED : ∀ᵐ x ∂μ, (x ∈ E → x ∈ D) ∧ (x ∈ D → x ∈ E) := by
    filter_upwards [hinv] with x hx
    refine ⟨fun hxE ↦ (hmemD x).2 ⟨0, fun j ↦ (hx (0 + j)).2 hxE⟩, fun hxD ↦ ?_⟩
    obtain ⟨i, hi⟩ := (hmemD x).1 hxD
    exact (hx (i + 0)).1 (hi 0)
  /- The bad sets. -/
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set α, ∀ N, B N = ⋂ k ∈ Finset.Icc 1 N, {y | c * k ≤ h k y} :=
    ⟨_, fun _ ↦ rfl⟩
  have hBm : ∀ N, MeasurableSet (B N) := fun N ↦ by
    rw [hB]
    exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le measurable_const (hm k)
  have hmemB : ∀ N y, y ∈ B N ↔ ∀ k, 1 ≤ k → k ≤ N → c * k ≤ h k y := fun N y ↦ by
    simp [hB, Finset.mem_Icc, and_imp]
  have hBi : ∀ N, Integrable ((B N).indicator (1 : α → ℝ)) μ := fun N ↦
    (integrable_const (1 : ℝ)).indicator (hBm N)
  have hBanti : Antitone B := fun N N' hNN' y hy ↦
    (hmemB N y).2 fun k hk1 hkN ↦ (hmemB N' y).1 hy k hk1 (hkN.trans hNN')
  have hBD : Tendsto (fun N ↦ μ (B N ∩ D)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun N ↦ B N ∩ D)
      (fun N ↦ ((hBm N).inter hDm).nullMeasurableSet)
      (fun N N' hNN' ↦ inter_subset_inter_left _ (hBanti hNN')) ⟨0, measure_ne_top μ _⟩
    have h2 : μ (⋂ N, B N ∩ D) = 0 := by
      refine measure_mono_null (t := {x | x ∈ D ∧ x ∉ E}) ?_
        (measure_eq_zero_iff_ae_notMem.2 ?_)
      · intro x hx
        rw [mem_iInter] at hx
        refine ⟨(hx 0).2, fun hxE ↦ ?_⟩
        obtain ⟨q, hqc, hfreq⟩ := (hmemE x).1 hxE
        obtain ⟨n, hn, hlt⟩ := hfreq 1
        have hcn : (q : ℝ) * n ≤ c * n := mul_le_mul_of_nonneg_right hqc.le n.cast_nonneg
        have := (hmemB n x).1 (hx n).1 n hn le_rfl
        linarith
      · filter_upwards [hED] with x hx
        rintro ⟨hxD, hxE⟩
        exact hxE (hx.2 hxD)
    rw [h2] at h1
    exact h1
  /- Steele's covering estimate along each good orbit. -/
  have hcov : ∀ᵐ x ∂μ, ∀ N n : ℕ,
      h n x ≤ c * (n - N - birkhoffSum T ((B N).indicator (1 : α → ℝ)) n x) := by
    filter_upwards [hsubO, hnpO] with x hsx hnx N n
    have key := le_mul_sub_of_covering (a := fun n j ↦ h n (T^[j] x))
      (bad := fun j ↦ T^[j] x ∈ B N) hc.le
      (fun n m j ↦ by
        have := hsx j n m
        rwa [← Function.iterate_add_apply, add_comm n j] at this)
      (fun n j ↦ hnx j n)
      (fun j hj ↦ by
        have hj' : ¬ T^[j] x ∈ B N := hj
        rw [hmemB] at hj'
        push Not at hj'
        obtain ⟨k, hk1, hkN, hk⟩ := hj'
        exact ⟨k, hk1, hkN, hk.le⟩) n 0
    have hS : birkhoffSum T ((B N).indicator (1 : α → ℝ)) n x =
        ∑ i ∈ Finset.range n, if T^[0 + i] x ∈ B N then (1 : ℝ) else 0 := by
      simp [birkhoffSum, Set.indicator_apply]
    rw [hS]
    simpa using key
  /- Birkhoff's theorem for the indicators of the bad sets. -/
  have hφ : ∀ N, ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T ((B N).indicator (1 : α →
    ℝ)) n x)
      atTop (𝓝 (μ[(B N).indicator (1 : α → ℝ) | MeasurableSpace.invariants T] x)) := fun N ↦
    ae_tendsto_birkhoffAverage_condExp hT (hBi N)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (2 * -c) := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; exact div_pos hε (by linarith)
  have hclaim : ∀ᵐ x ∂μ, ∀ N, μ[(B N).indicator (1 : α → ℝ) | MeasurableSpace.invariants T] x < t →
      ∀ᶠ n in atTop, h n x ≤ (c + ε) * n := by
    filter_upwards [hcov, ae_all_iff.2 hφ] with x hcx hφx N hlt
    have hA : ∀ᶠ n in atTop, birkhoffAverage ℝ T ((B N).indicator (1 : α → ℝ)) n x < t :=
      (tendsto_order.1 (hφx N)).2 t hlt
    obtain ⟨M, hM⟩ := exists_nat_ge (2 * -c * N / ε)
    filter_upwards [hA, eventually_ge_atTop (max M 1)] with n hn hnM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hnM
    have hnM' : (M : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hnM
    have hS : birkhoffSum T ((B N).indicator (1 : α → ℝ)) n x =
        n * birkhoffAverage ℝ T ((B N).indicator (1 : α → ℝ)) n x := by
      rw [birkhoffAverage, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (by linarith)),
        one_mul]
    have h1 := hcx N n
    rw [hS] at h1
    have h2 : 2 * -c * N ≤ ε * n := by
      have := hM.trans hnM'
      rwa [div_le_iff₀ hε, mul_comm (n : ℝ)] at this
    have h3 : -c * (n * birkhoffAverage ℝ T ((B N).indicator (1 : α → ℝ)) n x) ≤ -c * (n * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn.le (by linarith)) (by linarith)
    have h4 : -c * (n * t) = ε / 2 * n := by
      rw [ht]
      field_simp
      exact div_self hc.ne
    linarith
  /- Markov's inequality on the invariant set `D`. -/
  have hmarkov : ∀ N, μ ({x | t ≤ μ[(B N).indicator (1 : α → ℝ) | MeasurableSpace.invariants
    T] x} ∩ D) ≤
      ENNReal.ofReal (μ.real (B N ∩ D) / t) := by
    intro N
    have hφm := measurable_condExp_invariants (μ := μ) (T := T) ((B N).indicator (1 : α → ℝ))
    have hint : ∫ x in D, μ[(B N).indicator (1 : α → ℝ) | MeasurableSpace.invariants T] x ∂μ =
        μ.real (B N ∩ D) := by
      rw [setIntegral_condExp hI (hBi N) hDI,
        integral_indicator_one (hBm N), measureReal_restrict_apply (hBm N)]
    have hnn : 0 ≤ᵐ[μ.restrict D] μ[(B N).indicator (1 : α → ℝ) | MeasurableSpace.invariants T] :=
      ae_restrict_of_ae (condExp_nonneg (ae_of_all _ fun x ↦ by
        rw [Pi.zero_apply]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))
    have hmk := mul_meas_ge_le_integral_of_nonneg hnn integrable_condExp.integrableOn t
    rw [hint, measureReal_restrict_apply (measurableSet_le measurable_const hφm)] at hmk
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ htpos).2 (by linarith))
  /- The exceptional set is null. -/
  have hbad : μ {x | x ∈ D ∧ ¬ ∀ᶠ n in atTop, h n x ≤ (c + ε) * n} = 0 := by
    have hle : ∀ N, μ {x | x ∈ D ∧ ¬ ∀ᶠ n in atTop, h n x ≤ (c + ε) * n} ≤
        ENNReal.ofReal (μ.real (B N ∩ D) / t) := by
      intro N
      refine (measure_mono_ae (hclaim.mono fun x hx hxS ↦ ?_)).trans (hmarkov N)
      obtain ⟨hxD, hxbad⟩ := hxS
      refine ⟨?_, hxD⟩
      by_contra hlt
      exact hxbad (hx N (not_le.1 hlt))
    have h1 : Tendsto (fun N ↦ μ.real (B N ∩ D)) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hBD
      simpa [Function.comp_def, measureReal_def] using this
    have h2 := ENNReal.tendsto_ofReal (h1.div_const t)
    rw [zero_div, ENNReal.ofReal_zero] at h2
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h2 hle)
  filter_upwards [hED, measure_eq_zero_iff_ae_notMem.1 hbad] with x hx hxbad hfreq
  obtain ⟨q, hqc, hf⟩ := hfreq
  have hxE : x ∈ E := (hmemE x).2 ⟨q, hqc, fun N ↦ by
    obtain ⟨n, hn, hlt⟩ := frequently_atTop.1 hf N
    exact ⟨n, hn, hlt⟩⟩
  by_contra hcon
  exact hxbad ⟨hx.1 hxE, hcon⟩

end AhlbergHoffman
