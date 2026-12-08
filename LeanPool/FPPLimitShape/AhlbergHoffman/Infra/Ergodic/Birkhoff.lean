/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.MaximalLemma
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Birkhoff's pointwise ergodic theorem

Let `T` preserve the finite measure `μ` and let `f` be an integrable real function. Then the
Birkhoff averages `birkhoffAverage ℝ T f n` converge, almost everywhere and in `L¹(μ)`, to the
conditional expectation of `f` on the σ-algebra `MeasurableSpace.invariants T` of `T`-invariant
measurable sets. If `T` is ergodic and `μ` is a probability measure, the limit is `∫ f`.

## Proof

Write `f* = μ[f | invariants T]`; it is `T`-invariant, so it suffices to show that the Birkhoff
averages of `h = f - f*` tend to `0`. The function `h` has zero integral over every invariant
measurable set. For `ε > 0`, the set `B` of points where the Birkhoff sums of `h - ε` are unbounded
above is invariant and measurable, and the maximal ergodic lemma applied to `(h - ε) 1_B` gives
`0 ≤ ∫ x in B, (h - ε) = -ε μ B`, so `μ B = 0`. Hence almost everywhere
`birkhoffSum T h n ≤ n ε + C` for some `C`; the same for `-h` gives the a.e. convergence.

The `L¹` convergence follows for bounded `f` by dominated convergence and for general `f` by
truncation, since `f ↦ birkhoffAverage ℝ T f n` and `f ↦ f*` are `L¹` contractions.

## Main statements

* `AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp`: almost-everywhere convergence.
* `AhlbergHoffman.tendsto_eLpNorm_birkhoffAverage_sub_condExp`: `L¹` convergence.
* `AhlbergHoffman.ae_tendsto_birkhoffAverage_integral_of_ergodic`: the ergodic case.
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

section Elementary

variable {α : Type*} {T : α → α}

/-- The Birkhoff sums of the indicator of a `T`-invariant set. -/
theorem birkhoffSum_indicator_apply {s : Set α} (hs : T ⁻¹' s = s) (f : α → ℝ) (n : ℕ)
    (x : α) : birkhoffSum T (s.indicator f) n x = s.indicator (birkhoffSum T f n) x := by
  have hk : ∀ k, T^[k] x ∈ s ↔ x ∈ s := fun k ↦ by
    rw [← mem_preimage, Set.preimage_iterate_eq, Function.iterate_fixed hs k]
  by_cases hx : x ∈ s <;> simp [birkhoffSum, hk, hx]

theorem birkhoffSum_sub_const_apply (h : α → ℝ) (ε : ℝ) (n : ℕ) (x : α) :
    birkhoffSum T (fun y ↦ h y - ε) n x = birkhoffSum T h n x - n * ε := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

theorem birkhoffSum_neg_apply' (h : α → ℝ) (n : ℕ) (x : α) :
    birkhoffSum T (fun y ↦ -h y) n x = -birkhoffSum T h n x := by
  simp [birkhoffSum]

/-- If `|u n| ≤ n / (k + 1) + C_k` for every `k`, then `u n / n → 0`. -/
theorem tendsto_inv_mul_zero_of_forall_le {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, ∃ C, ∀ n : ℕ, |u n| ≤ n * (1 / (k + 1)) + C) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * u n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨C, hC⟩ := hu k
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |C| / δ)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (Nat.cast_nonneg N) hNn
  have h1 : 2 * |C| < n * δ := by
    have := hN.trans hNn
    rwa [div_lt_iff₀ hδ] at this
  have h2 : (n : ℝ) * (1 / (k + 1)) ≤ n * (δ / 2) := mul_le_mul_of_nonneg_left hk.le hn0.le
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, Nat.abs_cast, inv_mul_lt_iff₀ hn0]
  linarith [hC n, le_abs_self C]

theorem abs_birkhoffAverage_le {g : α → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K) (n : ℕ)
    (x : α) : |birkhoffAverage ℝ T g n x| ≤ K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [birkhoffAverage_zero_apply, abs_zero]
    exact hK
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : |birkhoffSum T g n x| ≤ n * K :=
    calc |birkhoffSum T g n x| ≤ ∑ k ∈ Finset.range n, |g (T^[k] x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, K := Finset.sum_le_sum fun k _ ↦ hg _
      _ = n * K := by simp
  rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hn']
  exact hsum

end Elementary

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- One half of the pointwise ergodic theorem: if `h` has nonpositive integral over every
`T`-invariant measurable set, then for `ε > 0` the Birkhoff sums of `h` are almost everywhere
at most `n ε + C`. -/
theorem ae_exists_birkhoffSum_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {h : α → ℝ} (hm : Measurable h) (hi : Integrable h μ)
    (hB : ∀ s, MeasurableSet s → T ⁻¹' s = s → ∫ x in s, h x ∂μ ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ C, ∀ n : ℕ, birkhoffSum T h n x ≤ n * ε + C := by
  obtain ⟨g, hg⟩ : ∃ g : α → ℝ, g = fun y ↦ h y - ε := ⟨_, rfl⟩
  have hgm : Measurable g := hg ▸ hm.sub measurable_const
  have hgi : Integrable g μ := hg ▸ hi.sub (integrable_const ε)
  have hSm : ∀ n, Measurable (birkhoffSum T g n) := measurable_birkhoffSum hT.measurable hgm
  obtain ⟨B, hBdef⟩ : ∃ B : Set α, B = {x | ∀ C : ℝ, ∃ n, C < birkhoffSum T g n x} :=
    ⟨_, rfl⟩
  have hmemB : ∀ x, x ∈ B ↔ ∀ C : ℝ, ∃ n, C < birkhoffSum T g n x := fun x ↦ by
    rw [hBdef]; rfl
  have hBm : MeasurableSet B := by
    have : B = ⋂ C : ℕ, ⋃ n : ℕ, {x | (C : ℝ) < birkhoffSum T g n x} := by
      ext x
      simp only [hmemB, mem_iInter, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun hx C ↦ hx C, fun hx C ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge C
      obtain ⟨n, hn⟩ := hx N
      exact ⟨n, hN.trans_lt hn⟩
    rw [this]
    exact MeasurableSet.iInter fun C ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_lt measurable_const (hSm n)
  have hBinv : T ⁻¹' B = B := by
    ext x
    rw [mem_preimage, hmemB, hmemB]
    constructor
    · intro hx C
      obtain ⟨n, hn⟩ := hx (C - g x)
      exact ⟨n + 1, by rw [birkhoffSum_succ_apply']; linarith⟩
    · intro hx C
      obtain ⟨n, hn⟩ := hx (max (C + g x) 0)
      cases n with
      | zero =>
        rw [birkhoffSum_zero_apply] at hn
        exact absurd hn (not_lt.mpr (le_max_right _ _))
      | succ n =>
        rw [birkhoffSum_succ_apply'] at hn
        exact ⟨n, by linarith [le_max_left (C + g x) 0]⟩
  have hφ := setIntegral_setOf_exists_birkhoffSum_pos_nonneg hT (hgm.indicator hBm)
    (hgi.indicator hBm)
  have hset : {x | ∃ n, 0 < birkhoffSum T (B.indicator g) n x} = B := by
    ext x
    simp only [mem_ofPred_eq, birkhoffSum_indicator_apply hBinv]
    constructor
    · rintro ⟨n, hn⟩
      by_contra hx
      rw [indicator_of_notMem hx] at hn
      exact lt_irrefl _ hn
    · intro hx
      obtain ⟨n, hn⟩ := (hmemB x).1 hx 0
      exact ⟨n, by rw [indicator_of_mem hx]; exact hn⟩
  rw [hset, setIntegral_congr_fun hBm fun x hx ↦ indicator_of_mem hx g, hg,
    integral_sub hi.integrableOn (integrable_const ε).integrableOn, setIntegral_const,
    smul_eq_mul] at hφ
  have hB0 : μ.real B = 0 :=
    le_antisymm (by nlinarith [hB B hBm hBinv, measureReal_nonneg (μ := μ) (s := B)])
      measureReal_nonneg
  rw [measureReal_eq_zero_iff] at hB0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with x hx
  rw [hmemB] at hx
  push Not at hx
  obtain ⟨C, hC⟩ := hx
  refine ⟨C, fun n ↦ ?_⟩
  have := hC n
  rw [hg, birkhoffSum_sub_const_apply] at this
  linarith

/-- If `h` has zero integral over every `T`-invariant measurable set, then its Birkhoff averages
tend to `0` almost everywhere. -/
theorem ae_tendsto_birkhoffAverage_zero [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {h : α → ℝ} (hm : Measurable h) (hi : Integrable h μ)
    (hB : ∀ s, MeasurableSet s → T ⁻¹' s = s → ∫ x in s, h x ∂μ = 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T h n x) atTop (𝓝 0) := by
  have hup : ∀ k : ℕ, ∀ᵐ x ∂μ, ∃ C, ∀ n : ℕ,
      birkhoffSum T h n x ≤ n * (1 / (k + 1)) + C := fun k ↦
    ae_exists_birkhoffSum_le hT hm hi (fun s hs hsT ↦ (hB s hs hsT).le) (by positivity)
  have hlow : ∀ k : ℕ, ∀ᵐ x ∂μ, ∃ C, ∀ n : ℕ,
      birkhoffSum T (fun y ↦ -h y) n x ≤ n * (1 / (k + 1)) + C := fun k ↦
    ae_exists_birkhoffSum_le hT hm.neg hi.neg
      (fun s hs hsT ↦ by simp only [Pi.neg_apply, integral_neg, hB s hs hsT, neg_zero, le_refl])
      (by positivity)
  filter_upwards [ae_all_iff.2 hup, ae_all_iff.2 hlow] with x hxu hxl
  refine tendsto_inv_mul_zero_of_forall_le fun k ↦ ?_
  obtain ⟨C, hC⟩ := hxu k
  obtain ⟨C', hC'⟩ := hxl k
  refine ⟨max C C', fun n ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have := hC' n
    rw [birkhoffSum_neg_apply'] at this
    linarith [le_max_right C C']
  · linarith [hC n, le_max_left C C']

theorem measurable_condExp_invariants (f : α → ℝ) :
    Measurable (μ[f | MeasurableSpace.invariants T]) :=
  stronglyMeasurable_condExp.measurable.mono (MeasurableSpace.invariants_le T) le_rfl

theorem condExp_invariants_comp (f : α → ℝ) :
    μ[f | MeasurableSpace.invariants T] ∘ T = μ[f | MeasurableSpace.invariants T] :=
  MeasurableSpace.comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable

/-- **Birkhoff's pointwise ergodic theorem.** For a measure-preserving map `T` of a finite
measure space and an integrable real function `f`, the Birkhoff averages of `f` converge almost
everywhere to the conditional expectation of `f` on the σ-algebra of `T`-invariant measurable
sets. -/
theorem ae_tendsto_birkhoffAverage_condExp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  suffices key : ∀ g : α → ℝ, Measurable g → Integrable g μ → ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T g n x) atTop
        (𝓝 (μ[g | MeasurableSpace.invariants T] x)) by
    have hfg := hf.aestronglyMeasurable.ae_eq_mk
    have hA : ∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffAverage ℝ T f n x =
        birkhoffAverage ℝ T (hf.aestronglyMeasurable.mk f) n x :=
      ae_all_iff.2 fun n ↦ hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hfg n
    filter_upwards [key _ hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      (hf.congr hfg), hA, condExp_congr_ae (m := MeasurableSpace.invariants T) hfg]
      with x hx hAx hcx
    rw [hcx]
    simpa only [hAx] using hx
  intro g hgm hgi
  have hI := MeasurableSpace.invariants_le T
  have hcm := measurable_condExp_invariants (μ := μ) (T := T) g
  have hcT := condExp_invariants_comp (μ := μ) (T := T) g
  have hci : Integrable (μ[g | MeasurableSpace.invariants T]) μ := integrable_condExp
  have hB : ∀ s, MeasurableSet s → T ⁻¹' s = s →
      ∫ x in s, (g - μ[g | MeasurableSpace.invariants T]) x ∂μ = 0 := by
    intro s hs hsT
    have hsI : MeasurableSet[MeasurableSpace.invariants T] s :=
      MeasurableSpace.measurableSet_invariants.2 ⟨hs, hsT⟩
    simp only [Pi.sub_apply]
    rw [integral_sub hgi.integrableOn hci.integrableOn, setIntegral_condExp hI hgi hsI, sub_self]
  filter_upwards [ae_tendsto_birkhoffAverage_zero hT (hgm.sub hcm) (hgi.sub hci) hB] with x hx
  have heq : ∀ n : ℕ, 1 ≤ n → birkhoffAverage ℝ T (g - μ[g | MeasurableSpace.invariants T]) n x
      + μ[g | MeasurableSpace.invariants T] x = birkhoffAverage ℝ T g n x := by
    intro n hn
    rw [birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ hcT
      (Nat.cast_ne_zero.2 (by omega)) x, sub_add_cancel]
  have := hx.add_const (μ[g | MeasurableSpace.invariants T] x)
  rw [zero_add] at this
  exact this.congr' (eventually_atTop.2 ⟨1, heq⟩)

/-! ### Convergence in `L¹` -/

/-- Birkhoff averages are contractions of `L¹`. -/
theorem eLpNorm_birkhoffAverage_le (hT : MeasurePreserving T μ μ) {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    eLpNorm (birkhoffAverage ℝ T g n) 1 μ ≤ eLpNorm g 1 μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birkhoffAverage_zero]
  have hsum : eLpNorm (birkhoffSum T g n) 1 μ ≤ n * eLpNorm g 1 μ := by
    have : birkhoffSum T g n = ∑ k ∈ Finset.range n, g ∘ T^[k] := by
      funext x
      simp [birkhoffSum, Finset.sum_apply]
    rw [this]
    calc eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) 1 μ
        ≤ ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) 1 μ := eLpNorm_sum_le le_rfl
      _ = ∑ _k ∈ Finset.range n, eLpNorm g 1 μ :=
          Finset.sum_congr rfl fun k _ ↦ eLpNorm_comp_measurePreserving hg (hT.iterate k)
      _ = n * eLpNorm g 1 μ := by simp
  have hA : birkhoffAverage ℝ T g n = (n : ℝ)⁻¹ • birkhoffSum T g n := rfl
  rw [hA, eLpNorm_const_smul, eNorm_inv (Nat.cast_ne_zero.2 hn.ne'), Real.eNorm_natCast]
  calc (n : ENNReal)⁻¹ * eLpNorm (birkhoffSum T g n) 1 μ
      ≤ (n : ENNReal)⁻¹ * (n * eLpNorm g 1 μ) := by gcongr
    _ = eLpNorm g 1 μ := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne')
        (ENNReal.natCast_ne_top n), one_mul]

/-- Comparison of the `L¹` errors in the ergodic theorem for two integrable functions. -/
theorem eLpNorm_birkhoffAverage_sub_condExp_le (hT : MeasurePreserving T μ μ) {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (n : ℕ) :
    eLpNorm (fun x ↦ birkhoffAverage ℝ T f n x - μ[f | MeasurableSpace.invariants T] x) 1 μ ≤
      eLpNorm (fun x ↦ birkhoffAverage ℝ T g n x - μ[g | MeasurableSpace.invariants T] x) 1 μ +
        2 * eLpNorm (f - g) 1 μ := by
  have hsplit : (fun x ↦ birkhoffAverage ℝ T f n x - μ[f | MeasurableSpace.invariants T] x) =
      (fun x ↦ birkhoffAverage ℝ T g n x - μ[g | MeasurableSpace.invariants T] x) +
        (birkhoffAverage ℝ T (f - g) n -
          (μ[f | MeasurableSpace.invariants T] - μ[g | MeasurableSpace.invariants T])) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, birkhoffAverage_sub_apply]
    ring
  have h1 : eLpNorm (birkhoffAverage ℝ T (f - g) n) 1 μ ≤ eLpNorm (f - g) 1 μ :=
    eLpNorm_birkhoffAverage_le hT (hf.sub hg).aestronglyMeasurable n
  have h2 : eLpNorm (μ[f | MeasurableSpace.invariants T] - μ[g | MeasurableSpace.invariants T])
      1 μ ≤ eLpNorm (f - g) 1 μ := by
    rw [← eLpNorm_congr_ae (condExp_sub hf hg _)]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  rw [hsplit, two_mul]
  calc _ ≤ _ + eLpNorm (birkhoffAverage ℝ T (f - g) n -
          (μ[f | MeasurableSpace.invariants T] - μ[g | MeasurableSpace.invariants T])) 1 μ :=
        eLpNorm_add_le le_rfl
    _ ≤ _ + (eLpNorm (birkhoffAverage ℝ T (f - g) n) 1 μ + eLpNorm
          (μ[f | MeasurableSpace.invariants T] - μ[g | MeasurableSpace.invariants T]) 1 μ) := by
        gcongr
        exact eLpNorm_sub_le le_rfl
    _ ≤ _ := by gcongr

/-- The `L¹` ergodic theorem for a bounded measurable function. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_condExp_of_bdd [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {g : α → ℝ} (hgm : Measurable g) {K : ℝ} (hK : 0 ≤ K)
    (hgK : ∀ x, |g x| ≤ K) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ birkhoffAverage ℝ T g n x -
      μ[g | MeasurableSpace.invariants T] x) 1 μ) atTop (𝓝 0) := by
  have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable K
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hgK x)
  have hae := ae_tendsto_birkhoffAverage_condExp hT hgi
  have hcK : ∀ᵐ x ∂μ, |μ[g | MeasurableSpace.invariants T] x| ≤ K := by
    filter_upwards [hae] with x hx
    exact le_of_tendsto' hx.abs fun n ↦ abs_birkhoffAverage_le hK hgK n x
  have hcm := measurable_condExp_invariants (μ := μ) (T := T) g
  have hAm : ∀ n, Measurable (fun x ↦ birkhoffAverage ℝ T g n x -
      μ[g | MeasurableSpace.invariants T] x) := fun n ↦
    ((measurable_birkhoffSum hT.measurable hgm n).const_smul ((n : ℝ)⁻¹)).sub hcm
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ ‖birkhoffAverage ℝ T g n x - μ[g | MeasurableSpace.invariants T] x‖ₑ)
    (f := fun _ ↦ 0) (fun _ ↦ ENNReal.ofReal (2 * K)) (fun n ↦ (hAm n).eNorm)
    (fun n ↦ by
      filter_upwards [hcK] with x hx
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [abs_le.1 hx, abs_le.1 (abs_birkhoffAverage_le (T := T) hK hgK n x)])
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
    (by
      filter_upwards [hae] with x hx
      have h0 := hx.sub_const (μ[g | MeasurableSpace.invariants T] x)
      rw [sub_self] at h0
      have h1 := (continuous_eNorm.tendsto (0 : ℝ)).comp h0
      rw [eNorm_zero] at h1
      exact h1)
  rw [lintegral_zero] at hlim
  exact hlim.congr fun n ↦ (eLpNorm_one_eq_lintegral_eNorm (hAm n).aestronglyMeasurable).symm

private theorem abs_max_neg_min_le {K t : ℝ} (hK : 0 ≤ K) : |max (-K) (min K t)| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_max_neg_min_le {K t : ℝ} (hK : 0 ≤ K) :
    |t - max (-K) (min K t)| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · have h1 : min K t ≤ t := min_le_right _ _
    have h2 : 0 ≤ min K t := le_min hK ht
    rw [max_eq_right (by linarith), abs_of_nonneg ht, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : min K t = t := min_eq_right (by linarith)
    have h2 : t ≤ max (-K) t := le_max_right _ _
    have h3 : max (-K) t ≤ 0 := max_le (by linarith) ht
    rw [h1, abs_of_nonpos ht, abs_of_nonpos (by linarith)]
    linarith

private theorem max_neg_min_eq {K t : ℝ} (h : |t| ≤ K) : max (-K) (min K t) = t := by
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- **Birkhoff's ergodic theorem in `L¹`.** For a measure-preserving map `T` of a finite measure
space and an integrable real function `f`, the Birkhoff averages of `f` converge in `L¹(μ)` to the
conditional expectation of `f` on the `T`-invariant σ-algebra. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_condExp [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ birkhoffAverage ℝ T f n x -
      μ[f | MeasurableSpace.invariants T] x) 1 μ) atTop (𝓝 0) := by
  suffices key : ∀ f : α → ℝ, Measurable f → Integrable f μ →
      Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ birkhoffAverage ℝ T f n x -
        μ[f | MeasurableSpace.invariants T] x) 1 μ) atTop (𝓝 0) by
    have hfg := hf.aestronglyMeasurable.ae_eq_mk
    refine (key _ hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hf.congr hfg)).congr
      fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hfg n,
      condExp_congr_ae (m := MeasurableSpace.invariants T) hfg] with x h1 h2
    rw [h1, h2]
  intro f hfm hfi
  obtain ⟨g, hg⟩ : ∃ g : ℕ → α → ℝ, ∀ K x, g K x = max (-(K : ℝ)) (min (K : ℝ) (f x)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hgm : ∀ K, Measurable (g K) := fun K ↦ by
    have : g K = fun x ↦ max (-(K : ℝ)) (min (K : ℝ) (f x)) := funext (hg K)
    rw [this]
    exact measurable_const.max (measurable_const.min hfm)
  have hgK : ∀ K x, |g K x| ≤ K := fun K x ↦ by
    rw [hg]; exact abs_max_neg_min_le K.cast_nonneg
  have hgi : ∀ K, Integrable (g K) μ := fun K ↦ Integrable.of_bound
    (hgm K).aestronglyMeasurable K (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hgK K x)
  have htr : Tendsto (fun K : ℕ ↦ eLpNorm (f - g K) 1 μ) atTop (𝓝 0) := by
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun K x ↦ ‖f x - g K x‖ₑ) (f := fun _ ↦ 0) (fun x ↦ ‖f x‖ₑ)
      (fun K ↦ (hfm.sub (hgm K)).eNorm)
      (fun K ↦ ae_of_all _ fun x ↦ by
        simp only [Real.eNorm_eq_ofReal_abs, hg]
        exact ENNReal.ofReal_le_ofReal (abs_sub_max_neg_min_le K.cast_nonneg))
      ((hasFiniteIntegral_iff_eNorm.1 hfi.2).ne)
      (ae_of_all _ fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |f x|
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun K hK ↦ ?_⟩)
        change (0 : ENNReal) = ‖f x - g K x‖ₑ
        rw [hg, max_neg_min_eq (hN.trans (Nat.cast_le.2 hK)), sub_self, eNorm_zero])
    rw [lintegral_zero] at hlim
    exact hlim.congr fun K ↦
      (eLpNorm_one_eq_lintegral_eNorm (hfm.sub (hgm K)).aestronglyMeasurable).symm
  have htr2 : Tendsto (fun K : ℕ ↦ 2 * eLpNorm (f - g K) 1 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul htr (Or.inr ENNReal.ofNat_ne_top)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨K, hK⟩ := ENNReal.tendsto_atTop_zero.1 htr2 (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1
    (tendsto_eLpNorm_birkhoffAverage_sub_condExp_of_bdd hT (hgm K) K.cast_nonneg (hgK K))
    (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨N, fun n hn ↦ ?_⟩
  calc _ ≤ _ := eLpNorm_birkhoffAverage_sub_condExp_le hT hfi (hgi K) n
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hn) (hK K le_rfl)
    _ = ε := ENNReal.add_halves ε

/-! ### The ergodic case -/

/-- **Birkhoff's ergodic theorem, ergodic case.** For an ergodic map of a probability space, the
Birkhoff averages of an integrable `f` converge almost everywhere to `∫ f`. -/
theorem ae_tendsto_birkhoffAverage_integral_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨c, hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (measurable_condExp_invariants (μ := μ) f) (condExp_invariants_comp (μ := μ) f)
  have hc' : c = ∫ y, f y ∂μ := by
    rw [← integral_condExp (MeasurableSpace.invariants_le T), integral_congr_ae hc]
    simp
  filter_upwards [ae_tendsto_birkhoffAverage_condExp hT.toMeasurePreserving hf, hc]
    with x hx hcx
  rwa [hcx, Function.const_apply, hc'] at hx

end AhlbergHoffman
