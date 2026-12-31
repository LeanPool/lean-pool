/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Window
public import LeanPool.SetsOfUniqueness.Pseudofunction
public import LeanPool.SetsOfUniqueness.WindowRules

/-!
# Cut-offs and partitions (PROOF.md, 2.4 to 2.6)

For a closed set `K` in an open set `U` the Wiener algebra has a cut-off `φ` that is `1` near `K`
and `0` off `U`, with `∑ |n| |φ̂(n)| < ∞` (2.4). Hence a nonzero pseudofunction is seen by functions
with small support (2.5). The partition of unity into `m` window functions of length `4π / m` (2.6)
is used in the key estimate (7.1).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The bump of (2.4) on the line: a `C³` function with values in `[0, 1]` that is `1` for
`|x - x₀| ≤ r` and `0` for `|x - x₀| > 2 r`. -/
theorem cutoff_line_aux (x₀ r : ℝ) (hr : 0 < r) : ∃ b : ℝ → ℂ, ContDiff ℝ 3 b ∧
    (∀ x ∉ Icc (x₀ - 2 * r) (x₀ - 2 * r + 4 * r), b x = 0) ∧ (∀ x, |x - x₀| ≤ r → b x = 1) ∧
    ∀ x, ∃ t ∈ Icc (0 : ℝ) 1, b x = t := by
  refine ⟨fun x => ((Real.smoothTransition ((x - x₀) / r + 2) *
    Real.smoothTransition (2 - (x - x₀) / r) : ℝ) : ℂ), ?_, fun x hx => ?_, fun x hx => ?_,
    fun x => ⟨_, ⟨?_, ?_⟩, rfl⟩⟩
  · exact Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop)))
  · beta_reduce
    by_cases h : x < x₀ - 2 * r
    · have h1 : (x - x₀) / r ≤ -2 := by rw [div_le_iff₀ hr]; linarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : (x - x₀) / r + 2 ≤ 0), zero_mul,
        Complex.ofReal_zero]
    · have h2 : x₀ + 2 * r < x := by
        by_contra h'; exact hx ⟨by linarith, by linarith⟩
      have h1 : 2 ≤ (x - x₀) / r := by rw [le_div_iff₀ hr]; linarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - (x - x₀) / r ≤ 0), mul_zero,
        Complex.ofReal_zero]
  · have h1 : -1 ≤ (x - x₀) / r := by rw [le_div_iff₀ hr]; linarith [(abs_le.1 hx).1]
    have h2 : (x - x₀) / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith [(abs_le.1 hx).2]
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (x - x₀) / r + 2),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - (x - x₀) / r), one_mul,
      Complex.ofReal_one]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

/-- A `C³` function with small support, continued with period `2π`, has its derivative in the Wiener
algebra: the numbers `n φ̂(n)` are the coefficients of some `φ'` (`-i` times the derivative). -/
theorem cutoff_deriv_aux (b : ℝ → ℂ) (a ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 5) (hb : ContDiff ℝ 3 b)
    (h0 : ∀ x ∉ Icc a (a + ℓ), b x = 0) :
    ∃ φ φ' : Wiener, (∀ n : ℤ, coeff φ' n = n * coeff φ n) ∧
      ∀ x ∈ Ico a (a + 2 * Real.pi), ev φ (x : 𝕋) = b x := by
  obtain ⟨C, -, hC⟩ := exists_wiener_of_isWindow
  have hb' : ContDiff ℝ 2 (deriv b) := by
    have : ContDiff ℝ (2 + 1) b := by simpa [two_add_one_eq_three] using hb
    exact (contDiff_succ_iff_deriv.mp this).2.2
  obtain ⟨B, -, hB⟩ := exists_isWindow b a ℓ hℓ (hb.of_le (by norm_num)) h0
  obtain ⟨B', -, hB'⟩ := exists_isWindow (deriv b) a ℓ hℓ hb' (deriv_zero_off h0)
  obtain ⟨g, -, g1, g2⟩ := hC b a ℓ B 0 hℓ hℓ' hB
  obtain ⟨g', -, -, g3⟩ := hC (deriv b) a ℓ B' 0 hℓ hℓ' hB'
  refine ⟨g, (-Complex.I) • g', fun n => ?_, fun x hx => ?_⟩
  · have h1 := parts b a ℓ (0 - n) (hb.of_le (by norm_num)) h0
    push_cast at h1
    rw [coeff_smul, g2, g3]
    push_cast
    linear_combination (-Complex.I * (2 * (Real.pi : ℂ))⁻¹) * h1 -
      n * ((2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, b x * Complex.exp ((0 - n) * x * Complex.I)) *
        Complex.I_sq
  · rw [g1 x hx, Complex.ofReal_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one]

/-- One bump on the circle: `1` near `x`, `0` off `U`, with a derivative in the Wiener algebra. -/
theorem cutoff_point_aux (U : Set 𝕋) (hU : IsOpen U) (x : 𝕋) (hx : x ∈ U) :
    ∃ φ φ' : Wiener, (∀ n : ℤ, coeff φ' n = n * coeff φ n) ∧ (∀ᶠ y in 𝓝 x, ev φ y = 1) ∧
      (∀ y ∉ U, ev φ y = 0) ∧ ∀ y, ∃ t ∈ Icc (0 : ℝ) 1, ev φ y = t := by
  obtain ⟨x₀, -, rfl⟩ := exists_rep 0 x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage (AddCircle.continuous_mk' _)) x₀ hx
  obtain ⟨r, hr, hr1, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 3 * r ≤ ε :=
    ⟨min 1 (ε / 3), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ε / 3)]⟩
  obtain ⟨b, b1, b2, b3, b4⟩ := cutoff_line_aux x₀ r hr
  obtain ⟨φ, φ', h1, h2⟩ :=
    cutoff_deriv_aux b (x₀ - 2 * r) (4 * r) (by linarith) (by linarith) b1 b2
  refine ⟨φ, φ', h1, ?_, fun y hy => ?_, fun y => ?_⟩
  · have hopen : IsOpen ((fun z : ℝ => (z : 𝕋)) '' Ioo (x₀ - r) (x₀ + r)) :=
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩]
    rintro _ ⟨z, hz, rfl⟩
    rw [h2 z ⟨by linarith [hz.1], by linarith [hz.2, Real.pi_gt_three]⟩]
    exact b3 z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  · obtain ⟨z, hz, rfl⟩ := exists_rep (x₀ - 2 * r) y
    rw [h2 z hz]
    refine b2 z fun hz' => hy (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz'.1, hz'.2]
  · obtain ⟨z, hz, rfl⟩ := exists_rep (x₀ - 2 * r) y
    rw [h2 z hz]; exact b4 z

/-- The product rule for coefficients: if `φ'` and `ψ'` have the coefficients `n φ̂(n)` and
`n ψ̂(n)`, then the coefficients of `φ' ψ + φ ψ'` are `n` times those of `φ ψ`. -/
theorem cutoff_mul_aux {φ φ' ψ ψ' : Wiener} (h : ∀ n : ℤ, coeff φ' n = n * coeff φ n)
    (k : ∀ n : ℤ, coeff ψ' n = n * coeff ψ n) (n : ℤ) :
    coeff (φ' * ψ + φ * ψ') n = n * coeff (φ * ψ) n := by
  rw [coeff_add]
  refine ((hasSum_coeff_mul φ' ψ n).add (hasSum_coeff_mul φ ψ' n)).unique ?_
  convert (hasSum_coeff_mul φ ψ n).mul_left (n : ℂ) using 2 with j
  rw [h, k]; push_cast; ring

/-- The union step of (2.4): if `φ'` and `ψ'` have the coefficients `n φ̂(n)` and `n ψ̂(n)`, then
those of `φ' + ψ' - (φ' ψ + φ ψ')` are `n` times those of `φ + ψ - φ ψ`. -/
theorem cutoff_union_aux {φ φ' ψ ψ' : Wiener} (h : ∀ n : ℤ, coeff φ' n = n * coeff φ n)
    (k : ∀ n : ℤ, coeff ψ' n = n * coeff ψ n) (n : ℤ) :
    coeff (φ' + ψ' + (-1 : ℂ) • (φ' * ψ + φ * ψ')) n =
      n * coeff (φ + ψ + (-1 : ℂ) • (φ * ψ)) n := by
  rw [coeff_add, coeff_add, coeff_smul, cutoff_mul_aux h k, coeff_add, coeff_add, coeff_smul, h, k]
  ring

/-- (2.4) with a derivative in the Wiener algebra in place of the summability: for a compact `K` in
an open `U` there is `φ` with values in `[0, 1]`, `1` near `K` and `0` off `U`. -/
theorem cutoff_compact_aux (K U : Set 𝕋) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ φ' : Wiener, (∀ n : ℤ, coeff φ' n = n * coeff φ n) ∧ (∀ᶠ y in 𝓝ˢ K, ev φ y = 1) ∧
      (∀ y ∉ U, ev φ y = 0) ∧ ∀ y, ∃ t ∈ Icc (0 : ℝ) 1, ev φ y = t := by
  refine IsCompact.induction_on (p := fun s => ∃ φ φ' : Wiener,
    (∀ n : ℤ, coeff φ' n = n * coeff φ n) ∧ (∀ᶠ y in 𝓝ˢ s, ev φ y = 1) ∧
      (∀ y ∉ U, ev φ y = 0) ∧ ∀ y, ∃ t ∈ Icc (0 : ℝ) 1, ev φ y = t) hK ?_ ?_ ?_ ?_
  · exact ⟨0, 0, fun n => by rw [coeff_zero, mul_zero], by simp, fun y _ => ev_zero y,
      fun y => ⟨0, by simp, by rw [ev_zero, Complex.ofReal_zero]⟩⟩
  · rintro s t hst ⟨φ, φ', h1, h2, h3⟩
    exact ⟨φ, φ', h1, h2.filter_mono (nhdsSet_mono hst), h3⟩
  · rintro s t ⟨φ, φ', h1, h2, h3, h4⟩ ⟨ψ, ψ', k1, k2, k3, k4⟩
    have e (y : 𝕋) : ev (φ + ψ + (-1 : ℂ) • (φ * ψ)) y = ev φ y + ev ψ y - ev φ y * ev ψ y := by
      rw [ev_add, ev_add, ev_smul, ev_mul]; ring
    refine ⟨_, _, cutoff_union_aux h1 k1, Filter.Eventually.union ?_ ?_, fun y hy => ?_,
      fun y => ?_⟩
    · filter_upwards [h2] with y hy
      rw [e, hy]; ring
    · filter_upwards [k2] with y hy
      rw [e, hy]; ring
    · rw [e, h3 y hy, k3 y hy]; ring
    · obtain ⟨p, hp, hp'⟩ := h4 y
      obtain ⟨q, hq, hq'⟩ := k4 y
      refine ⟨p + q - p * q, ⟨?_, ?_⟩, by rw [e, hp', hq']; push_cast; ring⟩
      · nlinarith [mul_nonneg hp.1 (sub_nonneg.2 hq.2), hq.1]
      · nlinarith [mul_nonneg (sub_nonneg.2 hp.2) (sub_nonneg.2 hq.2)]
  · intro x hx
    obtain ⟨φ, φ', h1, h2, h3⟩ := cutoff_point_aux U hU x (hKU hx)
    exact ⟨{y | ∀ᶠ z in 𝓝 y, ev φ z = 1},
      mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2 h2), φ, φ', h1,
      eventually_nhdsSet_iff_forall.2 fun y hy => hy, h3⟩

/-- (2.4) Smooth cut-offs: for a closed `K` in an open `U` there is `φ` with values in `[0, 1]`, `1`
near `K` and `0` off `U`, with `∑ |n| |φ̂(n)| < ∞`; this is what Rajchman's theorem (6.1) needs. -/
theorem exists_cutoff (K U : Set 𝕋) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : Wiener, (Summable fun n : ℤ => |(n : ℝ)| * ‖coeff φ n‖) ∧
      (∀ᶠ x in 𝓝ˢ K, ev φ x = 1) ∧ (∀ x ∉ U, ev φ x = 0) ∧
      ∀ x, ∃ t ∈ Icc (0 : ℝ) 1, ev φ x = t := by
  obtain ⟨φ, φ', h1, h2⟩ := cutoff_compact_aux K U hK.isCompact hU hKU
  refine ⟨φ, (summable_norm_coeff φ').congr fun n => ?_, h2⟩
  rw [h1, norm_mul, Complex.norm_intCast]

/-- Local vanishing on a compact set is vanishing under one function: if every `x ∈ K` has an `η`
with `η • T = 0` that is `1` near `x`, then one `η` with `η • T = 0` is `1` on all of `K`. -/
theorem exists_smul_eq_zero_of_isCompact (T : PF) (K : Set 𝕋) (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ η : Wiener, (∀ᶠ y in 𝓝 x, ev η y = 1) ∧ η • T = 0) :
    ∃ η : Wiener, η • T = 0 ∧ ∀ x ∈ K, ev η x = 1 := by
  refine IsCompact.induction_on (p := fun s => ∃ η : Wiener, η • T = 0 ∧
    ∀ x ∈ s, ev η x = 1) hK ⟨0, zero_smul Wiener T, by simp⟩
    (fun s t hst ⟨η, h, h'⟩ => ⟨η, h, fun x hx => h' x (hst hx)⟩) ?_ ?_
  · rintro s t ⟨η, h, h'⟩ ⟨ζ, k, k'⟩
    refine ⟨η + ζ - η * ζ, ?_, ?_⟩
    · rw [sub_smul, add_smul, mul_smul, h, k, smul_zero, add_zero, sub_zero]
    · rintro x (hx | hx)
      · rw [ev_sub, ev_add, ev_mul, h' x hx]; ring
      · rw [ev_sub, ev_add, ev_mul, k' x hx]; ring
  · intro x hx
    obtain ⟨η, h1, h2⟩ := h x hx
    exact ⟨{y | ev η y = 1}, mem_nhdsWithin_of_mem_nhds h1, η, h2, fun y hy => hy⟩

/-- (2.5) A nonzero pseudofunction is seen by functions with small support: `⟨φ, R⟩ ≠ 0` for some
`φ` that vanishes off a closed set of diameter at most `δ`. -/
theorem exists_localize (R : PF) (hR : R ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (φ : Wiener) (K : Set 𝕋), IsClosed K ∧ Metric.diam K ≤ δ ∧ (∀ x ∉ K, ev φ x = 0) ∧
      pair φ R ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hR
  obtain ⟨η, h1, h2⟩ := exists_smul_eq_zero_of_isCompact R univ isCompact_univ (fun x _ => by
    obtain ⟨φ, -, k1, k2, -⟩ := exists_cutoff {x} (Metric.ball x (δ / 2)) isClosed_singleton
      Metric.isOpen_ball (singleton_subset_iff.mpr (Metric.mem_ball_self (by positivity)))
    refine ⟨φ, by simpa using k1, eq_zero_of_pair _ fun g => ?_⟩
    rw [pair_smul]
    refine hcon (g * φ) (Metric.closedBall x (δ / 2)) Metric.isClosed_closedBall ?_ fun y hy => ?_
    · exact (Metric.diam_closedBall (by positivity)).trans (by linarith)
    · rw [ev_mul, k2 y (fun h => hy (Metric.ball_subset_closedBall h)), mul_zero])
  have : η = 1 := ev_ext fun x => by rw [h2 x (mem_univ x), ev_one]
  rw [this, one_smul] at h1; exact h1

/-- The difference `s(t + p) - s(t - q)` of two translates of the smooth step `s`: if `p + q ≥ 0`, a
bump that is `1` on `[1 - p, q]` and `0` off `[-p, q + 1]`. -/
noncomputable def step2 (p q : ℝ) (t : ℝ) : ℂ :=
  ((Real.smoothTransition (t + p) - Real.smoothTransition (t - q) : ℝ) : ℂ)

/-- The bump `step2` is `C²`. -/
theorem step2_contDiff (p q : ℝ) : ContDiff ℝ 2 (step2 p q) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_smooth.comp (by fun_prop)).sub
    (contDiff_smooth.comp (by fun_prop)))

/-- If `p + q ≥ 0`, the bump `step2` vanishes for `t ≤ -p` and for `t ≥ q + 1`. -/
theorem step2_zero {p q : ℝ} (hp : 0 ≤ p + q) {t : ℝ} (h : t ≤ -p ∨ q + 1 ≤ t) :
    step2 p q t = 0 := by
  unfold step2
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t + p ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t - q ≤ 0)]; simp
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + p),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - q)]; simp

/-- The bump `step2` is `1` for `1 - p ≤ t ≤ q`. -/
theorem step2_one {p q : ℝ} {t : ℝ} (h1 : 1 - p ≤ t) (h2 : t ≤ q) : step2 p q t = 1 := by
  unfold step2
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + p),
    Real.smoothTransition.zero_of_nonpos (by linarith : t - q ≤ 0)]; simp

/-! ### 2.6 The partition of unity -/

/-- (2.6) The partition of unity: for `m ≥ 13` there are `m` window functions of length `2 ρ`,
`ρ = 2π / m`, centred at the points `k ρ`, whose continuations with period `2π` add up to `1`. Their
height does not depend on `m`. -/
theorem exists_partition : ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 13 ≤ m → ∃ φ : ℕ → ℝ → ℂ,
    (∀ k : ℕ, IsWindow (φ k) ((k - 1) * (2 * Real.pi / m)) (2 * (2 * Real.pi / m)) B) ∧
    ∀ x : 𝕋, ∑ k ∈ Finset.range m,
      AddCircle.liftIco (2 * Real.pi) ((k - 1) * (2 * Real.pi / m)) (φ k) x = 1 := by
  obtain ⟨B, hB, hW⟩ := exists_isWindow (step2 1 0) (-1) 2 (by norm_num) (step2_contDiff 1 0)
    fun x hx => step2_zero (by norm_num) (by
      by_contra h; push Not at h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩)
  refine ⟨B, hB, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (13 : ℝ) ≤ m := by exact_mod_cast hm
  set ρ : ℝ := 2 * Real.pi / m with hρd
  have hρ : 0 < ρ := by positivity
  have hmρ : m * ρ = 2 * Real.pi := by rw [hρd]; field_simp
  refine ⟨fun k x => step2 1 0 ((x - k * ρ) / ρ), fun k => ?_, fun x => ?_⟩
  · convert hW.rescale (k * ρ) ρ hρ using 1 <;> ring
  · obtain ⟨y, hy, rfl⟩ := exists_rep 0 x
    rw [zero_add] at hy
    set t : ℝ := y / ρ with ht
    have hyt : y = t * ρ := by rw [ht]; field_simp
    have t0 : 0 ≤ t := div_nonneg hy.1 hρ.le
    have t1 : t < m := by rw [ht, div_lt_iff₀ hρ, hmρ]; exact hy.2
    -- the value of the `k`-th summand
    have val : ∀ k ∈ Finset.range m, AddCircle.liftIco (2 * Real.pi) ((k - 1) * ρ)
        (fun x => step2 1 0 ((x - k * ρ) / ρ)) (y : 𝕋) =
        step2 1 0 (t - k) + if k = 0 then step2 1 0 (t - m) else 0 := by
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hk
      have e : ∀ z : ℝ, (z * ρ - k * ρ) / ρ = z - k := fun z => by field_simp
      by_cases h0 : k = 0
      · subst h0
        simp only [Nat.cast_zero, ite_true, sub_zero]
        by_cases hc : t < m - 1
        · rw [AddCircle.liftIco_coe_apply (by constructor <;> nlinarith)]
          have := e t
          simp only [Nat.cast_zero, sub_zero] at this
          rw [hyt, this, step2_zero (t := t - m) (by norm_num) (Or.inl (by linarith)), add_zero]
        · have h2 : ((y : ℝ) : 𝕋) = ((y - 2 * Real.pi : ℝ) : 𝕋) :=
            (coe_eq_iff _ _).mpr ⟨1, by push_cast; ring⟩
          rw [h2, AddCircle.liftIco_coe_apply (by constructor <;> nlinarith)]
          have h3 : y - 2 * Real.pi = (t - m) * ρ := by rw [hyt, ← hmρ]; ring
          have := e (t - m)
          simp only [Nat.cast_zero, sub_zero] at this
          rw [h3, this, step2_zero (t := t) (by norm_num) (Or.inr (by linarith)), zero_add]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        rw [ite_eq_right h0, add_zero]
        by_cases hc : k - 1 ≤ t
        · rw [AddCircle.liftIco_coe_apply (by constructor <;> nlinarith), hyt, e]
        · push Not at hc
          have h2 : ((y : ℝ) : 𝕋) = ((y + 2 * Real.pi : ℝ) : 𝕋) :=
            (coe_eq_iff _ _).mpr ⟨-1, by push_cast; ring⟩
          have h3 : y + 2 * Real.pi = (t + m) * ρ := by rw [hyt, ← hmρ]; ring
          rw [h2, AddCircle.liftIco_coe_apply (by constructor <;> nlinarith), h3, e,
            step2_zero (by norm_num) (Or.inr (by linarith)),
            step2_zero (by norm_num) (Or.inl (by linarith))]
    rw [Finset.sum_congr rfl val, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range m) 0,
      ite_eq_left (Finset.mem_range.mpr (by omega))]
    -- telescoping
    have tel : ∀ M : ℕ, ∑ k ∈ Finset.range M, step2 1 0 (t - k) =
        ((Real.smoothTransition (t + 1) - Real.smoothTransition (t - M + 1) : ℝ) : ℂ) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]; unfold step2; push_cast
        rw [show t - ((M : ℝ) + 1) + 1 = t - M - 0 by ring]; ring
    rw [tel m]; unfold step2
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : t - m - 0 ≤ 0)]
    push_cast; ring

end Uniq
