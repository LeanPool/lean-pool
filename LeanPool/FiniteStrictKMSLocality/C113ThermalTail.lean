/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ThermalWeight
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Exponential

/-! DRE11 §5 / DRE13 Eq. (4): exact scalar thermal tail constants.
The finite factorial tail is the actual finite-chain majorant. Its singular
kernel is proved integrable, split at R/(8eJ), and bounded with the source
constants. The outside factor 2/beta retains both real-time differences. -/

@[expose] public section

open Real Set MeasureTheory Filter Finset
open scoped Topology
namespace C113.ThermalTail
noncomputable section

/-- The source factorial lower bound, from the positive exponential series. -/
theorem factorial_lower (R : ℕ) : ((R : ℝ) / Real.exp 1) ^ R ≤ (R.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (R : ℝ) (Nat.cast_nonneg R) R
  have he : Real.exp (R : ℝ) = Real.exp 1 ^ R := by
    rw [← Real.exp_natCast_mul]
    simp
  rw [he] at h
  have hf : (0 : ℝ) < (R.factorial : ℝ) := by positivity
  have hp : (0 : ℝ) < Real.exp 1 ^ R := by positivity
  rw [div_le_iff₀ hf] at h
  rw [div_pow]
  exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using h)

lemma term_step {x : ℝ} {R k : ℕ} (hx : 0 ≤ x) (h : x ≤ (R : ℝ) / 4) :
    x ^ (R + k + 1) / ((R + k + 1).factorial : ℝ) ≤
      (x ^ (R + k) / ((R + k).factorial : ℝ)) * (1 / 4) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  push_cast
  have hf : (0 : ℝ) < ((R + k).factorial : ℝ) := by positivity
  have hk : (0 : ℝ) < (R : ℝ) + k + 1 := by positivity
  apply (div_le_iff₀ (mul_pos hk hf)).mpr
  have hh : x ≤ ((R : ℝ) + k + 1) / 4 := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  calc
    x ^ (R + k) * x ≤ x ^ (R + k) * (((R : ℝ) + k + 1) / 4) :=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hx _)
    _ = x ^ (R + k) / ((R + k).factorial : ℝ) * (1 / 4) *
      (((R : ℝ) + k + 1) * ((R + k).factorial : ℝ)) := by field_simp

lemma term_geometric {x : ℝ} {R : ℕ} (hx : 0 ≤ x) (h : x ≤ (R : ℝ) / 4) (k : ℕ) :
    x ^ (R + k) / ((R + k).factorial : ℝ) ≤
      (x ^ R / (R.factorial : ℝ)) * (1 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ ≤ (x ^ (R + k) / ((R + k).factorial : ℝ)) * (1 / 4) := term_step hx h
        _ ≤ ((x ^ R / (R.factorial : ℝ)) * (1 / 4 : ℝ) ^ k) * (1 / 4) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring

/-- Finite factorial tail with the exact 4/3 geometric constant. -/
theorem finite_tail_bound {x : ℝ} {R M : ℕ} (hx : 0 ≤ x) (h : x ≤ (R : ℝ) / 4) :
    (∑ m ∈ Ico R (M + 1), x ^ m / (m.factorial : ℝ)) ≤
      (4 / 3 : ℝ) * x ^ R / (R.factorial : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hsum : (∑ k ∈ range (M + 1 - R), (1 / 4 : ℝ) ^ k) ≤ 4 / 3 := by
    have hs := Summable.sum_le_tsum (range (M + 1 - R))
      (fun k _ ↦ pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
    norm_num at hs ⊢
    exact hs
  calc
    _ ≤ ∑ k ∈ range (M + 1 - R), (x ^ R / (R.factorial : ℝ)) * (1 / 4 : ℝ) ^ k := by
      apply sum_le_sum
      intro k _
      simpa [Nat.add_comm] using term_geometric hx h k
    _ = (x ^ R / (R.factorial : ℝ)) * ∑ k ∈ range (M + 1 - R), (1 / 4 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ (x ^ R / (R.factorial : ℝ)) * (4 / 3) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring



/-- The short-time threshold at radius `R` and interaction bound `J`. -/
def cutoff (J : ℝ) (R : ℕ) : ℝ := (R : ℝ) / (8 * Real.exp 1 * J)

/-- The thermally weighted minimum of the finite propagation tail and two. -/
def tailKernel (beta J : ℝ) (R M : ℕ) (bcut t : ℝ) : ℝ :=
  min 2 (bcut * ∑ m ∈ Ico R (M + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) /
    Real.sinh (2 * Real.pi * t / beta)

/-- `log coth u` in Mathlib's primitive hyperbolic functions. -/
def logCoth (u : ℝ) : ℝ := Real.log (Real.cosh u / Real.sinh u)

/-- Exact DRE11 Eq. (3); `(4⁻¹)^R` is `4^(-R)` in the source. -/
def f (R : ℕ) (theta : ℝ) : ℝ :=
  8 / (3 * Real.pi * R) * (4 : ℝ)⁻¹ ^ R +
    (2 / Real.pi) * logCoth (Real.pi * R / (8 * Real.exp 1 * theta))

lemma cutoff_pos {J : ℝ} {R : ℕ} (hJ : 0 < J) (hR : 1 ≤ R) : 0 < cutoff J R := by
  unfold cutoff
  have : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  positivity

lemma cutoff_argument_bound {J t : ℝ} {R : ℕ} (hJ : 0 < J)
    (ht : t ≤ cutoff J R) : 2 * J * t ≤ (R : ℝ) / 4 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hR : (0 : ℝ) ≤ R := by positivity
  have hb : 2 * J * cutoff J R = (R : ℝ) / (4 * Real.exp 1) := by
    unfold cutoff
    field_simp
    ring
  calc
    _ ≤ 2 * J * cutoff J R := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := hb
    _ ≤ (R : ℝ) / 4 := by gcongr; norm_num

lemma cutoff_power_bound {J : ℝ} {R : ℕ} (hJ : 0 < J) (hR : 1 ≤ R) :
    (2 * J * cutoff J R) ^ R / (R.factorial : ℝ) ≤ (4 : ℝ)⁻¹ ^ R := by
  have hb : 2 * J * cutoff J R = ((R : ℝ) / Real.exp 1) * (4 : ℝ)⁻¹ := by
    unfold cutoff
    field_simp
    ring
  rw [hb, mul_pow]
  have hf : (0 : ℝ) < (R.factorial : ℝ) := by positivity
  apply (div_le_iff₀ hf).mpr
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (factorial_lower R)
    (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ R)

/-- Cancellation of the true singular csch kernel by the order-R factorial tail. -/
lemma tailKernel_near {beta J bcut t : ℝ} {R M : ℕ}
    (hb : 0 < beta) (hJ : 0 < J) (hR : 1 ≤ R) (hc : 0 ≤ bcut)
    (ht : 0 < t) (hT : t ≤ cutoff J R) :
    tailKernel beta J R M bcut t ≤
      ((4 / 3 : ℝ) * bcut * (2 * J) ^ R /
        ((R.factorial : ℝ) * (2 * Real.pi / beta))) * t ^ (R - 1) := by
  have ha : 0 < 2 * Real.pi / beta := by positivity
  have hs : (2 * Real.pi / beta) * t ≤ Real.sinh (2 * Real.pi * t / beta) := by
    simpa [div_mul_eq_mul_div] using
      Real.self_le_sinh_iff.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi * t / beta)
  have hsum := finite_tail_bound (R := R) (M := M)
    (by positivity : (0 : ℝ) ≤ 2 * J * t) (cutoff_argument_bound hJ hT)
  have htail : min 2 (bcut * ∑ m ∈ Ico R (M + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) ≤
      bcut * ((4 / 3 : ℝ) * (2 * J * t) ^ R / (R.factorial : ℝ)) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hsum hc)
  unfold tailKernel
  calc
    _ ≤ (bcut * ((4 / 3 : ℝ) * (2 * J * t) ^ R / (R.factorial : ℝ))) /
        Real.sinh (2 * Real.pi * t / beta) :=
      div_le_div_of_nonneg_right htail (Real.sinh_pos_iff.mpr (by positivity)).le
    _ ≤ (bcut * ((4 / 3 : ℝ) * (2 * J * t) ^ R / (R.factorial : ℝ))) /
        ((2 * Real.pi / beta) * t) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ha ht) hs
    _ = _ := by
      have hi : R - 1 + 1 = R := by omega
      have hp : t ^ R = t ^ (R - 1) * t := by rw [← pow_succ, hi]
      rw [mul_pow, hp]
      field_simp

lemma tailKernel_nonneg {beta J bcut t : ℝ} {R M : ℕ}
    (hb : 0 < beta) (hJ : 0 ≤ J) (hc : 0 ≤ bcut) (ht : 0 < t) :
    0 ≤ tailKernel beta J R M bcut t := by
  unfold tailKernel
  apply div_nonneg
  · apply le_min (by norm_num)
    apply mul_nonneg hc
    exact sum_nonneg (fun m _ ↦ by positivity)
  · exact (Real.sinh_pos_iff.mpr (by positivity)).le

lemma tailKernel_far {beta J bcut t : ℝ} {R M : ℕ} (hb : 0 < beta) (ht : 0 < t) :
    tailKernel beta J R M bcut t ≤ 2 / Real.sinh (2 * Real.pi * t / beta) := by
  unfold tailKernel
  exact div_le_div_of_nonneg_right (min_le_left _ _) (Real.sinh_pos_iff.mpr (by positivity)).le



lemma logCoth_eq_exp_ratio {r : ℝ} (hr : 0 < r) :
    logCoth (r / 2) = Real.log (1 + 2 / (Real.exp r - 1)) := by
  unfold logCoth
  congr 1
  have he : Real.exp r - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.mpr hr
    linarith
  have hs : Real.exp (r / 2) - Real.exp (-(r / 2)) ≠ 0 := by
    have := Real.sinh_pos_iff.mpr (by linarith : 0 < r / 2)
    rw [Real.sinh_eq] at this
    linarith
  have hx : Real.exp (r / 2) * Real.exp (-(r / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : Real.exp r = Real.exp (r / 2) * Real.exp (r / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq, Real.sinh_eq]
  field_simp
  rw [h2]
  nlinarith [Real.exp_pos (r / 2)]

lemma integrableOn_scaled_csch {alpha T : ℝ} (ha : 0 < alpha) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ 1 / Real.sinh (alpha * t)) (Ioi T) := by
  exact (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ 1 / Real.sinh y) T ha).mpr
    (C113.ThermalScalar.integrableOn_csch (mul_pos ha hT))

lemma integral_scaled_csch {alpha T : ℝ} (ha : 0 < alpha) (hT : 0 < T) :
    (∫ t : ℝ in Ioi T, 1 / Real.sinh (alpha * t)) =
      alpha⁻¹ * logCoth (alpha * T / 2) := by
  rw [integral_comp_mul_left_Ioi (fun y : ℝ ↦ 1 / Real.sinh y) T ha,
    C113.ThermalScalar.integral_csch (mul_pos ha hT), ← logCoth_eq_exp_ratio (mul_pos ha hT)]
  rfl

/-- The genuine finite-tail singular majorant is absolutely integrable. -/
theorem integrableOn_tailKernel {beta J bcut : ℝ} {R M : ℕ}
    (hb : 0 < beta) (hJ : 0 < J) (hR : 1 ≤ R) (hc : 0 ≤ bcut) :
    IntegrableOn (tailKernel beta J R M bcut) (Ioi 0) := by
  let T := cutoff J R
  have hT : 0 < T := cutoff_pos hJ hR
  have ha : 0 < 2 * Real.pi / beta := by positivity
  have hm : Measurable (tailKernel beta J R M bcut) := by
    unfold tailKernel
    fun_prop
  have hp : Continuous (fun t : ℝ ↦ ((4 / 3 : ℝ) * bcut * (2 * J) ^ R /
      ((R.factorial : ℝ) * (2 * Real.pi / beta))) * t ^ (R - 1)) := by fun_prop
  have hn : IntegrableOn (tailKernel beta J R M bcut) (Ioc 0 T) := by
    apply (hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (tailKernel_nonneg hb hJ.le hc ht.1)]
    exact tailKernel_near hb hJ hR hc ht.1 ht.2
  have hi := (integrableOn_scaled_csch ha hT).const_mul 2
  have ht : IntegrableOn (tailKernel beta J R M bcut) (Ioi T) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hT ht
    rw [Real.norm_eq_abs, abs_of_nonneg (tailKernel_nonneg hb hJ.le hc ht0)]
    have heq : (2 * Real.pi / beta) * t = 2 * Real.pi * t / beta := by ring
    rw [heq, mul_one_div]
    exact tailKernel_far hb ht0
  have hun : Set.Ioc (0 : ℝ) T ∪ Set.Ioi T = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h0, _⟩ | ht)
      · exact h0
      · exact lt_trans hT ht
    · intro ht
      by_cases h : t ≤ T
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [← hun]
  exact hn.union ht



/-- The source's small-time contribution, with its odd-difference factor two. -/
theorem small_integral_bound {beta J bcut : ℝ} {R M : ℕ}
    (hb : 0 < beta) (hJ : 0 < J) (hR : 1 ≤ R) (hc : 0 ≤ bcut) :
    (2 / beta) * (∫ t : ℝ in Ioc 0 (cutoff J R), tailKernel beta J R M bcut t) ≤
      (4 * bcut / (3 * Real.pi * R)) *
        ((2 * J * cutoff J R) ^ R / (R.factorial : ℝ)) := by
  let T := cutoff J R
  let A := (4 / 3 : ℝ) * bcut * (2 * J) ^ R /
    ((R.factorial : ℝ) * (2 * Real.pi / beta))
  have hT : 0 < T := cutoff_pos hJ hR
  have hi := (integrableOn_tailKernel (M := M) hb hJ hR hc).mono_set
    (Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) T ⊆ Set.Ioi 0)
  have hp : Continuous (fun t : ℝ ↦ A * t ^ (R - 1)) := by fun_prop
  have hpi : IntegrableOn (fun t : ℝ ↦ A * t ^ (R - 1)) (Set.Ioc 0 T) :=
    hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnear : (∫ t : ℝ in Ioc 0 T, tailKernel beta J R M bcut t) ≤
      ∫ t : ℝ in Ioc 0 T, A * t ^ (R - 1) := by
    apply integral_mono_ae hi hpi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact tailKernel_near hb hJ hR hc ht.1 ht.2
  have hintegral : (∫ t : ℝ in Ioc 0 T, A * t ^ (R - 1)) = A * T ^ R / R := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le, integral_pow]
    have hr : R - 1 + 1 = R := by omega
    rw [hr, zero_pow (by omega : R ≠ 0), sub_zero]
    rw [show ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) by exact_mod_cast hr]
    ring
  calc
    _ ≤ (2 / beta) * (∫ t : ℝ in Ioc 0 T, A * t ^ (R - 1)) :=
      mul_le_mul_of_nonneg_left hnear (by positivity)
    _ = (2 / beta) * (A * T ^ R / R) := by rw [hintegral]
    _ = _ := by
      dsimp [A, T]
      rw [mul_pow]
      field_simp
      ring

/-- The source's large-time contribution, with both time directions retained. -/
theorem large_integral_bound {beta J bcut : ℝ} {R M : ℕ}
    (hb : 0 < beta) (hJ : 0 < J) (hR : 1 ≤ R) (hc : 0 ≤ bcut) :
    (2 / beta) * (∫ t : ℝ in Ioi (cutoff J R), tailKernel beta J R M bcut t) ≤
      (2 / Real.pi) * logCoth (Real.pi * R / (8 * Real.exp 1 * (beta * J))) := by
  let T := cutoff J R
  let alpha := 2 * Real.pi / beta
  have hT : 0 < T := cutoff_pos hJ hR
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hi := (integrableOn_tailKernel (M := M) hb hJ hR hc).mono_set
    (Ioi_subset_Ioi hT.le)
  have hci := (integrableOn_scaled_csch ha hT).const_mul 2
  have hfar : (∫ t : ℝ in Ioi T, tailKernel beta J R M bcut t) ≤
      ∫ t : ℝ in Ioi T, 2 * (1 / Real.sinh (alpha * t)) := by
    apply integral_mono_ae hi hci
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hT ht
    have heq : alpha * t = 2 * Real.pi * t / beta := by dsimp [alpha]; ring
    rw [heq, mul_one_div]
    exact tailKernel_far hb ht0
  calc
    _ ≤ (2 / beta) * (∫ t : ℝ in Ioi T, 2 * (1 / Real.sinh (alpha * t))) :=
      mul_le_mul_of_nonneg_left hfar (by positivity)
    _ = (2 / beta) * (2 * (alpha⁻¹ * logCoth (alpha * T / 2))) := by
      rw [integral_const_mul, integral_scaled_csch ha hT]
    _ = _ := by
      have heq : alpha * T / 2 = Real.pi * R / (8 * Real.exp 1 * (beta * J)) := by
        dsimp [alpha, T, cutoff]
        field_simp
      rw [heq]
      dsimp [alpha]
      field_simp

/-- DRE11 Eqs. (26)-(27), for the actual finite factorial tail and singular kernel. -/
theorem scalar_cutoff_bound {beta J bcut : ℝ} {R M : ℕ}
    (hb : 0 < beta) (hJ : 0 < J) (hR : 1 ≤ R) (hc : 0 ≤ bcut) (hc2 : bcut ≤ 2) :
    (2 / beta) * (∫ t : ℝ in Ioi 0, tailKernel beta J R M bcut t) ≤ f R (beta * J) := by
  let T := cutoff J R
  have hT : 0 < T := cutoff_pos hJ hR
  have hi := integrableOn_tailKernel (M := M) hb hJ hR hc
  have hn := hi.mono_set (Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) T ⊆ Set.Ioi 0)
  have ht := hi.mono_set (Ioi_subset_Ioi hT.le)
  have hun : Set.Ioc (0 : ℝ) T ∪ Set.Ioi T = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h0, _⟩ | ht)
      · exact h0
      · exact lt_trans hT ht
    · intro ht
      by_cases h : t ≤ T
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hs : (∫ t : ℝ in Ioi 0, tailKernel beta J R M bcut t) =
      (∫ t : ℝ in Ioc 0 T, tailKernel beta J R M bcut t) +
      (∫ t : ℝ in Ioi T, tailKernel beta J R M bcut t) := by
    rw [← hun]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hn ht
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hsmall := small_integral_bound (M := M) hb hJ hR hc
  have hlarge := large_integral_bound (M := M) hb hJ hR hc
  have hcoef : 4 * bcut / (3 * Real.pi * R) ≤ 8 / (3 * Real.pi * R) := by
    gcongr
    linarith
  rw [hs, mul_add]
  unfold f
  apply add_le_add _ hlarge
  calc
    _ ≤ (4 * bcut / (3 * Real.pi * R)) *
      ((2 * J * T) ^ R / (R.factorial : ℝ)) := hsmall
    _ ≤ (4 * bcut / (3 * Real.pi * R)) * (4 : ℝ)⁻¹ ^ R :=
      mul_le_mul_of_nonneg_left (cutoff_power_bound hJ hR) (by positivity)
    _ ≤ (8 / (3 * Real.pi * R)) * (4 : ℝ)⁻¹ ^ R :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Explicit equivalence with the source's negative-power notation and log coth. -/
theorem f_eq_source (R : ℕ) (theta : ℝ) :
    f R theta = 8 / (3 * Real.pi * R) * (4 : ℝ) ^ (-(R : ℤ)) +
      (2 / Real.pi) * Real.log
        (Real.cosh (Real.pi * R / (8 * Real.exp 1 * theta)) /
          Real.sinh (Real.pi * R / (8 * Real.exp 1 * theta))) := by
  simp [f, logCoth, zpow_neg, inv_pow]

end
end C113.ThermalTail
