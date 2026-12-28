/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.NativeSpatialEnergy

/-! # Bounds on the reference work of the live onsite interaction -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset Filter Topology Stage1Native.SharedAction
noncomputable section

private theorem young_three (a u v : ℝ) (ha : 0 ≤ a) :
    a * u * v ≤ a ^ 3 / 3 + u ^ 2 / 2 + v ^ 6 / 6 := by
  have h₁ := sq_nonneg (u - a * v)
  have h₂ := mul_nonneg (sq_nonneg (v ^ 2 - a)) (show 0 ≤ v ^ 2 + 2 * a by positivity)
  nlinarith only [h₁, h₂]

/-- The endpoint exponents for the product of reference matter, matter
    error, and regulator error. The estimate uses their spatial summability. -/
theorem sum_mixed_l3_l2_l6 {S : Type*} (s : Finset S) (a u v : S → ℝ) {A U V : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hA : 0 < A) (hU : 0 < U) (hV : 0 < V)
    (h₃ : (∑ i ∈ s, a i ^ 3) ≤ A ^ 3)
    (h₂ : (∑ i ∈ s, u i ^ 2) ≤ U ^ 2)
    (h₆ : (∑ i ∈ s, v i ^ 6) ≤ V ^ 6) :
    (∑ i ∈ s, a i * u i * v i) ≤ A * U * V := by
  have hn₃ : (∑ i ∈ s, (a i / A) ^ 3) ≤ 1 := by
    simp only [div_pow, ← sum_div]
    exact (div_le_one (by positivity)).mpr h₃
  have hn₂ : (∑ i ∈ s, (u i / U) ^ 2) ≤ 1 := by
    simp only [div_pow, ← sum_div]
    exact (div_le_one (by positivity)).mpr h₂
  have hn₆ : (∑ i ∈ s, (v i / V) ^ 6) ≤ 1 := by
    simp only [div_pow, ← sum_div]
    exact (div_le_one (by positivity)).mpr h₆
  have hpre : (∑ i ∈ s, (a i / A) * (u i / U) * (v i / V)) ≤ 1 := by
    have hb := sum_le_sum (s := s) fun i _ =>
      young_three (a i / A) (u i / U) (v i / V) (div_nonneg (ha i) hA.le)
    simp only [sum_add_distrib, ← sum_div] at hb
    linarith only [hb, hn₃, hn₂, hn₆]
  have he : (∑ i ∈ s, (a i / A) * (u i / U) * (v i / V)) * (A * U * V) =
      ∑ i ∈ s, a i * u i * v i := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by field_simp
  rw [← he]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hpre (by positivity : 0 ≤ A * U * V)

/-- The two reference-variation terms in the exact centered reciprocal
    onsite identity. The same estimate applies to the relative onsite
    potential itself by taking `d = b + v`. -/
theorem finite_onsite_work_bound {S : Type*} (s : Finset S) (a d u v : S → ℂ)
    {A B U V : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V)
    (hD : ∀ i ∈ s, ‖d i‖ ≤ B) (ha : (∑ i ∈ s, ‖a i‖ ^ 3) ≤ A ^ 3)
    (hu : (∑ i ∈ s, ‖u i‖ ^ 2) ≤ U ^ 2) (hv : (∑ i ∈ s, ‖v i‖ ^ 6) ≤ V ^ 6) :
    (∑ i ∈ s, |19 * (d i).re * Complex.normSq (u i) +
        38 * (v i).re * realPair (a i) (u i)|) ≤
      19 * B * U ^ 2 + 38 * A * U * V := by
  have hm := sum_mixed_l3_l2_l6 s (fun i => ‖a i‖) (fun i => ‖u i‖) (fun i => ‖v i‖)
    (fun _ => norm_nonneg _) hA hU hV ha hu hv
  have hp (i : S) (hi : i ∈ s) : |19 * (d i).re * Complex.normSq (u i) +
      38 * (v i).re * realPair (a i) (u i)| ≤
      19 * B * ‖u i‖ ^ 2 + 38 * (‖a i‖ * ‖u i‖ * ‖v i‖) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (19 : ℝ)),
        abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hD i hi)) (by norm_num))
        (sq_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (38 : ℝ)), mul_assoc]
      have hb := mul_le_mul (Complex.abs_re_le_norm (v i)) (abs_realPair_le (a i) (u i))
        (abs_nonneg _) (norm_nonneg _)
      calc
        _ ≤ 38 * (‖v i‖ * (‖a i‖ * ‖u i‖)) := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = _ := by ring
  have h := sum_le_sum hp
  simp only [sum_add_distrib, ← mul_sum] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm (by norm_num : 0 ≤ (38 : ℝ))

/-- Absolute total reference work on the native infinite lattice.
    The χ error is allowed to have only homogeneous C19 energy and decay.
    In particular, no square summability of χ itself is assumed. -/
theorem native_onsite_work_bound (a d u v : Profile CubicSite) {A B U E : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hE : 0 < E) (hD : ∀ i, ‖d i‖ ≤ B)
    (ha : Summable (fun i => ‖a i‖ ^ 3)) (hau : (∑' i, ‖a i‖ ^ 3) ≤ A ^ 3)
    (hu : Summable (fun i => ‖u i‖ ^ 2)) (huu : (∑' i, ‖u i‖ ^ 2) ≤ U ^ 2)
    (hfar : Filter.Tendsto v Filter.cofinite (nhds 0))
    (hv : Summable (fun i => bondPair infiniteC19 v v i))
    (hvu : (∑' i, bondPair infiniteC19 v v i) ≤ E) :
    let work := fun i => 19 * (d i).re * Complex.normSq (u i) +
      38 * (v i).re * realPair (a i) (u i)
    Summable (fun i => |work i|) ∧
      (∑' i, |work i|) ≤ 19 * B * U ^ 2 + 152 * A * U * Real.sqrt E := by
  let work := fun i => 19 * (d i).re * Complex.normSq (u i) +
    38 * (v i).re * realPair (a i) (u i)
  have hvs := native_sobolev_sixth v hfar hv
  have hEE : 0 ≤ ∑' i, bondPair infiniteC19 v v i :=
    tsum_nonneg (native_bond_energy_nonneg v)
  have hV : 0 < 4 * Real.sqrt E := by positivity
  have hv₆ : (∑' i, ‖v i‖ ^ 6) ≤ (4 * Real.sqrt E) ^ 6 := calc
    _ ≤ 512 * (∑' i, bondPair infiniteC19 v v i) ^ 3 := hvs.2
    _ ≤ 512 * E ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEE hvu 3) (by norm_num)
    _ ≤ 4096 * E ^ 3 := by gcongr; norm_num
    _ = _ := by rw [mul_pow, show (4 : ℝ) ^ 6 = 4096 by norm_num,
      show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hE.le]
  have hb (s : Finset CubicSite) : (∑ i ∈ s, |work i|) ≤
      19 * B * U ^ 2 + 152 * A * U * Real.sqrt E := by
    have hw := finite_onsite_work_bound s a d u v hA hB hU hV
      (fun i _ => hD i) ((ha.sum_le_tsum s fun _ _ => by positivity).trans hau)
      ((hu.sum_le_tsum s fun _ _ => by positivity).trans huu)
      ((hvs.1.sum_le_tsum s fun _ _ => by positivity).trans hv₆)
    dsimp [work]
    convert hw using 1
    ring
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hb⟩

/-- A quantitative absorption range for the leading relative interaction.
    The positive comparison energy here consists of the scaled matter
    norm and the native regulator bond energy. -/
theorem native_relative_onsite_absorption (a b u v : Profile CubicSite) {eps U E : ℝ}
    (he : 0 < eps) (hU : 0 < U) (hE : 0 < E)
    (hB : ∀ i, ‖b i + v i‖ ≤ eps ^ 2 / 76)
    (ha : Summable (fun i => ‖a i‖ ^ 3)) (hau : (∑' i, ‖a i‖ ^ 3) ≤ (eps / 608) ^ 3)
    (hu : Summable (fun i => ‖u i‖ ^ 2)) (huu : (∑' i, ‖u i‖ ^ 2) ≤ U ^ 2)
    (hfar : Filter.Tendsto v Filter.cofinite (nhds 0))
    (hv : Summable (fun i => bondPair infiniteC19 v v i))
    (hvu : (∑' i, bondPair infiniteC19 v v i) ≤ E) :
    (∑' i, |leadingRelativePotential (a i) (b i) (u i) (v i)|) ≤
      (3 * (eps * U) ^ 2 + E) / 8 := by
  have hw := (native_onsite_work_bound a (fun i => b i + v i) u v
    (show 0 < eps / 608 by positivity) (show 0 ≤ eps ^ 2 / 76 by positivity)
    hU hE hB ha hau hu huu hfar hv hvu).2
  have heq (i : CubicSite) : leadingRelativePotential (a i) (b i) (u i) (v i) =
      19 * (b i + v i).re * Complex.normSq (u i) + 38 * (v i).re * realPair (a i) (u i) := by
    simp only [leadingRelativePotential, Complex.add_re]
    ring
  simp only [heq]
  refine hw.trans ?_
  have hsq := sq_nonneg (eps * U - Real.sqrt E)
  rw [sub_sq, Real.sq_sqrt hE.le] at hsq
  linarith only [hsq]

/-- The reference-variation share of the onsite work has a bound depending
    on slow time, even when the number of native steps grows. The spatial
    caps are explicit and can be supplied by an energy bootstrap. -/
theorem native_reference_work_slow_time (a d u v : ℕ → Profile CubicSite)
    {eps h K A B T : ℝ} {N : ℕ}
    (he : 0 < eps) (hh : 0 < h) (hK : 0 < K) (hA : 0 < A) (hB : 0 ≤ B)
    (hT : (N : ℝ) * h * eps ^ 2 ≤ T)
    (hd : ∀ n < N, ∀ i, ‖d n i‖ ≤ h * eps ^ 4 * B)
    (ha : ∀ n < N, Summable (fun i => ‖a n i‖ ^ 3) ∧
      (∑' i, ‖a n i‖ ^ 3) ≤ (h * eps ^ 3 * A) ^ 3)
    (hu : ∀ n < N, Summable (fun i => ‖u n i‖ ^ 2) ∧
      (∑' i, ‖u n i‖ ^ 2) ≤ (K / eps) ^ 2)
    (hv : ∀ n < N, Filter.Tendsto (v n) Filter.cofinite (nhds 0) ∧
      Summable (fun i => bondPair infiniteC19 (v n) (v n) i) ∧
      (∑' i, bondPair infiniteC19 (v n) (v n) i) ≤ K ^ 2) :
    (∑ n ∈ range N, ∑' i, |19 * (d n i).re * Complex.normSq (u n i) +
      38 * (v n i).re * realPair (a n i) (u n i)|) ≤ T * (19 * B + 152 * A) * K ^ 2 := by
  let W n := ∑' i, |19 * (d n i).re * Complex.normSq (u n i) +
    38 * (v n i).re * realPair (a n i) (u n i)|
  have hb (n : ℕ) (hn : n < N) : W n ≤ h * eps ^ 2 * ((19 * B + 152 * A) * K ^ 2) := by
    have hw := (native_onsite_work_bound (a n) (d n) (u n) (v n)
      (show 0 < h * eps ^ 3 * A by positivity) (show 0 ≤ h * eps ^ 4 * B by positivity)
      (show 0 < K / eps by positivity) (show 0 < K ^ 2 by positivity) (hd n hn)
      (ha n hn).1 (ha n hn).2 (hu n hn).1 (hu n hn).2
      (hv n hn).1 (hv n hn).2.1 (hv n hn).2.2).2
    refine hw.trans_eq ?_
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hK]
    field_simp
  change (∑ n ∈ range N, W n) ≤ _
  calc
    _ ≤ ∑ _ ∈ range N, h * eps ^ 2 * ((19 * B + 152 * A) * K ^ 2) :=
      sum_le_sum fun n hn => hb n (mem_range.mp hn)
    _ = ((N : ℝ) * h * eps ^ 2) * ((19 * B + 152 * A) * K ^ 2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc T]
      exact mul_le_mul_of_nonneg_right hT (by positivity)

/-- The half change of two endpoints, aligned to the middle layer's phase. -/
def centeredAlignedIncrement (z : ℂ) (p : ℕ → Profile CubicSite) (n : ℕ) (i : CubicSite) : ℂ :=
  (star z * p (n + 2) i - z * p n i) / 2

/-- The symmetric segment center in the same phase convention. -/
def centeredAlignedMean (z : ℂ) (p : ℕ → Profile CubicSite) (n : ℕ) (i : CubicSite) : ℂ :=
  (star z * p (n + 2) i + z * p n i) / 2

private theorem unit_centered_mean_far_zero (p : ℕ → Profile CubicSite)
    (hp : ∀ j, Tendsto (p j) cofinite (𝓝 0)) (n : ℕ) :
    Tendsto (centeredAlignedMean 1 p n) cofinite (𝓝 0) := by
  have he : centeredAlignedMean 1 p n = fun i => (p (n + 2) i + p n i) / 2 := by
    funext i
    simp only [centeredAlignedMean, star_one, one_mul]
  rw [he]
  simpa only [add_zero, zero_div] using ((hp (n + 2)).add (hp n)).div_const (2 : ℂ)

/-- Apply the accumulated reference work bound to the literal symmetric
    segments of one live coupled history. The decay of the χ errors
    follows from the two native initial layers and reference decay. -/
theorem live_reference_segment_work (z : ℂ) (p0 c0 p1 c1 : Profile CubicSite) (ref : History)
    {eps h K A B T : ℝ} {N : ℕ}
    (he : 0 < eps) (hh : 0 < h) (hK : 0 < K) (hA : 0 < A) (hB : 0 ≤ B)
    (hT : (N : ℝ) * h * eps ^ 2 ≤ T)
    (hp0 : Tendsto p0 cofinite (𝓝 0)) (hc0 : Tendsto c0 cofinite (𝓝 19))
    (hp1 : Tendsto p1 cofinite (𝓝 0)) (hc1 : Tendsto c1 cofinite (𝓝 19))
    (href : ∀ n, Tendsto (ref n).2 cofinite (𝓝 19)) :
    let live := polarizedHistory h p0 c0 p1 c1
    let da := centeredAlignedIncrement z (fun j => (ref j).1)
    let db := centeredAlignedIncrement 1 (fun j => (ref j).2)
    let u := centeredAlignedMean z (fun j i => (live j).1 i - (ref j).1 i)
    let v := centeredAlignedMean 1 (fun j i => (live j).2 i - (ref j).2 i)
    (∀ n < N, ∀ i, ‖db n i‖ ≤ h * eps ^ 4 * B) →
    (∀ n < N, Summable (fun i => ‖da n i‖ ^ 3) ∧ (∑' i, ‖da n i‖ ^ 3) ≤ (h * eps ^ 3 * A) ^ 3) →
    (∀ n < N, Summable (fun i => ‖u n i‖ ^ 2) ∧ (∑' i, ‖u n i‖ ^ 2) ≤ (K / eps) ^ 2) →
    (∀ n < N, Summable (fun i => bondPair infiniteC19 (v n) (v n) i) ∧
      (∑' i, bondPair infiniteC19 (v n) (v n) i) ≤ K ^ 2) →
    (∑ n ∈ range N, ∑' i, |19 * (db n i).re * Complex.normSq (u n i) +
      38 * (v n i).re * realPair (da n i) (u n i)|) ≤ T * (19 * B + 152 * A) * K ^ 2 := by
  intro live da db u v hd ha hu hv
  apply native_reference_work_slow_time da db u v he hh hK hA hB hT hd ha hu
  intro n hn
  have hf (j : ℕ) : Tendsto (fun i => (live j).2 i - (ref j).2 i) cofinite (𝓝 0) := by
    simpa only [sub_self] using ((live_quiet_far_field h p0 c0 p1 c1 hp0 hc0 hp1 hc1 j).2).sub
      (href j)
  exact ⟨unit_centered_mean_far_zero _ hf n, hv n hn⟩

end
end C19SchrodingerPoisson
