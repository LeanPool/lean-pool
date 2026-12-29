/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryComplementaryMesh

/-! Absolute convergence of the complementary Hermite series in
Adler–van Moerbeke, Proposition 7.1. -/

@[expose] public section

namespace PathLaws
open Filter
open scoped Topology

/-- For a small positive clock increment, the geometric denominator has the
linear lower bound used in Adler–van Moerbeke, Proposition 7.1, (7.10). -/
theorem hermite_complementary_geometric_denominator (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  -- The exponential tangent bound controls its reciprocal for nonnegative t.
  have he := Real.add_one_le_exp t
  have hm : (1 + t) * Real.exp (-t) ≤ 1 := by
    calc
      (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (by linarith [he]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have ht' : 0 < 1 + t := by linarith
  have hx : Real.exp (-t) ≤ 1 / (1 + t) := by
    apply (le_div_iff₀ ht').2
    nlinarith [hm]
  have hy : 1 / (1 + t) ≤ 1 - t / 2 := by
    apply (div_le_iff₀ ht').2
    nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  linarith

/-- The first omitted index at the logarithmic cutoff lies strictly beyond
the cutoff in mesh coordinates, as in Adler–van Moerbeke, Proposition 7.1,
equation (7.10). -/
theorem hermite_complementary_log_cutoff_floor (M : ℝ) (n : ℕ) (hn : 0 < n) :
    M * Real.log n <
      ((⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 : ℕ) : ℝ) *
        (n : ℝ)^(-(1 : ℝ) / 3) := by
  -- The natural floor is less than one below its argument, and the mesh is positive.
  have hp : 0 < (n : ℝ)^(-(1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hf := Nat.lt_floor_add_one (M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3))
  have hf' := (div_lt_iff₀ hp).mp hf
  simpa only [Nat.cast_add, Nat.cast_one] using hf'

/-- The logarithmic cutoff converts the exponential remainder to a power of
the rank, as in Adler–van Moerbeke, Proposition 7.1, equation (7.10). -/
theorem hermite_complementary_log_cutoff_exp (a M : ℝ) (ha : 0 ≤ a)
    (n : ℕ) (hn : 0 < n) :
    Real.exp (-a * (((⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 : ℕ) : ℝ) *
        (n : ℝ)^(-(1 : ℝ) / 3))) ≤ (n : ℝ)^(-a * M) := by
  -- Monotonicity of the exponential transfers the strict floor estimate.
  have hf := hermite_complementary_log_cutoff_floor M n hn
  conv_rhs => rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- At positive ranks and nonnegative cutoff parameter, the natural floor
coincides with the integer floor in Proposition 7.1, equation (7.10). -/
theorem hermite_complementary_log_cutoff_floor_cast (M : ℝ) (hM : 0 ≤ M)
    (n : ℕ) (hn : 0 < n) :
    (⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ : ℤ) =
      ⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋ := by
  -- The cutoff argument is nonnegative, so neither floor is truncated.
  apply Int.natCast_floor_eq_floor
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (mul_nonneg hM (Real.log_nonneg hn'))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The scaled clock increment is eventually at most one on the cubic mesh,
as required for the geometric estimate in Proposition 7.1, (7.10). -/
theorem hermite_complementary_clock_increment_eventually (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * (n : ℝ)^(-(1 : ℝ) / 3) ≤ 1 := by
  -- The inverse cubic mesh tends to zero, so its fixed multiple does too.
  have hh : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
        tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => a * (n : ℝ)^(-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hh
  exact (ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono
    (fun _ h => h.le)

/-- The two rank bounds and the spatial square-root factor together contribute
exactly one mesh width in Proposition 7.1, equation (7.10). -/
theorem hermite_complementary_rank_mesh_factor (C : ℝ) (n : ℕ) (hn : 0 < n) :
    Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
        (C * (n : ℝ)^(-(1 : ℝ) / 12))^2 =
      C^2 * (n : ℝ)^(-(1 : ℝ) / 3) := by
  -- Combine the two twelfth powers with the square root of the cubic mesh.
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) = (n : ℝ)^(-(1 : ℝ) / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]
    norm_num
  have hp : (n : ℝ)^(-(1 : ℝ) / 6) * (n : ℝ)^(-(1 : ℝ) / 12) *
      (n : ℝ)^(-(1 : ℝ) / 12) = (n : ℝ)^(-(1 : ℝ) / 3) := by
    rw [← Real.rpow_add hn', ← Real.rpow_add hn']
    norm_num
  rw [hs]
  nlinarith [hp]

/-- The mesh cancels the geometric denominator uniformly at small positive
clock increments, as in Proposition 7.1, equation (7.10). -/
theorem hermite_complementary_geometric_prefactor (C a h E : ℝ)
    (ha : 0 < a) (hh : 0 < h) (hsmall : a * h ≤ 1) (hE : 0 ≤ E) :
    (C^2 * h) * (E / (1 - Real.exp (-(a * h)))) ≤ (2 * C^2 / a) * E := by
  -- Bound the denominator below and cancel the positive mesh width.
  have hd := hermite_complementary_geometric_denominator (a * h)
    (mul_nonneg ha.le hh.le) hsmall
  have hden : 0 < a * h / 2 := by positivity
  calc
    (C^2 * h) * (E / (1 - Real.exp (-(a * h)))) ≤
        (C^2 * h) * (E / (a * h / 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hE hden hd) (by positivity)
    _ = (2 * C^2 / a) * E := by field_simp

/-- The rank estimate (7.8) implies absolute summability of the actual
complementary modes at any positive scaled clock, as used in (7.10) of
Adler–van Moerbeke, Proposition 7.1. -/
theorem hermite_complementary_absolute_summable
    (C : ℝ) (hC : 0 ≤ C) (K n : ℕ) (hn : 1 ≤ n) (hK : K ≤ n)
    (hbound : ∀ k : ℕ, K ≤ k → ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ)^(-(1 : ℝ) / 12))
    (d x y : ℝ) (hd : 0 < d) :
    Summable (fun j : ℕ => |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-(j : ℝ) * d) * hermiteMode (n+j) x * hermiteMode (n+j) y)|) := by
  let q := Real.exp (-d)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  -- Apply the rank bound at both coordinates and compare each rank with one.
  have hb : ∀ j : ℕ, ∀ z : ℝ, |hermiteMode (n+j) z| ≤ C := by
    intro j z
    have hr : (1 : ℝ) ≤ (n+j : ℕ) := by exact_mod_cast (show 1 ≤ n+j by omega)
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hr (show -(1 : ℝ) / 12 ≤ 0 by norm_num)
    have hh := hbound (n+j) (by omega) z
    nlinarith only [hh, hp, hC]
  -- The positive clock gives a summable geometric majorant.
  have hgeom : Summable (fun j : ℕ =>
      (Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) * C * C) * q^j) :=
    (summable_geometric_of_lt_one hq hq1).mul_left _
  apply hgeom.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro j
  have he : Real.exp (-(j : ℝ) * d) = q^j := by
    dsimp [q]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.exp_pos _), he]
  have hs := Real.sqrt_nonneg ((n : ℝ)^(-(1 : ℝ) / 3))
  have hpow : 0 ≤ q^j := pow_nonneg hq _
  have hx := hb j x
  have hy := hb j y
  have hz := mul_le_mul hx hy (abs_nonneg _) hC
  nlinarith only [hz, hs, hpow, mul_nonneg hs hpow]

/-- The complementary tail beyond any cutoff has the geometric majorant in
Adler–van Moerbeke, Proposition 7.1, equation (7.10). -/
theorem hermite_complementary_tail_bound
    (C : ℝ) (hC : 0 ≤ C) (K n L : ℕ) (hn : 1 ≤ n) (hK : K ≤ n)
    (hbound : ∀ k : ℕ, K ≤ k → ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ)^(-(1 : ℝ) / 12))
    (d x y : ℝ) (hd : 0 < d) :
    (∑' j : ℕ, |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-((L + j : ℕ) : ℝ) * d) * hermiteMode (n+(L+j)) x *
        hermiteMode (n+(L+j)) y)|) ≤
      (Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
        (C * (n : ℝ)^(-(1 : ℝ) / 12))^2) *
        (Real.exp (-d)^L / (1 - Real.exp (-d))) := by
  let q := Real.exp (-d)
  let B := C * (n : ℝ)^(-(1 : ℝ) / 12)
  let S := Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3))
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB : 0 ≤ B := mul_nonneg hC (Real.rpow_nonneg hnpos.le _)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  -- Compare the mode ranks n + L + j with n at both coordinates.
  have hb (j : ℕ) (z : ℝ) : |hermiteMode (n+(L+j)) z| ≤ B := by
    apply (hbound _ (by omega) z).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_rpow_of_nonpos hnpos (by exact_mod_cast (show n ≤ n+(L+j) by omega))
      (by norm_num)
  have hg : Summable (fun j : ℕ => (S * B^2 * q^L) * q^j) :=
    (summable_geometric_of_lt_one hq hq1).mul_left _
  have hf : Summable (fun j : ℕ => |S * (Real.exp (-((L+j : ℕ) : ℝ) * d) *
      hermiteMode (n+(L+j)) x * hermiteMode (n+(L+j)) y)|) := by
    simpa only [S, Nat.add_comm] using (summable_nat_add_iff L).2
      (hermite_complementary_absolute_summable C hC K n hn hK hbound d x y hd)
  -- Sum the geometric majorant starting at the exact first omitted index.
  have hle : (∑' j : ℕ, |S * (Real.exp (-((L+j : ℕ) : ℝ) * d) *
      hermiteMode (n+(L+j)) x * hermiteMode (n+(L+j)) y)|) ≤
      ∑' j : ℕ, (S * B^2 * q^L) * q^j := by
    apply Summable.tsum_le_tsum _ hf hg
    intro j
    have he : Real.exp (-((L+j : ℕ) : ℝ) * d) = q^L * q^j := by
      dsimp [q]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hS,
      abs_of_pos (Real.exp_pos _), he]
    have hh := mul_le_mul (hb j x) (hb j y) (abs_nonneg _) hB
    have hp : 0 ≤ S * (q^L * q^j) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hh hp]
  calc
    _ ≤ _ := hle
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
      dsimp [S, B, q]
      ring

/-- A larger positive clock only decreases each absolute complementary term,
as used in Proposition 7.1, equation (7.10). -/
theorem hermite_complementary_tail_clock_mono
    (C : ℝ) (hC : 0 ≤ C) (K n L : ℕ) (hn : 1 ≤ n) (hK : K ≤ n)
    (hbound : ∀ k : ℕ, K ≤ k → ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ)^(-(1 : ℝ) / 12))
    (a d x y : ℝ) (ha : 0 < a) (had : a ≤ d) :
    (∑' j : ℕ, |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-((L + j : ℕ) : ℝ) * d) * hermiteMode (n+(L+j)) x *
        hermiteMode (n+(L+j)) y)|) ≤
    ∑' j : ℕ, |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-((L + j : ℕ) : ℝ) * a) * hermiteMode (n+(L+j)) x *
        hermiteMode (n+(L+j)) y)| := by
  -- Both shifted series are absolutely summable at their positive clocks.
  have hs (b : ℝ) (hb : 0 < b) : Summable (fun j : ℕ =>
      |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
        (Real.exp (-((L + j : ℕ) : ℝ) * b) * hermiteMode (n+(L+j)) x *
          hermiteMode (n+(L+j)) y)|) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff L).2
      (hermite_complementary_absolute_summable C hC K n hn hK hbound b x y hb)
  apply Summable.tsum_le_tsum _ (hs d (lt_of_lt_of_le ha had)) (hs a ha)
  intro j
  -- Compare exponentials before multiplying by the nonnegative absolute factors.
  have he : Real.exp (-((L+j : ℕ) : ℝ) * d) ≤
      Real.exp (-((L+j : ℕ) : ℝ) * a) := by
    apply Real.exp_le_exp.mpr
    have hj : 0 ≤ ((L+j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
  gcongr

/-- The actual complementary tail and its absolute value are integrable for
counting measure, by the rank estimate in Proposition 7.1, (7.8) and (7.10). -/
theorem hermite_complementary_tail_integrable
    (C : ℝ) (hC : 0 ≤ C) (K n L : ℕ) (hn : 1 ≤ n) (hK : K ≤ n)
    (hbound : ∀ k : ℕ, K ≤ k → ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ)^(-(1 : ℝ) / 12))
    (d x y : ℝ) (hd : 0 < d) :
    MeasureTheory.Integrable (fun j : ℕ => Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-((L+j : ℕ) : ℝ) * d) * hermiteMode (n+(L+j)) x *
        hermiteMode (n+(L+j)) y)) MeasureTheory.Measure.count ∧
    MeasureTheory.Integrable (fun j : ℕ => |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-((L+j : ℕ) : ℝ) * d) * hermiteMode (n+(L+j)) x *
        hermiteMode (n+(L+j)) y)|) MeasureTheory.Measure.count := by
  -- Shift the absolutely summable series to its first omitted index.
  have hs : Summable (fun j : ℕ => |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-((L+j : ℕ) : ℝ) * d) * hermiteMode (n+(L+j)) x *
        hermiteMode (n+(L+j)) y)|) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff L).2
      (hermite_complementary_absolute_summable C hC K n hn hK hbound d x y hd)
  -- Counting-measure integrability is summability of the norm.
  constructor <;> apply MeasureTheory.integrable_count_iff.mpr <;>
    simpa only [Real.norm_eq_abs, abs_abs] using hs

/-- At the logarithmic cutoff the rank-geometric bound is a fixed multiple of
the decaying power of the rank, as in Proposition 7.1, equation (7.10). -/
theorem hermite_complementary_log_cutoff_bound
    (C : ℝ) (hC : 0 ≤ C) (K n : ℕ) (hn : 1 ≤ n) (hK : K ≤ n)
    (hbound : ∀ k : ℕ, K ≤ k → ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ)^(-(1 : ℝ) / 12))
    (a M x y : ℝ) (ha : 0 < a)
    (hsmall : a * (n : ℝ)^(-(1 : ℝ) / 3) ≤ 1) :
    (∑' j : ℕ, |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
      (Real.exp (-((⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j : ℕ) : ℝ) *
          (a * (n : ℝ)^(-(1 : ℝ) / 3))) *
        hermiteMode (n + (⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j)) x *
        hermiteMode (n + (⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j)) y)|) ≤
      (2 * C^2 / a) * (n : ℝ)^(-a * M) := by
  let h := (n : ℝ)^(-(1 : ℝ) / 3)
  let L := ⌊M * Real.log n / h⌋₊ + 1
  have hnpos : 0 < n := by omega
  have hh : 0 < h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnpos) _
  have hb := hermite_complementary_tail_bound C hC K n L hn hK hbound (a * h) x y
    (mul_pos ha hh)
  -- Rewrite the geometric numerator as the exponential at the omitted index.
  have he : Real.exp (-(a * h))^L = Real.exp (-a * ((L : ℝ) * h)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [hermite_complementary_rank_mesh_factor C n hnpos, he] at hb
  have hp := hermite_complementary_geometric_prefactor C a h
    (Real.exp (-a * ((L : ℝ) * h))) ha hh hsmall (Real.exp_pos _).le
  have hc := hermite_complementary_log_cutoff_exp a M ha.le n hnpos
  have hcoef : 0 ≤ 2 * C^2 / a := by positivity
  exact hb.trans (hp.trans (mul_le_mul_of_nonneg_left hc hcoef))

/-- With positive cutoff parameter, the fixed-rate logarithmic tail tends to
zero in Proposition 7.1, equation (7.10), uniformly in the spatial points. -/
theorem hermite_complementary_log_cutoff_limit
    (C : ℝ) (hC : 0 ≤ C) (K : ℕ)
    (hbound : ∀ k : ℕ, K ≤ k → ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ)^(-(1 : ℝ) / 12))
    (a M : ℝ) (ha : 0 < a) (hM : 0 < M) (x y : ℕ → ℝ) :
    Tendsto (fun n : ℕ =>
      ∑' j : ℕ, |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
        (Real.exp (-((⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j : ℕ) : ℝ) *
            (a * (n : ℝ)^(-(1 : ℝ) / 3))) *
          hermiteMode (n + (⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j)) (x n) *
          hermiteMode (n + (⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j)) (y n))|)
      atTop (𝓝 0) := by
  -- The power-law bound vanishes because the cutoff and rate are positive.
  have hp : Tendsto (fun n : ℕ => (2 * C^2 / a) * (n : ℝ)^(-a * M))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (mul_pos ha hM)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, neg_mul, Function.comp_def] using tendsto_const_nhds.mul ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
  · exact Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _
  · filter_upwards [eventually_ge_atTop (max 1 K),
      hermite_complementary_clock_increment_eventually a] with n hn hs
    exact hermite_complementary_log_cutoff_bound C hC K n
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) hbound a M (x n) (y n) ha hs

/-- The logarithmic complementary tail vanishes for every clock sequence
eventually bounded below by a positive constant, as in Proposition 7.1, (7.10). -/
theorem hermite_complementary_log_cutoff_varying_clock_limit
    (C : ℝ) (hC : 0 ≤ C) (K : ℕ)
    (hbound : ∀ k : ℕ, K ≤ k → ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ)^(-(1 : ℝ) / 12))
    (a M : ℝ) (ha : 0 < a) (hM : 0 < M) (x y d : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, a ≤ d n) :
    Tendsto (fun n : ℕ =>
      ∑' j : ℕ, |Real.sqrt ((n : ℝ)^(-(1 : ℝ) / 3)) *
        (Real.exp (-((⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j : ℕ) : ℝ) *
            (d n * (n : ℝ)^(-(1 : ℝ) / 3))) *
          hermiteMode (n + (⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j)) (x n) *
          hermiteMode (n + (⌊M * Real.log n / (n : ℝ)^(-(1 : ℝ) / 3)⌋₊ + 1 + j)) (y n))|)
      atTop (𝓝 0) := by
  -- Squeeze the actual clock tail between zero and the fixed-rate tail.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hermite_complementary_log_cutoff_limit C hC K hbound a M ha hM x y) ?_ ?_
  · exact Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _
  · filter_upwards [eventually_ge_atTop (max 1 K), hd] with n hn hdn
    have hnpos : 0 < n := by omega
    have hh : 0 < (n : ℝ)^(-(1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnpos) _
    exact hermite_complementary_tail_clock_mono C hC K n _
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) hbound
      (a * (n : ℝ)^(-(1 : ℝ) / 3)) (d n * (n : ℝ)^(-(1 : ℝ) / 3))
      (x n) (y n) (mul_pos ha hh) (mul_le_mul_of_nonneg_right hdn hh.le)

end PathLaws
