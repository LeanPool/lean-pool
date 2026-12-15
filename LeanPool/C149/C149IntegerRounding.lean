/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
The discrete part of the scalar quantization estimate in C149, equation
`eq:quantization`. This module is independent of the allocation model. Its local
Taylor inequality is an explicit premise, to be supplied by the contact analysis.
-/

@[expose] public section

namespace C149IntegerRounding

/-- The literal metric distance to the embedded integer lattice. -/
noncomputable def distanceZ (x : ℝ) : ℝ :=
  Metric.infDist x (Set.range (fun z : ℤ => (z : ℝ)))

/-- The metric distance to all integers is the minimum of the two adjacent
integer distances, including exact integers and ties. -/
theorem distanceZ_eq_min_abs_floor_ceil (x : ℝ) :
    distanceZ x = min |x - (⌊x⌋ : ℝ)| |x - (⌈x⌉ : ℝ)| := by
  apply le_antisymm
  · apply le_min
    · exact Metric.infDist_le_dist_of_mem ⟨⌊x⌋, rfl⟩
    · exact Metric.infDist_le_dist_of_mem ⟨⌈x⌉, rfl⟩
  · apply (Metric.le_infDist (Set.range_nonempty _)).2
    rintro y ⟨z, rfl⟩
    change min |x - (⌊x⌋ : ℝ)| |x - (⌈x⌉ : ℝ)| ≤ |x - (z : ℝ)|
    refine le_trans ?_ (round_le x z)
    unfold round
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Squared distance identity, with the same literal metric distance. -/
theorem distanceZ_sq_eq_min_sq (x : ℝ) :
    distanceZ x ^ 2 = min ((x - (⌊x⌋ : ℝ)) ^ 2) ((x - (⌈x⌉ : ℝ)) ^ 2) := by
  rw [distanceZ_eq_min_abs_floor_ceil]
  rcases le_total |x - (⌊x⌋ : ℝ)| |x - (⌈x⌉ : ℝ)| with h | h
  · rw [min_eq_left h, min_eq_left]
    · exact sq_abs _
    · nlinarith [abs_nonneg (x - (⌊x⌋ : ℝ)), abs_nonneg (x - (⌈x⌉ : ℝ)),
        sq_abs (x - (⌊x⌋ : ℝ)), sq_abs (x - (⌈x⌉ : ℝ))]
  · rw [min_eq_right h, min_eq_right]
    · exact sq_abs _
    · nlinarith [abs_nonneg (x - (⌊x⌋ : ℝ)), abs_nonneg (x - (⌈x⌉ : ℝ)),
        sq_abs (x - (⌊x⌋ : ℝ)), sq_abs (x - (⌈x⌉ : ℝ))]

/-- Taking the better of two values preserves a common error bound around the
minimum of their quadratic deficits. This permits either neighbor to win a tie. -/
theorem max_deficit_error_bound {fa fb E qa qb ε : ℝ}
    (ha : |fa - E + qa| ≤ ε) (hb : |fb - E + qb| ≤ ε) :
    |E - max fa fb - min qa qb| ≤ ε := by
  have ha' : |(E - fa) - qa| ≤ ε := by
    simpa only [show E - fa - qa = -(fa - E + qa) by ring, abs_neg] using ha
  have hb' : |(E - fb) - qb| ≤ ε := by
    simpa only [show E - fb - qb = -(fb - E + qb) by ring, abs_neg] using hb
  have h := (abs_min_sub_min_le_max (E - fa) (E - fb) qa qb).trans (max_le ha' hb')
  simpa only [min_sub_sub_left] using h

/-- The floor and ceiling grid points are within one mesh width of the contact. -/
theorem floor_ceil_grid_error {n θ : ℝ} (hn : 0 < n) :
    |(⌊n * θ⌋ : ℝ) / n - θ| < 1 / n ∧
    |(⌈n * θ⌉ : ℝ) / n - θ| < 1 / n := by
  constructor
  · have hid : (⌊n * θ⌋ : ℝ) / n - θ = ((⌊n * θ⌋ : ℝ) - n * θ) / n := by
      field_simp
    rw [hid, abs_div, abs_of_pos hn, div_lt_div_iff_of_pos_right hn,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.sub_one_lt_floor (n * θ)]
  · have hid : (⌈n * θ⌉ : ℝ) / n - θ = ((⌈n * θ⌉ : ℝ) - n * θ) / n := by
      field_simp
    rw [hid, abs_div, abs_of_pos hn, div_lt_div_iff_of_pos_right hn,
      abs_of_nonneg (sub_nonneg.mpr (Int.le_ceil _))]
    linarith [Int.ceil_lt_add_one (n * θ)]

/-- Exact normalization of the two grid quadratic deficits. -/
theorem min_grid_quadratic_eq {n θ Q : ℝ} (hn : 0 < n) (hQ : 0 ≤ Q) :
    min (Q * ((⌊n * θ⌋ : ℝ) / n - θ) ^ 2)
      (Q * ((⌈n * θ⌉ : ℝ) / n - θ) ^ 2) =
      Q * distanceZ (n * θ) ^ 2 / n ^ 2 := by
  have hf : (⌊n * θ⌋ : ℝ) / n - θ = -(n * θ - (⌊n * θ⌋ : ℝ)) / n := by
    field_simp
    ring
  have hc : (⌈n * θ⌉ : ℝ) / n - θ = -(n * θ - (⌈n * θ⌉ : ℝ)) / n := by
    field_simp
    ring
  rw [← mul_min_of_nonneg _ _ hQ, hf, hc, div_pow, div_pow, neg_sq, neg_sq,
    min_div_div_right (sq_nonneg n), ← distanceZ_sq_eq_min_sq]
  ring

/-- A local cubic Taylor bound implies the sharp same-constant cubic mesh
remainder. No claim about which adjacent point is the maximizer is needed. -/
theorem rounding_error_bound {f : ℝ → ℝ} {E Q C θ δ n : ℝ}
    (hn : 0 < n) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hmesh : 1 / n < δ)
    (hlocal : ∀ u : ℝ, |u - θ| < δ →
      |f u - E + Q * (u - θ) ^ 2| ≤ C * |u - θ| ^ 3) :
    |E - max (f ((⌊n * θ⌋ : ℝ) / n)) (f ((⌈n * θ⌉ : ℝ) / n)) -
      Q * distanceZ (n * θ) ^ 2 / n ^ 2| ≤ C / n ^ 3 := by
  obtain ⟨hf, hc⟩ := floor_ceil_grid_error (θ := θ) hn
  have hb (u : ℝ) (hu : |u - θ| < 1 / n) :
      |f u - E + Q * (u - θ) ^ 2| ≤ C / n ^ 3 := by
    calc
      _ ≤ C * |u - θ| ^ 3 := hlocal u (hu.trans hmesh)
      _ ≤ C * (1 / n) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hu.le 3) hC
      _ = C / n ^ 3 := by ring
  have h := max_deficit_error_bound (hb _ hf) (hb _ hc)
  rwa [min_grid_quadratic_eq hn hQ] at h

open Filter Asymptotics
open scoped Topology

/-- The explicit bound holds for all sufficiently large natural grid sizes. -/
theorem eventually_rounding_error_bound {f : ℝ → ℝ} {E Q C θ δ : ℝ}
    (hδ : 0 < δ) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hlocal : ∀ u : ℝ, |u - θ| < δ →
      |f u - E + Q * (u - θ) ^ 2| ≤ C * |u - θ| ^ 3) :
    ∀ᶠ N : ℕ in atTop,
      |E - max (f ((⌊(N : ℝ) * θ⌋ : ℝ) / N))
        (f ((⌈(N : ℝ) * θ⌉ : ℝ) / N)) -
        Q * distanceZ ((N : ℝ) * θ) ^ 2 / (N : ℝ) ^ 2| ≤ C / (N : ℝ) ^ 3 := by
  have hm : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < δ :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  filter_upwards [hm, eventually_ge_atTop 1] with N hm hN
  exact rounding_error_bound (by exact_mod_cast (show 0 < N by omega)) hQ hC hm hlocal

/-- The scalar remainder is `O(N⁻³)` at natural-number infinity. -/
theorem rounding_error_isBigO {f : ℝ → ℝ} {E Q C θ δ : ℝ}
    (hδ : 0 < δ) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hlocal : ∀ u : ℝ, |u - θ| < δ →
      |f u - E + Q * (u - θ) ^ 2| ≤ C * |u - θ| ^ 3) :
    (fun N : ℕ => E - max (f ((⌊(N : ℝ) * θ⌋ : ℝ) / N))
      (f ((⌈(N : ℝ) * θ⌉ : ℝ) / N)) -
      Q * distanceZ ((N : ℝ) * θ) ^ 2 / (N : ℝ) ^ 2) =O[atTop]
      (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ 3) := by
  apply Asymptotics.isBigO_iff.2
  refine ⟨C, ?_⟩
  filter_upwards [eventually_rounding_error_bound hδ hQ hC hlocal] with N hN
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (1 : ℝ) / (N : ℝ) ^ 3), mul_one_div] using hN

/-- Ordinary nonnegativity of distance to the integer lattice. -/
theorem distanceZ_nonneg (x : ℝ) : 0 ≤ distanceZ x := Metric.infDist_nonneg

/-- Universal nearest-integer bound, for the literal metric distance. -/
theorem distanceZ_le_half (x : ℝ) : distanceZ x ≤ 1 / 2 := by
  calc
    _ ≤ |x - (round x : ℝ)| :=
      Metric.infDist_le_dist_of_mem (s := Set.range (fun z : ℤ => (z : ℝ))) ⟨round x, rfl⟩
    _ ≤ 1 / 2 := abs_sub_round x

/-- For positive mesh size, the quadratic lattice term is at most Q/n².
The looser constant one is sufficient to discard any fixed lower branch. -/
theorem lattice_quadratic_le {n Q x : ℝ} (_hn : 0 < n) (hQ : 0 ≤ Q) :
    Q * distanceZ x ^ 2 / n ^ 2 ≤ Q / n ^ 2 := by
  have hd : distanceZ x ^ 2 ≤ 1 := by
    nlinarith [distanceZ_nonneg x, distanceZ_le_half x]
  exact div_le_div_of_nonneg_right
    (by nlinarith) (sq_nonneg n)

/-- The floor and ceiling counts are feasible in the integer interval 1..N
once the contact is at least one mesh width from zero. -/
theorem floor_ceil_indices_in_range {N : ℕ} {θ : ℝ}
    (hθ : θ < 1) (hleft : 1 ≤ (N : ℝ) * θ) :
    1 ≤ ⌊(N : ℝ) * θ⌋ ∧ ⌊(N : ℝ) * θ⌋ ≤ (N : ℤ) ∧
    1 ≤ ⌈(N : ℝ) * θ⌉ ∧ ⌈(N : ℝ) * θ⌉ ≤ (N : ℤ) := by
  have hf : (1 : ℤ) ≤ ⌊(N : ℝ) * θ⌋ := Int.le_floor.mpr (by simpa using hleft)
  have hfc := Int.floor_le_ceil ((N : ℝ) * θ)
  have hc : ⌈(N : ℝ) * θ⌉ ≤ (N : ℤ) := by
    apply Int.ceil_le.mpr
    simpa only [Int.cast_natCast] using mul_le_of_le_one_right (Nat.cast_nonneg N) hθ.le
  exact ⟨hf, hfc.trans hc, hf.trans hfc, hc⟩

/-- Feasibility of both adjacent counts for all sufficiently large N. -/
theorem eventually_floor_ceil_indices_in_range {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ ⌊(N : ℝ) * θ⌋ ∧ ⌊(N : ℝ) * θ⌋ ≤ (N : ℤ) ∧
      1 ≤ ⌈(N : ℝ) * θ⌉ ∧ ⌈(N : ℝ) * θ⌉ ≤ (N : ℤ) := by
  have hm : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < θ :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hθ0)
  filter_upwards [hm, eventually_ge_atTop 1] with N hm hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply floor_ceil_indices_in_range hθ1
  simpa only [mul_comm] using ((div_lt_iff₀ hn).mp hm).le

/-- A fixed strictly lower product branch is eventually inactive. Thus adding
that candidate leaves the same cubic constant C and the same lattice term. -/
theorem eventually_rounding_error_bound_with_product
    {f : ℝ → ℝ} {E Q C θ δ P : ℝ}
    (hδ : 0 < δ) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hP : P < E)
    (hlocal : ∀ u : ℝ, |u - θ| < δ →
      |f u - E + Q * (u - θ) ^ 2| ≤ C * |u - θ| ^ 3) :
    ∀ᶠ N : ℕ in atTop,
      |E - max P (max (f ((⌊(N : ℝ) * θ⌋ : ℝ) / N))
        (f ((⌈(N : ℝ) * θ⌉ : ℝ) / N))) -
        Q * distanceZ ((N : ℝ) * θ) ^ 2 / (N : ℝ) ^ 2| ≤ C / (N : ℝ) ^ 3 := by
  have ht := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun N : ℕ => Q / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 3)
      atTop (𝓝 0) := by
    convert ((ht.pow 2).const_mul Q).add ((ht.pow 3).const_mul C) using 1 <;>
      simp [div_eq_mul_inv]
  have hsmall : ∀ᶠ N : ℕ in atTop,
      Q / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 3 < E - P :=
    hlim.eventually (gt_mem_nhds (sub_pos.mpr hP))
  filter_upwards [eventually_rounding_error_bound hδ hQ hC hlocal, hsmall,
    eventually_ge_atTop 1] with N herror hsmall hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq := lattice_quadratic_le (x := (N : ℝ) * θ) hn hQ
  have hP' : P ≤ max (f ((⌊(N : ℝ) * θ⌋ : ℝ) / N))
      (f ((⌈(N : ℝ) * θ⌉ : ℝ) / N)) := by
    have hupper := (abs_le.mp herror).2
    linarith
  rwa [max_eq_right hP']

/-- Big-O form with the fixed lower product candidate included. -/
theorem rounding_error_with_product_isBigO
    {f : ℝ → ℝ} {E Q C θ δ P : ℝ}
    (hδ : 0 < δ) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hP : P < E)
    (hlocal : ∀ u : ℝ, |u - θ| < δ →
      |f u - E + Q * (u - θ) ^ 2| ≤ C * |u - θ| ^ 3) :
    (fun N : ℕ => E - max P (max (f ((⌊(N : ℝ) * θ⌋ : ℝ) / N))
      (f ((⌈(N : ℝ) * θ⌉ : ℝ) / N))) -
      Q * distanceZ ((N : ℝ) * θ) ^ 2 / (N : ℝ) ^ 2) =O[atTop]
      (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ 3) := by
  apply Asymptotics.isBigO_iff.2
  refine ⟨C, ?_⟩
  filter_upwards [eventually_rounding_error_bound_with_product hδ hQ hC hP hlocal] with N hN
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (1 : ℝ) / (N : ℝ) ^ 3), mul_one_div] using hN

/-- The conversion from a shared local cubic bound to a mesh remainder is
uniform in every parameter, with exactly the same C and a single mesh cutoff.
A compact-parameter application must establish the shared δ and C separately. -/
theorem eventually_uniform_rounding_error_bound {A : Type*}
    {f : A → ℝ → ℝ} {E Q θ : A → ℝ} {C δ : ℝ}
    (hδ : 0 < δ) (hQ : ∀ a, 0 ≤ Q a) (hC : 0 ≤ C)
    (hlocal : ∀ a u, |u - θ a| < δ →
      |f a u - E a + Q a * (u - θ a) ^ 2| ≤ C * |u - θ a| ^ 3) :
    ∀ᶠ N : ℕ in atTop, ∀ a,
      |E a - max (f a ((⌊(N : ℝ) * θ a⌋ : ℝ) / N))
        (f a ((⌈(N : ℝ) * θ a⌉ : ℝ) / N)) -
        Q a * distanceZ ((N : ℝ) * θ a) ^ 2 / (N : ℝ) ^ 2| ≤ C / (N : ℝ) ^ 3 := by
  have hm : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < δ :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  filter_upwards [hm, eventually_ge_atTop 1] with N hm hN a
  exact rounding_error_bound (by exact_mod_cast (show 0 < N by omega))
    (hQ a) hC hm (hlocal a)

/-- Uniform feasibility when all contacts stay a fixed positive distance from
both endpoints of the allocation interval. -/
theorem eventually_uniform_floor_ceil_indices_in_range {A : Type*}
    {θ : A → ℝ} {η : ℝ} (hη : 0 < η)
    (hlow : ∀ a, η ≤ θ a) (hhigh : ∀ a, θ a ≤ 1 - η) :
    ∀ᶠ N : ℕ in atTop, ∀ a,
      1 ≤ ⌊(N : ℝ) * θ a⌋ ∧ ⌊(N : ℝ) * θ a⌋ ≤ (N : ℤ) ∧
      1 ≤ ⌈(N : ℝ) * θ a⌉ ∧ ⌈(N : ℝ) * θ a⌉ ≤ (N : ℤ) := by
  have hm : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < η :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hη)
  filter_upwards [hm, eventually_ge_atTop 1] with N hm hN a
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply floor_ceil_indices_in_range (by linarith [hhigh a])
  have hlt : 1 / (N : ℝ) < θ a := hm.trans_le (hlow a)
  simpa only [mul_comm] using ((div_lt_iff₀ hn).mp hlt).le

/-- Uniform product-branch version. Besides a shared Taylor neighborhood and
cubic constant, it requires a uniform positive product gap and a common upper
bound on Q. These are precisely the extra compactness inputs used here. -/
theorem eventually_uniform_rounding_error_bound_with_product {A : Type*}
    {f : A → ℝ → ℝ} {E Q θ P : A → ℝ} {C δ η K : ℝ}
    (hδ : 0 < δ) (hQ : ∀ a, 0 ≤ Q a) (hC : 0 ≤ C) (hη : 0 < η)
    (hgap : ∀ a, η ≤ E a - P a) (hK : ∀ a, Q a ≤ K)
    (hlocal : ∀ a u, |u - θ a| < δ →
      |f a u - E a + Q a * (u - θ a) ^ 2| ≤ C * |u - θ a| ^ 3) :
    ∀ᶠ N : ℕ in atTop, ∀ a,
      |E a - max (P a) (max (f a ((⌊(N : ℝ) * θ a⌋ : ℝ) / N))
        (f a ((⌈(N : ℝ) * θ a⌉ : ℝ) / N))) -
        Q a * distanceZ ((N : ℝ) * θ a) ^ 2 / (N : ℝ) ^ 2| ≤ C / (N : ℝ) ^ 3 := by
  have ht := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun N : ℕ => K / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 3)
      atTop (𝓝 0) := by
    convert ((ht.pow 2).const_mul K).add ((ht.pow 3).const_mul C) using 1 <;>
      simp [div_eq_mul_inv]
  have hsmall : ∀ᶠ N : ℕ in atTop,
      K / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 3 < η := hlim.eventually (gt_mem_nhds hη)
  filter_upwards [eventually_uniform_rounding_error_bound hδ hQ hC hlocal, hsmall,
    eventually_ge_atTop 1] with N herror hsmall hN a
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq := (lattice_quadratic_le (x := (N : ℝ) * θ a) hn (hQ a)).trans
    (div_le_div_of_nonneg_right (hK a) (sq_nonneg (N : ℝ)))
  have hP' : P a ≤ max (f a ((⌊(N : ℝ) * θ a⌋ : ℝ) / N))
      (f a ((⌈(N : ℝ) * θ a⌉ : ℝ) / N)) := by
    have hupper := (abs_le.mp (herror a)).2
    linarith [hgap a]
  rw [max_eq_right hP']
  exact herror a





end C149IntegerRounding
