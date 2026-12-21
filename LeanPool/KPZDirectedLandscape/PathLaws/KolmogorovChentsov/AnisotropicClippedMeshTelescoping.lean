/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicClippedMesh
import Mathlib.Tactic
/-! Physical edges for the clipped-grid chaining in DOV `L:levy-est`. -/
@[expose] public section
namespace PathLaws
/-- A unit coordinate step whose endpoints lie in the rectangle determines a
legal positive edge. This is the edge-family bridge for the coordinate path
`clipped_signed_origin_coordinate_path` in DOV `L:levy-est`. -/
theorem clipped_coordinate_step_positive_edge (B z : Fin 4 → ℕ) (j : Fin 4) (a : ℕ)
    (hupper : ∀ l, anisotropicReplaceCoordinate z j (a + 1) l ≤ B l)
    (hlower : ∀ l, anisotropicReplaceCoordinate z j a l ≤ B l) :
    ∃ v : AnisotropicGridVertex B,
      (∀ l, (v l : ℕ) = anisotropicReplaceCoordinate z j a l) ∧
      (j, v) ∈ anisotropicPositiveEdgeFamily B := by
  let v : AnisotropicGridVertex B := fun l =>
    ⟨anisotropicReplaceCoordinate z j a l, Nat.lt_succ_of_le (hlower l)⟩
  refine ⟨v, fun _ => rfl, ?_⟩
  simp only [anisotropicPositiveEdgeFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := hupper j
  simp only [anisotropicReplaceCoordinate, ite_true] at h
  simp only [v, anisotropicReplaceCoordinate, ite_true]
  omega
private theorem physical_step_bound (B z : Fin 4 → ℕ) (j : Fin 4) (a : ℕ)
    (o h : Fin 4 → ℝ) (depth : Fin 4 → ℕ) (F : (Fin 4 → ℝ) → ℝ) (W : ℝ)
    (hu : ∀ l, anisotropicReplaceCoordinate z j (a + 1) l ≤ B l)
    (hl : ∀ l, anisotropicReplaceCoordinate z j a l ≤ B l)
    (hb : ∀ v : AnisotropicGridVertex B, (j, v) ∈ anisotropicPositiveEdgeFamily B →
      |F (fun l => o l + h l *
        (anisotropicReplaceCoordinate (fun t => (v t : ℕ)) j ((v j : ℕ) + 1) l : ℝ) /
          2 ^ depth l) - F (fun l => o l + h l * (v l : ℕ) / 2 ^ depth l)| ≤ W) :
    |F (fun l => o l + h l * (anisotropicReplaceCoordinate z j (a + 1) l : ℝ) /
      2 ^ depth l) - F (fun l => o l + h l * (anisotropicReplaceCoordinate z j a l : ℝ) /
      2 ^ depth l)| ≤ W := by
  -- Package the lower endpoint as a legal edge-family vertex.
  obtain ⟨v, hv, he⟩ := clipped_coordinate_step_positive_edge B z j a hu hl
  have hvj : (v j : ℕ) = a := by simpa [anisotropicReplaceCoordinate] using hv j
  have hhigh : anisotropicReplaceCoordinate (fun t => (v t : ℕ)) j ((v j : ℕ) + 1) =
      anisotropicReplaceCoordinate z j (a + 1) := by
    funext l
    by_cases hlj : l = j
    · subst l
      simp [anisotropicReplaceCoordinate, hvj]
    · simp [anisotropicReplaceCoordinate, hlj, hv l]
  have hb' := hb v he
  rw [hhigh] at hb'
  simpa only [hv] using hb'

/-- The signed-origin floor projection is at most one subdivision mesh below
its point. This is the physical projection estimate used with
`signed_origin_floor_bounds` in DOV `L:levy-est`. -/
theorem clipped_floor_projection_bounds (o x h : ℝ) (N : ℕ) (hh : 0 < h) :
    x - h / 2 ^ N < o + h * (⌊((2 : ℝ) ^ N / h) * (x - o)⌋ : ℝ) / 2 ^ N ∧
    o + h * (⌊((2 : ℝ) ^ N / h) * (x - o)⌋ : ℝ) / 2 ^ N ≤ x := by
  have ht := anisotropicProjection_bounds (0 : Fin 4) 0 N ((x - o) / h)
  simp only [anisotropicProjection, anisotropicFloor, anisotropicScale,
    anisotropicExponent, ite_true, Nat.cast_pow, Nat.cast_ofNat] at ht
  have heq : (2 : ℝ) ^ N * ((x - o) / h) = ((2 : ℝ) ^ N / h) * (x - o) := by ring
  rw [heq] at ht
  constructor
  · have hm := mul_lt_mul_of_pos_left ht.1 hh
    have hi : h * ((2 : ℝ) ^ N)⁻¹ = h / 2 ^ N := by ring
    rw [mul_sub, hi] at hm
    have hx : h * ((x - o) / h) = x - o := by field_simp
    rw [hx, ← mul_div_assoc] at hm
    linarith
  · have hm := mul_le_mul_of_nonneg_left ht.2 hh.le
    have hx : h * ((x - o) / h) = x - o := by field_simp
    rw [hx, ← mul_div_assoc] at hm
    linarith

/-- Signed-origin clipped floor projections converge to the original point
when the subdivision rate is positive. This is the limiting projection step
for `clipped_signed_origin_coordinate_path` in DOV `L:levy-est`. -/
theorem clipped_floor_projection_tendsto (o x h : ℝ) (offset rate : ℕ)
    (hh : 0 < h) (hrate : 0 < rate) :
    Filter.Tendsto (fun n : ℕ =>
      o + h * (⌊((2 : ℝ) ^ clippedSubdivisionExponent offset rate n / h) * (x - o)⌋ : ℝ) /
        2 ^ clippedSubdivisionExponent offset rate n) Filter.atTop (nhds x) := by
  -- Positive rates make the clipped depth tend to infinity.
  have hdepth : Filter.Tendsto (clippedSubdivisionExponent offset rate) Filter.atTop Filter.atTop
    := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop (b + offset)] with n hn
    simp only [clippedSubdivisionExponent]
    have hr : n ≤ rate * n := by nlinarith
    omega
  -- The physical mesh tends to zero by geometric decay.
  have hmesh : Filter.Tendsto
      (fun n : ℕ => h / 2 ^ clippedSubdivisionExponent offset rate n)
      Filter.atTop (nhds 0) := by
    have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp hdepth
    simpa only [Function.comp_def, one_div, one_mul, inv_pow, div_eq_mul_inv, mul_zero] using
      hg.const_mul h
  have hbelow : Filter.Tendsto (fun n : ℕ => x - h /
      2 ^ clippedSubdivisionExponent offset rate n) Filter.atTop (nhds x) := by
    simpa using tendsto_const_nhds.sub hmesh
  -- Squeeze the projection between the point and one mesh below it.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hbelow tendsto_const_nhds
  · intro n
    exact (clipped_floor_projection_bounds o x h _ hh).1.le
  · intro n
    exact (clipped_floor_projection_bounds o x h _ hh).2

/-- A geometric tail with logarithmic exponent at most one is bounded by a
universal geometric-linear sum times its initial scale. The summability and
bound supply the series step of DOV `L:levy-est`. -/
theorem clipped_geometric_log_tail (r β : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (n : ℕ) :
    Summable (fun k : ℕ => r ^ (n + k) * ((n + k : ℕ) + 1 : ℝ) ^ β) ∧
    (∑' k : ℕ, r ^ (n + k) * ((n + k : ℕ) + 1 : ℝ) ^ β) ≤
      r ^ n * ((n : ℝ) + 1) ^ β * (∑' k : ℕ, ((k : ℝ) + 1) * r ^ k) := by
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hrnorm
    have h₂ := summable_geometric_of_norm_lt_one hrnorm
    simpa only [pow_one, add_mul, one_mul] using h₁.add h₂
  have hmajor (k : ℕ) : r ^ (n + k) * ((n + k : ℕ) + 1 : ℝ) ^ β ≤
      (r ^ n * ((n : ℝ) + 1) ^ β) * (((k : ℝ) + 1) * r ^ k) := by
    have hbase : ((n + k : ℕ) + 1 : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (show (0 : ℝ) ≤ k by positivity)]
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((n + k : ℕ) + 1 : ℝ)) hbase hβ0
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at hp
    have hk : ((k : ℝ) + 1) ^ β ≤ (k : ℝ) + 1 :=
      Real.rpow_le_self_of_one_le (by have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) hβ1
    have hn : 0 ≤ ((n : ℝ) + 1) ^ β := Real.rpow_nonneg (by positivity) _
    have hpow : ((n + k : ℕ) + 1 : ℝ) ^ β ≤ ((n : ℝ) + 1) ^ β * ((k : ℝ) + 1) :=
      hp.trans (mul_le_mul_of_nonneg_left hk hn)
    rw [pow_add]
    calc
      _ ≤ (r ^ n * r ^ k) * (((n : ℝ) + 1) ^ β * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _))
      _ = _ := by ring
  have hmajor_sum : Summable (fun k : ℕ =>
      (r ^ n * ((n : ℝ) + 1) ^ β) * (((k : ℝ) + 1) * r ^ k)) :=
    hsum.mul_left _
  have htarget : Summable (fun k : ℕ => r ^ (n + k) * ((n + k : ℕ) + 1 : ℝ) ^ β) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg hr0 _) (Real.rpow_nonneg (by
      positivity) _))
      hmajor hmajor_sum
  refine ⟨htarget, ?_⟩
  calc
    _ ≤ ∑' k : ℕ, (r ^ n * ((n : ℝ) + 1) ^ β) * (((k : ℝ) + 1) * r ^ k) :=
      Summable.tsum_le_tsum hmajor htarget hmajor_sum
    _ = _ := hsum.tsum_mul_left _

/-- The extra dyadic decay in a transverse coordinate absorbs a change of
logarithmic exponent between zero and one. This is the transverse series
comparison for DOV `L:levy-est`. -/
theorem clipped_transverse_log_weight (α β : ℝ) (hα : 0 ≤ α) (hβ : β ≤ 1) (n : ℕ) :
    (1 / 4 : ℝ) ^ n * ((n : ℝ) + 1) ^ β ≤
      (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ α := by
  have htwo : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    have hnat : n + 1 ≤ 2 ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        omega
    exact_mod_cast hnat
  have hn : 1 ≤ ((n : ℝ) + 1) ^ α :=
    Real.one_le_rpow (by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hα
  have hb : ((n : ℝ) + 1) ^ β ≤ (n : ℝ) + 1 :=
    Real.rpow_le_self_of_one_le (by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hβ
  have hs : (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ≤ 1 := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ n * 2 ^ n := mul_le_mul_of_nonneg_left htwo (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hquarter : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  rw [hquarter]
  calc
    _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hhalf hhalf)]
    _ ≤ (1 / 2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hs hhalf
    _ ≤ _ := mul_le_mul_of_nonneg_left hn hhalf

/-- Replacing the four coordinates in order stays in the rectangle and leaves
identical coordinates unchanged. This is the physical coordinate path for
`anisotropic_coordinate_path` in DOV `L:levy-est`. -/
theorem clipped_box_coordinate_path (a b x y : Fin 4 → ℝ)
    (hx : ∀ j, a j ≤ x j ∧ x j ≤ b j)
    (hy : ∀ j, a j ≤ y j ∧ y j ≤ b j) :
    ∃ z : Fin 5 → Fin 4 → ℝ,
      z 0 = x ∧ z 4 = y ∧
      (∀ t j, a j ≤ z t j ∧ z t j ≤ b j) ∧
      (∀ i : Fin 4, z ⟨i.val, by omega⟩ i = x i ∧ z ⟨i.val + 1, by omega⟩ i = y i) ∧
      (∀ i : Fin 4, ∀ j, j ≠ i → z ⟨i.val + 1, by omega⟩ j = z ⟨i.val, by omega⟩ j) ∧
      (∀ i : Fin 4, x i = y i → z ⟨i.val + 1, by omega⟩ = z ⟨i.val, by omega⟩) := by
  let z : Fin 5 → Fin 4 → ℝ := fun t j => if j.val < t.val then y j else x j
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    simp [z]
  · funext j
    simp [z, j.isLt]
  · intro t j
    dsimp only [z]
    split
    · exact hy j
    · exact hx j
  · intro i
    simp [z]
  · intro i j hji
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    dsimp only [z]
    have heq : (j.val < i.val + 1) = (j.val < i.val) := by
      apply propext
      omega
    simp only [heq]
  · intro i hi
    funext j
    by_cases hji : j = i
    · subst j
      simp [z, hi]
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      dsimp only [z]
      have heq : (j.val < i.val + 1) = (j.val < i.val) := by
        apply propext
        omega
      simp only [heq]

/-- Physical natural-numerator floor projections converge coordinatewise and a
continuous field converges along them. The floor nonnegativity comes from
`signed_origin_floor_bounds` in the clipped-grid argument for DOV
`L:levy-est`. -/
theorem clipped_floor_field_tendsto (o x h : Fin 4 → ℝ)
    (L offset rate : Fin 4 → ℕ) (F : (Fin 4 → ℝ) → ℝ)
    (hh : ∀ j, 0 < h j) (hrate : ∀ j, 0 < rate j)
    (hx0 : ∀ j, o j ≤ x j)
    (hxL : ∀ j, x j - o j ≤ (L j : ℝ) * h j)
    (hF : ContinuousWithinAt F {z | ∀ j, o j ≤ z j ∧ z j - o j ≤ (L j : ℝ) * h j} x) :
    Filter.Tendsto (fun n : ℕ => F (fun j => o j + h j *
      ((⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
        (x j - o j)⌋ : ℤ).toNat : ℝ) /
      2 ^ clippedSubdivisionExponent (offset j) (rate j) n))
      Filter.atTop (nhds (F x)) := by
  apply hF.tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_pi_nhds.mpr
    intro j
    have ht := clipped_floor_projection_tendsto (o j) (x j) (h j) (offset j) (rate j)
      (hh j) (hrate j)
    apply ht.congr'
    filter_upwards with n
    have hfloor := (signed_origin_floor_bounds (o j) (x j) (h j)
      (clippedSubdivisionExponent (offset j) (rate j) n) (L j) (hh j) (hx0 j) (hxL j)).1
    have hcast : (((⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
        (x j - o j)⌋ : ℤ).toNat : ℕ) : ℝ) =
        (⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
          (x j - o j)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfloor
    rw [hcast]

  · apply Filter.Eventually.of_forall
    intro n j
    have hfloor := (signed_origin_floor_bounds (o j) (x j) (h j)
      (clippedSubdivisionExponent (offset j) (rate j) n) (L j) (hh j) (hx0 j) (hxL j)).1
    have hcast : (((⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
        (x j - o j)⌋ : ℤ).toNat : ℕ) : ℝ) =
        (⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
          (x j - o j)⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfloor
    dsimp only
    rw [hcast]
    have hp := clipped_floor_projection_bounds (o j) (x j) (h j) (clippedSubdivisionExponent (offset
      j) (rate j) n) (hh j)
    constructor
    · have hn : 0 ≤ (⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
          (x j - o j)⌋ : ℝ) := by exact_mod_cast hfloor
      have : 0 ≤ h j * (⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
          (x j - o j)⌋ : ℝ) / 2 ^ clippedSubdivisionExponent (offset j) (rate j) n := div_nonneg
            (mul_nonneg (hh j).le hn) (by positivity)
      linarith
    · linarith [hp.2, hxL j]

/-- If a displacement root is below the level-`n` dyadic scale, the level is
bounded by the logarithm of the scale ratio. This is the logarithmic
conversion step for `clippedPhysicalMesh_displacement_level` in DOV
`L:levy-est`. -/
theorem clipped_level_le_log_ratio (R q : ℝ) (n : ℕ) (hq : 0 < q)
    (hscale : q ≤ R * (1 / 2 : ℝ) ^ n) :
    ((n : ℝ) + 1) * Real.log 2 ≤ Real.log (2 * R / q) := by
  have htwo : 0 < (2 : ℝ) ^ n := by positivity
  have hscale' : q ≤ R / (2 : ℝ) ^ n := by
    simpa only [one_div, one_mul, inv_pow, div_eq_mul_inv] using hscale
  have hmul : q * (2 : ℝ) ^ n ≤ R := (le_div_iff₀ htwo).mp hscale'
  have hratio : (2 : ℝ) ^ (n + 1) ≤ 2 * R / q := by
    apply (le_div_iff₀ hq).2
    rw [pow_succ]
    nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (n + 1)) hratio
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

/-- The level bound in `clipped_level_le_log_ratio` converts to the physical
logarithm with the target coordinate's integer power. This is the
logarithmic conversion used after `clippedPhysicalMesh_displacement_level`
in DOV `L:levy-est`. -/
theorem clipped_level_le_physical_log (R d : ℝ) (p n : ℕ)
    (hR : 0 < R) (hd : 0 < d) (hp : 0 < p)
    (hscale : d ^ (1 / (p : ℝ)) ≤ R * (1 / 2 : ℝ) ^ n) :
    ((n : ℝ) + 1) * Real.log 2 ≤ Real.log (2 * R ^ p / d) := by
  let q := d ^ (1 / (p : ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos hd _
  have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqR : q ≤ R := by
    have hm := mul_le_mul_of_nonneg_left hhalf hR.le
    dsimp [q]
    linarith
  have hratio : 1 ≤ R / q := (one_le_div hq).2 hqR
  have hpow : R / q ≤ (R / q) ^ p := le_self_pow₀ hratio (Nat.ne_of_gt hp)
  have hqpow : q ^ p = d := by
    dsimp [q]
    simpa only [one_div] using Real.rpow_inv_natCast_pow hd.le (Nat.ne_of_gt hp)
  have hcompare : 2 * R / q ≤ 2 * R ^ p / d := by
    rw [div_pow, hqpow] at hpow
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)
  have hroot := clipped_level_le_log_ratio R q n hq hscale
  exact hroot.trans (Real.log_le_log (by positivity : 0 < 2 * R / q) hcompare)

/-- Consecutive dyadic scale comparisons convert the level weight to the
physical displacement and logarithm. This combines
`clippedPhysicalMesh_displacement_level` with `clipped_level_le_physical_log`
in DOV `L:levy-est`. -/
theorem clipped_crossing_modulus (R d β : ℝ) (p n : ℕ)
    (hR : 0 < R) (hd : 0 < d) (hp : 0 < p) (hβ : 0 ≤ β)
    (hupper : d ^ (1 / (p : ℝ)) ≤ R * (1 / 2 : ℝ) ^ n)
    (hlower : R * (1 / 2 : ℝ) ^ (n + 1) < d ^ (1 / (p : ℝ))) :
    R * (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ β ≤
      2 * d ^ (1 / (p : ℝ)) *
        (Real.log (2 * R ^ p / d) / Real.log 2) ^ β := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlevel : (n : ℝ) + 1 ≤ Real.log (2 * R ^ p / d) / Real.log 2 :=
    (le_div_iff₀ hlog2).2 (clipped_level_le_physical_log R d p n hR hd hp hupper)
  have hweight : ((n : ℝ) + 1) ^ β ≤
      (Real.log (2 * R ^ p / d) / Real.log 2) ^ β :=
    Real.rpow_le_rpow (by positivity) hlevel hβ
  have hscale : R * (1 / 2 : ℝ) ^ n ≤ 2 * d ^ (1 / (p : ℝ)) := by
    rw [pow_succ] at hlower
    linarith
  exact mul_le_mul hscale hweight (Real.rpow_nonneg (by positivity) _)
    (by positivity)

/-- Embedding a coarse numerator into a finer dyadic grid preserves its
physical location. This identifies the endpoints of consecutive
`clipped_signed_origin_coordinate_path` refinements in DOV `L:levy-est`. -/
theorem clipped_refinement_physical_embedding (o h : ℝ) (a m n : ℕ) (hmn : m ≤ n) :
    o + h * (((2 ^ (n - m) * a : ℕ) : ℝ)) / 2 ^ n =
      o + h * (a : ℝ) / 2 ^ m := by
  have hn : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
  have hp : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - m) * 2 ^ m := by
    calc
      _ = (2 : ℝ) ^ ((n - m) + m) := congrArg (fun k : ℕ => (2 : ℝ) ^ k) hn
      _ = _ := pow_add _ _ _
  rw [hpow]
  push_cast
  field_simp

/-- Two ordered coordinates separated by at most one clipped physical mesh
have floor numerators separated by at most one. This is the signed-origin
counterpart of `anisotropicFloor_nearby` for DOV `L:levy-est`. -/
theorem clipped_signed_origin_floor_nearby (o x y h : ℝ) (N : ℕ)
    (hh : 0 < h) (hxy : x ≤ y) (hnear : y - x ≤ h / 2 ^ N) :
    ⌊((2 : ℝ) ^ N / h) * (x - o)⌋ ≤ ⌊((2 : ℝ) ^ N / h) * (y - o)⌋ ∧
    ⌊((2 : ℝ) ^ N / h) * (y - o)⌋ ≤ ⌊((2 : ℝ) ^ N / h) * (x - o)⌋ + 1 := by
  have hxy' : (x - o) / h ≤ (y - o) / h := by
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  have hnear' : (y - o) / h ≤ (x - o) / h + ((2 : ℝ) ^ N)⁻¹ := by
    have ht := (div_le_div_iff_of_pos_right hh).2 hnear
    have he : (h / (2 : ℝ) ^ N) / h = ((2 : ℝ) ^ N)⁻¹ := by field_simp
    rw [he] at ht
    have hd : (y - x) / h = (y - o) / h - (x - o) / h := by ring
    rw [hd] at ht
    linarith
  have ht := anisotropicFloor_nearby (0 : Fin 4) N ((x - o) / h) ((y - o) / h) hxy' (by
    simpa [anisotropicScale, anisotropicExponent] using hnear')
  simpa only [anisotropicFloor, anisotropicScale, anisotropicExponent, ite_true,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using ht

/-- The normalized positive-edge bound controls one entire physical refinement
by at most 63 edges per direction. DV Lemma 3.3 supplies the lattice
decomposition; `clipped_signed_origin_coordinate_path` is the signed-origin
floor telescope deriving the omitted step in DOV `L:levy-est`. -/
theorem clipped_refinement_normalized_bound
    (o x h : Fin 4 → ℝ) (L offset rate : Fin 4 → ℕ) (n : ℕ)
    (p β : Fin 4 → ℝ) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ)
    (hh : ∀ j, 0 < h j) (hx0 : ∀ j, o j ≤ x j)
    (hxL : ∀ j, x j - o j ≤ (L j : ℝ) * h j)
    (hrate : ∀ j, rate j ≤ 6) (hH : 0 ≤ H)
    (hedge : ∀ j (v : AnisotropicGridVertex (fun l =>
        L l * 2 ^ clippedSubdivisionExponent (offset l) (rate l) (n + 1))),
      (j, v) ∈ anisotropicPositiveEdgeFamily (fun l =>
        L l * 2 ^ clippedSubdivisionExponent (offset l) (rate l) (n + 1)) →
      |F (fun l => o l + h l *
        (anisotropicReplaceCoordinate (fun t => (v t : ℕ)) j ((v j : ℕ) + 1) l : ℝ) /
          2 ^ clippedSubdivisionExponent (offset l) (rate l) (n + 1)) -
       F (fun l => o l + h l * (v l : ℕ) /
          2 ^ clippedSubdivisionExponent (offset l) (rate l) (n + 1))| ≤
       H * (h j / 2 ^ clippedSubdivisionExponent (offset j) (rate j) (n + 1)) ^
         (1 / p j) * ((n : ℝ) + 2) ^ β j) :
    |F (fun j => o j + h j *
        ((⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) (n + 1) / h j) *
          (x j - o j)⌋ : ℤ).toNat : ℝ) /
          2 ^ clippedSubdivisionExponent (offset j) (rate j) (n + 1)) -
     F (fun j => o j + h j *
        ((⌊((2 : ℝ) ^ clippedSubdivisionExponent (offset j) (rate j) n / h j) *
          (x j - o j)⌋ : ℤ).toNat : ℝ) /
          2 ^ clippedSubdivisionExponent (offset j) (rate j) n)| ≤
      63 * ∑ j : Fin 4,
        H * (h j / 2 ^ clippedSubdivisionExponent (offset j) (rate j) (n + 1)) ^
          (1 / p j) * ((n : ℝ) + 2) ^ β j := by
  let D : Fin 4 → ℕ := fun j => clippedSubdivisionExponent (offset j) (rate j) n
  let E : Fin 4 → ℕ := fun j => clippedSubdivisionExponent (offset j) (rate j) (n + 1)
  let q : Fin 4 → ℕ := fun j => 2 ^ (E j - D j)
  let a : Fin 4 → ℤ := fun j => ⌊((2 : ℝ) ^ D j / h j) * (x j - o j)⌋
  let b : Fin 4 → ℤ := fun j => ⌊((2 : ℝ) ^ E j / h j) * (x j - o j)⌋
  let u : Fin 4 → ℕ := fun j => q j * (a j).toNat
  let v : Fin 4 → ℕ := fun j => (b j).toNat
  let B : Fin 4 → ℕ := fun j => L j * 2 ^ E j
  let f : (Fin 4 → ℕ) → ℝ := fun z => F (fun j => o j + h j * (z j : ℝ) / 2 ^ E j)
  let W : Fin 4 → ℝ := fun j => H * (h j / 2 ^ E j) ^ (1 / p j) * ((n : ℝ) + 2) ^ β j
  -- The floor remainders yield bounded ordered vertices on the fine grid.
  have hb (j : Fin 4) : u j ≤ v j ∧ v j ≤ B j ∧ v j - u j ≤ 63 := by
    have hmono : D j ≤ E j := clippedSubdivisionExponent_mono _ _ (Nat.le_succ n)
    have hc := signed_origin_floor_refinement (o j) (x j) (h j) (D j) (E j) hmono
    have h0 := signed_origin_floor_bounds (o j) (x j) (h j) (D j) (L j) (hh j) (hx0 j) (hxL j)
    have h1 := signed_origin_floor_bounds (o j) (x j) (h j) (E j) (L j) (hh j) (hx0 j) (hxL j)
    exact clipped_refinement_natural_bounds (q j) (B j) (a j) (b j) h0.1 h1.1 h1.2
      (clippedSubdivision_refinement_factor_le _ _ n (hrate j)) hc.2.1 hc.2.2
  -- DV Lemma 3.3's lattice decomposition, with the signed-origin floor telescope.
  have hp := clipped_signed_origin_coordinate_path o x h L offset rate n hh hx0 hxL hrate f
  have hpath : |f v - f u| ≤ ∑ j : Fin 4, ((v j - u j : ℕ) : ℝ) * W j := by
    rw [hp.2.1]
    calc
      _ ≤ ∑ j : Fin 4, |∑ k ∈ Finset.range (v j - u j),
          (f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
            (u j + (k + 1))) - f (anisotropicReplaceCoordinate
              (anisotropicCoordinateState u v j.val) j (u j + k)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 4, ∑ _k ∈ Finset.range (v j - u j), W j := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ ∑ k ∈ Finset.range (v j - u j),
              |f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
                (u j + (k + 1))) - f (anisotropicReplaceCoordinate
                  (anisotropicCoordinateState u v j.val) j (u j + k))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k hk
            have hi := hp.2.2.2 j k (Finset.mem_range.mp hk)
            have hs := physical_step_bound B (anisotropicCoordinateState u v j.val) j
              (u j + k) o h E F (W j) (by simpa only [Nat.add_assoc] using hi.1) hi.2 (hedge j)
            simpa only [f, Nat.add_assoc] using hs
      _ = _ := by simp
  have hW (j : Fin 4) : 0 ≤ W j := by
    dsimp [W]
    exact mul_nonneg (mul_nonneg hH (Real.rpow_nonneg (div_nonneg (hh j).le (by positivity)) _))
      (Real.rpow_nonneg (by positivity) _)
  have hsum : (∑ j : Fin 4, ((v j - u j : ℕ) : ℝ) * W j) ≤
      63 * ∑ j : Fin 4, W j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (hW j)
    exact_mod_cast (hb j).2.2
  -- Embedded coarse numerators denote the same physical point at level n.
  have hembed : f u = F (fun j => o j + h j * ((a j).toNat : ℝ) / 2 ^ D j) := by
    dsimp only [f, u, q]
    congr 1
    funext j
    exact clipped_refinement_physical_embedding (o j) (h j) (a j).toNat (D j) (E j)
      (clippedSubdivisionExponent_mono _ _ (Nat.le_succ n))
  change |f v - F (fun j => o j + h j * ((a j).toNat : ℝ) / 2 ^ D j)| ≤ _
  rw [← hembed]
  exact hpath.trans hsum

/-- A convergent sequence whose successive increments have the target dyadic
weight is controlled by its geometric-logarithmic tail. This is the limit
step for `clipped_geometric_log_tail` in DOV `L:levy-est`. -/
theorem clipped_geometric_telescope (f : ℕ → ℝ) (y C β : ℝ) (n : ℕ)
    (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlim : Filter.Tendsto f Filter.atTop (nhds y))
    (hstep : ∀ l, |f (l + 1) - f l| ≤
      C * ((1 / 2 : ℝ) ^ l * ((l : ℝ) + 1) ^ β)) :
    |f n - y| ≤ C * ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ β *
      (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := by
  have hs := clipped_geometric_log_tail (1 / 2) β (by norm_num) (by norm_num) hβ0 hβ1 0
  have hsum : Summable (fun l : ℕ =>
      C * ((1 / 2 : ℝ) ^ l * ((l : ℝ) + 1) ^ β)) := by
    simpa using hs.1.mul_left C
  have hbound := dist_le_tsum_of_dist_le_of_tendsto
    (fun l : ℕ => C * ((1 / 2 : ℝ) ^ l * ((l : ℝ) + 1) ^ β))
    (f := f) (fun l => by simpa [Real.dist_eq, abs_sub_comm] using hstep l) hsum hlim n
  have ht := clipped_geometric_log_tail (1 / 2) β (by norm_num) (by norm_num) hβ0 hβ1 n
  have hseries := mul_le_mul_of_nonneg_left ht.2 hC
  rw [← ht.1.tsum_mul_left C] at hseries
  calc
    _ ≤ ∑' k : ℕ, C * ((1 / 2 : ℝ) ^ (n + k) * ((n + k : ℕ) + 1 : ℝ) ^ β) := by
      simpa only [Real.dist_eq, Nat.cast_add, Nat.cast_one] using hbound
    _ ≤ _ := hseries

/-- The four finer-level edge weights sum to at most four target weights.
This Lean derivation of the omitted chaining step in DOV `L:levy-est` uses
transverse decay and the fixed index shift. -/
theorem clipped_refinement_weight_sum (i : Fin 4) (β : Fin 4 → ℝ) (n : ℕ)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    (∑ j : Fin 4, (if j = i then (1 / 2 : ℝ) else 1 / 4) ^ (n + 1) *
      ((n : ℝ) + 2) ^ β j) ≤ 4 * ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ β i) := by
  have hshift : ((n : ℝ) + 2) ^ β i ≤ 2 * ((n : ℝ) + 1) ^ β i := by
    have hbase : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp := Real.rpow_le_rpow (by positivity) hbase (hβ i).1
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (hβ i).2) (by positivity))
  have ht : (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 2) ^ β i ≤
      (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ β i := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (2 * ((n : ℝ) + 1) ^ β i) :=
        mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ∑ _j : Fin 4, (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ β i := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j = i
      · simpa [h] using ht
      · simp only [h, ite_false]
        have hw := clipped_transverse_log_weight (β i) (β j) (hβ i).1 (hβ j).2 (n + 1)
        norm_num [Nat.cast_succ, add_assoc] at hw
        exact hw.trans ht
    _ = _ := by simp
end PathLaws
