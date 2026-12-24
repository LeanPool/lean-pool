/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicPositiveEdgeGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Absolute clipping implements the geometry omitted from DOV `L:levy-est`:
that estimate uses a common increment scale and a covering factor uniform in
the coordinate radii. DV Lemma 3.3 supplies the anisotropic lattice and
coordinate-edge decomposition, using multilinear interpolation via Lemma 3.4
and lattice coordinate moves. The floor quotient and remainder and the ordered
unit-path lemmas are Lean derivations imported from `AnisotropicPositiveEdgeGrid`. -/

@[expose] public section

namespace PathLaws

/-- Taking a reciprocal integer power root of a dyadic integer power
divides its exponent (DOV `L:levy-est`). -/
theorem dyadic_zpow_rpow_inv (e : ℤ) (p : ℕ) :
    ((2 : ℝ) ^ e) ^ (1 / (p : ℝ)) =
      (2 : ℝ) ^ ((e : ℝ) * (1 / (p : ℝ))) :=
  (Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 2) e (1 / (p : ℝ))).symm

/-- The absolute dyadic mesh at rate `rate` has powered scale
`2^(K - rate*n)` after taking its `1/p` power (clipped implementation of
the common-scale requirement in DOV `L:levy-est`). -/
theorem dyadicRateExponent_rpow_inv (K : ℤ) (rate n p : ℕ) (hp : 0 < p) :
    ((2 : ℝ) ^ ((p : ℤ) * K - (rate : ℤ) * p * n)) ^ (1 / (p : ℝ)) =
      (2 : ℝ) ^ ((K : ℝ) - (rate : ℝ) * n) := by
  rw [dyadic_zpow_rpow_inv]
  congr 1
  push_cast
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  field_simp

/-- Subdivision depths for the absolute clipping used to implement the
common-scale geometry in DOV `L:levy-est`. The offset is the gap between the
base exponent and the initial absolute exponent. -/
def clippedSubdivisionExponent (offset rate n : ℕ) : ℕ := rate * n - offset

/-- The clipped subdivision starts at the base mesh (DOV `L:levy-est`). -/
theorem clippedSubdivisionExponent_zero (offset rate : ℕ) :
    clippedSubdivisionExponent offset rate 0 = 0 := by
  simp [clippedSubdivisionExponent]

/-- Clipped subdivisions increase with the level (DOV `L:levy-est`). -/
theorem clippedSubdivisionExponent_mono (offset rate : ℕ) :
    Monotone (clippedSubdivisionExponent offset rate) := by
  intro m n h
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left rate h) offset

/-- Each clipped subdivision step increases its exponent by at most the
unclipped rate (DOV `L:levy-est`). -/
theorem clippedSubdivisionExponent_step (offset rate n : ℕ) :
    clippedSubdivisionExponent offset rate (n + 1) ≤
      clippedSubdivisionExponent offset rate n + rate := by
  simp only [clippedSubdivisionExponent, Nat.mul_add, Nat.mul_one]
  omega

/-- At level `n` the clipped subdivision exponent is at most `rate * n`
(DOV `L:levy-est`). -/
theorem clippedSubdivisionExponent_le (offset rate n : ℕ) :
    clippedSubdivisionExponent offset rate n ≤ rate * n := by
  exact Nat.sub_le _ _

/-- Clipping identifies the subdivided base exponent with the minimum of the
base and absolute exponents, including negative absolute exponents. This is a
clipped-grid derivation for DOV `L:levy-est`. -/
theorem clippedSubdivisionExponent_physical (b c : ℤ) (hbc : b ≤ c)
    (rate n : ℕ) :
    b - (clippedSubdivisionExponent (c - b).toNat rate n : ℤ) =
      min b (c - (rate * n : ℕ)) := by
  have hoff : ((c - b).toNat : ℤ) = c - b := Int.toNat_of_nonneg (by omega)
  by_cases h : (c - b).toNat ≤ rate * n
  · have hsub := Nat.cast_sub h (R := ℤ)
    simp only [clippedSubdivisionExponent, hsub]
    omega
  · have hz : rate * n - (c - b).toNat = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp only [clippedSubdivisionExponent, hz, Nat.cast_zero, sub_zero]
    omega

/-- The physical mesh obtained by clipping a base dyadic mesh at an
absolute dyadic scale, implementing the common-scale geometry in DOV
`L:levy-est`. -/
noncomputable def clippedPhysicalMesh (b c : ℤ) (rate n : ℕ) : ℝ :=
  (2 : ℝ) ^ (min b (c - (rate * n : ℕ)) : ℤ)

/-- The clipped physical mesh agrees with subdivision of the base mesh,
including when the absolute exponent is negative (DOV `L:levy-est`). -/
theorem clippedPhysicalMesh_eq_subdivision (b c : ℤ) (hbc : b ≤ c)
    (rate n : ℕ) :
    clippedPhysicalMesh b c rate n =
      (2 : ℝ) ^ b / 2 ^ clippedSubdivisionExponent (c - b).toNat rate n := by
  rw [clippedPhysicalMesh, ← clippedSubdivisionExponent_physical b c hbc rate n]
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [zpow_natCast]

/-- Clipping never makes the mesh larger than the absolute mesh (DOV
`L:levy-est`). -/
theorem clippedPhysicalMesh_le_absolute (b c : ℤ) (rate n : ℕ) :
    clippedPhysicalMesh b c rate n ≤ (2 : ℝ) ^ (c - (rate * n : ℕ)) := by
  rw [clippedPhysicalMesh]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (min_le_right _ _)

/-- Clipping never makes the mesh larger than its base mesh (DOV
`L:levy-est`). -/
theorem clippedPhysicalMesh_le_base (b c : ℤ) (rate n : ℕ) :
    clippedPhysicalMesh b c rate n ≤ (2 : ℝ) ^ b := by
  rw [clippedPhysicalMesh]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (min_le_left _ _)

/-- The base mesh is attained at level zero whenever its exponent does not
exceed the initial absolute exponent (DOV `L:levy-est`). -/
theorem clippedPhysicalMesh_zero (b c : ℤ) (hbc : b ≤ c) (rate : ℕ) :
    clippedPhysicalMesh b c rate 0 = (2 : ℝ) ^ b := by
  rw [clippedPhysicalMesh]
  simp only [Nat.mul_zero, Nat.cast_zero, sub_zero]
  rw [min_eq_left hbc]

/-- The `1/p` power of a clipped physical mesh is bounded by the absolute
dyadic scale, one part of the clipped implementation of DOV `L:levy-est`. -/
theorem clippedPhysicalMesh_rpow_inv_le_absolute (b : ℤ) (K : ℤ) (rate p n : ℕ)
    (hp : 0 < p) :
    (clippedPhysicalMesh b ((p : ℤ) * K) (rate * p) n) ^
        (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ ((K : ℝ) - (rate : ℝ) * n) := by
  rw [clippedPhysicalMesh]
  rw [dyadic_zpow_rpow_inv]
  have hmin : min b ((p : ℤ) * K - (rate * p * n : ℕ)) ≤
      (p : ℤ) * K - (rate * p * n : ℕ) := min_le_right _ _
  have hpcast : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hexp : (((p : ℤ) * K - (rate * p * n : ℕ) : ℤ) : ℝ) *
      (1 / (p : ℝ)) = (K : ℝ) - (rate : ℝ) * n := by
    push_cast
    field_simp
  have hpow : ((min b ((p : ℤ) * K - (rate * p * n : ℕ)) : ℤ) : ℝ) *
      (1 / (p : ℝ)) ≤ (K : ℝ) - (rate : ℝ) * n := by
    rw [← hexp]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpow

/-- A positive scale sequence that starts above a threshold and eventually
falls below it has a first crossing level. This is the discrete crossing
step used in the clipped implementation of DOV `L:levy-est`. -/
theorem exists_least_scale_crossing (s : ℕ → ℝ) (d : ℝ)
    (hstart : d ≤ s 0) (hex : ∃ m, s m < d) :
    ∃ n, d ≤ s n ∧ s (n + 1) < d := by
  obtain ⟨n, hn, hnext⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => s n < d) (not_lt_of_ge hstart) hex
  exact ⟨n, le_of_not_gt hn, hnext⟩

/-- A positive displacement below the base mesh has a first crossing, and
its powered size lies between consecutive absolute target scales, even on
the clipping plateau. This derives the displacement scale needed by DOV
`L:levy-est`, using `exists_least_scale_crossing`. -/
theorem clippedPhysicalMesh_displacement_level (b : ℤ) (K : ℤ) (p : ℕ)
    (hp : 0 < p) (hbc : b ≤ (p : ℤ) * K) (d : ℝ)
    (hd : 0 < d) (hdb : d ≤ (2 : ℝ) ^ b) :
    ∃ n : ℕ, d ≤ clippedPhysicalMesh b ((p : ℤ) * K) p n ∧
      clippedPhysicalMesh b ((p : ℤ) * K) p (n + 1) < d ∧
      (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (n + 1) < d ^ (1 / (p : ℝ)) ∧
      d ^ (1 / (p : ℝ)) ≤ (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ n := by
  have hroot : 0 < 1 / (p : ℝ) := by positivity
  have hdroot : 0 < d ^ (1 / (p : ℝ)) := Real.rpow_pos_of_pos hd _
  have hmesh (n : ℕ) : 0 < clippedPhysicalMesh b ((p : ℤ) * K) p n := by
    simp only [clippedPhysicalMesh]
    positivity
  -- Express the absolute powered mesh as a geometric sequence.
  have hscale (n : ℕ) : (2 : ℝ) ^ ((K : ℝ) - n) =
      (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ n := by
    have hc : ((K - n : ℤ) : ℝ) = (K : ℝ) - n := by push_cast; rfl
    rw [← hc, Real.rpow_intCast]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [div_eq_mul_inv, inv_pow]
  have hlim : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ K)
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hdroot).exists
  have hex : ∃ m, (clippedPhysicalMesh b ((p : ℤ) * K) p m) ^
      (1 / (p : ℝ)) < d ^ (1 / (p : ℝ)) := by
    refine ⟨m, lt_of_le_of_lt ?_ hm⟩
    simpa only [one_mul, Nat.cast_one, hscale] using
      clippedPhysicalMesh_rpow_inv_le_absolute b K 1 p m hp
  have hstart : d ^ (1 / (p : ℝ)) ≤
      (clippedPhysicalMesh b ((p : ℤ) * K) p 0) ^ (1 / (p : ℝ)) := by
    rw [clippedPhysicalMesh_zero b _ hbc]
    exact Real.rpow_le_rpow (le_of_lt hd) hdb (le_of_lt hroot)
  obtain ⟨n, hn, hnnext⟩ := exists_least_scale_crossing _ _ hstart hex
  have hdn : d ≤ clippedPhysicalMesh b ((p : ℤ) * K) p n :=
    (Real.rpow_le_rpow_iff (le_of_lt hd) (le_of_lt (hmesh n)) hroot).mp hn
  have hnext : clippedPhysicalMesh b ((p : ℤ) * K) p (n + 1) < d :=
    (Real.rpow_lt_rpow_iff (le_of_lt (hmesh (n + 1))) (le_of_lt hd) hroot).mp hnnext
  -- At the crossing the minimum cannot be the base branch.
  have habs : clippedPhysicalMesh b ((p : ℤ) * K) p (n + 1) =
      (2 : ℝ) ^ ((p : ℤ) * K - (p * (n + 1) : ℕ)) := by
    rw [clippedPhysicalMesh]
    have hmin : min b ((p : ℤ) * K - (p * (n + 1) : ℕ)) ≠ b := by
      intro he
      apply (not_lt_of_ge hdb)
      simpa only [clippedPhysicalMesh, he] using hnext
    rw [min_eq_right (le_of_not_ge (fun h => hmin (min_eq_left h)))]
  refine ⟨n, hdn, hnext, ?_, ?_⟩
  · rw [habs] at hnnext
    have h := dyadicRateExponent_rpow_inv K 1 (n + 1) p hp
    simp only [Nat.cast_one, one_mul] at h
    push_cast at hnnext
    push_cast at h
    rw [h] at hnnext
    have hs := hscale (n + 1)
    push_cast at hs
    rw [hs] at hnnext
    exact hnnext
  · have h := clippedPhysicalMesh_rpow_inv_le_absolute b K 1 p n hp
    simp only [one_mul, Nat.cast_one, hscale] at h
    exact hn.trans h

/-- The number of positive edges in a four-dimensional clipped grid with
coordinate rates at most six has growth exponent 24. This count implements
the scale-uniform covering bound required in DOV `L:levy-est`; the edge
family cardinality is supplied by the DV relative-grid module. -/
theorem clippedPositiveEdgeFamily_card (L offset rate : Fin 4 → ℕ)
    (hrate : ∀ j, rate j ≤ 6) (n : ℕ) :
    (anisotropicPositiveEdgeFamily (fun j =>
      L j * 2 ^ clippedSubdivisionExponent (offset j) (rate j) n)).card ≤
      4 * (∏ j : Fin 4, (L j + 1)) * 2 ^ (24 * n) := by
  let s : Fin 4 → ℕ := fun j => 2 ^ clippedSubdivisionExponent (offset j) (rate j) n
  have hs (j : Fin 4) : 1 ≤ s j := by
    dsimp [s]
    exact Nat.one_le_pow _ _ (by omega)
  have hp : (∏ j : Fin 4, (L j * s j + 1)) ≤
      ∏ j : Fin 4, ((L j + 1) * s j) := by
    apply Finset.prod_le_prod
    intro j _
    have := hs j
    nlinarith
  have he (j : Fin 4) : clippedSubdivisionExponent (offset j) (rate j) n ≤ 6 * n :=
    (clippedSubdivisionExponent_le _ _ _).trans (Nat.mul_le_mul_right n (hrate j))
  have hsum : (∑ j : Fin 4, clippedSubdivisionExponent (offset j) (rate j) n) ≤
      24 * n := by
    have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    have h3 := he 3
    simp only [Fin.sum_univ_four]
    omega
  have hscale : (∏ j : Fin 4, s j) ≤ 2 ^ (24 * n) := by
    dsimp [s]
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by omega) hsum
  calc
    _ ≤ 4 * Fintype.card (AnisotropicGridVertex (fun j => L j * s j)) :=
      anisotropicPositiveEdgeFamily_card_le _
    _ = 4 * (∏ j : Fin 4, (L j * s j + 1)) := by
      rw [anisotropicGridVertex_card]
    _ ≤ 4 * (∏ j : Fin 4, ((L j + 1) * s j)) := by gcongr
    _ ≤ 4 * (∏ j : Fin 4, (L j + 1)) * 2 ^ (24 * n) := by
      rw [Finset.prod_mul_distrib, mul_assoc]
      gcongr

/-- Refining a dyadic subdivision multiplies its reciprocal mesh by the
integer refinement factor (DOV `L:levy-est`). -/
theorem dyadic_subdivision_refinement (h : ℝ) (N N' : ℕ) (hNN : N ≤ N') :
    (2 : ℝ) ^ N' / h = ((2 : ℕ) ^ (N' - N) : ℝ) * ((2 : ℝ) ^ N / h) := by
  have he : N' = (N' - N) + N := by omega
  conv_lhs => rw [he, pow_add]
  push_cast
  ring

/-- Floor numerators for a signed-origin coordinate are coherent under an
integer refinement, and the fine numerator differs from the embedded coarse
numerator by less than the refinement factor. The quotient and remainder use
the Lean derivations `floor_refinement_div` and `floor_refinement_remainder`
from `AnisotropicPositiveEdgeGrid`. DV Lemma 3.3 supplies the anisotropic
lattice and coordinate-edge decomposition, using multilinear interpolation
via Lemma 3.4 and lattice coordinate moves. -/
theorem signed_origin_floor_refinement (o x h : ℝ) (N N' : ℕ) (hNN : N ≤ N') :
    let q : ℤ := (2 : ℕ) ^ (N' - N)
    let a : ℤ := ⌊((2 : ℝ) ^ N / h) * (x - o)⌋
    let a' : ℤ := ⌊((2 : ℝ) ^ N' / h) * (x - o)⌋
    a' / q = a ∧ 0 ≤ a' - q * a ∧ a' - q * a < q := by
  dsimp only
  have hq : (0 : ℤ) < ((2 : ℕ) ^ (N' - N) : ℤ) := by positivity
  rw [dyadic_subdivision_refinement h N N' hNN]
  constructor
  · simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] using
      floor_refinement_div ((2 : ℝ) ^ N / h) (x - o) _ hq
  · simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] using
      floor_refinement_remainder ((2 : ℝ) ^ N / h) (x - o) _ hq

/-- A closed physical interval, measured from an arbitrary signed origin,
has floor numerator within its subdivision grid. The normalized floor bound
is reused from the DV relative-grid result `anisotropicFloor_bounds`; affine
normalization gives this clipped-grid form for DOV `L:levy-est`. -/
theorem signed_origin_floor_bounds (o x h : ℝ) (N L : ℕ) (hh : 0 < h)
    (hx0 : o ≤ x) (hxL : x - o ≤ (L : ℝ) * h) :
    0 ≤ ⌊((2 : ℝ) ^ N / h) * (x - o)⌋ ∧
      ⌊((2 : ℝ) ^ N / h) * (x - o)⌋ ≤ (L * 2 ^ N : ℕ) := by
  have hy0 : 0 ≤ (x - o) / h := div_nonneg (sub_nonneg.mpr hx0) (le_of_lt hh)
  have hyL : (x - o) / h ≤ L := (div_le_iff₀ hh).2 hxL
  have hfloor := anisotropicFloor_bounds 0 0 N L ((x - o) / h) hy0 hyL
  have harg : ((2 : ℝ) ^ N / h) * (x - o) =
      (2 : ℝ) ^ N * ((x - o) / h) := by
    field_simp
  simpa only [anisotropicFloor, anisotropicScale, anisotropicExponent,
    ite_true, Nat.cast_pow, Nat.cast_ofNat, harg] using hfloor

/-- Consecutive clipped subdivisions have refinement factor at most 64
when their rate is at most six (DOV `L:levy-est`, via
`clippedSubdivisionExponent_step`). -/
theorem clippedSubdivision_refinement_factor_le (offset rate n : ℕ) (hrate : rate ≤ 6) :
    2 ^ (clippedSubdivisionExponent offset rate (n + 1) -
      clippedSubdivisionExponent offset rate n) ≤ 64 := by
  have h := clippedSubdivisionExponent_step offset rate n
  have he : clippedSubdivisionExponent offset rate (n + 1) -
      clippedSubdivisionExponent offset rate n ≤ 6 := by omega
  calc
    _ ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) he
    _ = 64 := by norm_num

/-- The generic coordinate replacement path for two ordered vertices whose
coordinate gaps are at most 63 has at most 252 unit edges, all inside the
fine rectangle. This is the path assembly used for signed-origin clipped
grids; the scalar floor coherence is given by
`signed_origin_floor_refinement` (DOV `L:levy-est`). -/
theorem clipped_grid_coordinate_path (u v B : Fin 4 → ℕ)
    (huv : ∀ j, u j ≤ v j) (hv : ∀ j, v j ≤ B j)
    (hgap : ∀ j, v j - u j ≤ 63) (f : (Fin 4 → ℕ) → ℝ) :
    f v - f u = ∑ j : Fin 4, ∑ k ∈ Finset.range (v j - u j),
      (f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + (k + 1))) -
       f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + k))) ∧
    (∑ j : Fin 4, (v j - u j)) ≤ 252 ∧
    ∀ j, ∀ k < v j - u j,
      (∀ l, anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + (k + 1)) l ≤ B l) ∧
      (∀ l, anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + k) l ≤ B l) := by
  refine ⟨anisotropic_unit_coordinate_path f u v huv, ?_, ?_⟩
  · calc
      (∑ j : Fin 4, (v j - u j)) ≤ ∑ _j : Fin 4, 63 :=
        Finset.sum_le_sum fun j _ => hgap j
      _ = 252 := by norm_num
  · intro j k hk
    have hb := anisotropic_unit_coordinate_path_bounds u v B huv hv j k hk
    exact ⟨fun l => (hb l).1, fun l => (hb l).2⟩


/-- Nonnegative coherent integer numerators give ordered natural vertices with
coordinate gap at most 63 (via `signed_origin_floor_refinement` and
`clippedSubdivision_refinement_factor_le`, DOV `L:levy-est`). -/
theorem clipped_refinement_natural_bounds (q B : ℕ) (a a' : ℤ)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hB : a' ≤ (B : ℤ)) (hq : q ≤ 64)
    (hr0 : 0 ≤ a' - (q : ℤ) * a) (hrq : a' - (q : ℤ) * a < q) :
    q * a.toNat ≤ a'.toNat ∧ a'.toNat ≤ B ∧
      a'.toNat - q * a.toNat ≤ 63 := by
  have hu : ((q * a.toNat : ℕ) : ℤ) = (q : ℤ) * a := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg ha]
  have hv : ((a'.toNat : ℕ) : ℤ) = a' := Int.toNat_of_nonneg ha'
  have huvZ : ((q * a.toNat : ℕ) : ℤ) ≤ (a'.toNat : ℤ) := by
    rw [hu, hv]
    omega
  have hvBZ : (a'.toNat : ℤ) ≤ (B : ℤ) := by rw [hv]; exact hB
  have huv : q * a.toNat ≤ a'.toNat := by exact_mod_cast huvZ
  have hvB : a'.toNat ≤ B := by exact_mod_cast hvBZ
  have hgapZ : ((a'.toNat - q * a.toNat : ℕ) : ℤ) < (q : ℤ) := by
    rw [Int.ofNat_sub huv, hv, hu]
    exact hrq
  have hgap : a'.toNat - q * a.toNat < q := by exact_mod_cast hgapZ
  exact ⟨huv, hvB, by omega⟩

/-- Signed-origin floor projections at consecutive clipped levels are coherent,
with a bounded coordinate path inside the finer box. DV Lemma 3.3 supplies
the anisotropic lattice and coordinate-edge decomposition, using multilinear
interpolation via Lemma 3.4 and lattice coordinate moves. The floor quotient
and remainder and the ordered unit-path lemmas are Lean derivations from
`AnisotropicPositiveEdgeGrid`. -/
theorem clipped_signed_origin_coordinate_path
    (o x h : Fin 4 → ℝ) (L offset rate : Fin 4 → ℕ) (n : ℕ)
    (hh : ∀ j, 0 < h j) (hx0 : ∀ j, o j ≤ x j)
    (hxL : ∀ j, x j - o j ≤ (L j : ℝ) * h j)
    (hrate : ∀ j, rate j ≤ 6) (f : (Fin 4 → ℕ) → ℝ) :
    let depth := fun j => clippedSubdivisionExponent (offset j) (rate j) n
    let next := fun j => clippedSubdivisionExponent (offset j) (rate j) (n + 1)
    let q := fun j => 2 ^ (next j - depth j)
    let old := fun j => ⌊((2 : ℝ) ^ depth j / h j) * (x j - o j)⌋
    let new := fun j => ⌊((2 : ℝ) ^ next j / h j) * (x j - o j)⌋
    let u := fun j => q j * (old j).toNat
    let v := fun j => (new j).toNat
    let B := fun j => L j * 2 ^ next j
    (∀ j, new j / (q j : ℤ) = old j) ∧
    f v - f u = ∑ j : Fin 4, ∑ k ∈ Finset.range (v j - u j),
      (f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + (k + 1))) -
       f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + k))) ∧
    (∑ j : Fin 4, (v j - u j)) ≤ 252 ∧
    ∀ j, ∀ k < v j - u j,
      (∀ l, anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + (k + 1)) l ≤ B l) ∧
      (∀ l, anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + k) l ≤ B l) := by
  dsimp only
  -- The scalar quotient and remainder describe each refinement.
  have hcoord (j : Fin 4) := signed_origin_floor_refinement (o j) (x j) (h j)
    (clippedSubdivisionExponent (offset j) (rate j) n)
    (clippedSubdivisionExponent (offset j) (rate j) (n + 1))
    (clippedSubdivisionExponent_mono _ _ (Nat.le_succ n))
  have hbounds (j : Fin 4) := clipped_refinement_natural_bounds
    (2 ^ (clippedSubdivisionExponent (offset j) (rate j) (n + 1) -
      clippedSubdivisionExponent (offset j) (rate j) n))
    (L j * 2 ^ clippedSubdivisionExponent (offset j) (rate j) (n + 1))
    _ _
    (signed_origin_floor_bounds (o j) (x j) (h j) _ (L j) (hh j) (hx0 j) (hxL j)).1
    (signed_origin_floor_bounds (o j) (x j) (h j) _ (L j) (hh j) (hx0 j) (hxL j)).1
    (signed_origin_floor_bounds (o j) (x j) (h j) _ (L j) (hh j) (hx0 j) (hxL j)).2
    (clippedSubdivision_refinement_factor_le _ _ n (hrate j))
    (hcoord j).2.1 (hcoord j).2.2
  -- Replace coordinates one unit at a time within the finer rectangle.
  exact ⟨fun j => (hcoord j).1,
    clipped_grid_coordinate_path _ _ _ (fun j => (hbounds j).1)
      (fun j => (hbounds j).2.1) (fun j => (hbounds j).2.2) f⟩

end PathLaws
