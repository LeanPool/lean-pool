/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Relative-grid formalization of the anisotropic lattice and positive coordinate
edges in DV Lemma 3.3, lines 900–959, cited by DOV `L:levy-est`, lines 742–760.
DV uses multilinear interpolation; this module supplies the deterministic
floor-coherent paths and bounded refinement telescope on the relative grid
used by the approved pre-extension argument. -/

@[expose] public section

namespace PathLaws

/-- The exponent of the anisotropic mesh in one coordinate (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
def anisotropicExponent (i j : Fin 4) (n : ℕ) : ℕ :=
  if j = i then n else 2 * n

/-- The number of subdivisions of a unit interval in one coordinate
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
def anisotropicScale (i j : Fin 4) (n : ℕ) : ℕ :=
  2 ^ anisotropicExponent i j n

/-- The integer floor numerator of a normalized coordinate at a given level
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
noncomputable def anisotropicFloor (i j : Fin 4) (n : ℕ) (x : ℝ) : ℤ :=
  ⌊(anisotropicScale i j n : ℝ) * x⌋

/-- The normalized floor projection in one coordinate (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
noncomputable def anisotropicProjection (i j : Fin 4) (n : ℕ) (x : ℝ) : ℝ :=
  (anisotropicFloor i j n x : ℝ) / anisotropicScale i j n

/-- The target coordinate scale doubles at each refinement (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicScale_succ_target (i : Fin 4) (n : ℕ) :
    anisotropicScale i i (n + 1) = 2 * anisotropicScale i i n := by
  simp [anisotropicScale, anisotropicExponent, pow_succ, Nat.mul_comm]

/-- Every other coordinate scale quadruples at each refinement (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicScale_succ_other (i j : Fin 4) (h : j ≠ i) (n : ℕ) :
    anisotropicScale i j (n + 1) = 4 * anisotropicScale i j n := by
  simp only [anisotropicScale, anisotropicExponent, ite_eq_right h]
  have he : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [he, pow_add]
  simp [Nat.mul_comm]

/-- The floor projection lies at or below the coordinate and less than one
mesh width below it (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicProjection_bounds (i j : Fin 4) (n : ℕ) (x : ℝ) :
    x - ((anisotropicScale i j n : ℝ)⁻¹) < anisotropicProjection i j n x ∧
      anisotropicProjection i j n x ≤ x := by
  -- Divide the two floor inequalities by the positive scale.
  have hp : 0 < (anisotropicScale i j n : ℝ) := by
    simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have h₁ := Int.sub_one_lt_floor ((anisotropicScale i j n : ℝ) * x)
  have h₂ := Int.floor_le ((anisotropicScale i j n : ℝ) * x)
  constructor
  · apply (lt_div_iff₀ hp).2
    have hinv : ((anisotropicScale i j n : ℝ)⁻¹) * anisotropicScale i j n = 1 :=
      inv_mul_cancel₀ (ne_of_gt hp)
    dsimp [anisotropicProjection, anisotropicFloor]
    nlinarith only [h₁, hinv]
  · apply (div_le_iff₀ hp).2
    dsimp [anisotropicProjection, anisotropicFloor]
    nlinarith only [h₂]

/-- Increasing an integer coordinate by one changes the affine physical
coordinate by exactly one positive mesh width (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_positive_physical_edge (i j : Fin 4) (n q : ℕ)
    (left r : ℝ) (hr : 0 < r) :
    (left + r * ((q + 1 : ℕ) : ℝ) / anisotropicScale i j n) -
      (left + r * (q : ℝ) / anisotropicScale i j n) =
        r / anisotropicScale i j n ∧
      0 < r / anisotropicScale i j n := by
  have hp : 0 < (anisotropicScale i j n : ℝ) := by
    simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  constructor
  · push_cast
    ring
  · exact div_pos hr hp

/-- A level vertex is fixed by the coordinate floor projection
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicProjection_vertex (i j : Fin 4) (n q : ℕ) :
    anisotropicProjection i j n ((q : ℝ) / anisotropicScale i j n) =
      (q : ℝ) / anisotropicScale i j n := by
  -- The scaled vertex is an integer, so its floor is itself.
  have hp : (anisotropicScale i j n : ℝ) ≠ 0 := by
    simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have h : (anisotropicScale i j n : ℝ) *
      ((q : ℝ) / anisotropicScale i j n) = (q : ℤ) := by
    push_cast
    field_simp
  simp only [anisotropicProjection, anisotropicFloor, h, Int.cast_natCast, Int.floor_natCast]

/-- A normalized point in the closed interval has a nonnegative floor numerator
within the level grid, including zero-width intervals (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicFloor_bounds (i j : Fin 4) (n L : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    0 ≤ anisotropicFloor i j n x ∧
      anisotropicFloor i j n x ≤ (L * anisotropicScale i j n : ℕ) := by
  -- Scale the interval bounds and apply monotonicity of the floor.
  have hs : 0 ≤ (anisotropicScale i j n : ℝ) := by positivity
  constructor
  · apply Int.floor_nonneg.mpr
    exact mul_nonneg hs hx0
  · have h : (anisotropicScale i j n : ℝ) * x ≤
        ((L * anisotropicScale i j n : ℕ) : ℝ) := by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hxL hs]
    have hf := (Int.floor_le ((anisotropicScale i j n : ℝ) * x)).trans h
    exact_mod_cast hf

/-- Dividing the fine floor numerator by the refinement factor recovers the
coarse numerator (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem floor_refinement_div (s x : ℝ) (k : ℤ) (hk : 0 < k) :
    ⌊((k : ℝ) * s) * x⌋ / k = ⌊s * x⌋ := by
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    (Int.mul_cast_floor_div_cancel_of_pos hk (s * x))

/-- Refining a scalar mesh by a positive integer leaves a remainder between
zero and the refinement factor (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem floor_refinement_remainder (s x : ℝ) (k : ℤ) (hk : 0 < k) :
    0 ≤ ⌊((k : ℝ) * s) * x⌋ - k * ⌊s * x⌋ ∧
      ⌊((k : ℝ) * s) * x⌋ - k * ⌊s * x⌋ < k := by
  -- Integer division of the fine numerator recovers the coarse numerator.
  have hdiv := floor_refinement_div s x k hk
  have hrem := Int.emod_nonneg ⌊((k : ℝ) * s) * x⌋ (ne_of_gt hk)
  have hlt := Int.emod_lt_of_pos ⌊((k : ℝ) * s) * x⌋ hk
  have heq := Int.emod_add_mul_ediv ⌊((k : ℝ) * s) * x⌋ k
  rw [hdiv] at heq
  omega

/-- A target-coordinate refinement uses at most one increasing unit step
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicFloor_refinement_target (i : Fin 4) (n : ℕ) (x : ℝ) :
    0 ≤ anisotropicFloor i i (n + 1) x - 2 * anisotropicFloor i i n x ∧
      anisotropicFloor i i (n + 1) x - 2 * anisotropicFloor i i n x < 2 := by
  have h := floor_refinement_remainder (anisotropicScale i i n : ℝ) x 2 (by omega)
  simpa only [anisotropicFloor, anisotropicScale_succ_target, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_ofNat] using h

/-- A non-target refinement uses at most three increasing unit steps
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicFloor_refinement_other (i j : Fin 4) (hji : j ≠ i)
    (n : ℕ) (x : ℝ) :
    0 ≤ anisotropicFloor i j (n + 1) x - 4 * anisotropicFloor i j n x ∧
      anisotropicFloor i j (n + 1) x - 4 * anisotropicFloor i j n x < 4 := by
  have h := floor_refinement_remainder (anisotropicScale i j n : ℝ) x 4 (by omega)
  simpa only [anisotropicFloor, anisotropicScale_succ_other i j hji, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_ofNat] using h

/-- Consecutive scalar increments telescope, including the empty path
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_scalar_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The point after replacing the first `t` coordinates of `u` by those of
`v` (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
def anisotropicCoordinateState (u v : Fin 4 → ℕ) (t : ℕ) : Fin 4 → ℕ :=
  fun j => if j.val < t then v j else u j

/-- Replacing one coordinate of a lattice point (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
def anisotropicReplaceCoordinate (z : Fin 4 → ℕ) (i : Fin 4) (q : ℕ) :
    Fin 4 → ℕ :=
  fun j => if j = i then q else z j

/-- Replacing coordinates in their fixed `Fin 4` order telescopes from `u` to
`v` (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_coordinate_path (f : (Fin 4 → ℕ) → ℝ)
    (u v : Fin 4 → ℕ) :
    f v - f u =
      ∑ t ∈ Finset.range 4,
        (f (anisotropicCoordinateState u v (t + 1)) -
          f (anisotropicCoordinateState u v t)) := by
  have ht := anisotropic_scalar_telescope (fun t => f (anisotropicCoordinateState u v t)) 4
  have hzero : anisotropicCoordinateState u v 0 = u := by
    funext j
    simp [anisotropicCoordinateState]
  have hfour : anisotropicCoordinateState u v 4 = v := by
    funext j
    simp [anisotropicCoordinateState]
  rw [hfour, hzero] at ht
  exact ht.symm

/-- Interpolating between two ordered values of one coordinate is the sum of
the consecutive positive unit-coordinate increments (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_axis_path (f : (Fin 4 → ℕ) → ℝ) (z : Fin 4 → ℕ)
    (i : Fin 4) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.range (b - a),
      (f (anisotropicReplaceCoordinate z i (a + (k + 1))) -
        f (anisotropicReplaceCoordinate z i (a + k))) =
      f (anisotropicReplaceCoordinate z i b) -
        f (anisotropicReplaceCoordinate z i a) := by
  have ht := anisotropic_scalar_telescope
    (fun k => f (anisotropicReplaceCoordinate z i (a + k))) (b - a)
  have hab' : a + (b - a) = b := by omega
  rw [hab'] at ht
  exact ht

/-- Vertices of the finite relative anisotropic grid with coordinate bounds
`B` (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
abbrev AnisotropicGridVertex (B : Fin 4 → ℕ) :=
  (j : Fin 4) → Fin (B j + 1)

/-- The number of grid vertices is the product of the coordinate side counts
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicGridVertex_card (B : Fin 4 → ℕ) :
    Fintype.card (AnisotropicGridVertex B) = ∏ j : Fin 4, (B j + 1) := by
  simp [AnisotropicGridVertex, Fintype.card_pi]

/-- The directed positive unit edges of a finite rectangular grid, represented
by their direction and lower vertex (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
def anisotropicPositiveEdgeFamily (B : Fin 4 → ℕ) :
    Finset (Fin 4 × AnisotropicGridVertex B) :=
  Finset.univ.filter fun e => e.2 e.1 < B e.1

/-- The edge family has at most four times the number of vertices (DOV
`L:levy-est`). -/
theorem anisotropicPositiveEdgeFamily_card_le (B : Fin 4 → ℕ) :
    (anisotropicPositiveEdgeFamily B).card ≤
      4 * Fintype.card (AnisotropicGridVertex B) := by
  rw [anisotropicPositiveEdgeFamily]
  calc
    _ ≤ (Finset.univ : Finset (Fin 4 × AnisotropicGridVertex B)).card :=
      Finset.card_filter_le _ _
    _ = 4 * Fintype.card (AnisotropicGridVertex B) := by
      simp [Fintype.card_prod]

/-- The four mesh exponents sum to seven times the level (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicExponent_sum (i : Fin 4) (n : ℕ) :
    ∑ j : Fin 4, anisotropicExponent i j n = 7 * n := by
  fin_cases i <;> simp [Fin.sum_univ_four, anisotropicExponent] <;> omega

/-- The positive edge count on the relative grid is bounded uniformly in the
side widths, including zero widths (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicPositiveEdgeFamily_card_scale (i : Fin 4) (n : ℕ)
    (L : Fin 4 → ℕ) :
    (anisotropicPositiveEdgeFamily (fun j => L j * anisotropicScale i j n)).card ≤
      4 * (∏ j : Fin 4, (L j + 1)) * 2 ^ (7 * n) := by
  have hprod : (∏ j : Fin 4, (L j * anisotropicScale i j n + 1)) ≤
      ∏ j : Fin 4, ((L j + 1) * anisotropicScale i j n) := by
    apply Finset.prod_le_prod
    intro j _
    have hs : 1 ≤ anisotropicScale i j n := by
      simp only [anisotropicScale]
      exact Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hscale : (∏ j : Fin 4, anisotropicScale i j n) = 2 ^ (7 * n) := by
    simp only [anisotropicScale]
    rw [Finset.prod_pow_eq_pow_sum, anisotropicExponent_sum]
  calc
    _ ≤ 4 * Fintype.card (AnisotropicGridVertex
        (fun j => L j * anisotropicScale i j n)) := anisotropicPositiveEdgeFamily_card_le _
    _ = 4 * (∏ j : Fin 4, (L j * anisotropicScale i j n + 1)) := by
      rw [anisotropicGridVertex_card]
    _ ≤ 4 * (∏ j : Fin 4, ((L j + 1) * anisotropicScale i j n)) := by gcongr
    _ = 4 * (∏ j : Fin 4, (L j + 1)) * 2 ^ (7 * n) := by
      rw [Finset.prod_mul_distrib, hscale, mul_assoc]

/-- Points separated by at most one target mesh have ordered floor numerators
separated by at most one (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicFloor_nearby (i : Fin 4) (n : ℕ) (x y : ℝ)
    (hxy : x ≤ y) (hnear : y ≤ x + (anisotropicScale i i n : ℝ)⁻¹) :
    anisotropicFloor i i n x ≤ anisotropicFloor i i n y ∧
      anisotropicFloor i i n y ≤ anisotropicFloor i i n x + 1 := by
  have hs : 0 < (anisotropicScale i i n : ℝ) := by
    simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hmul : (anisotropicScale i i n : ℝ) * y ≤
      (anisotropicScale i i n : ℝ) * x + 1 := by
    have h := mul_le_mul_of_nonneg_left hnear (le_of_lt hs)
    have hi : (anisotropicScale i i n : ℝ) * (anisotropicScale i i n : ℝ)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hs)
    nlinarith only [h, hi]
  constructor
  · exact Int.floor_mono (mul_le_mul_of_nonneg_left hxy (le_of_lt hs))
  · have h := Int.floor_mono hmul
    rw [Int.floor_add_one] at h
    exact h

/-- The corresponding target projections are ordered and separated by at
most one mesh width (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicProjection_nearby (i : Fin 4) (n : ℕ) (x y : ℝ)
    (hxy : x ≤ y) (hnear : y ≤ x + (anisotropicScale i i n : ℝ)⁻¹) :
    anisotropicProjection i i n x ≤ anisotropicProjection i i n y ∧
      anisotropicProjection i i n y ≤ anisotropicProjection i i n x +
        (anisotropicScale i i n : ℝ)⁻¹ := by
  have hs : 0 < (anisotropicScale i i n : ℝ) := by
    simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  obtain ⟨h₁, h₂⟩ := anisotropicFloor_nearby i n x y hxy hnear
  have h₁' : (anisotropicFloor i i n x : ℝ) ≤ anisotropicFloor i i n y := by exact_mod_cast h₁
  have h₂' : (anisotropicFloor i i n y : ℝ) ≤ anisotropicFloor i i n x + 1 := by exact_mod_cast h₂
  constructor
  · exact div_le_div_of_nonneg_right h₁' (le_of_lt hs)
  · dsimp [anisotropicProjection]
    have h := div_le_div_of_nonneg_right h₂' (le_of_lt hs)
    simpa [add_div, one_div] using h

/-- A scalar vertex remains a vertex at every finer level, hence its floor
projection reproduces it (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropicProjection_vertex_finer (i j : Fin 4) (m n q : ℕ)
    (hmn : m ≤ n) :
    anisotropicProjection i j n ((q : ℝ) / anisotropicScale i j m) =
      (q : ℝ) / anisotropicScale i j m := by
  have he : anisotropicExponent i j m ≤ anisotropicExponent i j n := by
    simp only [anisotropicExponent]
    split <;> omega
  have hd : anisotropicScale i j m ∣ anisotropicScale i j n := by
    exact Nat.pow_dvd_pow 2 he
  obtain ⟨k, hk⟩ := hd
  have hp : (anisotropicScale i j m : ℝ) ≠ 0 := by
    simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hk0 : (k : ℝ) ≠ 0 := by
    have hn : (anisotropicScale i j n : ℝ) ≠ 0 := by
      simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
      positivity
    rw [hk, Nat.cast_mul] at hn
    exact (mul_ne_zero_iff.mp hn).2
  have hv : ((q : ℝ) / anisotropicScale i j m) =
      ((q * k : ℕ) : ℝ) / anisotropicScale i j n := by
    rw [hk]
    push_cast
    field_simp
  rw [hv]
  exact anisotropicProjection_vertex i j n (q * k)

/-- An ordered one-mesh comparison consists of at most one positive edge;
when the two coordinates coincide the sum is empty (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_axis_nearby_path (f : (Fin 4 → ℕ) → ℝ)
    (z : Fin 4 → ℕ) (i : Fin 4) (a b : ℕ) (hab : a ≤ b)
    (hnear : b ≤ a + 1) :
    b - a ≤ 1 ∧
      (∑ k ∈ Finset.range (b - a),
        (f (anisotropicReplaceCoordinate z i (a + (k + 1))) -
          f (anisotropicReplaceCoordinate z i (a + k)))) =
        f (anisotropicReplaceCoordinate z i b) -
          f (anisotropicReplaceCoordinate z i a) := by
  exact ⟨by omega, anisotropic_axis_path f z i a b hab⟩

/-- Floor coherence across integer-dividing meshes, supplied as a deterministic
detail for the pre-extension relative-grid argument (DV Lemma 3.3, cited by
DOV `L:levy-est`). -/
theorem anisotropicProjection_coherent (i j : Fin 4) (m n : ℕ) (x : ℝ)
    (hmn : m ≤ n) :
    anisotropicProjection i j m (anisotropicProjection i j n x) =
      anisotropicProjection i j m x := by
  have he : anisotropicExponent i j m ≤ anisotropicExponent i j n := by
    simp only [anisotropicExponent]
    split <;> omega
  have hd : anisotropicScale i j m ∣ anisotropicScale i j n := Nat.pow_dvd_pow 2 he
  obtain ⟨k, hk⟩ := hd
  have hs : (anisotropicScale i j m : ℝ) ≠ 0 := by
    simp only [anisotropicScale, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hk0 : k ≠ 0 := by
    have hn : anisotropicScale i j n ≠ 0 := by
      simp [anisotropicScale]
    rw [hk] at hn
    exact (Nat.mul_ne_zero_iff.mp hn).2
  have harg : (anisotropicScale i j m : ℝ) * anisotropicProjection i j n x =
      (anisotropicFloor i j n x : ℝ) / k := by
    dsimp [anisotropicProjection]
    rw [hk, Nat.cast_mul]
    field_simp
  have hfloor : anisotropicFloor i j m (anisotropicProjection i j n x) =
      anisotropicFloor i j m x := by
    dsimp only [anisotropicFloor]
    rw [harg, Int.floor_div_natCast, Int.floor_intCast]
    have h := Int.mul_natCast_floor_div_cancel hk0 ((anisotropicScale i j m : ℝ) * x)
    unfold anisotropicFloor
    rw [hk, Nat.cast_mul]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  change (anisotropicFloor i j m (anisotropicProjection i j n x) : ℝ) / _ = _
  rw [hfloor]
  rfl

/-- Ordered coordinate replacements expand into consecutive unit increments
(the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_unit_coordinate_path (f : (Fin 4 → ℕ) → ℝ)
    (u v : Fin 4 → ℕ) (huv : ∀ j, u j ≤ v j) :
    f v - f u = ∑ j : Fin 4, ∑ k ∈ Finset.range (v j - u j),
      (f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + (k + 1))) -
       f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + k))) := by
  -- Expand each coordinate replacement using the scalar telescoping identity.
  rw [anisotropic_coordinate_path f u v, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  let t := j.val
  have hstart : anisotropicReplaceCoordinate (anisotropicCoordinateState u v t) j (u j) =
      anisotropicCoordinateState u v t := by
    funext l
    by_cases h : l = j
    · subst l
      simp [anisotropicReplaceCoordinate, anisotropicCoordinateState, t]
    · simp [anisotropicReplaceCoordinate, h]
  have hend : anisotropicReplaceCoordinate (anisotropicCoordinateState u v t) j (v j) =
      anisotropicCoordinateState u v (t + 1) := by
    funext l
    by_cases h : l = j
    · subst l
      simp [anisotropicReplaceCoordinate, anisotropicCoordinateState, t]
    · have hne : l.val ≠ t := by
        intro he
        apply h
        apply Fin.ext
        exact he
      simp only [anisotropicReplaceCoordinate, h, ite_false, anisotropicCoordinateState]
      have heq : (l.val < t + 1) = (l.val < t) := by
        apply propext
        omega
      simp only [heq]
  have hp := anisotropic_axis_path f (anisotropicCoordinateState u v t) j (u j) (v j) (huv j)
  rw [hend, hstart] at hp
  simpa [t] using hp.symm

/-- Every unit increment in an ordered coordinate path stays in the given
rectangle (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_unit_coordinate_path_bounds (u v B : Fin 4 → ℕ)
    (huv : ∀ j, u j ≤ v j) (hv : ∀ j, v j ≤ B j)
    (j : Fin 4) (k : ℕ) (hk : k < v j - u j) :
    ∀ l, anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
        (u j + (k + 1)) l ≤ B l ∧
      anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
        (u j + k) l ≤ B l := by
  intro l
  by_cases h : l = j
  · subst l
    simp only [anisotropicReplaceCoordinate, ite_true]
    have := hv j
    omega
  · simp only [anisotropicReplaceCoordinate, h, ite_false, anisotropicCoordinateState]
    split <;> constructor <;> first | exact hv l | exact (huv l).trans (hv l)

/-- Natural floor numerators of a point in a relative grid (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
noncomputable def anisotropicFloorVector (i : Fin 4) (n : ℕ) (x : Fin 4 → ℝ) :
    Fin 4 → ℕ := fun j => (anisotropicFloor i j n (x j)).toNat

/-- The coarse floor numerators embedded into the next grid (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
noncomputable def anisotropicEmbeddedFloorVector (i : Fin 4) (n : ℕ)
    (x : Fin 4 → ℝ) : Fin 4 → ℕ :=
  fun j => (if j = i then 2 else 4) * anisotropicFloorVector i n x j

/-- The embedded coarse and fine floor numerators are ordered and bounded,
with at most one target move and three other moves (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_refinement_vector_bounds (i : Fin 4) (n : ℕ)
    (L : Fin 4 → ℕ) (x : Fin 4 → ℝ)
    (hx0 : ∀ j, 0 ≤ x j) (hxL : ∀ j, x j ≤ L j) :
    ∀ j, anisotropicEmbeddedFloorVector i n x j ≤ anisotropicFloorVector i (n + 1) x j ∧
      anisotropicFloorVector i (n + 1) x j ≤ L j * anisotropicScale i j (n + 1) ∧
      anisotropicFloorVector i (n + 1) x j - anisotropicEmbeddedFloorVector i n x j ≤
        (if j = i then 1 else 3) := by
  intro j
  -- Convert the nonnegative integer floor bounds to natural numerators.
  have hc := anisotropicFloor_bounds i j n (L j) (x j) (hx0 j) (hxL j)
  have hf := anisotropicFloor_bounds i j (n + 1) (L j) (x j) (hx0 j) (hxL j)
  have hc' : ((anisotropicFloor i j n (x j)).toNat : ℤ) = anisotropicFloor i j n (x j) :=
    Int.toNat_of_nonneg hc.1
  have hf' : ((anisotropicFloor i j (n + 1) (x j)).toNat : ℤ) =
      anisotropicFloor i j (n + 1) (x j) := Int.toNat_of_nonneg hf.1
  by_cases h : j = i
  · subst j
    have hr := anisotropicFloor_refinement_target i n (x i)
    simp only [anisotropicEmbeddedFloorVector, anisotropicFloorVector, ite_true]
    constructor
    · omega
    constructor <;> omega
  · have hr := anisotropicFloor_refinement_other i j h n (x j)
    simp only [anisotropicEmbeddedFloorVector, anisotropicFloorVector, h, ite_false]
    constructor
    · omega
    constructor <;> omega

/-- On the relative grid, refinement of a projected point telescopes along
positive unit-coordinate edges with bounded numbers of moves. This floor-based
pre-extension path is the deterministic counterpart of the grid comparison in
DV Lemma 3.3, cited by DOV `L:levy-est`. -/
theorem anisotropic_refinement_path (i : Fin 4) (n : ℕ) (L : Fin 4 → ℕ)
    (x : Fin 4 → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hxL : ∀ j, x j ≤ L j)
    (f : (Fin 4 → ℕ) → ℝ) :
    let u := anisotropicEmbeddedFloorVector i n x
    let v := anisotropicFloorVector i (n + 1) x
    (∀ j, v j - u j ≤ if j = i then 1 else 3) ∧
    (∀ j k, k < v j - u j → ∀ l,
      anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
        (u j + (k + 1)) l ≤ L l * anisotropicScale i l (n + 1) ∧
      anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
        (u j + k) l ≤ L l * anisotropicScale i l (n + 1)) ∧
    f v - f u = ∑ j : Fin 4, ∑ k ∈ Finset.range (v j - u j),
      (f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + (k + 1))) -
       f (anisotropicReplaceCoordinate (anisotropicCoordinateState u v j.val) j
          (u j + k))) := by
  dsimp only
  -- Apply the ordered path to the coarse and fine floor vectors.
  have h := anisotropic_refinement_vector_bounds i n L x hx0 hxL
  refine ⟨fun j => (h j).2.2, ?_, anisotropic_unit_coordinate_path f _ _ (fun j => (h j).1)⟩
  exact fun j k hk => anisotropic_unit_coordinate_path_bounds _ _ _
    (fun l => (h l).1) (fun l => (h l).2.1) j k hk

/-- Nearby points that agree off the target axis project to either the same
vertex or the endpoints of one positive target edge (the relative-grid geometry of DV Lemma 3.3, cited in DOV `L:levy-est`). -/
theorem anisotropic_nearby_path (i : Fin 4) (n : ℕ) (L : Fin 4 → ℕ)
    (x y : Fin 4 → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hxL : ∀ j, x j ≤ L j)
    (hy0 : 0 ≤ y i) (hyL : y i ≤ L i)
    (hother : ∀ j, j ≠ i → y j = x j)
    (hxy : x i ≤ y i)
    (hnear : y i ≤ x i + (anisotropicScale i i n : ℝ)⁻¹)
    (f : (Fin 4 → ℕ) → ℝ) :
    let u := anisotropicFloorVector i n x
    let v := anisotropicFloorVector i n y
    u i ≤ v i ∧ v i - u i ≤ 1 ∧
    (∀ j, u j ≤ L j * anisotropicScale i j n ∧ v j ≤ L j * anisotropicScale i j n) ∧
    (∑ k ∈ Finset.range (v i - u i),
      (f (anisotropicReplaceCoordinate u i (u i + (k + 1))) -
        f (anisotropicReplaceCoordinate u i (u i + k)))) = f v - f u := by
  dsimp only
  -- The target floor increases by at most one; other coordinates agree.
  have hfx := anisotropicFloor_bounds i i n (L i) (x i) (hx0 i) (hxL i)
  have hfy := anisotropicFloor_bounds i i n (L i) (y i) hy0 hyL
  have hn := anisotropicFloor_nearby i n (x i) (y i) hxy hnear
  have hcx : ((anisotropicFloor i i n (x i)).toNat : ℤ) =
      anisotropicFloor i i n (x i) := Int.toNat_of_nonneg hfx.1
  have hcy : ((anisotropicFloor i i n (y i)).toNat : ℤ) =
      anisotropicFloor i i n (y i) := Int.toNat_of_nonneg hfy.1
  have hab : anisotropicFloorVector i n x i ≤ anisotropicFloorVector i n y i := by
    dsimp [anisotropicFloorVector]
    omega
  have hdiff : anisotropicFloorVector i n y i - anisotropicFloorVector i n x i ≤ 1 := by
    dsimp [anisotropicFloorVector]
    omega
  have hv : anisotropicReplaceCoordinate (anisotropicFloorVector i n x) i
      (anisotropicFloorVector i n y i) = anisotropicFloorVector i n y := by
    funext j
    by_cases h : j = i
    · subst j
      simp [anisotropicReplaceCoordinate]
    · simp [anisotropicReplaceCoordinate, h, anisotropicFloorVector, hother j h]
  have hu : anisotropicReplaceCoordinate (anisotropicFloorVector i n x) i
      (anisotropicFloorVector i n x i) = anisotropicFloorVector i n x := by
    funext j
    by_cases h : j = i <;> simp [anisotropicReplaceCoordinate, h]
  refine ⟨hab, hdiff, ?_, ?_⟩
  · intro j
    have hb := anisotropicFloor_bounds i j n (L j) (x j) (hx0 j) (hxL j)
    have hc : ((anisotropicFloor i j n (x j)).toNat : ℤ) =
        anisotropicFloor i j n (x j) := Int.toNat_of_nonneg hb.1
    have huj : anisotropicFloorVector i n x j ≤ L j * anisotropicScale i j n := by
      dsimp [anisotropicFloorVector]
      omega
    refine ⟨huj, ?_⟩
    by_cases h : j = i
    · subst j
      dsimp [anisotropicFloorVector]
      omega
    · simpa [anisotropicFloorVector, hother j h] using huj
  -- The single-axis telescope includes the empty sum when the floors agree.
  · have hp := anisotropic_axis_path f (anisotropicFloorVector i n x) i
      (anisotropicFloorVector i n x i) (anisotropicFloorVector i n y i) hab
    rw [hv, hu] at hp
    exact hp

end PathLaws
