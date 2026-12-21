/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTwoTimeTail

/-! # Brownian temporal grid interpolation -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The affine interpolation of two values, used in the grid interpolation of
`brownian_public_two_time_increment_tail` (DOV §11). -/
def temporalGridAffine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (u : ℝ) : E := (1 - u) • a + u • b

/-- The literal bilinear interpolation of four grid values in DOV §11,
with the temporal coordinates represented by their fractions in one cell. -/
def temporalGridBilinear (a00 a10 a01 a11 u v : ℝ) : ℝ :=
  (1 - u) * (1 - v) * a00 + u * (1 - v) * a10 +
    (1 - u) * v * a01 + u * v * a11

/-- The four weights of `temporalGridBilinear` are nonnegative and sum to one
on the closed cell (DOV §11). -/
theorem temporalGridBilinear_weights (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (1-u)*(1-v) ∧ 0 ≤ u*(1-v) ∧ 0 ≤ (1-u)*v ∧ 0 ≤ u*v ∧
      (1-u)*(1-v) + u*(1-v) + (1-u)*v + u*v = 1 := by
  -- Each factor is nonnegative on the closed cell; expand the sum.
  refine ⟨mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1),
    mul_nonneg hu0 (sub_nonneg.mpr hv1), mul_nonneg (sub_nonneg.mpr hu1) hv0,
    mul_nonneg hu0 hv0, ?_⟩
  ring

/-- Bilinear interpolation recovers all four grid values (DOV §11 and
`brownian_public_two_time_increment_tail`). -/
theorem temporalGridBilinear_vertices (a00 a10 a01 a11 : ℝ) :
    temporalGridBilinear a00 a10 a01 a11 0 0 = a00 ∧
    temporalGridBilinear a00 a10 a01 a11 1 0 = a10 ∧
    temporalGridBilinear a00 a10 a01 a11 0 1 = a01 ∧
    temporalGridBilinear a00 a10 a01 a11 1 1 = a11 := by
  -- At a vertex exactly one weight is one.
  simp [temporalGridBilinear]

/-- Neighboring cells with the same two values on their common edge agree
there (DOV §11). -/
theorem temporalGridBilinear_shared_edges (a00 a10 a01 a11 b10 b11 b01 : ℝ)
    (u v : ℝ) :
    temporalGridBilinear a00 a10 a01 a11 1 v =
      temporalGridBilinear a10 b10 a11 b11 0 v ∧
    temporalGridBilinear a00 a10 a01 a11 u 1 =
      temporalGridBilinear a01 a11 b01 b11 u 0 := by
  -- The two unused corners have zero weight on each common edge.
  simp [temporalGridBilinear]

/-- Bilinear interpolation preserves measurability of the four grid readouts
used in `brownian_public_two_time_increment_tail` (DOV §11). -/
theorem measurable_temporalGridBilinear {Ω : Type*} [MeasurableSpace Ω]
    (a00 a10 a01 a11 : Ω → ℝ) (u v : ℝ)
    (h00 : Measurable a00) (h10 : Measurable a10)
    (h01 : Measurable a01) (h11 : Measurable a11) :
    Measurable (fun ω => temporalGridBilinear (a00 ω) (a10 ω) (a01 ω) (a11 ω) u v) := by
  -- A fixed linear combination of measurable corner readouts is measurable.
  exact (((measurable_const.mul h00).add (measurable_const.mul h10)).add
    (measurable_const.mul h01)).add (measurable_const.mul h11)

/-- In one mesh interval the affine increment is the fraction of the edge
increment, in any real normed vector space (DOV §11). -/
theorem norm_temporalGridAffine_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : E) (u v : ℝ) :
    ‖temporalGridAffine a b u - temporalGridAffine a b v‖ = |u - v| * ‖b - a‖ := by
  -- Factor the difference into the change in fraction and the mesh edge.
  have h : temporalGridAffine a b u - temporalGridAffine a b v = (u-v) • (b-a) := by
    simp only [temporalGridAffine, sub_smul, smul_sub, one_smul]
    abel
  rw [h, norm_smul, Real.norm_eq_abs]

/-- Splitting two interpolated values at the intervening mesh vertices gives
three terms, valid for adjacent and separated cells alike (DOV §11). -/
theorem norm_temporalGridAffine_split {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b c d : E) (u v : ℝ) :
    ‖temporalGridAffine a b u - temporalGridAffine c d v‖ ≤
      |u - 1| * ‖b - a‖ + ‖b - c‖ + |v| * ‖d - c‖ := by
  -- Split at the two internal vertices and apply the triangle inequality.
  have hsplit : temporalGridAffine a b u - temporalGridAffine c d v =
      (temporalGridAffine a b u - b) + (b - c) + (c - temporalGridAffine c d v) := by
    abel
  have hleft : ‖temporalGridAffine a b u - b‖ = |u - 1| * ‖b - a‖ := by
    simpa [temporalGridAffine] using norm_temporalGridAffine_sub a b u 1
  have hright : ‖c - temporalGridAffine c d v‖ = |v| * ‖d - c‖ := by
    simpa [temporalGridAffine, abs_neg] using norm_temporalGridAffine_sub c d 0 v
  rw [hsplit]
  calc
    ‖(temporalGridAffine a b u - b) + (b - c) + (c - temporalGridAffine c d v)‖ ≤
        (‖temporalGridAffine a b u - b‖ + ‖b - c‖) +
          ‖c - temporalGridAffine c d v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = _ := by rw [hleft, hright]

/-- A partial mesh interval is controlled by its length to the one-sixth power
in the interpolation argument of DOV §11. -/
theorem temporalGrid_fraction_rpow (δ q : ℝ) (hδ : 0 < δ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : q * δ ^ ((1 : ℝ) / 6) ≤ (δ * q) ^ ((1 : ℝ) / 6) := by
  -- Compare the fraction with its one-sixth power and factor the product.
  have hq : q ≤ q ^ ((1 : ℝ) / 6) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        (by norm_num : (1 : ℝ) / 6 ≤ 1))
  rw [Real.mul_rpow hδ.le hq0]
  nlinarith only [mul_nonneg (Real.rpow_nonneg hδ.le ((1 : ℝ) / 6)) (sub_nonneg.mpr hq)]

/-- Uniform one-dimensional mesh interpolation estimate from the grid
increment bound, in any real normed vector space (DOV §11). The two cell
coordinates are ordered; adjacent cells and coincident positions are included. -/
theorem norm_temporalGridAffine_mesh {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℕ → E) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (i j : ℕ) (hij : i ≤ j)
    (hgrid : ∀ a b : ℕ, i ≤ a → b ≤ j+1 → a ≤ b → ‖f b - f a‖ ≤
      C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6)) (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (horder : (i : ℝ) + u ≤ (j : ℝ) + v) :
    ‖temporalGridAffine (f i) (f (i+1)) u -
      temporalGridAffine (f j) (f (j+1)) v‖ ≤
      3 * C * (δ * (((j : ℝ) + v) - ((i : ℝ) + u))) ^ ((1 : ℝ) / 6) := by
  have hedge (k : ℕ) (hki : i ≤ k) (hkj : k ≤ j) : ‖f (k+1) - f k‖ ≤ C * δ ^ ((1 : ℝ) / 6) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] using
      hgrid k (k+1) hki (by omega) (Nat.le_succ k)
  have hH : 0 ≤ δ * (((j : ℝ) + v) - ((i : ℝ) + u)) :=
    mul_nonneg hδ.le (sub_nonneg.mpr horder)
  by_cases heq : i = j
  · -- One cell: its fraction difference is at most one.
    subst j
    have huv : u ≤ v := by linarith
    have hq0 : 0 ≤ v-u := sub_nonneg.mpr huv
    have hq1 : v-u ≤ 1 := by linarith
    have hfrac := temporalGrid_fraction_rpow δ (v-u) hδ hq0 hq1
    have hnorm := hedge i (le_refl _) (le_refl _)
    rw [norm_temporalGridAffine_sub, abs_of_nonpos (sub_nonpos.mpr huv)]
    have hpow := Real.rpow_nonneg hH ((1 : ℝ) / 6)
    have : δ * (((i : ℝ) + v) - ((i : ℝ) + u)) = δ * (v-u) := by ring
    rw [this] at hpow ⊢
    nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hnorm),
      mul_nonneg hC (sub_nonneg.mpr hfrac), mul_nonneg hC hpow]
  · -- Distinct cells: split into the two partial edges and the middle grid span.
    have hsucc : i+1 ≤ j := by omega
    have hcast : ((i+1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hsucc
    have hmiddle0 : 0 ≤ δ * ((j : ℝ) - ((i+1 : ℕ) : ℝ)) :=
      mul_nonneg hδ.le (sub_nonneg.mpr hcast)
    have hleft0 : 0 ≤ δ * (1-u) := mul_nonneg hδ.le (sub_nonneg.mpr hu1)
    have hright0 : 0 ≤ δ * v := mul_nonneg hδ.le hv0
    have hleft : δ * (1-u) ≤ δ * (((j : ℝ) + v) - ((i : ℝ) + u)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      push_cast at hcast
      linarith
    have hright : δ * v ≤ δ * (((j : ℝ) + v) - ((i : ℝ) + u)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      push_cast at hcast
      linarith
    have hmiddle : δ * ((j : ℝ) - ((i+1 : ℕ) : ℝ)) ≤
        δ * (((j : ℝ) + v) - ((i : ℝ) + u)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      push_cast
      linarith
    have hpL := Real.rpow_le_rpow hleft0 hleft (by norm_num : (0 : ℝ) ≤ 1/6)
    have hpR := Real.rpow_le_rpow hright0 hright (by norm_num : (0 : ℝ) ≤ 1/6)
    have hpM := Real.rpow_le_rpow hmiddle0 hmiddle (by norm_num : (0 : ℝ) ≤ 1/6)
    have hfL := temporalGrid_fraction_rpow δ (1-u) hδ (sub_nonneg.mpr hu1) (by linarith)
    have hfR := temporalGrid_fraction_rpow δ v hδ hv0 hv1
    have hm := hgrid (i+1) j (by omega) (by omega) hsucc
    have hs := norm_temporalGridAffine_split (f i) (f (i+1)) (f j) (f (j+1)) u v
    rw [abs_of_nonpos (sub_nonpos.mpr hu1), abs_of_nonneg hv0, norm_sub_rev (f (i+1)) (f j)] at hs
    have he1 := hedge i (le_refl _) hij
    have he2 := hedge j hij (le_refl _)
    nlinarith only [hs, hm, mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr he1),
      mul_nonneg hv0 (sub_nonneg.mpr he2), mul_nonneg hC (sub_nonneg.mpr hfL),
      mul_nonneg hC (sub_nonneg.mpr hfR), mul_nonneg hC (sub_nonneg.mpr hpL),
      mul_nonneg hC (sub_nonneg.mpr hpR), mul_nonneg hC (sub_nonneg.mpr hpM)]


/-- A convex affine combination does not increase a common norm bound, as used
for the untouched coordinate in the DOV §11 interpolation argument. -/
theorem norm_temporalGridAffine_difference_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b c d : E) (u K : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : ‖a - c‖ ≤ K) (hb : ‖b - d‖ ≤ K) :
    ‖temporalGridAffine a b u - temporalGridAffine c d u‖ ≤ K := by
  -- Subtract cornerwise and use convexity of the norm.
  have heq : temporalGridAffine a b u - temporalGridAffine c d u =
      (1-u) • (a-c) + u • (b-d) := by
    simp only [temporalGridAffine, smul_sub]
    abel
  rw [heq]
  calc
    ‖(1-u) • (a-c) + u • (b-d)‖ ≤ ‖(1-u) • (a-c)‖ + ‖u • (b-d)‖ := norm_add_le _ _
    _ = (1-u) * ‖a-c‖ + u * ‖b-d‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hu1), abs_of_nonneg hu0]
    _ ≤ (1-u) * K + u * K := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu1))
      (mul_le_mul_of_nonneg_left hb hu0)
    _ = K := by ring

/-- Two coordinate moves give a uniform bilinear mesh estimate from uniform
coordinatewise grid increments, in a real normed space (DOV §11). -/
theorem norm_temporalGridBilinear_mesh {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℕ → ℕ → E) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l)
    (hx : ∀ a b r : ℕ, i ≤ a → b ≤ j+1 → a ≤ b → k ≤ r → r ≤ k+1 →
      ‖f b r - f a r‖ ≤ C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6))
    (hy : ∀ a b r : ℕ, k ≤ a → b ≤ l+1 → a ≤ b → j ≤ r → r ≤ j+1 →
      ‖f r b - f r a‖ ≤ C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6))
    (u v u' v' : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hu'0 : 0 ≤ u') (hu'1 : u' ≤ 1) (hv'0 : 0 ≤ v') (hv'1 : v' ≤ 1)
    (hxorder : (i : ℝ) + u ≤ (j : ℝ) + u')
    (hyorder : (k : ℝ) + v ≤ (l : ℝ) + v') :
    ‖temporalGridAffine (temporalGridAffine (f i k) (f (i+1) k) u)
        (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u) v -
      temporalGridAffine (temporalGridAffine (f j l) (f (j+1) l) u')
        (temporalGridAffine (f j (l+1)) (f (j+1) (l+1)) u') v'‖ ≤
      3 * C * (δ * (((j : ℝ) + u') - ((i : ℝ) + u))) ^ ((1 : ℝ) / 6) +
      3 * C * (δ * (((l : ℝ) + v') - ((k : ℝ) + v))) ^ ((1 : ℝ) / 6) := by
  -- Move the first coordinate at each corner of the second cell.
  let X := 3 * C * (δ * (((j : ℝ) + u') - ((i : ℝ) + u))) ^ ((1 : ℝ) / 6)
  let Y := 3 * C * (δ * (((l : ℝ) + v') - ((k : ℝ) + v))) ^ ((1 : ℝ) / 6)
  have hfirst (r : ℕ) (hkr : k ≤ r) (hrk : r ≤ k+1) :
      ‖temporalGridAffine (f i r) (f (i+1) r) u -
        temporalGridAffine (f j r) (f (j+1) r) u'‖ ≤ X :=
    norm_temporalGridAffine_mesh (fun q => f q r) δ C hδ hC
      i j hij (fun a b ha hb hab => hx a b r ha hb hab hkr hrk) u u' hu0 hu1 hu'0 hu'1 hxorder
  -- Interpolate the second-coordinate grid bounds using convexity.
  have hsecondGrid (a b : ℕ) (ha : k ≤ a) (hb : b ≤ l+1) (hab : a ≤ b) :
      ‖temporalGridAffine (f j b) (f (j+1) b) u' -
        temporalGridAffine (f j a) (f (j+1) a) u'‖ ≤
        C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6) :=
    norm_temporalGridAffine_difference_le _ _ _ _ u' _ hu'0 hu'1
      (hy a b j ha hb hab (le_refl _) (by omega))
      (hy a b (j+1) ha hb hab (by omega) (le_refl _))
  have hsecond := norm_temporalGridAffine_mesh
    (fun r => temporalGridAffine (f j r) (f (j+1) r) u') δ C hδ hC
    k l hkl hsecondGrid v v' hv0 hv1 hv'0 hv'1 hyorder
  have hmove := norm_temporalGridAffine_difference_le
    (temporalGridAffine (f i k) (f (i+1) k) u)
    (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u)
    (temporalGridAffine (f j k) (f (j+1) k) u')
    (temporalGridAffine (f j (k+1)) (f (j+1) (k+1)) u') v X hv0 hv1
    (hfirst k (le_refl _) (by omega)) (hfirst (k+1) (by omega) (le_refl _))
  -- Add the two coordinate moves.
  have hsplit : temporalGridAffine (temporalGridAffine (f i k) (f (i+1) k) u)
      (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u) v -
      temporalGridAffine (temporalGridAffine (f j l) (f (j+1) l) u')
        (temporalGridAffine (f j (l+1)) (f (j+1) (l+1)) u') v' =
      (temporalGridAffine (temporalGridAffine (f i k) (f (i+1) k) u)
        (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u) v -
       temporalGridAffine (temporalGridAffine (f j k) (f (j+1) k) u')
        (temporalGridAffine (f j (k+1)) (f (j+1) (k+1)) u') v) +
      (temporalGridAffine (temporalGridAffine (f j k) (f (j+1) k) u')
        (temporalGridAffine (f j (k+1)) (f (j+1) (k+1)) u') v -
       temporalGridAffine (temporalGridAffine (f j l) (f (j+1) l) u')
        (temporalGridAffine (f j (l+1)) (f (j+1) (l+1)) u') v') := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hmove hsecond)


/-- The finite-mesh affine estimate in either order, with bounds needed only
up to the last supported vertex (DOV §11). -/
theorem norm_temporalGridAffine_mesh_unordered {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℕ → E) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (N : ℕ) (hgrid : ∀ a b : ℕ, b ≤ N → a ≤ b → ‖f b - f a‖ ≤
      C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6))
    (i j : ℕ) (hi : i+1 ≤ N) (hj : j+1 ≤ N)
    (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ‖temporalGridAffine (f i) (f (i+1)) u - temporalGridAffine (f j) (f (j+1)) v‖ ≤
      3*C*(δ * |((j : ℝ)+v)-((i : ℝ)+u)|) ^ ((1 : ℝ)/6) := by
  -- Order the actual cell positions, then reverse the norm if necessary.
  by_cases hf : i ≤ j ∧ (i : ℝ)+u ≤ (j : ℝ)+v
  · have hm := norm_temporalGridAffine_mesh f δ C hδ hC i j hf.1
      (fun a b _ hb hab => hgrid a b (by omega) hab) u v hu0 hu1 hv0 hv1 hf.2
    simpa only [abs_of_nonneg (sub_nonneg.mpr hf.2)] using hm
  · have hji : j ≤ i := by
      by_contra hn
      have hn' : i+1 ≤ j := by omega
      have hr : ((i+1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hn'
      push_cast at hr
      apply hf
      constructor
      · omega
      · linarith
    have hpos' : (j : ℝ)+v ≤ (i : ℝ)+u := by
      by_cases hEq : i = j
      · subst j
        have hnot : ¬ (i : ℝ)+u ≤ (i : ℝ)+v := by
          intro h
          exact hf ⟨le_refl _, h⟩
        exact le_of_not_ge hnot
      · have hn' : j+1 ≤ i := by omega
        have hr : ((j+1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hn'
        push_cast at hr
        linarith
    have hm := norm_temporalGridAffine_mesh f δ C hδ hC j i hji
      (fun a b _ hb hab => hgrid a b (by omega) hab) v u hv0 hv1 hu0 hu1 hpos'
    rw [norm_sub_rev] at hm
    rw [abs_of_nonpos (sub_nonpos.mpr hpos')]
    convert hm using 1; congr 2; ring

/-- The bilinear finite-mesh estimate in either coordinate order, from
coordinatewise grid bounds on a finite rectangle (DOV §11). -/
theorem norm_temporalGridBilinear_mesh_unordered {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℕ → ℕ → E) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (N M : ℕ)
    (hx : ∀ a b r : ℕ, b ≤ N → r ≤ M → a ≤ b → ‖f b r - f a r‖ ≤
      C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6))
    (hy : ∀ a b r : ℕ, b ≤ M → r ≤ N → a ≤ b → ‖f r b - f r a‖ ≤
      C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6))
    (i j k l : ℕ) (hi : i+1 ≤ N) (hj : j+1 ≤ N) (hk : k+1 ≤ M) (hl : l+1 ≤ M)
    (u v u' v' : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hu'0 : 0 ≤ u') (hu'1 : u' ≤ 1) (hv'0 : 0 ≤ v') (hv'1 : v' ≤ 1) :
    ‖temporalGridAffine (temporalGridAffine (f i k) (f (i+1) k) u)
        (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u) v -
      temporalGridAffine (temporalGridAffine (f j l) (f (j+1) l) u')
        (temporalGridAffine (f j (l+1)) (f (j+1) (l+1)) u') v'‖ ≤
      3*C*(δ * |((j : ℝ)+u')-((i : ℝ)+u)|) ^ ((1 : ℝ)/6) +
      3*C*(δ * |((l : ℝ)+v')-((k : ℝ)+v)|) ^ ((1 : ℝ)/6) := by
  -- Move the first coordinate using the symmetric one-dimensional estimate.
  let X := 3*C*(δ * |((j : ℝ)+u')-((i : ℝ)+u)|) ^ ((1 : ℝ)/6)
  let Y := 3*C*(δ * |((l : ℝ)+v')-((k : ℝ)+v)|) ^ ((1 : ℝ)/6)
  have hfirst (r : ℕ) (hr : r ≤ M) :
      ‖temporalGridAffine (f i r) (f (i+1) r) u -
        temporalGridAffine (f j r) (f (j+1) r) u'‖ ≤ X :=
    norm_temporalGridAffine_mesh_unordered (fun a => f a r) δ C hδ hC N
      (fun a b hb hab => hx a b r hb hr hab) i j hi hj u u' hu0 hu1 hu'0 hu'1
  -- Convexly combine grid increments before moving the second coordinate.
  have hsecondGrid (a b : ℕ) (hb : b ≤ M) (hab : a ≤ b) :
      ‖temporalGridAffine (f j b) (f (j+1) b) u' -
        temporalGridAffine (f j a) (f (j+1) a) u'‖ ≤
        C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6) :=
    norm_temporalGridAffine_difference_le _ _ _ _ u' _ hu'0 hu'1
      (hy a b j hb (by omega) hab) (hy a b (j+1) hb hj hab)
  have hsecond := norm_temporalGridAffine_mesh_unordered
    (fun r => temporalGridAffine (f j r) (f (j+1) r) u') δ C hδ hC M
    hsecondGrid k l hk hl v v' hv0 hv1 hv'0 hv'1
  have hmove := norm_temporalGridAffine_difference_le
    (temporalGridAffine (f i k) (f (i+1) k) u)
    (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u)
    (temporalGridAffine (f j k) (f (j+1) k) u')
    (temporalGridAffine (f j (k+1)) (f (j+1) (k+1)) u') v X hv0 hv1
    (hfirst k (by omega)) (hfirst (k+1) hk)
  -- The triangle inequality joins the two coordinate moves.
  have hsplit : temporalGridAffine (temporalGridAffine (f i k) (f (i+1) k) u)
      (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u) v -
      temporalGridAffine (temporalGridAffine (f j l) (f (j+1) l) u')
        (temporalGridAffine (f j (l+1)) (f (j+1) (l+1)) u') v' =
      (temporalGridAffine (temporalGridAffine (f i k) (f (i+1) k) u)
        (temporalGridAffine (f i (k+1)) (f (i+1) (k+1)) u) v -
       temporalGridAffine (temporalGridAffine (f j k) (f (j+1) k) u')
        (temporalGridAffine (f j (k+1)) (f (j+1) (k+1)) u') v) +
      (temporalGridAffine (temporalGridAffine (f j k) (f (j+1) k) u')
        (temporalGridAffine (f j (k+1)) (f (j+1) (k+1)) u') v -
       temporalGridAffine (temporalGridAffine (f j l) (f (j+1) l) u')
        (temporalGridAffine (f j (l+1)) (f (j+1) (l+1)) u') v') := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hmove hsecond)


/-- The literal centered readout at a vertex of a grid-aligned closed temporal
rectangle, retaining the physical endpoints and centering in
`brownianPublicGridReadout` (DOV §11). -/
noncomputable def brownianTemporalRectangleGrid {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (b n x y t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
    (hb : 0 < b) (hn : 1 ≤ n) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hgap : ∀ i : Fin (N + 1), ∀ j : Fin (M + 1),
      1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
    (hupper : ∀ i : Fin (N + 1), ∀ j : Fin (M + 1),
      (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
    (hℓ : ∀ i : Fin (N + 1), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) =
      -n * (t₀ + (i.val : ℝ)/n))
    (hk : ∀ j : Fin (M + 1), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) =
      -n * (s₀ + (j.val : ℝ)/n))
    (i : Fin (N + 1)) (j : Fin (M + 1)) (ω : Ω) : ℝ :=
  brownianPublicGridReadout B b n x y (t₀ + (i.val : ℝ)/n) (s₀ + (j.val : ℝ)/n)
    (ℓ₀ - (i.val : ℤ)) (k₀ - (j.val : ℤ)) hb hn (hgap i j) (hupper i j)
    hx hy hscale (hℓ i) (hk j) ω

/-- The guarded rectangle readout is exactly the accepted centered grid
readout, with its actual physical endpoints (DOV §11). -/
theorem brownianTemporalRectangleGrid_eq {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (b n x y t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
    (hb : 0 < b) (hn : 1 ≤ n) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hgap : ∀ i : Fin (N + 1), ∀ j : Fin (M + 1),
      1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
    (hupper : ∀ i : Fin (N + 1), ∀ j : Fin (M + 1),
      (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
    (hℓ : ∀ i : Fin (N + 1), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) =
      -n * (t₀ + (i.val : ℝ)/n))
    (hk : ∀ j : Fin (M + 1), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) =
      -n * (s₀ + (j.val : ℝ)/n))
    (i : Fin (N + 1)) (j : Fin (M + 1)) (ω : Ω) :
    brownianTemporalRectangleGrid B b n x y t₀ s₀ ℓ₀ k₀ N M hb hn hx hy hscale
      hgap hupper hℓ hk i j ω =
    brownianPublicGridReadout B b n x y (t₀ + (i.val : ℝ)/n) (s₀ + (j.val : ℝ)/n)
      (ℓ₀ - (i.val : ℤ)) (k₀ - (j.val : ℤ)) hb hn (hgap i j) (hupper i j)
      hx hy hscale (hℓ i) (hk j) ω := by
  -- The rectangle uses the accepted readout without changing its arguments.
  rfl


/-- A finite rectangle of readouts has the stated representatives in normed
Lp whenever its corners satisfy the grid moment input (DOV §11 and
`brownianTemporalRectangleGrid`). -/
theorem temporalRectangle_toLp_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ENNReal) (N M : ℕ)
    (F : Fin (N + 1) → Fin (M + 1) → Ω → ℝ)
    (hF : ∀ i j, MemLp (F i j) p μ) (i : Fin (N + 1)) (j : Fin (M + 1)) :
    (hF i j).toLp (F i j) =ᵐ[μ] F i j := by
  -- The canonical Lp class agrees almost everywhere with its readout.
  exact (hF i j).coeFn_toLp

/-- Evaluation of an Lp affine combination agrees with the affine combination
of its representatives, as used in `norm_temporalGridBilinear_mesh_unordered`. -/
theorem temporalGridAffine_coe_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ENNReal} (a b : Lp ℝ p μ) (f g : Ω → ℝ)
    (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g) (u : ℝ) :
    temporalGridAffine a b u =ᵐ[μ] fun ω => temporalGridAffine (f ω) (g ω) u := by
  -- Evaluate addition and scalar multiplication before substituting representatives.
  filter_upwards [Lp.coeFn_add ((1-u) • a) (u • b), Lp.coeFn_smul (1-u) a,
    Lp.coeFn_smul u b, ha, hb] with ω hadd hleft hright ha' hb'
  change (((1-u) • a + u • b : Lp ℝ p μ) : Ω → ℝ) ω = _ at hadd
  rw [temporalGridAffine, hadd]
  change ((1-u) • a : Lp ℝ p μ) ω + ((u • b : Lp ℝ p μ) ω) = _
  rw [hleft, hright]
  change (1-u) * a ω + u * b ω = _
  rw [ha', hb']
  rfl

/-- The Lp bilinear interpolation evaluates to the literal scalar interpolation
of four representatives, by `temporalGridAffine_coe_ae`. -/
theorem temporalGridBilinear_coe_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ENNReal} (a b c d : Lp ℝ p μ)
    (f g h q : Ω → ℝ) (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g)
    (hc : c =ᵐ[μ] h) (hd : d =ᵐ[μ] q) (u v : ℝ) :
    temporalGridAffine (temporalGridAffine a b u) (temporalGridAffine c d u) v =ᵐ[μ]
      fun ω => temporalGridBilinear (f ω) (g ω) (h ω) (q ω) u v := by
  -- Evaluate the two horizontal interpolations and then the vertical one.
  have hleft := temporalGridAffine_coe_ae a b f g ha hb u
  have hright := temporalGridAffine_coe_ae c d h q hc hd u
  filter_upwards [temporalGridAffine_coe_ae _ _ _ _ hleft hright v] with ω hω
  rw [hω]
  simp only [temporalGridAffine, temporalGridBilinear, smul_eq_mul]
  ring

/-- The unordered Lp mesh estimate and its scalar increment representative,
from `norm_temporalGridBilinear_mesh_unordered` (DOV §11). -/
theorem temporalGridBilinear_lp_mesh {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ENNReal} [Fact (1 ≤ p)]
    (g : ℕ → ℕ → Ω → ℝ) (V : ℕ → ℕ → Lp ℝ p μ)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) (N M : ℕ)
    (hV : ∀ a b, a ≤ N → b ≤ M → V a b =ᵐ[μ] g a b)
    (hx : ∀ a b r : ℕ, b ≤ N → r ≤ M → a ≤ b → ‖V b r - V a r‖ ≤
      C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6))
    (hy : ∀ a b r : ℕ, b ≤ M → r ≤ N → a ≤ b → ‖V r b - V r a‖ ≤
      C * (δ * ((b : ℝ) - (a : ℝ))) ^ ((1 : ℝ) / 6))
    (i j k l : ℕ) (hi : i+1 ≤ N) (hj : j+1 ≤ N) (hk : k+1 ≤ M) (hl : l+1 ≤ M)
    (u v u' v' : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hu'0 : 0 ≤ u') (hu'1 : u' ≤ 1) (hv'0 : 0 ≤ v') (hv'1 : v' ≤ 1) :
    ∃ W : Lp ℝ p μ, W =ᵐ[μ] (fun ω =>
      temporalGridBilinear (g i k ω) (g (i+1) k ω) (g i (k+1) ω) (g (i+1) (k+1) ω) u v -
      temporalGridBilinear (g j l ω) (g (j+1) l ω) (g j (l+1) ω) (g (j+1) (l+1) ω) u' v') ∧
      ‖W‖ ≤ 3*C*(δ * |((j : ℝ)+u')-((i : ℝ)+u)|) ^ ((1 : ℝ)/6) +
        3*C*(δ * |((l : ℝ)+v')-((k : ℝ)+v)|) ^ ((1 : ℝ)/6) := by
  -- Evaluate each cell using the supported vertex representatives.
  let A := temporalGridAffine (temporalGridAffine (V i k) (V (i+1) k) u)
    (temporalGridAffine (V i (k+1)) (V (i+1) (k+1)) u) v
  let B := temporalGridAffine (temporalGridAffine (V j l) (V (j+1) l) u')
    (temporalGridAffine (V j (l+1)) (V (j+1) (l+1)) u') v'
  have hA := temporalGridBilinear_coe_ae (V i k) (V (i+1) k) (V i (k+1)) (V (i+1) (k+1))
    (g i k) (g (i+1) k) (g i (k+1)) (g (i+1) (k+1))
    (hV i k (by omega) (by omega)) (hV (i+1) k hi (by omega))
    (hV i (k+1) (by omega) hk) (hV (i+1) (k+1) hi hk) u v
  have hB := temporalGridBilinear_coe_ae (V j l) (V (j+1) l) (V j (l+1)) (V (j+1) (l+1))
    (g j l) (g (j+1) l) (g j (l+1)) (g (j+1) (l+1))
    (hV j l (by omega) (by omega)) (hV (j+1) l hj (by omega))
    (hV j (l+1) (by omega) hl) (hV (j+1) (l+1) hj hl) u' v'
  refine ⟨A - B, ?_, ?_⟩
  · -- Subtraction of the Lp classes gives the actual scalar increment.
    filter_upwards [Lp.coeFn_sub A B, hA, hB] with ω hsub ha hb
    change (A-B) ω = A ω - B ω at hsub
    rw [hsub, ha, hb]
  · -- Apply the checked normed-space estimate directly to the Lp array.
    exact norm_temporalGridBilinear_mesh_unordered V δ C hδ hC N M hx hy
      i j k l hi hj hk hl u v u' v' hu0 hu1 hv0 hv1 hu'0 hu'1 hv'0 hv'1

/-- Subtracting a common anchor from the four corners subtracts it once from
bilinear interpolation, as in `temporalGridBilinear_weights` (DOV §11). -/
theorem temporalGridBilinear_sub_anchor (a b c d z u v : ℝ) :
    temporalGridBilinear (a-z) (b-z) (c-z) (d-z) u v =
      temporalGridBilinear a b c d u v - z := by
  -- The four weights sum to one.
  simp only [temporalGridBilinear]
  ring

/-- A finite array of anchored differences has a total Lp array that agrees
at supported vertices and is zero outside the rectangle, by `MemLp.coeFn_toLp`. -/
theorem temporalRectangle_anchored_toLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ENNReal) (N M : ℕ)
    (F : Fin (N + 1) → Fin (M + 1) → Ω → ℝ)
    (hF : ∀ i j, MemLp (fun ω => F i j ω - F 0 0 ω) p μ) :
    ∃ V : ℕ → ℕ → Lp ℝ p μ,
      (∀ (i : Fin (N + 1)) (j : Fin (M + 1)),
        V i.val j.val =ᵐ[μ] fun ω => F i j ω - F 0 0 ω) ∧
      (∀ i j, N < i ∨ M < j → V i j = 0) := by
  classical
  -- Construct each supported class from its anchored representative.
  let V : ℕ → ℕ → Lp ℝ p μ := fun i j =>
    if hi : i < N+1 then
      if hj : j < M+1 then
        (hF ⟨i, hi⟩ ⟨j, hj⟩).toLp (fun ω => F ⟨i, hi⟩ ⟨j, hj⟩ ω - F 0 0 ω)
      else 0
    else 0
  refine ⟨V, ?_, ?_⟩
  · -- Fin extensionality identifies the supported class with the given indices.
    intro i j
    simpa only [V, dite_eq_left i.isLt, dite_eq_left j.isLt] using (hF i j).coeFn_toLp
  · -- Indices outside either side take the zero branch.
    intro i j h
    rcases h with hi | hj
    · simp only [V, dite_eq_right (by omega : ¬ i < N+1)]
    · by_cases hi : i < N+1
      · simp only [V, dite_eq_left hi, dite_eq_right (by omega : ¬ j < M+1)]
      · simp only [V, dite_eq_right hi]

end PathLaws.DL
