/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuous

/-! # Square dyadic bilinear -/

@[expose] public section

namespace PathLaws.DL

/-- The closed unit interval used in the square construction of DV Lemma 3.3. -/
abbrev SquareUnitInterval := Set.Icc (0 : ℝ) 1

/-- The closed unit square used in the dyadic construction of DV Lemma 3.3. -/
abbrev SquareUnit := SquareUnitInterval × SquareUnitInterval

/-- The number of cells in either coordinate of the dyadic grid. -/
def squareDyadicSize (n : ℕ) : ℕ := 2 ^ n

/-- The normalized mesh has exactly `2 ^ n` cells, including its last vertex. -/
def squareDyadicMesh (n : ℕ) : ℕ := squareDyadicSize n - 1

private theorem mesh_add_one (n : ℕ) : squareDyadicMesh n + 1 = squareDyadicSize n := by
  unfold squareDyadicMesh squareDyadicSize
  have h : 0 < 2 ^ n := pow_pos (by omega) _
  omega

/-- Normalize a square coordinate to the dyadic mesh of DV Lemma 3.3. -/
noncomputable def squareDyadicNormalize (n : ℕ) (u : SquareUnitInterval) :
    TemporalGridInterval (squareDyadicMesh n) :=
  ⟨(squareDyadicSize n : ℝ) * u, by
    have hp : (0 : ℝ) ≤ squareDyadicSize n := Nat.cast_nonneg _
    constructor
    · exact mul_nonneg hp u.property.1
    · have h : ((squareDyadicMesh n : ℝ) + 1) = squareDyadicSize n := by
        exact_mod_cast mesh_add_one n
      rw [h]
      nlinarith [u.property.2]⟩

/-- A dyadic grid vertex, clamped to the closed interval for arbitrary indices. -/
noncomputable def squareDyadicVertex (n i : ℕ) : SquareUnitInterval :=
  ⟨(min i (squareDyadicSize n) : ℝ) / squareDyadicSize n, by
    have hp : (0 : ℝ) < squareDyadicSize n := by
      exact_mod_cast (show 0 < squareDyadicSize n from pow_pos (by omega) _)
    constructor
    · exact div_nonneg (by positivity) (le_of_lt hp)
    · rw [div_le_one hp]
      exact_mod_cast min_le_right i (squareDyadicSize n)⟩

/-- The piecewise bilinear dyadic approximation in DV Lemma 3.3. -/
noncomputable def squareDyadicInterpolant (n : ℕ) (H : SquareUnit → ℝ)
    (p : SquareUnit) : ℝ :=
  temporalGridField (squareDyadicMesh n) (squareDyadicMesh n)
    (fun i j (_ : Unit) => H (squareDyadicVertex n i, squareDyadicVertex n j))
    (((), squareDyadicNormalize n p.1), squareDyadicNormalize n p.2)

/-- The dyadic interpolant is continuous, by `continuous_temporalGridField` (DV Lemma 3.3). -/
theorem continuous_squareDyadicInterpolant (n : ℕ) (H : SquareUnit → ℝ) :
    Continuous (squareDyadicInterpolant n H) := by
  -- Compose the continuous normalized grid field with the coordinate scalings.
  apply (continuous_temporalGridField _ _ _ (by intros; exact continuous_const)).comp
  apply Continuous.prodMk
  · apply Continuous.prodMk continuous_const
    apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  · apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_subtype_val.comp continuous_snd)

/-- On every closed dyadic cell, the interpolant has the bilinear vertex formula
`temporalGridField_eq_cell` (DV Lemma 3.3). -/
theorem squareDyadicInterpolant_eq_cell (n : ℕ) (H : SquareUnit → ℝ)
    (p : SquareUnit) (i j : ℕ)
    (hi0 : (i : ℝ) ≤ (squareDyadicSize n : ℝ) * p.1)
    (hi1 : (squareDyadicSize n : ℝ) * p.1 ≤ (i : ℝ) + 1)
    (hj0 : (j : ℝ) ≤ (squareDyadicSize n : ℝ) * p.2)
    (hj1 : (squareDyadicSize n : ℝ) * p.2 ≤ (j : ℝ) + 1) :
    squareDyadicInterpolant n H p =
      temporalGridBilinear (H (squareDyadicVertex n i, squareDyadicVertex n j))
        (H (squareDyadicVertex n (i + 1), squareDyadicVertex n j))
        (H (squareDyadicVertex n i, squareDyadicVertex n (j + 1)))
        (H (squareDyadicVertex n (i + 1), squareDyadicVertex n (j + 1)))
        ((squareDyadicSize n : ℝ) * p.1 - i)
        ((squareDyadicSize n : ℝ) * p.2 - j) := by
  -- Evaluate the normalized grid field on the selected closed cell.
  exact temporalGridField_eq_cell _ _ _ () _ _ i j hi0 hi1 hj0 hj1

/-- The dyadic interpolant as a continuous map (DV Lemma 3.3). -/
noncomputable def squareDyadicContinuousMap (n : ℕ) (H : SquareUnit → ℝ) :
    C(SquareUnit, ℝ) := ⟨squareDyadicInterpolant n H, continuous_squareDyadicInterpolant n H⟩

/-- The constant base point and successive dyadic increments of DV Lemma 3.3. -/
noncomputable def squareDyadicIncrement (n : ℕ) (H : SquareUnit → ℝ) :
    C(SquareUnit, ℝ) :=
  match n with
  | 0 => squareDyadicContinuousMap 0 H -
      ContinuousMap.const SquareUnit (H (⟨0, by norm_num⟩, ⟨0, by norm_num⟩))
  | k + 1 => squareDyadicContinuousMap (k + 1) H - squareDyadicContinuousMap k H

/-- A bilinear interpolation is bounded above by a common bound for its four
vertices, using `temporalGridBilinear_weights` (DV Lemma 3.3). -/
theorem temporalGridBilinear_le_of_vertices (a b c d u v M : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    temporalGridBilinear a b c d u v ≤ M := by
  -- Multiply the four vertex bounds by the nonnegative bilinear weights.
  obtain ⟨h00, h10, h01, h11, hsum⟩ := temporalGridBilinear_weights u v hu0 hu1 hv0 hv1
  have h0 := mul_nonneg h00 (sub_nonneg.mpr ha)
  have h1 := mul_nonneg h10 (sub_nonneg.mpr hb)
  have h2 := mul_nonneg h01 (sub_nonneg.mpr hc)
  have h3 := mul_nonneg h11 (sub_nonneg.mpr hd)
  have hm : ((1-u)*(1-v) + u*(1-v) + (1-u)*v + u*v) * M = M := by rw [hsum, one_mul]
  simp only [temporalGridBilinear]
  nlinarith only [h0, h1, h2, h3, hm]

/-- Two bilinear combinations differ by at most a common bound for every pair
of their vertices, by `temporalGridBilinear_weights` (DV equation (28)). -/
theorem abs_temporalGridBilinear_sub_le_of_vertices
    (a b c d e f g h u v s t C : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hab : ∀ x ∈ ({a, b, c, d} : Set ℝ), ∀ y ∈ ({e, f, g, h} : Set ℝ), |x - y| ≤ C) :
    |temporalGridBilinear a b c d u v - temporalGridBilinear e f g h s t| ≤ C := by
  -- Each first combination is within C of every vertex of the second.
  have hpair (x y : ℝ) (hx : x ∈ ({a,b,c,d} : Set ℝ))
      (hy : y ∈ ({e,f,g,h} : Set ℝ)) : x ≤ y + C ∧ y ≤ x + C := by
    have := abs_le.mp (hab x hx y hy)
    constructor <;> linarith
  have hfirst (y : ℝ) (hy : y ∈ ({e,f,g,h} : Set ℝ)) :
      temporalGridBilinear a b c d u v ≤ y + C ∧
      y ≤ temporalGridBilinear a b c d u v + C := by
    have ha := hpair a y (by simp) hy
    have hb := hpair b y (by simp) hy
    have hc := hpair c y (by simp) hy
    have hd := hpair d y (by simp) hy
    constructor
    · exact temporalGridBilinear_le_of_vertices a b c d u v (y + C) hu0 hu1 hv0 hv1
        ha.1 hb.1 hc.1 hd.1
    · have hh := temporalGridBilinear_le_of_vertices (-a) (-b) (-c) (-d) u v (C - y)
        hu0 hu1 hv0 hv1 (by linarith [ha.2]) (by linarith [hb.2])
        (by linarith [hc.2]) (by linarith [hd.2])
      simp only [temporalGridBilinear] at hh ⊢
      nlinarith only [hh]
  have he := hfirst e (by simp)
  have hf := hfirst f (by simp)
  have hg := hfirst g (by simp)
  have hh := hfirst h (by simp)
  -- Average the four comparisons against the second set of weights.
  apply abs_le.mpr
  constructor
  · have hbound := temporalGridBilinear_le_of_vertices e f g h s t
      (temporalGridBilinear a b c d u v + C) hs0 hs1 ht0 ht1 he.2 hf.2 hg.2 hh.2
    linarith
  · have hbound := temporalGridBilinear_le_of_vertices (-e) (-f) (-g) (-h) s t
      (C - temporalGridBilinear a b c d u v) hs0 hs1 ht0 ht1
      (by linarith [he.1]) (by linarith [hf.1]) (by linarith [hg.1]) (by linarith [hh.1])
    simp only [temporalGridBilinear] at hbound ⊢
    nlinarith only [hbound]

private theorem squareDyadic_normalize_vertex (n i : ℕ) (hi : i ≤ squareDyadicSize n) :
    (squareDyadicSize n : ℝ) * (squareDyadicVertex n i : ℝ) = i := by
  -- A vertex is its index divided by the positive mesh size.
  have hp : (squareDyadicSize n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < squareDyadicSize n from pow_pos (by omega) _))
  simp only [squareDyadicVertex]
  rw [min_eq_left (by exact_mod_cast hi : (i : ℝ) ≤ squareDyadicSize n)]
  field_simp

/-- The dyadic interpolant agrees with the input at each grid vertex, including
both endpoints, by `temporalGridBilinear_vertices` (DV Lemma 3.3). -/
theorem squareDyadicInterpolant_vertex (n : ℕ) (H : SquareUnit → ℝ) (i j : ℕ)
    (hi : i ≤ squareDyadicSize n) (hj : j ≤ squareDyadicSize n) :
    squareDyadicInterpolant n H (squareDyadicVertex n i, squareDyadicVertex n j) =
      H (squareDyadicVertex n i, squareDyadicVertex n j) := by
  -- For a positive index use the preceding cell, including at the last vertex.
  have hi' := squareDyadic_normalize_vertex n i hi
  have hj' := squareDyadic_normalize_vertex n j hj
  cases i with
  | zero =>
    cases j with
    | zero =>
      have h := squareDyadicInterpolant_eq_cell n H
        (squareDyadicVertex n 0, squareDyadicVertex n 0) 0 0
        (by simpa using hi'.ge) (by rw [hi']; norm_num)
        (by simpa using hj'.ge) (by rw [hj']; norm_num)
      simpa [hi', hj', temporalGridBilinear] using h
    | succ j =>
      have h := squareDyadicInterpolant_eq_cell n H
        (squareDyadicVertex n 0, squareDyadicVertex n (j+1)) 0 j
        (by simpa using hi'.ge) (by rw [hi']; norm_num)
        (by rw [hj']; push_cast; linarith) (by rw [hj']; push_cast; linarith)
      simpa [hi', hj', temporalGridBilinear] using h
  | succ i =>
    cases j with
    | zero =>
      have h := squareDyadicInterpolant_eq_cell n H
        (squareDyadicVertex n (i+1), squareDyadicVertex n 0) i 0
        (by rw [hi']; push_cast; linarith) (by rw [hi']; push_cast; linarith)
        (by simpa using hj'.ge) (by rw [hj']; norm_num)
      simpa [hi', hj', temporalGridBilinear] using h
    | succ j =>
      have h := squareDyadicInterpolant_eq_cell n H
        (squareDyadicVertex n (i+1), squareDyadicVertex n (j+1)) i j
        (by rw [hi']; push_cast; linarith) (by rw [hi']; push_cast; linarith)
        (by rw [hj']; push_cast; linarith) (by rw [hj']; push_cast; linarith)
      simpa [hi', hj', temporalGridBilinear] using h

private theorem two_edges_bound (f : ℕ → ℝ) (i r s : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hr : i ≤ r ∧ r ≤ i + 2) (hs : i ≤ s ∧ s ≤ i + 2)
    (h0 : |f (i + 1) - f i| ≤ C) (h1 : |f (i + 2) - f (i + 1)| ≤ C) :
    |f r - f s| ≤ 2 * C := by
  -- Every pair among three consecutive vertices uses at most two edges.
  have h02 : |f (i + 2) - f i| ≤ 2 * C := by
    have h := abs_sub_le (f (i + 2)) (f (i+1)) (f i)
    linarith
  have hr' : r = i ∨ r = i+1 ∨ r = i + 2 := by omega
  have hs' : s = i ∨ s = i+1 ∨ s = i + 2 := by omega
  rcases hr' with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    simp_all only [sub_self, abs_zero, abs_sub_comm] <;> linarith

/-- Any two values on the nine fine vertices of one coarse cell differ by at
most four coordinate edges, as in DV equation (28). -/
theorem squareDyadic_nine_vertices_oscillation (n i j : ℕ) (H : SquareUnit → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ a b : ℕ, a < squareDyadicSize (n+1) → b ≤ squareDyadicSize (n+1) →
      |H (squareDyadicVertex (n+1) (a+1), squareDyadicVertex (n+1) b) -
       H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b)| ≤ C)
    (hy : ∀ a b : ℕ, a ≤ squareDyadicSize (n+1) → b < squareDyadicSize (n+1) →
      |H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) (b+1)) -
       H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b)| ≤ C)
    (hi : 2*i + 2 ≤ squareDyadicSize (n+1))
    (hj : 2*j+2 ≤ squareDyadicSize (n+1))
    (a b c d : ℕ) (ha : 2*i ≤ a ∧ a ≤ 2*i + 2) (hb : 2*j ≤ b ∧ b ≤ 2*j+2)
    (hc : 2*i ≤ c ∧ c ≤ 2*i + 2) (hd : 2*j ≤ d ∧ d ≤ 2*j+2) :
    |H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b) -
      H (squareDyadicVertex (n+1) c, squareDyadicVertex (n+1) d)| ≤ 4*C := by
  -- Move at most two fine edges in each coordinate within the coarse cell.
  have hfirst := two_edges_bound
    (fun x => H (squareDyadicVertex (n+1) x, squareDyadicVertex (n+1) b))
    (2*i) a c C hC ha hc
    (hx (2*i) b (by omega) (by omega)) (hx (2*i+1) b (by omega) (by omega))
  have hsecond := two_edges_bound
    (fun y => H (squareDyadicVertex (n+1) c, squareDyadicVertex (n+1) y))
    (2*j) b d C hC hb hd
    (hy c (2*j) (by omega) (by omega)) (hy c (2*j+1) (by omega) (by omega))
  have h := abs_sub_le (H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b))
    (H (squareDyadicVertex (n+1) c, squareDyadicVertex (n+1) b))
    (H (squareDyadicVertex (n+1) c, squareDyadicVertex (n+1) d))
  linarith

private theorem squareDyadic_size_succ (n : ℕ) :
    squareDyadicSize (n+1) = 2 * squareDyadicSize n := by
  simp [squareDyadicSize, pow_succ, Nat.mul_comm]

private theorem squareDyadic_vertex_double (n i : ℕ) (hi : i ≤ squareDyadicSize n) :
    squareDyadicVertex n i = squareDyadicVertex (n+1) (2*i) := by
  -- Doubling both the index and the mesh size leaves the vertex unchanged.
  apply Subtype.ext
  have h := squareDyadic_normalize_vertex n i hi
  have h' := squareDyadic_normalize_vertex (n+1) (2*i) (by
    rw [squareDyadic_size_succ]; omega)
  have hp : (0 : ℝ) < squareDyadicSize n := by
    exact_mod_cast (show 0 < squareDyadicSize n from pow_pos (by omega) _)
  rw [squareDyadic_size_succ] at h'
  push_cast at h'
  nlinarith

private theorem squareDyadic_half_cell (n i : ℕ) (u : SquareUnitInterval)
    (h0 : (i : ℝ) ≤ (squareDyadicSize n : ℝ) * u)
    (h1 : (squareDyadicSize n : ℝ) * u ≤ (i : ℝ) + 1) :
    ∃ k : ℕ, 2*i ≤ k ∧ k+1 ≤ 2*i + 2 ∧
      (k : ℝ) ≤ (squareDyadicSize (n+1) : ℝ) * u ∧
      (squareDyadicSize (n+1) : ℝ) * u ≤ (k : ℝ)+1 := by
  -- Split the closed coarse interval at its midpoint.
  have hs : (squareDyadicSize (n+1) : ℝ) = 2 * squareDyadicSize n := by
    exact_mod_cast squareDyadic_size_succ n
  by_cases h : (squareDyadicSize (n+1) : ℝ) * u ≤ (2*i : ℕ) + 1
  · refine ⟨2*i, by omega, by omega, ?_, h⟩
    rw [hs]; push_cast; nlinarith
  · refine ⟨2*i+1, by omega, by omega, ?_, ?_⟩
    · push_cast at *; linarith
    · rw [hs]; push_cast; nlinarith

/-- Successive dyadic interpolants differ by at most four fine-grid coordinate
edges, using the common coarse cell in DV equation (28). -/
theorem squareDyadicIncrement_succ_pointwise (n : ℕ) (H : SquareUnit → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ a b : ℕ, a < squareDyadicSize (n+1) → b ≤ squareDyadicSize (n+1) →
      |H (squareDyadicVertex (n+1) (a+1), squareDyadicVertex (n+1) b) -
       H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b)| ≤ C)
    (hy : ∀ a b : ℕ, a ≤ squareDyadicSize (n+1) → b < squareDyadicSize (n+1) →
      |H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) (b+1)) -
       H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b)| ≤ C)
    (p : SquareUnit) : |squareDyadicIncrement (n+1) H p| ≤ 4*C := by
  -- Choose a coarse cell and one of its two fine half-cells in each coordinate.
  obtain ⟨i, hi0, hi1⟩ := temporalGrid_cell_cover (squareDyadicMesh n)
    (squareDyadicNormalize n p.1) (squareDyadicNormalize n p.1).property.1
    (squareDyadicNormalize n p.1).property.2
  obtain ⟨j, hj0, hj1⟩ := temporalGrid_cell_cover (squareDyadicMesh n)
    (squareDyadicNormalize n p.2) (squareDyadicNormalize n p.2).property.1
    (squareDyadicNormalize n p.2).property.2
  change (i.val : ℝ) ≤ (squareDyadicSize n : ℝ) * p.1 at hi0
  change (squareDyadicSize n : ℝ) * p.1 ≤ (i.val : ℝ) + 1 at hi1
  change (j.val : ℝ) ≤ (squareDyadicSize n : ℝ) * p.2 at hj0
  change (squareDyadicSize n : ℝ) * p.2 ≤ (j.val : ℝ) + 1 at hj1
  obtain ⟨k, hk0, hk1, hk2, hk3⟩ := squareDyadic_half_cell n i.val p.1 hi0 hi1
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ := squareDyadic_half_cell n j.val p.2 hj0 hj1
  have hi : i.val + 1 ≤ squareDyadicSize n := by
    have h := mesh_add_one n
    have hlt := i.isLt
    omega
  have hj : j.val + 1 ≤ squareDyadicSize n := by
    have h := mesh_add_one n
    have hlt := j.isLt
    omega
  have hi' : 2*i.val+2 ≤ squareDyadicSize (n+1) := by
    rw [squareDyadic_size_succ]; omega
  have hj' : 2*j.val+2 ≤ squareDyadicSize (n+1) := by
    rw [squareDyadic_size_succ]; omega
  have hc := squareDyadicInterpolant_eq_cell n H p i.val j.val hi0 hi1 hj0 hj1
  have hf := squareDyadicInterpolant_eq_cell (n+1) H p k l hk2 hk3 hl2 hl3
  -- Identify all coarse corners with even-indexed fine vertices.
  rw [squareDyadic_vertex_double n i.val (by omega),
    squareDyadic_vertex_double n (i.val+1) hi,
    squareDyadic_vertex_double n j.val (by omega),
    squareDyadic_vertex_double n (j.val+1) hj] at hc
  -- Every pair of corners belongs to the same nine-vertex array.
  have hpairs : ∀ x ∈ ({H (squareDyadicVertex (n+1) (2*i.val), squareDyadicVertex (n+1) (2*j.val)),
      H (squareDyadicVertex (n+1) (2*(i.val+1)), squareDyadicVertex (n+1) (2*j.val)),
      H (squareDyadicVertex (n+1) (2*i.val), squareDyadicVertex (n+1) (2*(j.val+1))),
      H (squareDyadicVertex (n+1) (2*(i.val+1)), squareDyadicVertex (n+1) (2*(j.val+1)))} : Set ℝ),
      ∀ y ∈ ({H (squareDyadicVertex (n+1) k, squareDyadicVertex (n+1) l),
      H (squareDyadicVertex (n+1) (k+1), squareDyadicVertex (n+1) l),
      H (squareDyadicVertex (n+1) k, squareDyadicVertex (n+1) (l+1)),
      H (squareDyadicVertex (n+1) (k+1), squareDyadicVertex (n+1) (l+1))} : Set ℝ),
      |x - y| ≤ 4*C := by
    intro x hx' y hy'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
    rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
      apply squareDyadic_nine_vertices_oscillation n i.val j.val H C hC hx hy hi' hj' <;> omega
  -- Apply the two convex combinations and reverse their difference.
  change |squareDyadicInterpolant (n+1) H p - squareDyadicInterpolant n H p| ≤ 4*C
  rw [hc, hf, abs_sub_comm]
  apply abs_temporalGridBilinear_sub_le_of_vertices
  · linarith [hi0]
  · linarith [hi1]
  · linarith [hj0]
  · linarith [hj1]
  · linarith [hk2]
  · linarith [hk3]
  · linarith [hl2]
  · linarith [hl3]
  · exact hpairs

/-- The supremum norm of a positive-level dyadic increment is bounded by four
fine-grid coordinate edges, by `squareDyadicIncrement_succ_pointwise` (DV (28)). -/
theorem squareDyadicIncrement_succ_norm (n : ℕ) (H : SquareUnit → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ a b : ℕ, a < squareDyadicSize (n+1) → b ≤ squareDyadicSize (n+1) →
      |H (squareDyadicVertex (n+1) (a+1), squareDyadicVertex (n+1) b) -
       H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b)| ≤ C)
    (hy : ∀ a b : ℕ, a ≤ squareDyadicSize (n+1) → b < squareDyadicSize (n+1) →
      |H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) (b+1)) -
       H (squareDyadicVertex (n+1) a, squareDyadicVertex (n+1) b)| ≤ C) :
    ‖squareDyadicIncrement (n+1) H‖ ≤ 4*C := by
  -- The continuous-map norm is the supremum of the pointwise absolute values.
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 4*C)).2
  intro p
  simpa only [Real.norm_eq_abs] using squareDyadicIncrement_succ_pointwise n H C hC hx hy p

/-- The initial dyadic increment is bounded by two level-zero coordinate
edges, as in the base case of DV equation (28). -/
theorem squareDyadicIncrement_zero_norm (H : SquareUnit → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ a b : ℕ, a < squareDyadicSize 0 → b ≤ squareDyadicSize 0 →
      |H (squareDyadicVertex 0 (a+1), squareDyadicVertex 0 b) -
       H (squareDyadicVertex 0 a, squareDyadicVertex 0 b)| ≤ C)
    (hy : ∀ a b : ℕ, a ≤ squareDyadicSize 0 → b < squareDyadicSize 0 →
      |H (squareDyadicVertex 0 a, squareDyadicVertex 0 (b+1)) -
       H (squareDyadicVertex 0 a, squareDyadicVertex 0 b)| ≤ C) :
    ‖squareDyadicIncrement 0 H‖ ≤ 2 * C := by
  -- The sole level-zero cell has four corners, each within two edges of the origin.
  let z := H (squareDyadicVertex 0 0, squareDyadicVertex 0 0)
  have horigin : (⟨0, by norm_num⟩ : SquareUnitInterval) = squareDyadicVertex 0 0 := by
    apply Subtype.ext
    norm_num [squareDyadicVertex, squareDyadicSize]
  have h10 := hx 0 0 (by simp [squareDyadicSize]) (by simp [squareDyadicSize])
  have h01 := hy 0 0 (by simp [squareDyadicSize]) (by simp [squareDyadicSize])
  have h11edge := hy 1 0 (by simp [squareDyadicSize]) (by simp [squareDyadicSize])
  have h11 : |H (squareDyadicVertex 0 1, squareDyadicVertex 0 1) - z| ≤ 2 * C := by
    have h := abs_sub_le (H (squareDyadicVertex 0 1, squareDyadicVertex 0 1))
      (H (squareDyadicVertex 0 1, squareDyadicVertex 0 0)) z
    dsimp [z] at *
    linarith
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2 * C)).2
  intro p
  have hp := squareDyadicInterpolant_eq_cell 0 H p 0 0
    (by simpa [squareDyadicSize] using p.1.property.1)
    (by simpa [squareDyadicSize] using p.1.property.2)
    (by simpa [squareDyadicSize] using p.2.property.1)
    (by simpa [squareDyadicSize] using p.2.property.2)
  -- Compare the bilinear combination against the constant origin combination.
  have hpairs : ∀ x ∈ ({H (squareDyadicVertex 0 0, squareDyadicVertex 0 0),
      H (squareDyadicVertex 0 1, squareDyadicVertex 0 0),
      H (squareDyadicVertex 0 0, squareDyadicVertex 0 1),
      H (squareDyadicVertex 0 1, squareDyadicVertex 0 1)} : Set ℝ),
      ∀ y ∈ ({z,z,z,z} : Set ℝ), |x - y| ≤ 2 * C := by
    intro x hx' y hy'
    have hy'' : y = z := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] using hy'
    subst y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · simp [z, hC]
    · dsimp [z]; linarith
    · dsimp [z]; linarith
    · exact h11
  have hb := abs_temporalGridBilinear_sub_le_of_vertices _ _ _ _ z z z z
    (p.1 : ℝ) (p.2 : ℝ) 0 0 (2 * C)
    p.1.property.1 p.1.property.2 p.2.property.1 p.2.property.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpairs
  change |squareDyadicInterpolant 0 H p - H (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)| ≤ 2 * C
  rw [horigin, hp]
  simpa [squareDyadicSize, temporalGridBilinear, z] using hb

private theorem squareDyadic_vertex_close (n i : ℕ) (u : SquareUnitInterval)
    (hi : i + 1 ≤ squareDyadicSize n)
    (h0 : (i : ℝ) ≤ (squareDyadicSize n : ℝ) * u)
    (h1 : (squareDyadicSize n : ℝ) * u ≤ (i : ℝ) + 1) :
    dist u (squareDyadicVertex n i) ≤ 1 / squareDyadicSize n ∧
      dist u (squareDyadicVertex n (i+1)) ≤ 1 / squareDyadicSize n := by
  -- Both endpoints of a cell are at most one mesh width away.
  have hp : (0 : ℝ) < squareDyadicSize n := by
    exact_mod_cast (show 0 < squareDyadicSize n from pow_pos (by omega) _)
  have hv0 := squareDyadic_normalize_vertex n i (by omega)
  have hv1 := squareDyadic_normalize_vertex n (i+1) hi
  push_cast at hv1
  have hwidth : (squareDyadicSize n : ℝ) * (1 / squareDyadicSize n) = 1 := by
    field_simp
  constructor <;> rw [Subtype.dist_eq, Real.dist_eq, abs_le] <;> constructor <;>
    nlinarith [hwidth]

/-- A dyadic interpolant is uniformly close to a uniformly continuous input
once the mesh is smaller than its continuity radius (DV Lemma 3.3). -/
theorem squareDyadicInterpolant_uniform_bound (H : SquareUnit → ℝ) (n : ℕ)
    (ε δ : ℝ) (hε : 0 < ε)
    (hmod : ∀ x y : SquareUnit, dist x y < δ → dist (H x) (H y) < ε/2)
    (hmesh : 1 / (squareDyadicSize n : ℝ) < δ) (p : SquareUnit) :
    dist (H p) (squareDyadicInterpolant n H p) < ε := by
  -- Select the cell and bound the distance from the point to each corner.
  obtain ⟨i, hi0, hi1⟩ := temporalGrid_cell_cover (squareDyadicMesh n)
    (squareDyadicNormalize n p.1) (squareDyadicNormalize n p.1).property.1
    (squareDyadicNormalize n p.1).property.2
  obtain ⟨j, hj0, hj1⟩ := temporalGrid_cell_cover (squareDyadicMesh n)
    (squareDyadicNormalize n p.2) (squareDyadicNormalize n p.2).property.1
    (squareDyadicNormalize n p.2).property.2
  change (i.val : ℝ) ≤ (squareDyadicSize n : ℝ) * p.1 at hi0
  change (squareDyadicSize n : ℝ) * p.1 ≤ (i.val : ℝ) + 1 at hi1
  change (j.val : ℝ) ≤ (squareDyadicSize n : ℝ) * p.2 at hj0
  change (squareDyadicSize n : ℝ) * p.2 ≤ (j.val : ℝ) + 1 at hj1
  have hi : i.val+1 ≤ squareDyadicSize n := by
    have h := mesh_add_one n
    have hlt := i.isLt
    omega
  have hj : j.val+1 ≤ squareDyadicSize n := by
    have h := mesh_add_one n
    have hlt := j.isLt
    omega
  obtain ⟨hx0, hx1⟩ := squareDyadic_vertex_close n i.val p.1 hi hi0 hi1
  obtain ⟨hy0, hy1⟩ := squareDyadic_vertex_close n j.val p.2 hj hj0 hj1
  have h00 := hmod p (squareDyadicVertex n i.val, squareDyadicVertex n j.val)
    (by rw [Prod.dist_eq]; exact max_lt (lt_of_le_of_lt hx0 hmesh) (lt_of_le_of_lt hy0 hmesh))
  have h10 := hmod p (squareDyadicVertex n (i.val+1), squareDyadicVertex n j.val)
    (by rw [Prod.dist_eq]; exact max_lt (lt_of_le_of_lt hx1 hmesh) (lt_of_le_of_lt hy0 hmesh))
  have h01 := hmod p (squareDyadicVertex n i.val, squareDyadicVertex n (j.val+1))
    (by rw [Prod.dist_eq]; exact max_lt (lt_of_le_of_lt hx0 hmesh) (lt_of_le_of_lt hy1 hmesh))
  have h11 := hmod p (squareDyadicVertex n (i.val+1), squareDyadicVertex n (j.val+1))
    (by rw [Prod.dist_eq]; exact max_lt (lt_of_le_of_lt hx1 hmesh) (lt_of_le_of_lt hy1 hmesh))
  -- A convex combination of the four nearby values is nearby as well.
  rw [Real.dist_eq] at h00 h10 h01 h11 ⊢
  have hc := squareDyadicInterpolant_eq_cell n H p i.val j.val hi0 hi1 hj0 hj1
  rw [hc]
  have hpairs : ∀ x ∈ ({H p, H p, H p, H p} : Set ℝ),
      ∀ y ∈ ({H (squareDyadicVertex n i.val, squareDyadicVertex n j.val),
        H (squareDyadicVertex n (i.val+1), squareDyadicVertex n j.val),
        H (squareDyadicVertex n i.val, squareDyadicVertex n (j.val+1)),
        H (squareDyadicVertex n (i.val+1), squareDyadicVertex n (j.val+1))} : Set ℝ),
        |x - y| ≤ ε/2 := by
    intro x hx y hy
    have hx' : x = H p := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] using
      hx
    subst x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact le_of_lt h00
    · exact le_of_lt h10
    · exact le_of_lt h01
    · exact le_of_lt h11
  have h := abs_temporalGridBilinear_sub_le_of_vertices (H p) (H p) (H p) (H p)
    (H (squareDyadicVertex n i.val, squareDyadicVertex n j.val))
    (H (squareDyadicVertex n (i.val+1), squareDyadicVertex n j.val))
    (H (squareDyadicVertex n i.val, squareDyadicVertex n (j.val+1)))
    (H (squareDyadicVertex n (i.val+1), squareDyadicVertex n (j.val+1)))
    0 0 ((squareDyadicSize n : ℝ) * p.1 - i.val)
    ((squareDyadicSize n : ℝ) * p.2 - j.val) (ε/2) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num)
    (by linarith [hi0]) (by linarith [hi1]) (by linarith [hj0]) (by linarith [hj1]) hpairs
  norm_num [temporalGridBilinear] at h ⊢
  linarith

/-- The dyadic bilinear interpolants converge uniformly to a continuous input
on the compact square, as observed in DV Lemma 3.3. -/
theorem squareDyadicInterpolant_tendstoUniformly (H : SquareUnit → ℝ) (hH : Continuous H) :
    TendstoUniformly (fun n => squareDyadicInterpolant n H) H Filter.atTop := by
  -- Compactness gives one continuity radius valid over the whole square.
  have hu := CompactSpace.uniformContinuous_of_continuous hH
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (by positivity)
  -- The dyadic mesh width tends to zero.
  have ht : Filter.Tendsto (fun n : ℕ => (1/2 : ℝ)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually_lt_const hδ] with n hn p
  apply squareDyadicInterpolant_uniform_bound H n ε δ hε
    (fun x y hxy => hmod hxy) _ p
  simpa [squareDyadicSize, Nat.cast_pow, one_div, inv_pow] using hn

end PathLaws.DL
