/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.SquareDyadicLogModulus

/-! Affine interpolation and Gaussian dyadic scales for DV Lemmas 3.3 and 3.4. -/

@[expose] public section

namespace PathLaws

open DL

/-- A Gaussian weighted geometric sum bounds the fine levels in DV Lemma 3.3,
equation (27); this summation supplies an omitted calculation. -/
theorem gaussianDyadic_weighted_sum_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℝ), 0 ≤ m → ∀ k n : ℕ,
      (∑ j ∈ Finset.range n, 2 * (m * (((k + j + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2))) ≤
      M * m * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)
  let v : ℕ → ℝ := fun j => ((j : ℝ) + 2) * q ^ j
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  -- A linear polynomial times q^j is summable by the geometric series.
  have hv : Summable v := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hqn
    have h₂ := (summable_geometric_of_norm_lt_one hqn).mul_left (2 : ℝ)
    have h := h₁.add h₂
    convert h using 1; ext j; simp [v, pow_one]; ring
  have hv0 (j : ℕ) : 0 ≤ v j := by dsimp [v]; positivity
  refine ⟨2 * ∑' j, v j + 1, by positivity, ?_⟩
  intro m hm k n
  let S : ℝ := m * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  -- Split the level exponent and bound the shifted polynomial factor.
  have hterm (j : ℕ) :
      2 * (m * (((k + j + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2)) ≤ 2 * S * v j := by
    have hp : (((k + j + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / 2) ≤
        ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * ((j : ℝ) + 2) := by
      have hi : ((k + j + 1 : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) * ((j : ℝ) + 2) := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((k + j + 1 : ℕ) : ℝ) + 1) hi (by
        norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)] at hr
      exact hr.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le (by have := Nat.cast_nonneg (α := ℝ) j; linarith) (by
          norm_num)) (by positivity))
    have hpow : (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2) ≤
        (2 : ℝ) ^ (-(k : ℝ) / 2) * q ^ j := by
      have he : -((k + j + 1 : ℕ) : ℝ) / 2 = -(k : ℝ) / 2 + (-(1 : ℝ) / 2) * j + (-(1 : ℝ) / 2)
        := by push_cast; ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num : (0 : ℝ)
          ≤ 2)]
      change (2 : ℝ) ^ (-(k : ℝ) / 2) * q ^ j * q ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) * q ^ j
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(k : ℝ) / 2))
        (pow_nonneg hq0 j)]
    dsimp [S, v]
    have := mul_le_mul hp hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by positivity : 0
      ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * ((j : ℝ) + 2))
    nlinarith [mul_nonneg hm (sub_nonneg.mpr this)]
  have hfinite : (∑ j ∈ Finset.range n, v j) ≤ ∑' j, v j :=
    hv.sum_le_tsum (Finset.range n) (fun j _ => hv0 j)
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2 * S * v j := Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * S * ∑ j ∈ Finset.range n, v j := by rw [Finset.mul_sum]
    _ ≤ 2 * S * ∑' j, v j := mul_le_mul_of_nonneg_left hfinite (by positivity)
    _ ≤ (2 * ∑' j, v j + 1) * m * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      dsimp [S] at *
      nlinarith

/-- The dyadic split has the logarithmic Gaussian scale in DV Lemma 3.3. -/
theorem gaussianDyadic_log_scale (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    let k := ⌊-Real.log d / Real.log 2⌋₊
    d ≤ 1 / (2 : ℝ) ^ k ∧
      ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
        (max 1 (1 / Real.log 2)) ^ ((1 : ℝ) / 2) * Real.sqrt 2 *
          (Real.sqrt d * (1 + |Real.log d|) ^ ((1 : ℝ) / 2)) := by
  -- The logarithmic floor selects a mesh within a factor two of d.
  let t := -Real.log d / Real.log 2
  let k := ⌊t⌋₊
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log d ≤ 0 := Real.log_nonpos hd.le hd₁
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hlog) hl.le
  have hk : (k : ℝ) ≤ t := Nat.floor_le ht
  have hk' : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hmul : t * Real.log 2 = -Real.log d := by
    dsimp [t]; field_simp
  have hmesh : d ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    apply (Real.le_rpow_iff_log_le hd (by norm_num)).2
    nlinarith [mul_le_mul_of_nonneg_right hk hl.le]
  have hscale : (2 : ℝ) ^ (-(k : ℝ)) ≤ 2 * d := by
    apply (Real.rpow_le_iff_le_log (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 2 * d)).2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hd)]
    nlinarith [mul_lt_mul_of_pos_right hk' hl]
  -- Compare the level factor with the logarithm of the distance.
  have hpoly : (k : ℝ) + 1 ≤ max 1 (1 / Real.log 2) * (1 + |Real.log d|) := by
    rw [abs_of_nonpos hlog]
    have h1 : (1 : ℝ) ≤ max 1 (1 / Real.log 2) := le_max_left _ _
    have h2 : 1 / Real.log 2 ≤ max 1 (1 / Real.log 2) := le_max_right _ _
    have h3 := mul_le_mul_of_nonneg_right h2 (neg_nonneg.mpr hlog)
    have ht_eq : t = (1 / Real.log 2) * -Real.log d := by dsimp [t]; ring
    nlinarith [ht_eq]
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hpoly
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ max 1 (1 / Real.log 2))
    (by positivity : (0 : ℝ) ≤ 1 + |Real.log d|)] at hp
  -- Taking square roots converts the mesh size to the Gaussian scale.
  have hs : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ Real.sqrt 2 * Real.sqrt d := by
    have h := Real.sqrt_le_sqrt hscale
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    convert h using 1; congr 1; ring
  constructor
  · simpa [k, t, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div] using hmesh
  · have h := mul_le_mul hp hs (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (by positivity : 0 ≤ (max 1 (1 / Real.log 2)) ^ ((1 : ℝ) / 2) *
        (1 + |Real.log d|) ^ ((1 : ℝ) / 2))
    nlinarith

private theorem gaussianDyadic_coarse_sum :
    ∃ A : ℝ, 0 < A ∧ ∀ (m d : ℝ), 0 ≤ m → 0 ≤ d → ∀ k : ℕ,
      d ≤ 1 / (2 : ℝ) ^ k →
      (∑ n ∈ Finset.range (k + 1),
        8 * m * ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) * d) ≤
        A * m * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hden : 0 < r - 1 := sub_pos.mpr hr
  refine ⟨8 * (r / (r - 1)), by positivity, ?_⟩
  intro m d hm hd k hmesh
  let w (n : ℕ) := ((n : ℝ) + 1) ^ ((1 : ℝ) / 2)
  have hrpow (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) / 2) = r ^ n := by
    rw [show (n : ℝ) / 2 = (1 / 2 : ℝ) * n by ring,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  -- The nondecreasing level weight is bounded by its value at the split.
  have hterm (n : ℕ) (hn : n ∈ Finset.range (k + 1)) :
      8 * m * w n * (2 : ℝ) ^ ((n : ℝ) / 2) * d ≤ (8 * m * w k * d) * r ^ n := by
    have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    have hwle : w n ≤ w k := Real.rpow_le_rpow (by positivity)
      (add_le_add hnk' le_rfl) (by norm_num)
    rw [hrpow]
    calc
      _ ≤ 8 * m * w k * r ^ n * d := by gcongr
      _ = _ := by ring
  -- Sum the remaining geometric progression up to level k.
  have hgeom : (∑ n ∈ Finset.range (k + 1), r ^ n) ≤ r / (r - 1) * r ^ k := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).2
    rw [geom_sum_mul, pow_succ, mul_comm (r ^ k) r]
    exact sub_le_self _ zero_le_one
  have hmesh' : d ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
      using hmesh
  have hscaled : d * r ^ k ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    calc
      _ ≤ (2 : ℝ) ^ (-(k : ℝ)) * r ^ k := mul_le_mul_of_nonneg_right hmesh' (by positivity)
      _ = _ := by
        rw [← hrpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  calc
    _ ≤ ∑ n ∈ Finset.range (k + 1), (8 * m * w k * d) * r ^ n :=
      Finset.sum_le_sum hterm
    _ = (8 * m * w k * d) * ∑ n ∈ Finset.range (k + 1), r ^ n := by rw [Finset.mul_sum]
    _ ≤ (8 * m * w k * d) * (r / (r - 1) * r ^ k) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (8 * (r / (r - 1)) * m * w k) * (d * r ^ k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by positivity)

/-- The affine interpolants converge uniformly, by `squareDyadicInterpolant_tendstoUniformly`
and the construction of DV Lemmas 3.3 and 3.4. -/
theorem gaussianDyadic_interpolant_uniform (H : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    TendstoUniformly (fun n p => squareDyadicInterpolant n (fun q => H q.1) p)
      (fun p => H p.1) Filter.atTop :=
  squareDyadicInterpolant_tendstoUniformly _ (H.continuous.comp continuous_fst)

/-- The successive affine interpolants satisfy the global slope estimate (26),
by `squareDyadicIncrement_coordinate_bound` in DV Lemma 3.3. -/
theorem gaussianDyadic_interpolant_slope (H : C(Set.Icc (0 : ℝ) 1, ℝ))
    (n : ℕ) (x y z : Set.Icc (0 : ℝ) 1) :
    |squareDyadicIncrement n (fun p => H p.1) (y, z) -
      squareDyadicIncrement n (fun p => H p.1) (x, z)| ≤
      2 * (squareDyadicSize n : ℝ) * ‖squareDyadicIncrement n (fun p => H p.1)‖ * |(y : ℝ) - x| :=
  (squareDyadicIncrement_coordinate_bound n (fun p => H p.1) x y z).1

/-- The common-cell estimate (28) for an affine interpolant constant in its
second coordinate follows from `squareDyadicIncrement_succ_norm` and
`squareDyadicIncrement_zero_norm` (DV Lemmas 3.3 and 3.4). -/
theorem gaussianDyadic_interpolant_norm (H : C(Set.Icc (0 : ℝ) 1, ℝ))
    (b : ℝ) (hb : 0 ≤ b)
    (hedge : ∀ (n : ℕ) (i : Fin (2 ^ n)),
      |H (squareDyadicVertex n (i.val + 1)) - H (squareDyadicVertex n i.val)| ≤
        b * (((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)))
    (n : ℕ) :
    ‖squareDyadicIncrement n (fun p => H p.1)‖ ≤
      4 * (b * ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)) := by
  let w (n : ℕ) : ℝ := b * (((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2))
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  -- Horizontal edges inherit the supplied bounds; vertical edges vanish.
  have hx (n a : ℕ) (ha : a < squareDyadicSize n) :
      |H (squareDyadicVertex n (a + 1)) - H (squareDyadicVertex n a)| ≤ w n := by
    exact hedge n ⟨a, by simpa [squareDyadicSize] using ha⟩
  cases n with
  | zero =>
    have h := squareDyadicIncrement_zero_norm (fun p => H p.1) (w 0) (hw 0)
      (fun a _ ha _ => hx 0 a ha)
      (fun _ _ _ _ => by simpa using hw 0)
    dsimp [w] at h ⊢
    nlinarith [hw 0]
  | succ n =>
    have h := squareDyadicIncrement_succ_norm n (fun p => H p.1) (w (n+1)) (hw (n+1))
      (fun a _ ha _ => hx (n+1) a ha)
      (fun _ _ _ _ => by simpa using hw (n+1))
    simpa only [w, mul_assoc] using h

/-- The affine interpolation argument of DV Lemmas 3.3 and 3.4: adjacent
edge bounds give the one-coordinate logarithmic modulus via (26)–(28). -/
theorem gaussianDyadic_interpolant_modulus :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : C(Set.Icc (0 : ℝ) 1, ℝ)) (b : ℝ), 0 ≤ b →
      (∀ (n : ℕ) (i : Fin (2 ^ n)),
        |H (squareDyadicVertex n (i.val + 1)) - H (squareDyadicVertex n i.val)| ≤
          b * (((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2))) →
      ∀ x y : Set.Icc (0 : ℝ) 1, (x : ℝ) < y →
        |H y - H x| ≤ C * b *
          (Real.sqrt ((y : ℝ) - x) * (1 + |Real.log ((y : ℝ) - x)|) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨A, hA, hhead⟩ := gaussianDyadic_coarse_sum
  obtain ⟨M, hM, htail⟩ := gaussianDyadic_weighted_sum_bound
  let B : ℝ := (max 1 (1 / Real.log 2)) ^ ((1 : ℝ) / 2) * Real.sqrt 2
  refine ⟨(A + 4 * M) * B, by dsimp [B]; positivity, ?_⟩
  intro H b hb hedge x y hxy
  let d : ℝ := (y : ℝ) - x
  have hd0 : 0 ≤ d := le_of_lt (sub_pos.mpr hxy)
  have hdpos : 0 < d := sub_pos.mpr hxy
  have hd1 : d ≤ 1 := by dsimp [d]; linarith [x.property.1, y.property.2]
  let k := ⌊-Real.log d / Real.log 2⌋₊
  obtain ⟨hmesh, hscale⟩ := gaussianDyadic_log_scale d hdpos hd1
  change d ≤ 1 / (2 : ℝ) ^ k at hmesh
  let w (n : ℕ) := ((n : ℝ) + 1) ^ ((1 : ℝ) / 2)
  let S : ℝ := w k * (2 : ℝ) ^ (-(k : ℝ) / 2)
  change S ≤ B * (Real.sqrt d * (1 + |Real.log d|) ^ ((1 : ℝ) / 2)) at hscale
  let H' : SquareUnit → ℝ := fun p => H p.1
  let G (n : ℕ) := squareDyadicIncrement n H'
  let z : SquareUnitInterval := ⟨0, by norm_num⟩
  let p : SquareUnit := (y, z)
  let q : SquareUnit := (x, z)
  have huniform := gaussianDyadic_interpolant_uniform H
  -- The common-cell estimate includes the constant base increment.
  have hnorm (n : ℕ) : ‖G n‖ ≤ 4 * (b * w n * (2 : ℝ) ^ (-(n : ℝ) / 2)) :=
    gaussianDyadic_interpolant_norm H b hb hedge n
  have hsmall (n : ℕ) : |G n p - G n q| ≤ 2 * (squareDyadicSize n : ℝ) * ‖G n‖ * d := by
    simpa only [G, H', p, q, d, abs_of_pos (sub_pos.mpr hxy)] using
      gaussianDyadic_interpolant_slope H n x y z
  let Δ (n : ℕ) := G n p - G n q
  -- The constant base cancels in the finite telescope.
  have htel (N : ℕ) : ∑ n ∈ Finset.range (N + 1), Δ n =
      squareDyadicInterpolant N H' p - squareDyadicInterpolant N H' q := by
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one]
      change (squareDyadicInterpolant 0 H' p - H' (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)) -
        (squareDyadicInterpolant 0 H' q - H' (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)) = _
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      change squareDyadicInterpolant N H' p - squareDyadicInterpolant N H' q +
        ((squareDyadicInterpolant (N + 1) H' p - squareDyadicInterpolant N H' p) -
          (squareDyadicInterpolant (N + 1) H' q - squareDyadicInterpolant N H' q)) = _
      ring

  -- Up to level k use the slope estimate (26) and sum a growing geometric progression.
  have hfirst : (∑ n ∈ Finset.range (k + 1), |Δ n|) ≤ A * b * S := by
    have hterm (n : ℕ) :
        |Δ n| ≤ 8 * b * w n * (2 : ℝ) ^ ((n : ℝ) / 2) * d := by
      have hpow : (squareDyadicSize n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) =
          (2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [squareDyadicSize, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc
        _ ≤ 2 * (squareDyadicSize n : ℝ) * ‖G n‖ * d := hsmall n
        _ ≤ 2 * (squareDyadicSize n : ℝ) * (4 * (b * w n * (2 : ℝ) ^ (-(n : ℝ) / 2))) * d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnorm n) (by positivity)) hd0
        _ = 8 * b * w n * ((squareDyadicSize n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * d := by ring
        _ = _ := by rw [hpow]
    exact (Finset.sum_le_sum fun n _ => hterm n).trans
      (by simpa only [w, S, mul_assoc] using hhead b d hb hd0 k hmesh)
  -- Above level k use the two supremum-norm bounds (27) and the weighted tail sum.
  have hlast (N : ℕ) : (∑ j ∈ Finset.range N, |Δ (k + 1 + j)|) ≤ 4 * M * b * S := by
    have hterm (j : ℕ) :
        |Δ (k + 1 + j)| ≤
          4 * (2 * (b * w (k + j + 1) * (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2))) := by
      let n := k + j + 1
      have habs (p : SquareUnit) : |G n p| ≤ ‖G n‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (G n) p
      rw [Nat.add_right_comm k 1 j]
      calc
        |Δ n| ≤ 2 * ‖G n‖ := (abs_sub _ _).trans
          (by linarith only [habs p, habs q])
        _ ≤ _ := by linarith only [hnorm n]
    calc
      _ ≤ ∑ j ∈ Finset.range N,
        4 * (2 * (b * w (k + j + 1) * (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        simpa only [w, S, mul_assoc] using mul_le_mul_of_nonneg_left (htail b hb k N)
          (by norm_num : (0 : ℝ) ≤ 4)
  have hfinite (N : ℕ) :
      |squareDyadicInterpolant (k + N) H' p - squareDyadicInterpolant (k + N) H' q| ≤
        (A + 4 * M) * b * S := by
    rw [← htel, Nat.add_right_comm k N 1]
    calc
      _ ≤ ∑ n ∈ Finset.range (k + 1 + N), |Δ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.sum_range_add]
        linarith only [hfirst, hlast N]
  -- Uniform convergence on the square gives the limit of the finite telescopes.
  have hshift : Filter.Tendsto (fun N : ℕ => k + N) Filter.atTop Filter.atTop := by
    simpa only [Nat.add_comm] using Filter.tendsto_add_atTop_nat k
  have hlimit := le_of_tendsto (((huniform.tendsto_at p).sub (huniform.tendsto_at q)).abs.comp
    hshift)
    (Filter.Eventually.of_forall hfinite)
  change |H y - H x| ≤ (A + 4 * M) * b * S at hlimit
  calc
    _ ≤ (A + 4 * M) * b * S := hlimit
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hscale
        (show 0 ≤ (A + 4 * M) * b by positivity)]

end PathLaws
end
