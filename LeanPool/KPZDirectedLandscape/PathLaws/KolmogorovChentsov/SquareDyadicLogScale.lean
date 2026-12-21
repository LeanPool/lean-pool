/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.SquareDyadicLogModulus

/-! Conversion of dyadic scales to the logarithmic modulus in DOV `L:levy-est`. -/

@[expose] public section

namespace PathLaws

/-- The floor of the logarithmic scale bounds the mesh and its weighted size,
as used in DOV `L:levy-est`. -/
theorem square_log_dyadic_scale (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    let k := ⌊-Real.log d / Real.log 2⌋₊
    d ≤ 1 / (2 : ℝ) ^ k ∧
      ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
        (max 1 (1 / Real.log 2)) ^ ((2 : ℝ) / 3) * Real.sqrt 2 *
          (Real.sqrt d * (1 + |Real.log d|) ^ ((2 : ℝ) / 3)) := by
  -- The floor traps the logarithmic scale between two consecutive levels.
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
  -- Bound the polynomial level factor by the logarithmic factor.
  have hpoly : (k : ℝ) + 1 ≤ max 1 (1 / Real.log 2) * (1 + |Real.log d|) := by
    rw [abs_of_nonpos hlog]
    have h1 : (1 : ℝ) ≤ max 1 (1 / Real.log 2) := le_max_left _ _
    have h2 : 1 / Real.log 2 ≤ max 1 (1 / Real.log 2) := le_max_right _ _
    have h3 := mul_le_mul_of_nonneg_right h2 (neg_nonneg.mpr hlog)
    have ht_eq : t = (1 / Real.log 2) * -Real.log d := by dsimp [t]; ring
    nlinarith [ht_eq]
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hpoly (by norm_num : (0 : ℝ)
    ≤ 2 / 3)
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ max 1 (1 / Real.log 2)) (by positivity : (0 : ℝ)
    ≤ 1 + |Real.log d|)] at hp
  -- Taking square roots converts the mesh estimate to the required scale.
  have hs : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ Real.sqrt 2 * Real.sqrt d := by
    have h := Real.sqrt_le_sqrt hscale
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    convert h using 1; congr 1; ring
  constructor
  · simpa [k, t, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div] using hmesh
  ·
    have h := mul_le_mul hp hs (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by positivity : 0
      ≤ (max 1 (1 / Real.log 2)) ^ ((2 : ℝ) / 3) * (1 + |Real.log d|) ^ ((2 : ℝ) / 3))
    nlinarith

private theorem squareDyadic_coarse_sum :
    ∃ A : ℝ, 0 < A ∧ ∀ (m d : ℝ), 0 ≤ m → 0 ≤ d → ∀ k : ℕ,
      d ≤ 1 / (2 : ℝ) ^ k →
      (∑ n ∈ Finset.range (k + 1),
        8 * m * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) / 2) * d) ≤
        A * m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hden : 0 < r - 1 := sub_pos.mpr hr
  refine ⟨8 * (r / (r - 1)), by positivity, ?_⟩
  intro m d hm hd k hmesh
  let w (n : ℕ) := ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)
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

open DL

/-- The corrected square modulus of DOV `L:levy-est`, obtained by telescoping
the bilinear interpolants with DV Lemma 3.3, equations (26)–(28). -/
theorem squareDyadic_log_modulus :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} (F : ℝ × ℝ → Ω → ℝ)
      (m : ℝ), 0 ≤ m → ∀ ω : Ω,
      ContinuousOn (fun p => F p ω) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
      ω ∉ ⋃ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k))
        (j : Fin (2 ^ k + 1)), squareDyadicEdgeEvent F m k d i j →
      ∀ x y u v : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |F (x, y) ω - F (u, v) ω| ≤ C * m *
        (Real.sqrt (max |x - u| |y - v|) *
          (1 + |Real.log (max |x - u| |y - v|)|) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨A, hA, hhead⟩ := squareDyadic_coarse_sum
  obtain ⟨M, hM, htail⟩ := squareDyadic_weighted_sum_bound
  let B : ℝ := (max 1 (1 / Real.log 2)) ^ ((2 : ℝ) / 3) * Real.sqrt 2
  refine ⟨2 * (A + 4 * M) * B, by dsimp [B]; positivity, ?_⟩
  intro Ω F m hm ω hc hω x y u v hx hy hu hv
  let d : ℝ := max |x - u| |y - v|
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) (le_max_left _ _)
  -- Equal points give zero directly.
  by_cases hd : d = 0
  · have hxu : x = u := by
      have h := le_trans (le_max_left |x - u| |y - v|) (le_of_eq hd)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have hyv : y = v := by
      have h := le_trans (le_max_right |x - u| |y - v|) (le_of_eq hd)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    subst u
    subst v
    simp
  have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
  have hd1 : d ≤ 1 := by
    dsimp [d]
    apply max_le <;> rw [abs_le] <;> constructor <;>
      linarith [hx.1, hx.2, hy.1, hy.2, hu.1, hu.2, hv.1, hv.2]
  let k := ⌊-Real.log d / Real.log 2⌋₊
  obtain ⟨hmesh, hscale⟩ := square_log_dyadic_scale d hdpos hd1
  change d ≤ 1 / (2 : ℝ) ^ k at hmesh
  let w (n : ℕ) := ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)
  let S : ℝ := w k * (2 : ℝ) ^ (-(k : ℝ) / 2)
  change S ≤ B * (Real.sqrt d * (1 + |Real.log d|) ^ ((2 : ℝ) / 3)) at hscale
  let H : SquareUnit → ℝ := fun p => F (p.1, p.2) ω
  let G (n : ℕ) := squareDyadicIncrement n H
  have hH : Continuous H := hc.comp_continuous
    (continuous_subtype_val.prodMap continuous_subtype_val) (fun p => ⟨p.1.property, p.2.property⟩)
  have huniform := squareDyadicInterpolant_tendstoUniformly H hH
  -- Equation (28) supplies the common-cell norm bound at every level.
  have hnorm (n : ℕ) : ‖G n‖ ≤ 4 * (m * w n * (2 : ℝ) ^ (-(n : ℝ) / 2)) :=
    squareDyadicIncrement_norm_le_of_not_mem F m hm ω hω n
  -- Bound one coordinate segment using the actual interpolant increments.
  have hline (p q : SquareUnit)
      (hsmall : ∀ n : ℕ, |G n p - G n q| ≤ 2 * (squareDyadicSize n : ℝ) * ‖G n‖ * d) :
      |H p - H q| ≤ (A + 4 * M) * m * S := by
    let Δ (n : ℕ) := G n p - G n q
    -- Subtract the two telescopes. The level minus one values cancel.
    have htel (N : ℕ) : ∑ n ∈ Finset.range (N + 1), Δ n =
        squareDyadicInterpolant N H p - squareDyadicInterpolant N H q := by
      induction N with
      | zero =>
        simp only [Nat.zero_add, Finset.sum_range_one]
        change (squareDyadicInterpolant 0 H p - H (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)) -
          (squareDyadicInterpolant 0 H q - H (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)) = _
        ring
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        change squareDyadicInterpolant N H p - squareDyadicInterpolant N H q +
          ((squareDyadicInterpolant (N + 1) H p - squareDyadicInterpolant N H p) -
            (squareDyadicInterpolant (N + 1) H q - squareDyadicInterpolant N H q)) = _
        ring
    -- Up to level k use the slope estimate (26) and sum a growing geometric progression.
    have hfirst : (∑ n ∈ Finset.range (k + 1), |Δ n|) ≤ A * m * S := by
      have hterm (n : ℕ) :
          |Δ n| ≤ 8 * m * w n * (2 : ℝ) ^ ((n : ℝ) / 2) * d := by
        have hpow : (squareDyadicSize n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) =
            (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [squareDyadicSize, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        calc
          _ ≤ 2 * (squareDyadicSize n : ℝ) * ‖G n‖ * d := hsmall n
          _ ≤ 2 * (squareDyadicSize n : ℝ) * (4 * (m * w n * (2 : ℝ) ^ (-(n : ℝ) / 2))) * d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnorm n) (by positivity)) hd0
          _ = 8 * m * w n * ((squareDyadicSize n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * d := by ring
          _ = _ := by rw [hpow]
      exact (Finset.sum_le_sum fun n _ => hterm n).trans
        (by simpa only [w, S, mul_assoc] using hhead m d hm hd0 k hmesh)
    -- Above level k use the two supremum-norm bounds (27) and the weighted tail sum.
    have hlast (N : ℕ) : (∑ j ∈ Finset.range N, |Δ (k + 1 + j)|) ≤ 4 * M * m * S := by
      have hterm (j : ℕ) :
          |Δ (k + 1 + j)| ≤
            4 * (2 * (m * w (k + j + 1) * (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2))) := by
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
          4 * (2 * (m * w (k + j + 1) * (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2))) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          simpa only [w, S, mul_assoc] using mul_le_mul_of_nonneg_left (htail m hm k N)
            (by norm_num : (0 : ℝ) ≤ 4)
    have hfinite (N : ℕ) :
        |squareDyadicInterpolant (k + N) H p - squareDyadicInterpolant (k + N) H q| ≤
          (A + 4 * M) * m * S := by
      rw [← htel, Nat.add_right_comm k N 1]
      calc
        _ ≤ ∑ n ∈ Finset.range (k + 1 + N), |Δ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          rw [Finset.sum_range_add]
          linarith only [hfirst, hlast N]
    -- Uniform convergence on the square gives the limit of the finite telescopes.
    have hshift : Filter.Tendsto (fun N : ℕ => k + N) Filter.atTop Filter.atTop := by
      simpa only [Nat.add_comm] using Filter.tendsto_add_atTop_nat k
    exact le_of_tendsto (((huniform.tendsto_at p).sub (huniform.tendsto_at q)).abs.comp hshift)
      (Filter.Eventually.of_forall hfinite)
  -- Apply the two coordinate estimates at the same split and join the segments.
  let X : SquareUnitInterval := ⟨x, hx⟩
  let Y : SquareUnitInterval := ⟨y, hy⟩
  let U : SquareUnitInterval := ⟨u, hu⟩
  let V : SquareUnitInterval := ⟨v, hv⟩
  have hhorizontal := hline (X, Y) (U, Y) fun n =>
    (squareDyadicIncrement_coordinate_bound n H U X Y).1.trans
      (mul_le_mul_of_nonneg_left (le_max_left |x - u| |y - v|) (by positivity))
  have hvertical := hline (U, Y) (U, V) fun n =>
    (squareDyadicIncrement_coordinate_bound n H V Y U).2.trans
      (mul_le_mul_of_nonneg_left (le_max_right |x - u| |y - v|) (by positivity))
  change |H (X, Y) - H (U, V)| ≤ _
  calc
    _ ≤ 2 * (A + 4 * M) * m * S := by
      linarith only [abs_sub_le (H (X, Y)) (H (U, Y)) (H (U, V)), hhorizontal, hvertical]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hscale
        (show 0 ≤ 2 * (A + 4 * M) * m by positivity)]

end PathLaws
end
