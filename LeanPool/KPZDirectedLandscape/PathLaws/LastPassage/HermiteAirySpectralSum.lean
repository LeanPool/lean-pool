/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryOutwardBound
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryComplementaryMesh

/-! # Hermite occupied modes at the soft edge

The mesh reindexing for Adler–van Moerbeke (2005), Lemmas 7.1–7.2. -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws

/-- At a fixed nonnegative mesh point the cell index is eventually below the
rank and is negligible relative to it, as in the mode reindexing of
Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem hermite_edge_mesh_index (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => (⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℝ) / n)
      atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ < n := by
  let h : ℕ → ℝ := fun n => (n : ℝ)^(-(1 : ℝ)/3)
  -- The soft-edge mesh tends to zero and satisfies n h^3 = 1.
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa only [h, Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp
        tendsto_natCast_atTop_atTop
  have hscale : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (h n)^3 = 1 := by
    filter_upwards [hn] with n hnn
    dsimp [h]
    calc
      _ = (n : ℝ) * (n : ℝ)^(-1 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn.le]
        congr 1; norm_num
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hnn.ne']
  -- The cell position stays bounded, whereas two remaining powers of h vanish.
  have hcell : Tendsto (fun n => (⌊z / h n⌋₊ : ℝ) * h n) atTop (𝓝 z) := by
    simpa only [h, neg_div, mul_comm] using complementary_mesh_floor_limit hz
  have hratio : Tendsto (fun n => (⌊z / h n⌋₊ : ℝ) / n) atTop (𝓝 0) := by
    have hl := hcell.mul (hh.pow 2)
    rw [show z * 0 ^ 2 = 0 by ring] at hl
    refine hl.congr' ?_
    filter_upwards [hn, hscale] with n hnn hs
    have hn0 : (n : ℝ) ≠ 0 := hnn.ne'
    calc
      (⌊z / h n⌋₊ : ℝ) * h n * h n ^ 2 =
          (⌊z / h n⌋₊ : ℝ) * ((h n)^3) := by ring
      _ = (⌊z / h n⌋₊ : ℝ) / n := by
        have : (h n)^3 = 1 / (n : ℝ) := (eq_div_iff hn0).2 (by nlinarith [hs])
        simp only [this, div_eq_mul_inv, one_mul]
  refine ⟨hratio, ?_⟩
  -- A ratio strictly below one gives the required natural-number inequality.
  filter_upwards [hn, hratio.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hnn hr
  have hi : (⌊z / h n⌋₊ : ℝ) < n := (div_lt_one hnn).mp hr
  change ⌊z / h n⌋₊ < n
  exact_mod_cast hi

/-- The occupied mode `n - 1 - j` has asymptotic rank one relative to `n`
for the cell index `j`, as required in Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem tendsto_hermite_edge_mode_ratio (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ =>
      ((n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ) : ℝ) / n)
      atTop (𝓝 1) := by
  let j : ℕ → ℕ := fun n => ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊
  have hj := hermite_edge_mesh_index z hz
  change Tendsto (fun n : ℕ => (j n : ℝ) / n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, j n < n at hj
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  -- Subtract the negligible cell and the last-mode offset from the rank.
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hi).sub hj.1
  rw [show (1 : ℝ) - 0 - 0 = 1 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [hn, hj.2] with n hnn hjn
  have hcast : ((n - 1 - j n : ℕ) : ℝ) = (n : ℝ) - 1 - j n := by
    have hle : j n + 1 ≤ n := hjn
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [Nat.cast_one]
  rw [hcast]
  field_simp

/-- The reindexed occupied mode tends to infinity at each fixed nonnegative
mesh point, as in Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem tendsto_hermite_edge_mode_atTop (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊) atTop atTop := by
  -- The ratio tends to one, so the mode eventually exceeds half the rank.
  have hr := (tendsto_hermite_edge_mode_ratio z hz).eventually_const_lt
    (show (1 / 2 : ℝ) < 1 by norm_num)
  apply tendsto_atTop.2
  intro k
  have hn : ∀ᶠ n : ℕ in atTop, 2 * k + 1 ≤ n := eventually_ge_atTop _
  filter_upwards [hr, hn] with n hratio hlarge
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbound := (lt_div_iff₀ hpos).mp hratio
  have hk : (2 * (k : ℝ) + 1) ≤ n := by exact_mod_cast hlarge
  have : (k : ℝ) ≤ ((n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ) : ℝ) := by
    linarith
  exact_mod_cast this

/-- Rationalizing the difference of turning points isolates the mesh position;
this is the turning-point comparison in Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem hermite_edge_turning_point_rationalize (N m h : ℝ)
    (hN : 0 < N) (hm : 0 ≤ m) (hh : 0 < h) :
    2 * (Real.sqrt N - Real.sqrt m) / Real.sqrt h =
      ((N - m) * h) * (2 / (h * Real.sqrt h * (Real.sqrt N + Real.sqrt m))) := by
  -- Difference of squares converts the turning-point gap into the mode gap.
  have hsum : Real.sqrt N + Real.sqrt m ≠ 0 := by positivity
  have hroot : Real.sqrt h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh)
  have hsquare : (Real.sqrt N - Real.sqrt m) * (Real.sqrt N + Real.sqrt m) = N - m := by
    nlinarith [Real.sq_sqrt hN.le, Real.sq_sqrt hm]
  field_simp
  nlinarith [hsquare]

/-- The distance in mesh units from the reindexed mode to the rank tends to
the cell location, as in Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem tendsto_hermite_edge_mode_gap (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3) *
      ((n : ℝ) - ((n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ) : ℝ)))
      atTop (𝓝 z) := by
  let h : ℕ → ℝ := fun n => (n : ℝ)^(-(1 : ℝ)/3)
  let j : ℕ → ℕ := fun n => ⌊z / h n⌋₊
  -- The mesh width vanishes, and the floor times the width tends to z.
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa only [h, Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp
        tendsto_natCast_atTop_atTop
  have hj := (hermite_edge_mesh_index z hz).2
  change ∀ᶠ n in atTop, j n < n at hj
  have hc : Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 z) := by
    simpa only [h, j, neg_div, mul_comm] using complementary_mesh_floor_limit hz
  have ht := hh.add hc
  rw [zero_add] at ht
  -- The mode gap is exactly one plus the cell index.
  refine ht.congr' ?_
  filter_upwards [hj] with n hjn
  have hcast : ((n - 1 - j n : ℕ) : ℝ) = (n : ℝ) - 1 - j n := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [Nat.cast_one]
  change h n + (j n : ℝ) * h n = h n * ((n : ℝ) - ((n - 1 - j n : ℕ) : ℝ))
  rw [hcast]
  ring

/-- The rationalized soft-edge displacement tends to `u + z` for varying
spatial coordinates, as in Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem tendsto_hermite_edge_rationalized_displacement (z u : ℝ) (hz : 0 ≤ z)
    (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n : ℕ =>
      let m := (n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ)
      let r := (m : ℝ) / n
      r^((1 : ℝ)/6) * v n +
        2 * ((n : ℝ)^(-(1 : ℝ)/3) * ((n : ℝ) - m)) * r^((1 : ℝ)/6) /
          (1 + Real.sqrt r)) atTop (𝓝 (u + z)) := by
  let r : ℕ → ℝ := fun n =>
    ((n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ) : ℝ) / n
  let g : ℕ → ℝ := fun n => (n : ℝ)^(-(1 : ℝ)/3) *
    ((n : ℝ) - ((n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ) : ℝ))
  -- Both the fractional-power ratio and the square-root ratio converge to one.
  have hr : Tendsto r atTop (𝓝 1) := tendsto_hermite_edge_mode_ratio z hz
  have hp : Tendsto (fun n => (r n)^((1 : ℝ)/6)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hr.rpow_const (Or.inl one_ne_zero)
  have hs : Tendsto (fun n => Real.sqrt (r n)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using hr.sqrt
  have hg : Tendsto g atTop (𝓝 z) := tendsto_hermite_edge_mode_gap z hz
  -- Substitute those limits into the rationalized expression.
  have ht := (hp.mul hv).add (((hg.const_mul 2).mul hp).div
    (tendsto_const_nhds.add hs) (by norm_num : (1 : ℝ) + 1 ≠ 0))
  convert ht using 1; norm_num

/-- The ratio of rank and mode spatial scales is `(m / N)^(1/6)`, in the
normalization of Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem hermite_edge_spatial_scale_ratio (N m : ℝ) (hN : 0 < N) (hm : 0 < m) :
    Real.sqrt (N^(-(1 : ℝ)/3)) / m^(-(1 : ℝ)/6) = (m / N)^((1 : ℝ)/6) := by
  -- Express the square root and both negative powers as positive powers.
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le, Real.div_rpow hm.le hN.le]
  have he : (-(1 : ℝ) / 3) * (1 / 2) = -(1 / 6) := by norm_num
  rw [he, Real.rpow_neg hN.le, show (-(1 : ℝ)/6) = -((1 : ℝ)/6) by ring,
    Real.rpow_neg hm.le]
  field_simp

/-- The actual rank-edge coordinate, expressed in mode-edge units, has the
rationalized form used in Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem hermite_edge_displacement_eq (N m u : ℝ) (hN : 0 < N) (hm : 0 < m) :
    let h := N^(-(1 : ℝ)/3)
    (2 * Real.sqrt N + Real.sqrt h * u - 2 * Real.sqrt m) / m^(-(1 : ℝ)/6) =
      (m / N)^((1 : ℝ)/6) * u +
        2 * (h * (N - m)) * (m / N)^((1 : ℝ)/6) /
          (1 + Real.sqrt (m / N)) := by
  intro h
  have hh : 0 < h := Real.rpow_pos_of_pos hN _
  have hb : 0 < m^(-(1 : ℝ)/6) := Real.rpow_pos_of_pos hm _
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hratio := hermite_edge_spatial_scale_ratio N m hN hm
  change Real.sqrt h / m^(-(1 : ℝ)/6) = _ at hratio
  -- The cubic edge scale gives h * sqrt(h) * sqrt(N) = 1.
  have hprod : h * Real.sqrt h * Real.sqrt N = 1 := by
    dsimp [h]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le,
      ← Real.rpow_add hN, ← Real.rpow_add hN]
    have he : (-(1 : ℝ)/3) + (-(1 : ℝ)/3) * (1/2) + 1/2 = 0 := by norm_num
    rw [he, Real.rpow_zero]
  -- Extract sqrt(m / N) from the turning-point denominator.
  have hs : Real.sqrt (m / N) = Real.sqrt m / Real.sqrt N := Real.sqrt_div hm.le N
  have hsroot : Real.sqrt N * Real.sqrt (m / N) = Real.sqrt m := by
    rw [hs]
    field_simp
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsum : 0 < 1 + Real.sqrt (m / N) := by positivity
  have hden : h * Real.sqrt h * (Real.sqrt N + Real.sqrt m) =
      1 + Real.sqrt (m / N) := by
    calc
      _ = (h * Real.sqrt h * Real.sqrt N) * (1 + Real.sqrt (m / N)) := by
        rw [← hsroot]
        ring
      _ = _ := by rw [hprod, one_mul]
  have hrat := hermite_edge_turning_point_rationalize N m h hN hm.le hh
  have hgap : (Real.sqrt N - Real.sqrt m) * (1 + Real.sqrt (m / N)) =
      (N - m) * h * Real.sqrt h := by
    rw [← hden]
    field_simp at hrat
    nlinarith [hrat]
  rw [← hratio]
  field_simp
  nlinarith [hgap]

/-- The actual rank-edge coordinate, measured from the occupied mode's
turning point, tends to `u + z`; see Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem tendsto_hermite_edge_displacement (z u : ℝ) (hz : 0 ≤ z)
    (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n : ℕ =>
      let m := (n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ)
      (2 * Real.sqrt n + Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) * v n -
        2 * Real.sqrt m) / (m : ℝ)^(-(1 : ℝ)/6)) atTop (𝓝 (u + z)) := by
  -- The mode and rank are positive eventually, so the exact identity applies.
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hm : ∀ᶠ n : ℕ in atTop,
      0 < n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ :=
    (tendsto_hermite_edge_mode_atTop z hz).eventually_gt_atTop 0
  apply (tendsto_hermite_edge_rationalized_displacement z u hz v hv).congr'
  filter_upwards [hn, hm] with n hnn hmm
  have hmreal : (0 : ℝ) < (n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ) := by
    exact_mod_cast hmm
  exact (hermite_edge_displacement_eq n _ (v n) hnn hmreal).symm

/-- The occupied spectral weight converges at a fixed mesh point for varying
clocks, in the normalization of Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem tendsto_hermite_edge_spectral_weight (z d : ℝ) (hz : 0 ≤ z)
    (clock : ℕ → ℝ) (hd : Tendsto clock atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => Real.exp (clock n *
      ((n : ℝ)^(-(1 : ℝ)/3) * ((n : ℝ) -
        ((n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊ : ℕ) : ℝ)))))
      atTop (𝓝 (Real.exp (d * z))) := by
  -- Multiply the converging clock by the mesh-scaled mode gap, then exponentiate.
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (hd.mul (tendsto_hermite_edge_mode_gap z hz))

/-- The actual rank-normalized occupied mode converges at a fixed mesh point,
including varying spatial coordinates; see `tendsto_hermiteMode_airyContour`
and Adler–van Moerbeke (2005), Lemma 7.2. -/
theorem tendsto_hermite_edge_mesh_mode (z u : ℝ) (hz : 0 ≤ z)
    (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 u)) :
    MeasureTheory.Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    Tendsto (fun n : ℕ =>
      let m := n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊
      (n : ℝ)^((1 : ℝ)/12) * hermiteMode m
        (2 * Real.sqrt n + Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) * v n))
      atTop (𝓝 ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)) := by
  let m : ℕ → ℕ := fun n => n - 1 - ⌊z / (n : ℝ)^(-(1 : ℝ)/3)⌋₊
  let w : ℕ → ℝ := fun n => (2 * Real.sqrt n +
    Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) * v n - 2 * Real.sqrt (m n : ℝ)) /
      (m n : ℝ)^(-(1 : ℝ)/6)
  have hm : Tendsto m atTop atTop := tendsto_hermite_edge_mode_atTop z hz
  have hw : Tendsto w atTop (𝓝 (u + z)) := tendsto_hermite_edge_displacement z u hz v hv
  obtain ⟨hint, hmode⟩ := tendsto_hermiteMode_airyContour_reindexed m hm w (u + z) hw
  refine ⟨hint, ?_⟩
  -- The normalization ratio tends to one because mode/rank tends to one.
  have hr : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1) :=
    tendsto_hermite_edge_mode_ratio z hz
  have hr' : Tendsto (fun n : ℕ => (n : ℝ) / m n) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using hr.inv₀ one_ne_zero
  have hp : Tendsto (fun n : ℕ => ((n : ℝ) / m n)^((1 : ℝ)/12)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hr'.rpow_const (Or.inl one_ne_zero)
  have ht := hp.mul hmode
  rw [one_mul] at ht
  refine ht.congr' ?_
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hmpos : ∀ᶠ n in atTop, 0 < m n := hm.eventually_gt_atTop 0
  filter_upwards [hn, hmpos] with n hnn hmm
  have hmm' : 0 < (m n : ℝ) := by exact_mod_cast hmm
  have hb : (m n : ℝ)^(-(1 : ℝ)/6) ≠ 0 := (Real.rpow_pos_of_pos hmm' _).ne'
  have hc : (m n : ℝ)^((1 : ℝ)/12) ≠ 0 := (Real.rpow_pos_of_pos hmm' _).ne'
  -- Restore the physical point and cancel the mode normalization.
  have hx : 2 * Real.sqrt (m n : ℝ) + (m n : ℝ)^(-(1 : ℝ)/6) * w n =
      2 * Real.sqrt n + Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) * v n := by
    dsimp [w]
    field_simp
    ring
  rw [hx, Real.div_rpow hnn.le hmm'.le]
  field_simp
  simp only [m, neg_div]

/-- The occupied mesh integrand converges pointwise for varying clocks and
spatial coordinates, using `tendsto_hermiteMode_airyContour` in the
normalization of Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem tendsto_hermite_occupied_mesh (z u v d : ℝ) (hz : 0 ≤ z)
    (us vs ds : ℕ → ℝ) (hu : Tendsto us atTop (𝓝 u))
    (hv : Tendsto vs atTop (𝓝 v)) (hd : Tendsto ds atTop (𝓝 d)) :
    MeasureTheory.Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    MeasureTheory.Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    Tendsto (fun n : ℕ =>
      let h := (n : ℝ)^(-(1 : ℝ)/3)
      let j := ⌊z / h⌋₊
      let m := n - 1 - j
      if j < n then
        Real.exp (ds n * (h * ((n : ℝ) - m))) *
          ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt n + Real.sqrt h * us n)) *
          ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt n + Real.sqrt h * vs n))
      else 0) atTop (𝓝 (Real.exp (d*z) *
        ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
          ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) *
        ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
          ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re))) := by
  -- Both spatial modes and the spectral weight converge separately.
  obtain ⟨hui, hum⟩ := tendsto_hermite_edge_mesh_mode z u hz us hu
  obtain ⟨hvi, hvm⟩ := tendsto_hermite_edge_mesh_mode z v hz vs hv
  refine ⟨hui, hvi, ?_⟩
  have hw := tendsto_hermite_edge_spectral_weight z d hz ds hd
  have ht := (hw.mul hum).mul hvm
  -- The floor index lies in the occupied range eventually.
  refine ht.congr' ?_
  filter_upwards [(hermite_edge_mesh_index z hz).2] with n hn
  simp only [hn, ite_true]

/-- Two rank-normalized modes supply the inverse square-root mesh factor,
as in the occupied mesh of Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem hermite_edge_mesh_normalization (N : ℝ) (hN : 0 < N) :
    (N^((1 : ℝ)/12))^2 = (Real.sqrt (N^(-(1 : ℝ)/3)))⁻¹ := by
  -- Both sides are the same real power of the positive rank.
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le]
  congr 1; norm_num

/-- Reindex the shared occupied kernel by the soft-edge mesh cells in
Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem hermiteOccupied_edge_mesh (N : ℕ) (hN : 0 < N) (d u v : ℝ) :
    let h := (N : ℝ)^(-(1 : ℝ)/3)
    let x := 2 * Real.sqrt N + Real.sqrt h * u
    let y := 2 * Real.sqrt N + Real.sqrt h * v
    Real.sqrt h * Real.exp ((N : ℝ) * (d*h)) * hermiteOccupied N (d*h) x y =
      h * ∑ j ∈ Finset.range N,
        let m := N - 1 - j
        Real.exp (d * (h * ((N : ℝ) - m))) *
          ((N : ℝ)^((1 : ℝ)/12) * hermiteMode m x) *
          ((N : ℝ)^((1 : ℝ)/12) * hermiteMode m y) := by
  intro h x y
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := Real.rpow_pos_of_pos hNr _
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hfactor : h * ((N : ℝ)^((1 : ℝ)/12))^2 = Real.sqrt h := by
    rw [hermite_edge_mesh_normalization N hNr]
    change h * (Real.sqrt h)⁻¹ = Real.sqrt h
    have hsquare := Real.sq_sqrt hh.le
    field_simp
    nlinarith
  -- Apply the clock gauge and reverse the occupied mode index.
  have hg := hermiteOccupied_clock_gauge N 0 (d*h) x y
  simp only [sub_zero, zero_sub] at hg
  calc
    _ = Real.sqrt h * (Real.exp ((N : ℝ) * (d*h)) * hermiteOccupied N (d*h) x y) := by ring
    _ = _ := by
      rw [hg, Finset.mul_sum, Finset.mul_sum]
      conv_lhs => rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j _
      have he : -((N : ℝ) - (N - 1 - j : ℕ)) * (-(d*h)) =
          d * (h * ((N : ℝ) - (N - 1 - j : ℕ))) := by ring
      rw [he, ← hfactor]
      ring

/-- The rank and inverse-mesh clock compensations agree, as in the edge
scaling of Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem hermite_edge_clock_exponent (N d : ℝ) (hN : 0 < N) :
    N * (d * N ^ (-(1:ℝ)/3)) = d / (N ^ (-(1:ℝ)/3))^2 := by
  let h := N ^ (-(1:ℝ)/3)
  -- The cubic mesh satisfies N h³ = 1.
  have he : N * h ^ 3 = 1 := by
    dsimp [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num only [Nat.cast_ofNat] at ⊢
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hN.ne'
  have hp : h ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  -- Cancel the positive mesh squared.
  change N * (d * h) = d / h^2
  apply (eq_div_iff (pow_ne_zero 2 hp)).2
  calc
    N * (d * h) * h^2 = d * (N * h^3) := by ring
    _ = d := by rw [he, mul_one]

end PathLaws
