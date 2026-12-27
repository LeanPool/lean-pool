/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoCarrierMixing.Gap

/-! # Eigenvector mixing ratios and weights

Candidate model only. Claims only what Lean proves.

For the upper eigenvalue `m + s` an eigenvector is `(1, ratioPlus d g s)` with
signed ratio `(s - d) / g`; for the lower, `(1, ratioMinus d g s)` with signed
ratio `-(s + d) / g`. This module proves the eigenvector equations in both rows,
orthogonality in ratio form `ratioPlus * ratioMinus = -1`, the sign pattern set by
the coupling sign, the carrier weights `(s + d) / (2 * s)` and `(s - d) / (2 * s)`
summing to one with maximal mixing `1 / 2, 1 / 2` exactly at resonance, and
squared ratio bounds deciding which carrier dominates which eigenstate from the
detuning sign alone.

Overlap fence: mixing ratios and weights of two coupled carriers, not a sector
readout (SectorReadout) and not a density gradient (DensityGradient). Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 source. C19 foundation: Greg D. Partin (c19-core), credited distinctly;
no derivation of `d` or `g` from C19 dynamics is claimed.
-/

namespace LeanPool.TwoCarrierMixing

public section

/-- Signed mixing ratio of the upper eigenstate: carrier-two amplitude over carrier-
one amplitude, `(s - d) / g`.
-/
@[expose] def ratioPlus (d g s : Rat) : Rat :=
  (s - d) / g

/-- Signed mixing ratio of the lower eigenstate: `-(s + d) / g`.
-/
@[expose] def ratioMinus (d g s : Rat) : Rat :=
  -(s + d) / g

/-- Weight of carrier one in the upper eigenstate: `(s + d) / (2 * s)`.
-/
@[expose] def weightPlus1 (d s : Rat) : Rat :=
  (s + d) / (2 * s)

/-- Weight of carrier two in the upper eigenstate: `(s - d) / (2 * s)`.
-/
@[expose] def weightPlus2 (d s : Rat) : Rat :=
  (s - d) / (2 * s)

/-- Weight of carrier one in the lower eigenstate. -/
@[expose] def weightMinus1 (d s : Rat) : Rat :=
  (s - d) / (2 * s)

/-- Weight of carrier two in the lower eigenstate. -/
@[expose] def weightMinus2 (d s : Rat) : Rat :=
  (s + d) / (2 * s)

theorem s_sub_d_pos_of_coupling {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) : 0 < s - d := by
  have h1 := absRat_d_lt_root hs hs0 hg
  have h2 := le_absRat d
  grind

theorem s_add_d_pos_of_coupling {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) : 0 < s + d := by
  have h1 := absRat_d_lt_root hs hs0 hg
  have h2 := neg_le_absRat d
  grind

theorem s_sub_d_nonneg {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    0 ≤ s - d := by
  have h1 := absRat_d_le_root hs hs0
  have h2 := le_absRat d
  grind

theorem s_add_d_nonneg {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    0 ≤ s + d := by
  have h1 := absRat_d_le_root hs hs0
  have h2 := neg_le_absRat d
  grind

/-! ## Eigenvector equations and orthogonality -/

theorem eigvec_plus_row1 {m d g s : Rat}
    (hg : g ≠ 0) :
    (level1 m d - eigPlus m s)
      + g * ratioPlus d g s = 0 := by
  unfold level1 eigPlus ratioPlus; grind

theorem eigvec_plus_row2 {m d g s : Rat}
    (hs : s * s = disc d g) (hg : g ≠ 0) :
    g + (level2 m d - eigPlus m s)
      * ratioPlus d g s = 0 := by
  unfold level2 eigPlus ratioPlus disc at *
  grind

theorem eigvec_minus_row1 {m d g s : Rat}
    (hg : g ≠ 0) :
    (level1 m d - eigMinus m s)
      + g * ratioMinus d g s = 0 := by
  unfold level1 eigMinus ratioMinus; grind

theorem eigvec_minus_row2 {m d g s : Rat}
    (hs : s * s = disc d g) (hg : g ≠ 0) :
    g + (level2 m d - eigMinus m s)
      * ratioMinus d g s = 0 := by
  unfold level2 eigMinus ratioMinus disc at *
  grind

theorem ratio_product {d g s : Rat}
    (hs : s * s = disc d g) (hg : g ≠ 0) :
    ratioPlus d g s * ratioMinus d g s = -1 := by
  unfold ratioPlus ratioMinus disc at *
  grind

theorem ratioPlus_ne_zero {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) : ratioPlus d g s ≠ 0 := by
  unfold ratioPlus
  have h1 := s_sub_d_pos_of_coupling hs hs0 hg
  grind

theorem ratioMinus_ne_zero {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) : ratioMinus d g s ≠ 0 := by
  unfold ratioMinus
  have h1 := s_add_d_pos_of_coupling hs hs0 hg
  grind

theorem ratio_signs {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    (0 < g → 0 < ratioPlus d g s
      ∧ ratioMinus d g s < 0)
    ∧ (g < 0 → ratioPlus d g s < 0
      ∧ 0 < ratioMinus d g s) := by
  have h1 := s_sub_d_pos_of_coupling hs hs0 hg
  have h2 := s_add_d_pos_of_coupling hs hs0 hg
  unfold ratioPlus ratioMinus
  constructor
  · intro hgpos
    constructor
    · exact div_pos' h1 hgpos
    · rw [Rat.div_lt_iff hgpos]; grind
  · intro hgneg
    constructor
    · by_cases hlt : (s - d) / g < 0
      · exact hlt
      · exfalso
        have h3 : (0 : Rat) ≤ (s - d) / g := by grind
        have h4 := Rat.mul_nonneg h3
          (show (0 : Rat) ≤ -g by grind)
        have h5 : (s - d) / g * (-g) = -(s - d) := by
          grind
        grind
    · have h3 : (0 : Rat) < (s + d) / (-g) :=
        div_pos' h2 (by grind)
      have h4 : -(s + d) / g = (s + d) / (-g) := by
        grind
      rw [h4]; exact h3

/-- Main result: eigenvector ratios and orthogonality. Both rows of both eigenvector
equations hold, the ratios multiply to `-1` (orthogonality of the two eigenstates
in ratio form), neither ratio vanishes at nonzero coupling, and the coupling sign
fixes both ratio signs.
-/
theorem mixing_ratio_orthogonality {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    (level1 m d - eigPlus m s)
        + g * ratioPlus d g s = 0
      ∧ g + (level2 m d - eigPlus m s)
          * ratioPlus d g s = 0
      ∧ (level1 m d - eigMinus m s)
          + g * ratioMinus d g s = 0
      ∧ g + (level2 m d - eigMinus m s)
          * ratioMinus d g s = 0
      ∧ ratioPlus d g s * ratioMinus d g s = -1
      ∧ ratioPlus d g s ≠ 0
      ∧ ratioMinus d g s ≠ 0
      ∧ (0 < g → 0 < ratioPlus d g s
          ∧ ratioMinus d g s < 0)
      ∧ (g < 0 → ratioPlus d g s < 0
          ∧ 0 < ratioMinus d g s) := by
  refine ⟨eigvec_plus_row1 hg,
    eigvec_plus_row2 hs hg,
    eigvec_minus_row1 hg,
    eigvec_minus_row2 hs hg,
    ratio_product hs hg,
    ratioPlus_ne_zero hs hs0 hg,
    ratioMinus_ne_zero hs hs0 hg,
    (ratio_signs hs hs0 hg).1,
    (ratio_signs hs hs0 hg).2⟩

/-! ## Carrier weights -/

theorem weightPlus_sum {d s : Rat} (hs : s ≠ 0) :
    weightPlus1 d s + weightPlus2 d s = 1 := by
  unfold weightPlus1 weightPlus2; grind

theorem weightMinus_sum {d s : Rat} (hs : s ≠ 0) :
    weightMinus1 d s + weightMinus2 d s = 1 := by
  unfold weightMinus1 weightMinus2; grind

theorem weight_swap (d s : Rat) :
    weightMinus1 d s = weightPlus2 d s
      ∧ weightMinus2 d s = weightPlus1 d s := by
  unfold weightMinus1 weightMinus2
    weightPlus1 weightPlus2
  exact ⟨rfl, rfl⟩

theorem weightPlus1_nonneg {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s) :
    0 ≤ weightPlus1 d s := by
  unfold weightPlus1
  apply div_nonneg' (s_add_d_nonneg hs (by grind))
  grind

theorem weightPlus2_nonneg {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s) :
    0 ≤ weightPlus2 d s := by
  unfold weightPlus2
  apply div_nonneg' (s_sub_d_nonneg hs (by grind))
  grind

theorem weightPlus1_le_one {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s) :
    weightPlus1 d s ≤ 1 := by
  have h1 := weightPlus_sum (d := d) (show s ≠ 0 by grind)
  have h2 := weightPlus2_nonneg hs hs0
  grind

theorem weightPlus2_le_one {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s) :
    weightPlus2 d s ≤ 1 := by
  have h1 := weightPlus_sum (d := d) (show s ≠ 0 by grind)
  have h2 := weightPlus1_nonneg hs hs0
  grind

theorem weightPlus_diff {d s : Rat} (hs : s ≠ 0) :
    weightPlus1 d s - weightPlus2 d s = d / s := by
  unfold weightPlus1 weightPlus2; grind

theorem weight_resonance {g s : Rat}
    (_hs : s * s = disc 0 g) (hs0 : 0 < s) :
    weightPlus1 0 s = 1 / 2
      ∧ weightPlus2 0 s = 1 / 2
      ∧ weightMinus1 0 s = 1 / 2
      ∧ weightMinus2 0 s = 1 / 2 := by
  unfold weightPlus1 weightPlus2
    weightMinus1 weightMinus2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem weight_dominance {d s : Rat} (hs0 : 0 < s) :
    (0 < d → 1 / 2 < weightPlus1 d s
      ∧ weightPlus2 d s < 1 / 2)
    ∧ (d < 0 → weightPlus1 d s < 1 / 2
      ∧ 1 / 2 < weightPlus2 d s)
    ∧ (d = 0 → weightPlus1 d s = 1 / 2) := by
  unfold weightPlus1 weightPlus2
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    constructor
    · rw [Rat.lt_div_iff (by grind : (0:Rat) < 2 * s)]
      grind
    · rw [Rat.div_lt_iff (by grind : (0:Rat) < 2 * s)]
      grind
  · intro hd
    constructor
    · rw [Rat.div_lt_iff (by grind : (0:Rat) < 2 * s)]
      grind
    · rw [Rat.lt_div_iff (by grind : (0:Rat) < 2 * s)]
      grind
  · intro hd; rw [hd]; grind

theorem weight_of_ratio {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s)
    (hg : g ≠ 0) :
    weightPlus1 d s
        = 1 / (1 + ratioPlus d g s * ratioPlus d g s)
      ∧ weightPlus2 d s
        = (ratioPlus d g s * ratioPlus d g s)
          / (1 + ratioPlus d g s * ratioPlus d g s) := by
  unfold weightPlus1 weightPlus2 ratioPlus disc at *
  constructor <;> grind

/-- Main result: carrier weights. The upper weights sum to one, lie in `[0, 1]`,
differ by exactly `d / s`, swap between the two eigenstates, are both `1 / 2` at
resonance (maximal mixing), and the detuning sign decides which carrier dominates
the upper eigenstate.
-/
theorem mixing_weights {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s) :
    weightPlus1 d s + weightPlus2 d s = 1
      ∧ weightMinus1 d s + weightMinus2 d s = 1
      ∧ 0 ≤ weightPlus1 d s ∧ weightPlus1 d s ≤ 1
      ∧ 0 ≤ weightPlus2 d s ∧ weightPlus2 d s ≤ 1
      ∧ weightPlus1 d s - weightPlus2 d s = d / s
      ∧ weightMinus1 d s = weightPlus2 d s
      ∧ weightMinus2 d s = weightPlus1 d s
      ∧ (d = 0 → weightPlus1 d s = 1 / 2
          ∧ weightPlus2 d s = 1 / 2)
      ∧ (0 < d → 1 / 2 < weightPlus1 d s)
      ∧ (d < 0 → weightPlus1 d s < 1 / 2) := by
  refine ⟨weightPlus_sum (by grind),
    weightMinus_sum (by grind),
    weightPlus1_nonneg hs hs0,
    weightPlus1_le_one hs hs0,
    weightPlus2_nonneg hs hs0,
    weightPlus2_le_one hs hs0,
    weightPlus_diff (by grind),
    (weight_swap d s).1, (weight_swap d s).2,
    ?_, ?_, ?_⟩
  · intro hd
    have h := weight_resonance (g := g)
      (s := s) (by rw [hd] at hs; exact hs) hs0
    rw [hd]; exact ⟨h.1, h.2.1⟩
  · intro hd; exact ((weight_dominance hs0).1 hd).1
  · intro hd; exact ((weight_dominance hs0).2.1 hd).1

/-! ## Squared ratio bounds -/

theorem ratioPlus_sq {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    ratioPlus d g s * ratioPlus d g s
      = (s - d) / (s + d) := by
  unfold ratioPlus disc at *
  have h1 := s_add_d_pos_of_coupling hs hs0 hg
  grind

theorem ratioMinus_sq {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    ratioMinus d g s * ratioMinus d g s
      = (s + d) / (s - d) := by
  unfold ratioMinus disc at *
  have h1 := s_sub_d_pos_of_coupling hs hs0 hg
  grind

theorem ratio_double_angle {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    ratioPlus d g s - 1 / ratioPlus d g s
      = -2 * d / g := by
  unfold ratioPlus disc at *
  have h1 := s_sub_d_pos_of_coupling hs hs0 hg
  grind

theorem ratioPlus_sq_le_one_of_nonneg {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) (hd : 0 ≤ d) :
    ratioPlus d g s * ratioPlus d g s ≤ 1 := by
  rw [ratioPlus_sq hs hs0 hg]
  apply div_le_of_le_mul
    (s_add_d_pos_of_coupling hs hs0 hg)
  grind

theorem one_le_ratioPlus_sq_of_nonpos {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) (hd : d ≤ 0) :
    1 ≤ ratioPlus d g s * ratioPlus d g s := by
  rw [ratioPlus_sq hs hs0 hg]
  apply le_div_of_mul_le
    (s_add_d_pos_of_coupling hs hs0 hg)
  grind

theorem ratioPlus_sq_eq_one_iff {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    ratioPlus d g s * ratioPlus d g s = 1 ↔ d = 0 := by
  rw [ratioPlus_sq hs hs0 hg]
  have h1 := s_add_d_pos_of_coupling hs hs0 hg
  constructor
  · intro h
    have h2 : s - d = s + d := by
      have h3 : (s - d) / (s + d) * (s + d)
          = 1 * (s + d) := by rw [h]
      grind
    grind
  · intro h; rw [h]; grind

/-- Main result: squared mixing-ratio bounds. The upper squared ratio is `(s - d) / (s
+ d)`, at most one exactly on the nonnegative-detuning side, at least one on the
other, equal to one exactly at resonance; the lower squared ratio is its
reciprocal form; and `r - 1 / r = -2 * d / g` exactly.
-/
theorem mixing_ratio_bounds {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    ratioPlus d g s * ratioPlus d g s
        = (s - d) / (s + d)
      ∧ ratioMinus d g s * ratioMinus d g s
        = (s + d) / (s - d)
      ∧ (0 ≤ d → ratioPlus d g s * ratioPlus d g s
          ≤ 1)
      ∧ (d ≤ 0 → 1 ≤ ratioPlus d g s
          * ratioPlus d g s)
      ∧ (ratioPlus d g s * ratioPlus d g s = 1
          ↔ d = 0)
      ∧ ratioPlus d g s - 1 / ratioPlus d g s
        = -2 * d / g := by
  refine ⟨ratioPlus_sq hs hs0 hg,
    ratioMinus_sq hs hs0 hg,
    fun hd => ratioPlus_sq_le_one_of_nonneg
      hs hs0 hg hd,
    fun hd => one_le_ratioPlus_sq_of_nonpos
      hs hs0 hg hd,
    ratioPlus_sq_eq_one_iff hs hs0 hg,
    ratio_double_angle hs hs0 hg⟩

end

end LeanPool.TwoCarrierMixing
