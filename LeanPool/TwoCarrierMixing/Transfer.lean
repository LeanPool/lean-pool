/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoCarrierMixing.Mixing

/-! # Energy transfer amplitude, resonance width, decoupling

Candidate model only. Claims only what Lean proves.

Starting on one carrier, the transferred fraction oscillates with squared
amplitude `transferAmp d g = g * g / (d * d + g * g)`: full transfer exactly at
resonance, none exactly when decoupled, at least half exactly inside the resonance
width `absRat d ≤ absRat g`. The oscillation factor enters as a declared `u` in
`[0, 1]` (the squared-sine factor); no trigonometry is formalized and none is
needed for the amplitude theory. Decoupling limits are exact identities and
enclosures, not asymptotics.

Overlap fence: transfer amplitude of two coupled carriers, not a sector readout
(SectorReadout), not a density gradient (DensityGradient). Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 source. C19 foundation: Greg D. Partin (c19-core), credited distinctly;
no derivation of `d` or `g` from C19 dynamics is claimed.
-/

namespace LeanPool.TwoCarrierMixing

public section

/-- Squared energy-transfer oscillation amplitude: `g * g / (d * d + g * g)`.
-/
@[expose] def transferAmp (d g : Rat) : Rat :=
  (g * g) / disc d g

/-- Detuning share `d * d / (d * d + g * g)`, the complement of the transfer
amplitude.
-/
@[expose] def detuneShare (d g : Rat) : Rat :=
  (d * d) / disc d g

/-- Transferred fraction at declared oscillation factor `u` (squared-sine factor, in
`[0, 1]` when physical): amplitude times factor.
-/
@[expose] def transferAt (d g u : Rat) : Rat :=
  transferAmp d g * u

/-- Fraction remaining on the starting carrier. -/
@[expose] def stayAt (d g u : Rat) : Rat :=
  1 - transferAt d g u

theorem transferAmp_nonneg {d g : Rat}
    (h : 0 < disc d g) : 0 ≤ transferAmp d g :=
  div_nonneg' (sq_nonneg g) h

theorem detuneShare_nonneg {d g : Rat}
    (h : 0 < disc d g) : 0 ≤ detuneShare d g :=
  div_nonneg' (sq_nonneg d) h

theorem transferAmp_le_one {d g : Rat}
    (h : 0 < disc d g) : transferAmp d g ≤ 1 := by
  unfold transferAmp
  apply div_le_of_le_mul h
  have h1 := disc_ge_g_sq d g
  grind

theorem detuneShare_le_one {d g : Rat}
    (h : 0 < disc d g) : detuneShare d g ≤ 1 := by
  unfold detuneShare
  apply div_le_of_le_mul h
  have h1 := disc_ge_d_sq d g
  grind

theorem amp_add_share {d g : Rat}
    (h : 0 < disc d g) :
    transferAmp d g + detuneShare d g = 1 := by
  unfold transferAmp detuneShare disc at *
  grind

theorem transferAmp_pos {d g : Rat} (hg : g ≠ 0) :
    0 < transferAmp d g :=
  div_pos' (sq_pos_of_ne hg)
    (disc_pos_of_ne (Or.inr hg))

theorem transferAmp_eq_one_iff {d g : Rat}
    (hg : g ≠ 0) :
    transferAmp d g = 1 ↔ d = 0 := by
  have h : 0 < disc d g := disc_pos_of_ne (Or.inr hg)
  constructor
  · intro h1
    have h2 := amp_add_share h
    have h3 : detuneShare d g = 0 := by grind
    unfold detuneShare at h3
    have h4 : d * d = 0 := by grind
    exact eq_zero_of_sq_eq_zero h4
  · intro hd
    rw [hd]
    unfold transferAmp disc
    grind

theorem transferAmp_eq_zero_iff {d g : Rat}
    (hd : d ≠ 0) :
    transferAmp d g = 0 ↔ g = 0 := by
  have h : 0 < disc d g := disc_pos_of_ne (Or.inl hd)
  unfold transferAmp
  constructor
  · intro h1
    have h2 : g * g = 0 := by grind
    exact eq_zero_of_sq_eq_zero h2
  · intro hg; rw [hg]; grind

theorem transferAmp_swap (d g : Rat) :
    transferAmp g d = detuneShare d g := by
  unfold transferAmp detuneShare
  rw [disc_swap]

theorem transferAmp_sign_invariant (d g : Rat) :
    transferAmp (-d) g = transferAmp d g
      ∧ transferAmp d (-g) = transferAmp d g := by
  unfold transferAmp
  have h := disc_sign_invariant d g
  refine ⟨?_, ?_⟩ <;> grind

theorem transferAmp_scale {k d g : Rat} (hk : k ≠ 0) :
    transferAmp (k * d) (k * g) = transferAmp d g := by
  unfold transferAmp
  rw [disc_scale]
  grind

theorem weight_product_amp {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s) :
    weightPlus1 d s * weightPlus2 d s
      = transferAmp d g / 4 := by
  unfold weightPlus1 weightPlus2 transferAmp disc at *
  grind

/-- Main result: transfer amplitude bounds. The squared amplitude lies in `[0, 1]`,
complements the detuning share to one, is positive iff the coupling is nonzero (in
the stated one-sided forms), equals one exactly at resonance, equals zero exactly
when decoupled, is sign- and scale-invariant, swaps with the share under detuning-
coupling swap, and is four times the weight product.
-/
theorem transfer_amplitude_bounds {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s)
    (h : 0 < disc d g) :
    0 ≤ transferAmp d g ∧ transferAmp d g ≤ 1
      ∧ 0 ≤ detuneShare d g ∧ detuneShare d g ≤ 1
      ∧ transferAmp d g + detuneShare d g = 1
      ∧ (g ≠ 0 → 0 < transferAmp d g)
      ∧ (g ≠ 0 → (transferAmp d g = 1 ↔ d = 0))
      ∧ (d ≠ 0 → (transferAmp d g = 0 ↔ g = 0))
      ∧ transferAmp g d = detuneShare d g
      ∧ weightPlus1 d s * weightPlus2 d s
        = transferAmp d g / 4 := by
  refine ⟨transferAmp_nonneg h,
    transferAmp_le_one h,
    detuneShare_nonneg h,
    detuneShare_le_one h,
    amp_add_share h,
    fun hg => transferAmp_pos hg,
    fun hg => transferAmp_eq_one_iff hg,
    fun hd => transferAmp_eq_zero_iff hd,
    transferAmp_swap d g,
    weight_product_amp hs hs0⟩

/-! ## The oscillation -/

theorem transferAt_nonneg {d g u : Rat}
    (h : 0 < disc d g) (hu : 0 ≤ u) :
    0 ≤ transferAt d g u :=
  mul_nonneg' (transferAmp_nonneg h) hu

theorem transferAt_le_amp {d g u : Rat}
    (h : 0 < disc d g) (hu : u ≤ 1) :
    transferAt d g u ≤ transferAmp d g := by
  unfold transferAt
  have h1 := transferAmp_nonneg h
  have h2 := Rat.mul_le_mul_of_nonneg_left hu h1
  grind

theorem transferAt_full (d g : Rat) :
    transferAt d g 1 = transferAmp d g := by
  unfold transferAt; grind

theorem transferAt_zero_factor (d g : Rat) :
    transferAt d g 0 = 0 := by
  unfold transferAt; grind

theorem transfer_add_stay (d g u : Rat) :
    transferAt d g u + stayAt d g u = 1 := by
  unfold stayAt; grind

theorem transferAt_mono_factor {d g u v : Rat}
    (h : 0 < disc d g) (huv : u ≤ v) :
    transferAt d g u ≤ transferAt d g v := by
  unfold transferAt
  exact Rat.mul_le_mul_of_nonneg_left huv
    (transferAmp_nonneg h)

/-- Main result: transfer oscillation. At any declared oscillation factor in `[0, 1]`
the transferred fraction lies between zero and the amplitude, attains the
amplitude at factor one and zero at factor zero, is monotone in the factor, and
complements the staying fraction to one. In phase form, factor `(1 - c) / 2` for
declared `c` in `[-1, 1]` obeys the same bounds: the amplitude is the exact
maximum transfer, never exceeded at any phase.
-/
theorem transfer_oscillation {d g u c : Rat}
    (h : 0 < disc d g) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ transferAt d g u
      ∧ transferAt d g u ≤ transferAmp d g
      ∧ transferAt d g 1 = transferAmp d g
      ∧ transferAt d g 0 = 0
      ∧ transferAt d g u + stayAt d g u = 1
      ∧ 0 ≤ transferAt d g ((1 - c) / 2)
      ∧ transferAt d g ((1 - c) / 2)
        ≤ transferAmp d g
      ∧ (∀ v : Rat, u ≤ v →
          transferAt d g u ≤ transferAt d g v) := by
  refine ⟨transferAt_nonneg h hu0,
    transferAt_le_amp h hu1,
    transferAt_full d g,
    transferAt_zero_factor d g,
    transfer_add_stay d g u,
    transferAt_nonneg h (by grind),
    transferAt_le_amp h (by grind),
    fun v huv => transferAt_mono_factor h huv⟩

/-! ## Resonance width -/

theorem amp_ge_half_iff {d g : Rat}
    (h : 0 < disc d g) :
    1 / 2 ≤ transferAmp d g ↔ d * d ≤ g * g := by
  unfold transferAmp disc at *
  rw [le_div_iff_of_pos h]
  constructor <;> intro h1 <;> grind

theorem amp_ge_half_iff_abs {d g : Rat}
    (h : 0 < disc d g) :
    1 / 2 ≤ transferAmp d g
      ↔ absRat d ≤ absRat g := by
  rw [amp_ge_half_iff h]
  constructor
  · intro h1
    apply le_of_sq_le_sq (absRat_nonneg d)
      (absRat_nonneg g)
    rwa [absRat_sq, absRat_sq]
  · intro h1
    have h2 := sq_le_sq_of_le (absRat_nonneg d) h1
    rwa [absRat_sq, absRat_sq] at h2

theorem amp_eq_half_iff {d g : Rat} (hg : g ≠ 0) :
    transferAmp d g = 1 / 2 ↔ d * d = g * g := by
  have h : 0 < disc d g := disc_pos_of_ne (Or.inr hg)
  unfold transferAmp disc at *
  constructor
  · intro h1
    have h2 : (g * g) / (d * d + g * g) * (d * d + g * g)
        = 1 / 2 * (d * d + g * g) := by rw [h1]
    grind
  · intro h1; grind

theorem amp_ge_iff {d g t : Rat}
    (h : 0 < disc d g) :
    t ≤ transferAmp d g
      ↔ t * (d * d) ≤ (1 - t) * (g * g) := by
  unfold transferAmp disc at *
  rw [le_div_iff_of_pos h]
  constructor <;> intro h1 <;> grind

/-- Main result: resonance width. Amplitude is at least half its resonant value
exactly on `absRat d ≤ absRat g` — a detuning interval of width `2 * absRat g`
centred at resonance — equals half exactly at the edges `d * d = g * g`, and the
general threshold `t` cuts the width by `t * (d * d) ≤ (1 - t) * (g * g)`.
-/
theorem resonance_width {d g t : Rat}
    (h : 0 < disc d g) :
    (1 / 2 ≤ transferAmp d g ↔ absRat d ≤ absRat g)
      ∧ (1 / 2 ≤ transferAmp d g ↔ d * d ≤ g * g)
      ∧ (g ≠ 0 → (transferAmp d g = 1 / 2
          ↔ d * d = g * g))
      ∧ (t ≤ transferAmp d g
          ↔ t * (d * d) ≤ (1 - t) * (g * g))
      ∧ (d = 0 → transferAmp d g = 1 ∨ g = 0) := by
  refine ⟨amp_ge_half_iff_abs h,
    amp_ge_half_iff h,
    fun hg => amp_eq_half_iff hg,
    amp_ge_iff h, ?_⟩
  intro hd
  by_cases hg : g = 0
  · exact Or.inr hg
  · exact Or.inl ((transferAmp_eq_one_iff hg).mpr hd)

/-! ## Decoupling limits -/

theorem amp_le_ratio_sq {d g : Rat} (hd : d ≠ 0) :
    transferAmp d g ≤ (g / d) * (g / d) := by
  have h : 0 < disc d g := disc_pos_of_ne (Or.inl hd)
  unfold transferAmp
  rw [div_le_iff_of_pos h]
  have h1 : (g / d) * (g / d) * disc d g
      = (g * g) * (disc d g / (d * d)) := by
    unfold disc; grind
  rw [h1]
  have h2 : (1 : Rat) ≤ disc d g / (d * d) := by
    apply le_div_of_mul_le (sq_pos_of_ne hd)
    have h3 := disc_ge_d_sq d g
    grind
  have h3 := sq_nonneg g
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 h3
  grind

theorem amp_le_of_dominance {d g n : Rat}
    (h : 0 < disc d g) (hn : 0 ≤ n)
    (hdom : n * (g * g) ≤ d * d) :
    transferAmp d g ≤ 1 / (1 + n) := by
  unfold transferAmp disc at *
  rw [div_le_div_cross h (by grind)]
  have h1 := sq_nonneg g
  have h2 := sq_nonneg d
  grind

theorem shift_le {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hd : d ≠ 0) :
    s - absRat d ≤ (g * g) / (2 * absRat d) := by
  have h1 := repulsion_shift_identity hs
  have h2 := absRat_d_le_root hs hs0
  have h3 := absRat_pos_of_ne hd
  rw [le_div_iff_of_pos (by grind : (0:Rat) < 2 * absRat d)]
  have h4 := Rat.mul_le_mul_of_nonneg_left
    (show 2 * absRat d ≤ s + absRat d by grind)
    (show (0:Rat) ≤ s - absRat d by grind)
  grind

theorem decoupled_spectrum {m d s : Rat}
    (hs : s * s = disc d 0) (hs0 : 0 ≤ s) :
    gapSq d 0 = (2 * absRat d) * (2 * absRat d)
      ∧ s = absRat d
      ∧ (0 < d → weightPlus1 d s = 1
          ∧ weightPlus2 d s = 0
          ∧ eigPlus m s = level1 m d
          ∧ eigMinus m s = level2 m d)
      ∧ (d < 0 → weightPlus1 d s = 0
          ∧ weightPlus2 d s = 1
          ∧ eigPlus m s = level2 m d
          ∧ eigMinus m s = level1 m d) := by
  have h1 : s = absRat d :=
    (root_eq_absRat_d_iff hs hs0).mpr rfl
  refine ⟨gapSq_eq_detuning_iff.mpr rfl, h1, ?_, ?_⟩
  · intro hd
    have h2 : absRat d = d := absRat_of_nonneg (by grind)
    unfold weightPlus1 weightPlus2 eigPlus eigMinus
      level1 level2
    rw [h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · intro hd
    have h2 : absRat d = -d := absRat_of_neg hd
    unfold weightPlus1 weightPlus2 eigPlus eigMinus
      level1 level2
    rw [h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Main result: decoupling limits. At zero coupling transfer vanishes (nonzero
detuning), the spectrum is the bare levels with pure-carrier weights; at large
detuning the amplitude is at most `(g / d) ^ 2` and at most `1 / (1 + n)` under
`n`-fold detuning dominance; and the repulsion shift is at most the second-order
bound `(g * g) / (2 * absRat d)`. These are exact enclosures at every parameter
value, not limits.
-/
theorem decoupling_limits {m d g s n : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    (g = 0 → d ≠ 0 → transferAmp d g = 0)
      ∧ (d ≠ 0 → transferAmp d g ≤ (g / d) * (g / d))
      ∧ (0 < disc d g → 0 ≤ n → n * (g * g) ≤ d * d
          → transferAmp d g ≤ 1 / (1 + n))
      ∧ (d ≠ 0 → s - absRat d
          ≤ (g * g) / (2 * absRat d))
      ∧ (g = 0 → gapSq d g
          = (2 * absRat d) * (2 * absRat d)
          ∧ s = absRat d)
      ∧ (g = 0 → 0 < d → eigPlus m s = level1 m d
          ∧ eigMinus m s = level2 m d) := by
  refine ⟨?_, fun hd => amp_le_ratio_sq hd,
    fun h hn hdom => amp_le_of_dominance h hn hdom,
    fun hd => shift_le hs hs0 hd, ?_, ?_⟩
  · intro hg hd
    exact (transferAmp_eq_zero_iff hd).mpr hg
  · intro hg
    have hs' : s * s = disc d 0 := by rw [hg] at hs; exact hs
    have h := decoupled_spectrum (m := m) hs' hs0
    exact ⟨by rw [hg]; exact h.1, h.2.1⟩
  · intro hg hd
    have hs' : s * s = disc d 0 := by rw [hg] at hs; exact hs
    have h := decoupled_spectrum (m := m) hs' hs0
    have h2 := h.2.2.1 hd
    exact ⟨h2.2.2.1, h2.2.2.2⟩

end

end LeanPool.TwoCarrierMixing
