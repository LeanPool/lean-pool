/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoCarrierMixing.Transfer

/-! # Identifiability and falsification thresholds

Candidate model only. Claims only what Lean proves.

A gap measurement alone cannot separate detuning from coupling: swapping them
leaves the squared gap fixed while the transfer amplitude becomes its complement,
with the extreme pair `(1, 0)` versus `(0, 1)` sharing gap square `4` at
amplitudes `0` and `1`. Gap and amplitude jointly do identify both squares
exactly. Amplitude alone cannot fix scale. The thresholds below are the model's
kill criteria stated as the implications any measurement must satisfy.

Overlap fence: identifiability of the mixing gap and transfer amplitude, not a
sector readout (SectorReadout), not a density gradient (DensityGradient).
Background: Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct
from this Apache-2.0 source. C19 foundation: Greg D. Partin (c19-core), credited
distinctly; no derivation of `d` or `g` from C19 dynamics is claimed.
-/

namespace LeanPool.TwoCarrierMixing

public section

/-! ## Gap alone does not identify -/

theorem gap_pair_extreme :
    gapSq 1 0 = 4 ∧ gapSq 0 1 = 4
      ∧ transferAmp 1 0 = 0
      ∧ transferAmp 0 1 = 1 := by
  unfold transferAmp gapSq disc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem amp_swap_ne {d g : Rat}
    (h : 0 < disc d g) (hne : d * d ≠ g * g) :
    transferAmp d g ≠ transferAmp g d := by
  intro hEq
  have hswap := transferAmp_swap d g
  have h1 := amp_add_share h
  have h2 : transferAmp d g = 1 / 2 := by grind
  apply hne
  unfold transferAmp disc at h2
  have hd2 : (0 : Rat) < d * d + g * g := by
    unfold disc at h; exact h
  grind

theorem sign_invisible_spectral {d g s : Rat}
    (_hg : g ≠ 0) :
    gapSq d (-g) = gapSq d g
      ∧ transferAmp d (-g) = transferAmp d g
      ∧ ratioPlus d (-g) s = -ratioPlus d g s := by
  refine ⟨(gapSq_sign_invariant d g).2,
    (transferAmp_sign_invariant d g).2, ?_⟩
  unfold ratioPlus; grind

/-- Main result: gap non-identifiability. For every detuning and coupling, the swapped
pair has the same squared gap and complementary amplitude; the extreme pair `(1,
0)`, `(0, 1)` shares gap square `4` at amplitudes `0` and `1`; away from half
maximum the swapped amplitudes differ outright; and sign flips are invisible to
gap and amplitude. No function of the gap alone can return the detuning, the
coupling, or the amplitude.
-/
theorem gap_not_identifiable (d g : Rat) :
    gapSq g d = gapSq d g
      ∧ transferAmp g d = detuneShare d g
      ∧ gapSq 1 0 = gapSq 0 1
      ∧ transferAmp 1 0 = 0 ∧ transferAmp 0 1 = 1
      ∧ (0 < disc d g → d * d ≠ g * g
          → transferAmp d g ≠ transferAmp g d)
      ∧ (g ≠ 0 → gapSq d (-g) = gapSq d g
          ∧ transferAmp d (-g) = transferAmp d g) := by
  refine ⟨gapSq_swap d g, transferAmp_swap d g,
    by rw [gap_pair_extreme.1, gap_pair_extreme.2.1],
    gap_pair_extreme.2.2.1, gap_pair_extreme.2.2.2,
    fun h hne => amp_swap_ne h hne, ?_⟩
  intro hg
  exact ⟨(gapSq_sign_invariant d g).2,
    (transferAmp_sign_invariant d g).2⟩

/-! ## Joint identifiability, amplitude scale -/

theorem coupling_sq_of_amp {d g : Rat}
    (h : 0 < disc d g) :
    g * g = transferAmp d g * disc d g := by
  unfold transferAmp; grind

theorem detuning_sq_of_share {d g : Rat}
    (h : 0 < disc d g) :
    d * d = detuneShare d g * disc d g := by
  unfold detuneShare; grind

theorem joint_identifies_squares {d1 g1 d2 g2 : Rat}
    (h1 : 0 < disc d1 g1) (h2 : 0 < disc d2 g2)
    (hgap : gapSq d1 g1 = gapSq d2 g2)
    (hamp : transferAmp d1 g1 = transferAmp d2 g2) :
    d1 * d1 = d2 * d2 ∧ g1 * g1 = g2 * g2 := by
  have hdisc : disc d1 g1 = disc d2 g2 := by
    unfold gapSq at hgap; grind
  have hg := coupling_sq_of_amp h1
  have hg2 := coupling_sq_of_amp h2
  have hd := detuning_sq_of_share h1
  have hd2 := detuning_sq_of_share h2
  have hshare : detuneShare d1 g1
      = detuneShare d2 g2 := by
    have ha1 := amp_add_share h1
    have ha2 := amp_add_share h2
    grind
  constructor <;> grind

theorem amp_scale_pair :
    transferAmp 1 1 = 1 / 2
      ∧ transferAmp 2 2 = 1 / 2
      ∧ gapSq 1 1 = 8 ∧ gapSq 2 2 = 32 := by
  unfold transferAmp gapSq disc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Main result: joint identifiability. Gap square and amplitude together recover both
squares exactly (`g * g = amp * disc`, `d * d = share * disc`), equal gap-and-
amplitude data force equal squares, while amplitude alone is scale-blind: `(1, 1)`
and `(2, 2)` share amplitude `1 / 2` at gap squares `8` and `32`.
-/
theorem joint_identifiability {d g : Rat}
    (h : 0 < disc d g) :
    g * g = transferAmp d g * disc d g
      ∧ d * d = detuneShare d g * disc d g
      ∧ (∀ d2 g2 : Rat, 0 < disc d2 g2
          → gapSq d g = gapSq d2 g2
          → transferAmp d g = transferAmp d2 g2
          → d * d = d2 * d2 ∧ g * g = g2 * g2)
      ∧ transferAmp 1 1 = transferAmp 2 2
      ∧ gapSq 1 1 ≠ gapSq 2 2
      ∧ (∀ k : Rat, k ≠ 0
          → transferAmp (k * d) (k * g)
            = transferAmp d g
            ∧ gapSq (k * d) (k * g)
              = (k * k) * gapSq d g) := by
  refine ⟨coupling_sq_of_amp h,
    detuning_sq_of_share h,
    fun d2 g2 h2 hgap hamp =>
      joint_identifies_squares h h2 hgap hamp,
    by rw [amp_scale_pair.1, amp_scale_pair.2.1],
    by rw [amp_scale_pair.2.2.1,
      amp_scale_pair.2.2.2]; grind,
    fun k hk => ⟨transferAmp_scale hk,
      gapSq_scale k d g⟩⟩

/-! ## Falsification thresholds -/

/-- Main result: falsification thresholds. Each clause is a kill criterion in
contrapositive-safe form: a squared gap below the coupling floor, an amplitude
above one, half-maximum transfer outside the resonance width, a level crossing at
nonzero coupling, observed transfer above the amplitude at any phase, or transfer
above a quarter under threefold detuning dominance — any one of these, measured,
kills the specified model at those parameters.
-/
theorem falsification_thresholds {m d g s u : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (h : 0 < disc d g) (hu : u ≤ 1) :
    ¬ gapSq d g < (2 * absRat g) * (2 * absRat g)
      ∧ ¬ 1 < transferAmp d g
      ∧ (1 / 2 ≤ transferAmp d g
          → absRat d ≤ absRat g)
      ∧ (g ≠ 0 → eigMinus m s ≠ eigPlus m s)
      ∧ transferAt d g u ≤ transferAmp d g
      ∧ (3 * (g * g) ≤ d * d
          → transferAmp d g ≤ 1 / 4)
      ∧ (g ≠ 0 → transferAmp d g < 1 → d ≠ 0)
      ∧ (d ≠ 0 → 0 < transferAmp d g → g ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, transferAt_le_amp h hu,
    ?_, ?_, ?_⟩
  · have h1 := gapSq_ge_coupling d g; grind
  · have h1 := transferAmp_le_one h; grind
  · intro h1; exact (amp_ge_half_iff_abs h).mp h1
  · intro hg hEq
    have h1 : eigMinus m s < eigPlus m s :=
      eigMinus_lt_eigPlus_of_coupling hs hs0 hg
    grind
  · intro hdom
    have h1 := amp_le_of_dominance h
      (show (0:Rat) ≤ 3 by grind) hdom
    grind
  · intro hg hlt hd
    have h1 : transferAmp d g = 1 :=
      (transferAmp_eq_one_iff hg).mpr hd
    grind
  · intro hd hpos hg
    have h1 : transferAmp d g = 0 :=
      (transferAmp_eq_zero_iff hd).mpr hg
    grind

/-! ## Capstone -/

/-- Main result: capstone. The specified two-carrier model in one statement:
eigenvalues through the discriminant with trace twice the centre; avoided crossing
with gap floor `(2 * absRat g) ^ 2` attained exactly at resonance and no crossing
at nonzero coupling; orthogonal mixing ratios; weights summing to one and maximal
at resonance; transfer amplitude in `[0, 1]`, one exactly at resonance, at least
half exactly inside the resonance width; gap alone non-identifying while gap with
amplitude identifies both squares. Candidate only: that any physical carrier pair
is this system, and what forces `m`, `d`, `g`, remain open and unclaimed.
-/
theorem capstone_two_carrier_mixing {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s)
    (h : 0 < disc d g) :
    (∀ lam : Rat, charPoly m d g lam = 0
        ↔ lam = eigPlus m s ∨ lam = eigMinus m s)
      ∧ eigPlus m s + eigMinus m s = 2 * m
      ∧ (2 * absRat g) * (2 * absRat g) ≤ gapSq d g
      ∧ (gapSq d g = (2 * absRat g) * (2 * absRat g)
          ↔ d = 0)
      ∧ (g ≠ 0 → eigMinus m s < eigPlus m s)
      ∧ (g ≠ 0 → ratioPlus d g s * ratioMinus d g s
          = -1)
      ∧ weightPlus1 d s + weightPlus2 d s = 1
      ∧ (d = 0 → weightPlus1 d s = 1 / 2
          ∧ weightPlus2 d s = 1 / 2)
      ∧ 0 ≤ transferAmp d g ∧ transferAmp d g ≤ 1
      ∧ (g ≠ 0 → (transferAmp d g = 1 ↔ d = 0))
      ∧ (1 / 2 ≤ transferAmp d g
          ↔ absRat d ≤ absRat g)
      ∧ gapSq 1 0 = gapSq 0 1
      ∧ transferAmp 1 0 ≠ transferAmp 0 1
      ∧ g * g = transferAmp d g * disc d g
      ∧ d * d = detuneShare d g * disc d g := by
  refine ⟨fun lam =>
      (eigenvalues_characterization hs).2,
    (trace_and_product m d s).1,
    gapSq_ge_coupling d g,
    gapSq_eq_coupling_iff,
    fun hg => eigMinus_lt_eigPlus_of_coupling
      hs (by grind) hg,
    fun hg => ratio_product hs hg,
    weightPlus_sum (by grind),
    fun hd => (mixing_weights hs hs0).2.2.2.2.2.2.2.2.2.1 hd,
    transferAmp_nonneg h,
    transferAmp_le_one h,
    fun hg => transferAmp_eq_one_iff hg,
    amp_ge_half_iff_abs h,
    (gap_not_identifiable d g).2.2.1,
    by rw [gap_pair_extreme.2.2.1,
      gap_pair_extreme.2.2.2]; grind,
    coupling_sq_of_amp h,
    detuning_sq_of_share h⟩

end

end LeanPool.TwoCarrierMixing
