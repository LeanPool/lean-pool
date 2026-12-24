/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField

/-! # Airy sheet disjoint row scaling -/

@[expose] public section

namespace PathLaws.DL

/-- The positive-clock height and center factors in DOV Proposition 9.2,
using `brownian_fixed_slab_normalization` with the child count `n * L`. -/
theorem disjoint_row_height_and_center (n L : ℝ) (hn : 0 < n) (hL : 0 < L) :
    L ^ ((1 : ℝ) / 3) * (n * L) ^ ((1 : ℝ) / 6) =
      Real.sqrt L * n ^ ((1 : ℝ) / 6) ∧
    Real.sqrt L * Real.sqrt (n * L) = L * Real.sqrt n := by
  have h := brownian_fixed_slab_normalization n L hn hL
  have hc : (n * L) ^ (-(1 : ℝ) / 6) * (n * L) ^ ((1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add (mul_pos hn hL)]
    norm_num
  constructor
  · calc
      _ = (Real.sqrt L * n ^ ((1 : ℝ) / 6)) *
          ((n * L) ^ (-(1 : ℝ) / 6) * (n * L) ^ ((1 : ℝ) / 6)) := by
            rw [← h]; ring
      _ = _ := by rw [hc, mul_one]
  · rw [Real.sqrt_mul hn.le]
    rw [show Real.sqrt L * (Real.sqrt n * Real.sqrt L) =
      (Real.sqrt L * Real.sqrt L) * Real.sqrt n by ring, Real.mul_self_sqrt hL.le]

/-- The spatial drift factor in DOV Proposition 9.2 cancels under the same
positive clock as in `brownian_fixed_slab_normalization`. -/
theorem disjoint_row_drift_factor (n L : ℝ) (hn : 0 < n) (hL : 0 < L) :
    Real.sqrt L * (n * L) ^ ((1 : ℝ) / 6) * L ^ (-(2 : ℝ) / 3) =
      n ^ ((1 : ℝ) / 6) := by
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hn.le hL.le]
  have hp : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 6) *
      L ^ (-(2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hL, ← Real.rpow_add hL]
    norm_num
  calc
    _ = (L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 6) *
        L ^ (-(2 : ℝ) / 3)) * n ^ ((1 : ℝ) / 6) := by ring
    _ = _ := by rw [hp, one_mul]

/-- With a positive rounded clock, the child coordinates map to the literal
physical endpoints in DOV Proposition 9.2, by `brownian_fixed_slab_endpoints`. -/
theorem disjoint_row_clock_endpoints (n L t x y : ℝ) (hn : 0 < n) (hL : 0 < L) :
    t + L * (2 * (x * L ^ (-(2 : ℝ) / 3)) * (n * L) ^ (-(1 : ℝ) / 3)) =
      t + 2 * x * n ^ (-(1 : ℝ) / 3) ∧
    t + L * (1 + 2 * (y * L ^ (-(2 : ℝ) / 3)) * (n * L) ^ (-(1 : ℝ) / 3)) =
      t + L + 2 * y * n ^ (-(1 : ℝ) / 3) := by
  have h := brownian_fixed_slab_endpoints n L L t x y hn hL
  have hdiv : L / L - 1 = 0 := by simp [ne_of_gt hL]
  simpa only [hdiv, zero_mul, zero_div, add_zero] using h

/-- DOV Proposition 9.2: a positive affine clock converts a block with its
actual row count into the physically centered preliminary sheet, using
`brownian_fixed_slab_lastPassage_affine` and `preliminaryAirySheet_apply`. -/
theorem disjoint_row_block_affine {k : ℕ} (f g : RowProfiles k)
    (N L t x y : ℝ) (hN : 0 < N) (hL : 0 < L)
    (hcount : (k + 1 : ℝ) = N * L)
    (horder : t + 2 * x * N ^ (-(1 : ℝ) / 3) ≤
      t + L + 2 * y * N ^ (-(1 : ℝ) / 3))
    (c : Fin (k + 1) → ℝ)
    (hg : ∀ i u, g i u = f i (t + L * u) / Real.sqrt L - c i) :
    N ^ ((1 : ℝ) / 6) *
      (lastPassage f ⟨(t + 2 * x * N ^ (-(1 : ℝ) / 3),
        t + L + 2 * y * N ^ (-(1 : ℝ) / 3)), horder⟩ -
        2 * L * Real.sqrt N - 2 * (y - x) * N ^ ((1 : ℝ) / 6)) =
      L ^ ((1 : ℝ) / 3) * preliminaryAirySheet g
        (x * L ^ (-(2 : ℝ) / 3), y * L ^ (-(2 : ℝ) / 3)) := by
  let X := x * L ^ (-(2 : ℝ) / 3)
  let Y := y * L ^ (-(2 : ℝ) / 3)
  let A := 2 * X * (N * L) ^ (-(1 : ℝ) / 3)
  let B := 1 + 2 * Y * (N * L) ^ (-(1 : ℝ) / 3)
  -- The physical endpoint guard transfers through the positive clock.
  obtain ⟨hA, hB⟩ := disjoint_row_clock_endpoints N L t x y hN hL
  have hunit : A ≤ B := by
    dsimp [A, B, X, Y] at *
    nlinarith
  have hs : airySheetPhysicalStart ⟨k + 1, Nat.succ_pos k⟩ X ≤
      rescaledMelonTime ⟨k + 1, Nat.succ_pos k⟩ Y := by
    unfold airySheetPhysicalStart rescaledMelonTime
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one, hcount]
    simpa only [A, B, neg_div] using hunit
  -- Apply the affine passage identity and evaluate the true-count sheet.
  have hlp := brownian_fixed_slab_lastPassage_affine f g t L A B (Real.sqrt L)
    hL (Real.sqrt_pos.mpr hL) hunit c hg
  have hp : lastPassage f ⟨(t + 2 * x * N ^ (-(1 : ℝ) / 3),
        t + L + 2 * y * N ^ (-(1 : ℝ) / 3)), horder⟩ =
      Real.sqrt L * lastPassage g ⟨(A, B), hunit⟩ := by
    simpa only [A, B, X, Y, hA, hB] using hlp
  have hsht := preliminaryAirySheet_apply g X Y hs
  have hsht' : preliminaryAirySheet g (X, Y) = (N * L) ^ ((1 : ℝ) / 6) *
      (lastPassage g ⟨(A, B), hunit⟩ - 2 * Real.sqrt (N * L) -
        2 * (Y - X) * (N * L) ^ ((1 : ℝ) / 6)) := by
    dsimp only [rescaledMelonScale, airySheetPhysicalStart, rescaledMelonTime] at hsht
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one, hcount] at hsht
    simpa only [A, B, neg_div] using hsht
  -- The height, center, and spatial drift factors match separately.
  obtain ⟨hh, hc⟩ := disjoint_row_height_and_center N L hN hL
  have hd := disjoint_row_drift_factor N L hN hL
  rw [hp, hsht']
  dsimp only [X, Y]
  rw [← mul_assoc, hh]
  calc
    _ = (Real.sqrt L * N ^ ((1 : ℝ) / 6)) *
      (lastPassage g ⟨(A, B), hunit⟩ - 2 * Real.sqrt (N * L) -
        2 * (y * L ^ (-(2 : ℝ) / 3) - x * L ^ (-(2 : ℝ) / 3)) *
          (N * L) ^ ((1 : ℝ) / 6)) := by
      have hc' := congrArg (fun v : ℝ => 2 * N ^ ((1 : ℝ) / 6) * v) hc
      have hd' := congrArg (fun v : ℝ => 2 * (y - x) * N ^ ((1 : ℝ) / 6) * v) hd
      nlinarith only [hc', hd']
    _ = _ := rfl

/-- DOV Proposition 9.2: the two disjoint row blocks have centered passage
sum equal to the two positive-clock preliminary sheets, by
`disjoint_row_block_affine`. -/
theorem disjoint_row_pair_affine {a b : ℕ} (f : RowProfiles (a + (b + 1)))
    (g : RowProfiles a) (h : RowProfiles b) (x w z : ℝ)
    (c : Fin (a + 1) → ℝ) (d : Fin (b + 1) → ℝ)
    (hg : ∀ i u, g i u = prefixRows (a := a) (b := b + 1) f i
      (((a + 1 : ℝ) / (a + b + 2)) * u) /
      Real.sqrt ((a + 1 : ℝ) / (a + b + 2)) - c i)
    (hh : ∀ i u, h i u = adjacentRowSuffix (a := a) (b := b) f i
      (((a + 1 : ℝ) / (a + b + 2)) + ((b + 1 : ℝ) / (a + b + 2)) * u) /
      Real.sqrt ((b + 1 : ℝ) / (a + b + 2)) - d i)
    (hleft : 2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3))
    (hright : (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      1 + 2 * z * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)) :
    (a + b + 2 : ℝ) ^ ((1 : ℝ) / 6) *
      (lastPassage (prefixRows (a := a) (b := b + 1) f)
        ⟨(2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3),
          (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)), hleft⟩ +
       lastPassage (adjacentRowSuffix (a := a) (b := b) f)
        ⟨((a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3),
          1 + 2 * z * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)), hright⟩ -
       2 * Real.sqrt (a + b + 2 : ℝ) -
       2 * (z - x) * (a + b + 2 : ℝ) ^ ((1 : ℝ) / 6)) =
      ((a + 1 : ℝ) / (a + b + 2)) ^ ((1 : ℝ) / 3) *
        preliminaryAirySheet g (x * ((a + 1 : ℝ) / (a + b + 2)) ^ (-(2 : ℝ) / 3),
          w * ((a + 1 : ℝ) / (a + b + 2)) ^ (-(2 : ℝ) / 3)) +
      ((b + 1 : ℝ) / (a + b + 2)) ^ ((1 : ℝ) / 3) *
        preliminaryAirySheet h (w * ((b + 1 : ℝ) / (a + b + 2)) ^ (-(2 : ℝ) / 3),
          z * ((b + 1 : ℝ) / (a + b + 2)) ^ (-(2 : ℝ) / 3)) := by
  let N : ℝ := a + b + 2
  let L : ℝ := (a + 1 : ℝ) / N
  let M : ℝ := (b + 1 : ℝ) / N
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hsum : L + M = 1 := by dsimp [L, M, N]; field_simp; ring
  have hcountL : (a + 1 : ℝ) = N * L := by dsimp [L]; field_simp
  have hcountM : (b + 1 : ℝ) = N * M := by dsimp [M]; field_simp
  have hl : 0 + 2 * x * N ^ (-(1 : ℝ) / 3) ≤
      0 + L + 2 * w * N ^ (-(1 : ℝ) / 3) := by simpa [N, L] using hleft
  have hr : L + 2 * w * N ^ (-(1 : ℝ) / 3) ≤
      L + M + 2 * z * N ^ (-(1 : ℝ) / 3) := by simpa [N, L, hsum] using hright
  -- Apply the one-block identity to the literal prefix and adjacent suffix.
  have h₁ := disjoint_row_block_affine (prefixRows (a := a) (b := b + 1) f) g
    N L 0 x w hN hL hcountL hl c (by simpa [N, L] using hg)
  have h₂ := disjoint_row_block_affine (adjacentRowSuffix (a := a) (b := b) f) h
    N M L w z hN hM hcountM hr d (by simpa [N, L, M] using hh)
  -- The clocks and the two spatial drifts telescope.
  simp only [zero_add, hsum] at h₁ h₂
  have hcenter := congrArg (fun v : ℝ => N ^ ((1 : ℝ) / 6) * (2 * v * Real.sqrt N)) hsum
  dsimp only [N, L, M] at h₁ h₂ hcenter ⊢
  nlinarith only [h₁, h₂, hcenter]

end PathLaws.DL

end
