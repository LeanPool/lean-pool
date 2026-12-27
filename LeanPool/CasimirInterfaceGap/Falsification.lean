/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CasimirInterfaceGap.Attainment
public import LeanPool.CasimirInterfaceGap.Basic
public import LeanPool.CasimirInterfaceGap.Evolution
public import LeanPool.CasimirInterfaceGap.Regimes

/-! # Casimir interface gap: obstructions and kill criteria

Candidate model only. Claims only what Lean proves.
No added numbers: declared inputs only; concrete
pairs in obstruction proofs are witnesses inside the
relations, not physical values. A single-gap
pressure cannot return the width, the root readout
cannot return the coefficient, and the kill
criteria are exact impossibilities: mismatch kills,
no refit. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source.
-/

namespace LeanPool.CasimirInterfaceGap

public section

/-- Main: single-gap obstruction. No function of
single-gap pressure and bare gap returns the width
for all declared inputs, and the root readout alone
cannot return the coefficient: it is the same at
every coefficient while pressures differ. -/
theorem single_gap_obstruction :
    (¬ ∃ f : Rat → Rat → Rat,
      ∀ k d sigma : Rat, 0 < k → 0 < d → 0 ≤ sigma →
        f (pressure k d sigma) d = sigma)
    ∧ (∀ k1 k2 d1 sigma : Rat, 0 < k2 → 0 < d1 →
        0 ≤ sigma →
        pressure k1 d1 sigma / pressure k2 d1 sigma
          = k1 / k2)
    ∧ (∀ d1 d2 sigma : Rat,
        rootReadout d1 d2 sigma
          = effGap d2 sigma / effGap d1 sigma) := by
  refine ⟨?_, ?_, fun d1 d2 sigma => rfl⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 16 1 1 (by grind) (by grind) (by grind)
    have h2 := hf 81 1 2 (by grind) (by grind) (by grind)
    unfold pressure effGap pow4 at h1 h2
    grind
  · intro k1 k2 d1 sigma hk2 hd1 hs
    unfold pressure
    have hp : pow4 (effGap d1 sigma) ≠ 0 := by
      have := pow4_pos (effGap_pos hd1 hs)
      grind
    have hk20 : k2 ≠ 0 := by grind
    apply cancel_right hk20
    have h1 := Rat.div_mul_cancel (a := k1) hk20
    have h2 : (k1 / pow4 (effGap d1 sigma)
        / (k2 / pow4 (effGap d1 sigma))) * k2 = k1 := by
      apply cancel_right hp
      have h3 := Rat.div_mul_cancel
        (a := k1 / pow4 (effGap d1 sigma)
          / (k2 / pow4 (effGap d1 sigma)))
        (show k2 / pow4 (effGap d1 sigma) ≠ 0 by
          by_cases hc : k2 / pow4 (effGap d1 sigma) = 0
          · have hh := Rat.div_mul_cancel (a := k2) hp
            grind
          · exact hc)
      grind
    grind

/-- The stated physical hypotheses exclude suppression at or above one,
a root readout at or above the sharp ratio, disagreement of recovered widths
for consistent data, and balance at or beyond the rest gap. A gain below one
keeps an initial value above its target after the first step. -/
theorem falsification_kill_criteria
    {c D k d d1 d2 d3 sigma q12 q13 target gain x : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hs : 0 < sigma) (h12 : d1 < d2)
    (hq12 : q12 ≠ 1) (hq13 : q13 ≠ 1)
    (_hg0 : 0 < gain) (hg1 : gain < 1)
    (hx : target < x) :
    ¬ (1 ≤ suppression d sigma)
    ∧ ¬ (d2 / d1 ≤ rootReadout d1 d2 sigma)
    ∧ (recoveredSigma d1 d2 q12
        ≠ recoveredSigma d1 d3 q13 →
      ¬ ∃ s : Rat, 0 ≤ s
        ∧ rootReadout d1 d2 s = q12
        ∧ rootReadout d1 d3 s = q13)
    ∧ ¬ (relaxIter target gain x 1 ≤ target)
    ∧ (D ≤ d → netForce c D k d sigma ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := suppression_lt_one (sigma := sigma) hd hs
    grind
  · have := rootReadout_lt_sharp_ratio (sigma := sigma) hd1 hs h12
    grind
  · intro hne hex
    have hcons := (three_gap_consistency hd1 hd2 hd3
      hq12 hq13).mp hex
    grind
  · have hsign := (deviation_one_sign hx).1 hg1
    grind
  · intro hle hzero
    have := netForce_neg_of_ge_rest (sigma := sigma)
      hc hk hd (by grind) hle
    grind

/-- Main: capstone. Width suppresses pressure below
sharp, the two-gap ratio softens below the sharp
ratio, the root readout identifies the width, stable
gains attain tolerance, and no spring balance sits
at or beyond the rest gap. Candidate only. -/
theorem capstone_casimir_interface_gap
    {c D k d d1 d2 sigma Dg g S h eps : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hd1 : 0 < d1) (hs : 0 < sigma) (h12 : d1 < d2)
    (hg0 : 0 < g) (hg2 : g < 2)
    (hh0 : 0 < h) (hh2 : h < 2) (heps : 0 < eps) :
    pressure k d sigma < sharpPressure k d
    ∧ rootReadout d1 d2 sigma < d2 / d1
    ∧ rootReadout d1 d2
        (recoveredSigma d1 d2
          (rootReadout d1 d2 sigma))
        = rootReadout d1 d2 sigma
    ∧ (∃ n : Nat,
        absR (gapIter Dg g d n - Dg) < eps
        ∧ absR (widthIter S h sigma n - S) < eps)
    ∧ (D ≤ d → netForce c D k d sigma < 0) := by
  have hd2 : 0 < d2 := by grind
  have hroot1 : 1 < rootReadout d1 d2 sigma :=
    rootReadout_gt_one (sigma := sigma) hd1 (by grind) h12
  have hrecpos : 0 ≤ recoveredSigma d1 d2
      (rootReadout d1 d2 sigma) := by
    rw [recoveredSigma_rootReadout hd1 (by grind)
      (by grind)]
    grind
  refine ⟨pressure_lt_sharp hk hd hs,
    rootReadout_lt_sharp_ratio hd1 hs h12,
    (two_gap_identification hd1 hd2 hroot1 hrecpos).1,
    ?_,
    fun hle => netForce_neg_of_ge_rest hc hk hd
      (by grind) hle⟩
  obtain ⟨n, hn1, hn2, -⟩ := tolerance_attainment
    (D := Dg) (g := g) (d := d) (S := S) (h := h)
    (sigma := sigma) (eps := eps) hg0 hg2 hh0 hh2 heps
  exact ⟨n, hn1, hn2⟩

end
