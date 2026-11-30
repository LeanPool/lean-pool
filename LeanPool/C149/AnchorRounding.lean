/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# C149 / C003-B DRE43: under-anchor integer-rank exclusion

This is the scalar argument of DRE43 section 5. All scalar definitions retain
the source normalization. The convexity and tangent premises are explicit;
there is no matrix support, physical-profile equality, or DRE39 profile join.
The rejected active input is allowed to be negative. Rank zero is excluded.
-/

@[expose] public section

noncomputable section

namespace C149DRE43AnchorRounding

/-- The source active-qubit input `y_j`. -/
def activeInput (N j : ℕ) (beta xi : ℝ) : ℝ :=
  beta - (N : ℝ) * (beta - xi) / (j : ℝ)

/-- The source finite classical candidate `R_j`. -/
def rankValue (H : ℝ → ℝ) (N j : ℕ) (a beta xi : ℝ) : ℝ :=
  (((N : ℝ) - (j : ℝ)) * a * beta +
    (j : ℝ) * H (activeInput N j beta xi)) / (N : ℝ)

/-- The source tangent residual `J`. -/
def anchorGain (H : ℝ → ℝ) (a beta ya lambda : ℝ) : ℝ :=
  H ya + lambda * (beta - ya) - a * beta

/-- The source rank-j anchor support value `U_j`. -/
def anchorUpper (H : ℝ → ℝ) (N j : ℕ)
    (a beta ya lambda xi : ℝ) : ℝ :=
  a * beta - lambda * (beta - xi) +
    ((j : ℝ) / (N : ℝ)) * anchorGain H a beta ya lambda

/-- The source tangent error `E(h)`. -/
def tangentError (H : ℝ → ℝ) (ya lambda h : ℝ) : ℝ :=
  H ya + lambda * h - H (ya + h)

/-- The exact strict rounding margin in (43.A) and (43.10). -/
def roundingGap (H : ℝ → ℝ) (a beta ya : ℝ) : ℝ :=
  2 * H ((beta + ya) / 2) - H ya - a * beta

/-- The exact integer choice in section 5. -/
def roundedRank (N : ℕ) (beta ya xi : ℝ) : ℕ :=
  ⌈(N : ℝ) * (beta - xi) / (beta - ya)⌉₊

theorem tangentError_zero (H : ℝ → ℝ) (ya lambda : ℝ) :
    tangentError H ya lambda 0 = 0 := by
  simp [tangentError]

/-- The scalar error is convex when the actual source profile is concave on
the anchor-to-midpoint interval. This is a formal implication, not a proof
that the DRE39 profile satisfies the premise. -/
theorem tangentError_convex_of_concave
    (H : ℝ → ℝ) (beta ya lambda : ℝ)
    (hH : ConcaveOn ℝ (Set.Icc ya ((beta + ya) / 2)) H) :
    ConvexOn ℝ (Set.Icc 0 ((beta - ya) / 2))
      (tangentError H ya lambda) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hxH : ya + x ∈ Set.Icc ya ((beta + ya) / 2) := by
    constructor <;> linarith [hx.1, hx.2]
  have hyH : ya + y ∈ Set.Icc ya ((beta + ya) / 2) := by
    constructor <;> linarith [hy.1, hy.2]
  have hc := hH.2 hxH hyH hs ht hst
  simp only [smul_eq_mul] at hc ⊢
  have harg : s * (ya + x) + t * (ya + y) = ya + (s * x + t * y) := by
    calc
      s * (ya + x) + t * (ya + y) = (s + t) * ya + (s * x + t * y) := by ring
      _ = ya + (s * x + t * y) := by rw [hst]; ring
  rw [harg] at hc
  dsimp [tangentError]
  nlinarith [congrArg (fun u : ℝ => u * H ya) hst]

/-- A direct chord estimate. Its `k*h <= ell` premise is exactly the
ceiling remainder bound, and includes the endpoint `k=2`. -/
theorem scaled_convex_error_le
    (E : ℝ → ℝ) {ell h k : ℝ}
    (hell : 0 < ell) (hk : 0 ≤ k)
    (hh : h ∈ Set.Icc 0 (ell / 2))
    (hkh : k * h ≤ ell)
    (hconv : ConvexOn ℝ (Set.Icc 0 (ell / 2)) E)
    (hzero : E 0 = 0) (hmid : 0 ≤ E (ell / 2)) :
    k * E h ≤ 2 * E (ell / 2) := by
  let w : ℝ := 2 * h / ell
  have hw0 : 0 ≤ w := div_nonneg (by linarith [hh.1]) (le_of_lt hell)
  have hw1 : w ≤ 1 := by
    apply (div_le_iff₀ hell).2
    linarith [hh.2]
  have hcombo : (1 - w) * 0 + w * (ell / 2) = h := by
    dsimp [w]
    field_simp [ne_of_gt hell]
    ring
  have hc := hconv.2
    (show (0 : ℝ) ∈ Set.Icc 0 (ell / 2) from ⟨le_rfl, by linarith⟩)
    (show ell / 2 ∈ Set.Icc 0 (ell / 2) from ⟨by linarith, le_rfl⟩)
    (show 0 ≤ 1 - w by linarith) hw0 (show 1 - w + w = 1 by ring)
  simp only [smul_eq_mul] at hc
  rw [hcombo, hzero] at hc
  simp only [mul_zero, zero_add] at hc
  have hkw : k * w ≤ 2 := by
    dsimp [w]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hell).2
    nlinarith [hkh]
  calc
    k * E h ≤ k * (w * E (ell / 2)) := mul_le_mul_of_nonneg_left hc hk
    _ = (k * w) * E (ell / 2) := by ring
    _ ≤ 2 * E (ell / 2) := mul_le_mul_of_nonneg_right hkw hmid

/-- Exact integer ceiling exclusion with an `eta/N` margin. The theorem does
not assume nonnegativity of the rejected active input `y_j`. The assumption
`0 <= ya` is used only to record feasibility of the winning finite candidate.
Convexity and the midpoint tangent bound are deliberately exposed. -/
theorem under_anchor_exclusion
    (H : ℝ → ℝ) {N j : ℕ} (a beta ya lambda xi : ℝ)
    (hN : 0 < N) (hj : 1 ≤ j) (_hjN : j ≤ N)
    (hya : 0 ≤ ya) (hanchor : ya < beta)
    (hxi : ya ≤ xi) (hxib : xi < beta)
    (hconv : ConvexOn ℝ (Set.Icc 0 ((beta - ya) / 2))
      (tangentError H ya lambda))
    (htangent : H ((beta + ya) / 2) ≤
      H ya + lambda * ((beta - ya) / 2))
    (heta : 0 < roundingGap H a beta ya)
    (hunder : activeInput N j beta xi < ya) :
    let k := roundedRank N beta ya xi
    2 ≤ k ∧ k ≤ N ∧ j < k ∧
      activeInput N k beta xi ∈ Set.Icc ya ((beta + ya) / 2) ∧
      0 ≤ activeInput N k beta xi ∧
      roundingGap H a beta ya / (N : ℝ) ≤
        rankValue H N k a beta xi - anchorUpper H N j a beta ya lambda xi ∧
      0 < roundingGap H a beta ya / (N : ℝ) := by
  let ell : ℝ := beta - ya
  let D : ℝ := (N : ℝ) * (beta - xi) / ell
  let k : ℕ := ⌈D⌉₊
  have hell : 0 < ell := sub_pos.mpr hanchor
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hjR : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hD0 : 0 < D := div_pos (mul_pos hNR (sub_pos.mpr hxib)) hell
  have hDN : D ≤ (N : ℝ) := by
    apply (div_le_iff₀ hell).2
    dsimp [ell]
    nlinarith [mul_nonneg (le_of_lt hNR) (sub_nonneg.mpr hxi)]
  have hjD : (j : ℝ) < D := by
    have hdiv : ell < (N : ℝ) * (beta - xi) / (j : ℝ) := by
      dsimp [activeInput] at hunder
      dsimp [ell]
      linarith
    have hmul := (lt_div_iff₀ hjR).1 hdiv
    apply (lt_div_iff₀ hell).2
    nlinarith [hmul]
  have hjk : j < k := Nat.lt_ceil.mpr hjD
  have hk2 : 2 ≤ k := by omega
  have hkN : k ≤ N := Nat.ceil_le.mpr hDN
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hDk : D ≤ (k : ℝ) := Nat.le_ceil D
  have hkD : (k : ℝ) < D + 1 := Nat.ceil_lt_add_one (le_of_lt hD0)
  have hjkR : (j : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast (Nat.add_one_le_iff.mpr hjk)
  let h : ℝ := activeInput N k beta xi - ya
  have hnum : (N : ℝ) * (beta - xi) = ell * D := by
    dsimp [D]
    field_simp [ne_of_gt hell]
  have hkh : (k : ℝ) * h = ell * ((k : ℝ) - D) := by
    dsimp [h, activeInput]
    have hcancel := div_mul_cancel₀ ((N : ℝ) * (beta - xi)) (ne_of_gt hkR)
    dsimp [ell] at hnum ⊢
    nlinarith [hcancel]
  have hh0 : 0 ≤ h := by
    have hp : 0 ≤ ell * ((k : ℝ) - D) :=
      mul_nonneg (le_of_lt hell) (sub_nonneg.mpr hDk)
    nlinarith [hkh]
  have hkhle : (k : ℝ) * h ≤ ell := by
    rw [hkh]
    nlinarith [mul_pos hell (by linarith : 0 < D + 1 - (k : ℝ))]
  have hhmid : h ≤ ell / 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 2) hh0]
  have hmid : 0 ≤ tangentError H ya lambda (ell / 2) := by
    have hm : ya + ell / 2 = (beta + ya) / 2 := by dsimp [ell]; ring
    dsimp [tangentError]
    rw [hm]
    exact sub_nonneg.mpr htangent
  have herror : (k : ℝ) * tangentError H ya lambda h ≤
      2 * tangentError H ya lambda (ell / 2) :=
    scaled_convex_error_le (tangentError H ya lambda)
      hell (le_of_lt hkR) ⟨hh0, hhmid⟩ hkhle hconv
      (tangentError_zero H ya lambda) hmid
  have hgapid : anchorGain H a beta ya lambda -
      2 * tangentError H ya lambda (ell / 2) = roundingGap H a beta ya := by
    have hm : ya + ell / 2 = (beta + ya) / 2 := by dsimp [ell]; ring
    dsimp [anchorGain, tangentError, roundingGap]
    rw [hm]
    dsimp [ell]
    ring
  have hJ : 0 < anchorGain H a beta ya lambda := by
    linarith only [hgapid, heta, hmid]
  have hid : (N : ℝ) *
      (rankValue H N k a beta xi - anchorUpper H N j a beta ya lambda xi) =
      ((k : ℝ) - (j : ℝ)) * anchorGain H a beta ya lambda -
        (k : ℝ) * tangentError H ya lambda h := by
    have harg : ya + h = activeInput N k beta xi := by dsimp [h]; ring
    have hR : (N : ℝ) * rankValue H N k a beta xi =
        ((N : ℝ) - (k : ℝ)) * a * beta +
          (k : ℝ) * H (activeInput N k beta xi) := by
      unfold rankValue
      exact mul_div_cancel₀ _ (ne_of_gt hNR)
    have hU : (N : ℝ) * anchorUpper H N j a beta ya lambda xi =
        (N : ℝ) * a * beta - (N : ℝ) * lambda * (beta - xi) +
          (j : ℝ) * anchorGain H a beta ya lambda := by
      unfold anchorUpper
      field_simp [ne_of_gt hNR]
    rw [mul_sub, hR, hU]
    dsimp [tangentError]
    rw [harg]
    dsimp [anchorGain]
    have hkhsource : (k : ℝ) * (beta - ya - h) = (N : ℝ) * (beta - xi) := by
      dsimp [ell] at hnum hkh
      nlinarith only [hnum, hkh]
    linear_combination -lambda * hkhsource
  have hmargin : roundingGap H a beta ya ≤
      (N : ℝ) *
        (rankValue H N k a beta xi - anchorUpper H N j a beta ya lambda xi) := by
    rw [hid]
    have hjgain : anchorGain H a beta ya lambda ≤
        ((k : ℝ) - (j : ℝ)) * anchorGain H a beta ya lambda := by
      nlinarith only [mul_nonneg (by linarith only [hjkR] : 0 ≤ (k : ℝ) - (j : ℝ) - 1)
        (le_of_lt hJ)]
    linarith only [hgapid, herror, hjgain]
  have hybounds : activeInput N k beta xi ∈ Set.Icc ya ((beta + ya) / 2) := by
    dsimp [h, ell] at hh0 hhmid
    constructor <;> linarith
  change 2 ≤ k ∧ k ≤ N ∧ j < k ∧ _
  refine ⟨hk2, hkN, hjk, hybounds, le_trans hya hybounds.1, ?_, div_pos heta hNR⟩
  apply (div_le_iff₀ hNR).2
  rw [mul_comm]
  exact hmargin

/-- Source-profile-facing form: concavity of `H` on precisely the permitted
interval and a tangent upper bound there imply the full ceiling exclusion.
No concavity outside this interval or physical equality is inferred. -/
theorem under_anchor_exclusion_of_concave
    (H : ℝ → ℝ) {N j : ℕ} (a beta ya lambda xi : ℝ)
    (hN : 0 < N) (hj : 1 ≤ j) (hjN : j ≤ N)
    (hya : 0 ≤ ya) (hanchor : ya < beta)
    (hxi : ya ≤ xi) (hxib : xi < beta)
    (hH : ConcaveOn ℝ (Set.Icc ya ((beta + ya) / 2)) H)
    (htangent : ∀ y ∈ Set.Icc ya ((beta + ya) / 2),
      H y ≤ H ya + lambda * (y - ya))
    (heta : 0 < roundingGap H a beta ya)
    (hunder : activeInput N j beta xi < ya) :
    let k := roundedRank N beta ya xi
    2 ≤ k ∧ k ≤ N ∧ j < k ∧
      activeInput N k beta xi ∈ Set.Icc ya ((beta + ya) / 2) ∧
      0 ≤ activeInput N k beta xi ∧
      roundingGap H a beta ya / (N : ℝ) ≤
        rankValue H N k a beta xi - anchorUpper H N j a beta ya lambda xi ∧
      0 < roundingGap H a beta ya / (N : ℝ) := by
  apply under_anchor_exclusion H a beta ya lambda xi hN hj hjN hya hanchor hxi hxib
    (tangentError_convex_of_concave H beta ya lambda hH)
  · have ht := htangent ((beta + ya) / 2) ⟨by linarith, le_rfl⟩
    convert ht using 1
    congr 1
    ring
  · exact heta
  · exact hunder


end C149DRE43AnchorRounding
