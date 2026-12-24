/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Melon jump inverse bracket -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws.DL

/-- DOV E:pi-tt: deterministic bracketing of a finite inverse rank by the
weak and strict limiting thresholds. The abstract convergence and rank
equivalence hypotheses are separate from any construction of melon paths.
The checked proof originates in the Kimi K3.1 Pro Low draft for
`melon-jump-inverse-bracket` (2026-12-15). -/
theorem eventually_inverse_jump_bracket
    (z : ℕ → ℕ → ℝ) (Z : ℕ → ℝ) (r : ℕ → ℕ) (t : ℝ)
    (hZ : ∀ k, Tendsto (fun n => z n k) atTop (𝓝 (Z k)))
    (hr : ∀ k, ∀ᶠ n in atTop, r n ≤ k ↔ z n k ≤ t)
    (hweak : ∃ k, Z k ≤ t) (hstrict : ∃ k, Z k < t) :
    ∀ᶠ n in atTop, Nat.find hweak ≤ r n ∧ r n ≤ Nat.find hstrict := by
  -- The strict limiting threshold gives the eventual upper bound.
  have hupp : ∀ᶠ n in atTop, r n ≤ Nat.find hstrict := by
    have hs : Z (Nat.find hstrict) < t := Nat.find_spec hstrict
    have hev : ∀ᶠ n in atTop, z n (Nat.find hstrict) < t :=
      (hZ _).eventually (gt_mem_nhds hs)
    filter_upwards [hr (Nat.find hstrict), hev] with n hn hzn
    exact hn.mpr hzn.le
  -- Minimality of the weak threshold rules out every lower finite rank.
  have hlow : ∀ᶠ n in atTop, Nat.find hweak ≤ r n := by
    cases hfind : Nat.find hweak with
    | zero => simp
    | succ k =>
      have hnot : ¬ Z k ≤ t := Nat.find_min hweak (by omega)
      have htk : t < Z k := lt_of_not_ge hnot
      have hev : ∀ᶠ n in atTop, t < z n k :=
        (hZ k).eventually (lt_mem_nhds htk)
      filter_upwards [hr k, hev] with n hn hzn
      apply Nat.succ_le_iff.mpr
      exact lt_of_not_ge (fun hrk => (not_le_of_gt hzn) (hn.mp hrk))
  exact hlow.and hupp

/-- DOV E:pi-tt: away from a limiting jump, the weak and strict thresholds
coincide, so the finite inverse rank is eventually their common value. This
uses only the abstract inverse-rank hypotheses above; it does not itself
construct or identify a càdlàg melon path. -/
theorem eventually_inverse_jump_rank_eq_of_no_limiting_jump
    (z : ℕ → ℕ → ℝ) (Z : ℕ → ℝ) (r : ℕ → ℕ) (t : ℝ)
    (hZ : ∀ k, Tendsto (fun n => z n k) atTop (𝓝 (Z k)))
    (hr : ∀ k, ∀ᶠ n in atTop, r n ≤ k ↔ z n k ≤ t)
    (hweak : ∃ k, Z k ≤ t) (hstrict : ∃ k, Z k < t)
    (hnojump : ∀ k, Z k ≠ t) :
    Nat.find hweak = Nat.find hstrict ∧
      ∀ᶠ n in atTop, r n = Nat.find hweak := by
  -- At the weak threshold, absence of equality upgrades the weak inequality.
  have hweakStrict : Z (Nat.find hweak) < t :=
    lt_of_le_of_ne (Nat.find_spec hweak) (hnojump _)
  -- The strict witness at that index and the weak witness at the strict index
  -- identify both least thresholds by Nat.find minimality.
  have hstrictLeWeak : Nat.find hstrict ≤ Nat.find hweak :=
    Nat.find_min' hstrict hweakStrict
  have hweakLeStrict : Nat.find hweak ≤ Nat.find hstrict :=
    Nat.find_min' hweak (Nat.find_spec hstrict).le
  have hthreshold : Nat.find hweak = Nat.find hstrict :=
    Nat.le_antisymm hweakLeStrict hstrictLeWeak
  -- The two eventual bounds collapse to equality at the common threshold.
  have hbracket := eventually_inverse_jump_bracket z Z r t hZ hr hweak hstrict
  refine ⟨hthreshold, ?_⟩
  filter_upwards [hbracket] with n hn
  exact Nat.le_antisymm (hthreshold ▸ hn.2) hn.1

end PathLaws.DL
