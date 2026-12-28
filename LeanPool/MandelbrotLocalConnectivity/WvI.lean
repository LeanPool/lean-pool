/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtW
public import LeanPool.MandelbrotLocalConnectivity.WdH

/-!
# Local widths in the disk of a tower, for all bases

`notes-review/WaveBd-blueprint.md`, section 2.

* `out_gen`: `Out` in one form for all bases `J`, also `J = 0`.
* `loc_le`: **the width at a bush of level `m` in `U 0` is at most `w_m + v`, for `J ≤ m + 1`.**
  For `m = l - 1` this is the bound for the curves that leave the second cover, also for `J = 0`
  and for `J = l`,
  where the bush is the base itself; for `m = l + 1` it is the one for the nontrivial curves.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Wv
open MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw MLC.Fl MLC.Wd

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvs b c n t t' ρ y)
include H

/-- a bush of a level lies in the filled Julia set -/
lemma bsh_fill (m i : ℕ) : Bsh c (n m) (n (m + 1)) i ⊆ {z | Gr c z = 0} :=
  by
  intro z hz
  obtain ⟨k, hk, h1⟩ := mem_bsh.1 hz
  exact
    Pt.lit_gr (H.ch (m + 1) (by omega))
      (by rw [Lit, mem_iUnion₂]; exact ⟨k, Finset.mem_range.2 hk.1, h1⟩)

/-- the bushes of level `m` lie in the base `J ≤ m + 1` -/
lemma lit_base {J m : ℕ} (hJ : J ≤ m + 1) : Lit c (n (m + 1)) ⊆ Base c n J := by
  have C := H.ch (m + 1) (by omega)
  have := chain_pos C (Nat.lt_succ_self m)
  obtain ⟨-, e1, -⟩ := level_cyc C (Nat.lt_succ_self m)
  rw [e1, Base]
  refine iUnion_subset fun i => ?_
  split_ifs with h
  · exact bsh_fill H m i.val
  · obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    refine (Wd.bsh_nest C (by omega : j ≤ m) (Nat.lt_succ_self m) i.val).trans fun z hz => ?_
    obtain ⟨k, hk, h1⟩ := mem_bsh.1 hz
    rw [Lit, mem_iUnion₂]; exact ⟨k, Finset.mem_range.2 hk.1, h1⟩

/-- **The width at a bush of level `m` in the disk of a tower with base `J ≤ m + 1`.** -/
theorem loc_le {J m i : ℕ} (hJ : J ≤ m + 1) {U Y : ℕ → Set ℂ} {pr : ℕ → ℂ → ℂ} {v w h : ℝ}
    {P : ℂ → ℂ} (hv : Out c n J U Y pr v) (hw : Wat c n m w)
    (hi : Bsh c (n m) (n (m + 1)) i ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0)
    (A :
      Height.AnnularCover (U 0) (Y 0 ∩ pr 0 ⁻¹' Lit c (n (m + 1)))
        (Y 0 ∩ pr 0 ⁻¹' Bsh c (n m) (n (m + 1)) i) h P) :
    w / 2 ≤ 1 / h ∧ 1 / h ≤ w + v :=
  by
  have C := H.ch (m + 1) (by omega)
  have := chain_pos C (Nat.lt_succ_self m)
  obtain ⟨H', e1, e2⟩ := level_cyc C (Nat.lt_succ_self m)
  obtain ⟨h₀, P₀, A₀, rfl⟩ := hw
  obtain ⟨g, Q, E, F, rfl⟩ := hv
  have e3 : Uk (f c)^[n (J - 1)] (Om c 0) 0 = {z | Gr c z < 1} := om_zero
  have hs := lit_base H hJ
  rw [e3] at F
  have hi' : Bsh c (n m) (n (m + 1)) (i : ZMod (n m)).val = Bsh c (n m) (n (m + 1)) i := by
    rw [ZMod.val_natCast, bsh_mod]
  rw [e1, e2] at A₀
  rw [e1] at A hs
  exact
    H'.width_filled F hs (i := (i : ZMod (n m))) (by rw [hi']; exact hi)
      (by rw [ZMod.val_zero]; exact A₀) (by rw [hi']; exact A)
end

end MLC.Wv
