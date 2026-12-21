/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extending a twisted complex jet across every period seam -/
@[expose] public section

noncomputable section

open Set

namespace C201.AppendixB.Quasiperiodic

/-- Extends the cell function using the representative in [0, L) and an integer power of k. -/
def extend {L : ℝ} (hL : 0 < L) (k : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  k ^ toIcoDiv hL 0 x * f (toIcoMod hL 0 x)

/-- Asserts that a shift by j periods multiplies the function by k to the power j. -/
def Twists (L : ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ (x : ℝ) (j : ℤ), f (x + j • L) = k ^ j * f x

theorem extend_twists {L : ℝ} (hL : 0 < L) {k : ℂ} (hk : k ≠ 0) (f : ℝ → ℂ) :
    Twists L k (extend hL k f) := by
  intro x j
  simp only [extend, toIcoDiv_add_zsmul, toIcoMod_add_zsmul, zpow_add₀ hk]
  ring

theorem extend_eq_on_cell {L : ℝ} (hL : 0 < L) {k : ℂ} (hk : k ≠ 0) {f : ℝ → ℂ}
    (hf : f L = k * f 0) : EqOn (extend hL k f) f (Icc 0 L) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · have hmem : x ∈ Ico 0 (0 + L) := by simpa using (show x ∈ Ico 0 L from ⟨hx.1, h⟩)
    have hz : toIcoDiv hL 0 x = 0 := (toIcoDiv_eq_iff hL).2 (by simpa using hmem)
    simp only [extend, hz, zpow_zero, one_mul, (toIcoMod_eq_self hL).2 hmem]
  · have ha := extend_twists hL hk f 0 1
    simpa [extend, hf] using ha

theorem global_derivative {L : ℝ} (hL : 0 < L) {k : ℂ} {U D : ℝ → ℂ} (hU : Twists L k U)
    (hD : Twists L k D) (hbase : ∀ t ∈ Icc 0 L, HasDerivWithinAt U (D t) (Icc 0 L) t) :
    ∀ x, HasDerivAt U (D x) x := by
  have piece (j : ℤ) (x : ℝ) (hx : x ∈ Icc (j • L) (j • L + L)) :
    HasDerivWithinAt U (D x) (Icc (j • L) (j • L + L)) x := by
    let a : ℝ := j • L
    have hm : MapsTo (fun s ↦ s - a) (Icc a (a + L)) (Icc 0 L) := by
      intro s hs
      exact ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add.mpr (by linarith [hs.2])⟩
    have hi : HasDerivWithinAt (fun s : ℝ ↦ s - a) 1 (Icc a (a + L)) x :=
      ((hasDerivAt_id x).sub_const a).hasDerivWithinAt
    have hd := ((hbase (x - a) (hm hx)).scomp x hi hm).fun_const_smul (k ^ j)
    have hval (s : ℝ) : U s = k ^ j * U (s - a) := by simpa [a] using hU (s - a) j
    have hdr : D x = k ^ j * D (x - a) := by simpa [a] using hD (x - a) j
    rw [hdr]
    apply
      HasDerivWithinAt.congr_of_mem (f := fun s ↦ k ^ j * U (s - a)) _ (fun s _ ↦ hval s) hx
    simpa only [smul_eq_mul, one_smul, Function.comp_apply] using hd
  intro x
  let j := toIcoDiv hL 0 x
  let a : ℝ := j • L
  have hr : x - a ∈ Ico 0 L := toIcoMod_mem_Ico' hL x
  have hx0 : a ≤ x := sub_nonneg.mp hr.1
  have hx1 : x < a + L := by linarith [hr.2]
  have hright := piece j x ⟨hx0, hx1.le⟩
  rcases lt_or_eq_of_le hx0 with hlt | heq
  · exact hright.hasDerivAt (Icc_mem_nhds hlt hx1)
  · have hshift : (j - 1) • L = a - L := by simp [a, sub_smul]
    have hleft : HasDerivWithinAt U (D x) (Icc (a - L) a) x := by
      have hx : x ∈ Icc ((j - 1) • L) ((j - 1) • L + L) := by
        rw [hshift]
        constructor <;> linarith
      simpa only [hshift, sub_add_cancel] using piece (j - 1) x hx
    have hu := hleft.union hright
    rw [Icc_union_Icc_eq_Icc (by linarith : a - L ≤ a) (by linarith : a ≤ a + L)] at hu
    exact hu.hasDerivAt (Icc_mem_nhds (by linarith) hx1)

/-- A continuous unit-twisted function has a single bound on all real times. -/
theorem exists_global_bound {L : ℝ} (hL : 0 < L) {k : ℂ} (hk : ‖k‖ = 1) {U : ℝ → ℂ}
    (hU : Twists L k U) (hc : ContinuousOn U (Icc 0 L)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖U x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C, (norm_nonneg (U 0)).trans (hC 0 ⟨le_rfl, hL.le⟩), fun x ↦ ?_⟩
  let r := toIcoMod hL 0 x
  let j := toIcoDiv hL 0 x
  have h := hU r j
  rw [show r + j • L = x from toIcoMod_add_toIcoDiv_zsmul hL 0 x] at h
  rw [h, norm_mul, norm_zpow, hk, one_zpow, one_mul]
  exact hC r (Ico_subset_Icc_self (toIcoMod_mem_Ico' hL x))

end C201.AppendixB.Quasiperiodic
