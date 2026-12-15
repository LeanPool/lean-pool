/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174FourierBath

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

/-! A nonzero physical-node rate forces a nonscalar translated local jump in the
C174 gain/loss construction. This uses the inverse discrete Fourier transform
on the operator family, so there is no assumption on reflection of the rates. -/

open scoped BigOperators Matrix
open C174Fourier

@[expose] public section

namespace C174Bath

variable {ι β : Type*} {N r : ℕ} [DecidableEq ι] [NeZero N]

private theorem annMode_scalar (b : Fin N → Matrix ι ι ℂ)
    (hb : ∀ j, ∃ z : ℂ, b j = z • 1) (m : Fin N) :
    ∃ z : ℂ, annMode b m = z • 1 := by
  classical
  choose z hz using hb
  refine ⟨∑ j, star (kernel j m) * z j, ?_⟩
  simp only [annMode, hz, smul_smul, Finset.sum_smul]

/-- A nonzero modal coefficient on a nonscalar ladder detects a nonscalar
translate of its original loss filter. -/
theorem loss_row_nonscalar_at (a : Fin N → Matrix ι ι ℂ) (w : Fin r → ℂ) (m : Fin N)
    (hmodal : ∀ (v : ℂ), v ≠ 0 → ∀ z : ℂ, v • a m ≠ z • 1)
    (hw : amplitude w m ≠ 0) :
    ∃ j : Fin N, ∀ z : ℂ, (∑ s, w s • siteAnn a (siteAt j s)) ≠ z • 1 := by
  by_contra! hall
  simp_rw [lossRow_eq_siteAnn] at hall
  obtain ⟨z, hz⟩ := annMode_scalar _ hall m
  rw [annMode_siteAnn] at hz
  exact hmodal _ hw z hz

/-- The gain filter is the adjoint of the corresponding loss filter, preserving
the nonscalar witness at the same node. -/
theorem gain_row_nonscalar_at (a : Fin N → Matrix ι ι ℂ) (w : Fin r → ℂ) (m : Fin N)
    (hmodal : ∀ (v : ℂ), v ≠ 0 → ∀ z : ℂ, v • a m ≠ z • 1)
    (hw : amplitude w m ≠ 0) :
    ∃ j : Fin N, ∀ z : ℂ,
      (∑ s, star (w s) • (siteAnn a (siteAt j s))ᴴ) ≠ z • 1 := by
  obtain ⟨j, hj⟩ := loss_row_nonscalar_at a w m hmodal hw
  refine ⟨j, fun z hz => hj (star z) ?_⟩
  rw [gainRow_eq_siteAnn a w j, ← lossRow_eq_siteAnn a w j] at hz
  simpa using congrArg Matrix.conjTranspose hz

private theorem exists_nonzero_amplitude [Fintype β] (w : β → Fin r → ℂ) (m : Fin N)
    (h : (∑ i, ‖amplitude (w i) m‖ ^ 2) ≠ 0) : ∃ i, amplitude (w i) m ≠ 0 := by
  by_contra! hz
  exact h (by simp [hz])

/-- A nonzero summed loss rate from Gram-factor rows implies a nonscalar local
loss jump in the constructed translate family. -/
theorem loss_family_nonscalar_at [Fintype β] (a : Fin N → Matrix ι ι ℂ)
    (w : β → Fin r → ℂ) (m : Fin N)
    (hmodal : ∀ (v : ℂ), v ≠ 0 → ∀ z : ℂ, v • a m ≠ z • 1)
    (h : (∑ i, ‖amplitude (w i) m‖ ^ 2) ≠ 0) :
    ∃ (i : β) (j : Fin N), ∀ z : ℂ, (∑ s, w i s • siteAnn a (siteAt j s)) ≠ z • 1 := by
  obtain ⟨i, hi⟩ := exists_nonzero_amplitude w m h
  obtain ⟨j, hj⟩ := loss_row_nonscalar_at a (w i) m hmodal hi
  exact ⟨i, j, hj⟩

/-- A nonzero summed gain rate from Gram-factor rows implies a nonscalar local
gain jump in the constructed translate family. -/
theorem gain_family_nonscalar_at [Fintype β] (a : Fin N → Matrix ι ι ℂ)
    (w : β → Fin r → ℂ) (m : Fin N)
    (hmodal : ∀ (v : ℂ), v ≠ 0 → ∀ z : ℂ, v • a m ≠ z • 1)
    (h : (∑ i, ‖amplitude (w i) m‖ ^ 2) ≠ 0) :
    ∃ (i : β) (j : Fin N), ∀ z : ℂ,
      (∑ s, star (w i s) • (siteAnn a (siteAt j s))ᴴ) ≠ z • 1 := by
  obtain ⟨i, hi⟩ := exists_nonzero_amplitude w m h
  obtain ⟨j, hj⟩ := gain_row_nonscalar_at a (w i) m hmodal hi
  exact ⟨i, j, hj⟩

end C174Bath

end
