/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174Fourier

/-!
# Fourier phases on translated and supported families
-/

open scoped BigOperators

@[expose] public section

noncomputable section

namespace C174Fourier

variable {N r : ℕ} [NeZero N]

/-- Translation of a finite-ring site by the given residue. -/
def shift (t : ZMod N) (j : Fin N) : Fin N :=
  (ZMod.finEquiv N).symm (ZMod.finEquiv N j + t)

/-- Positive momentum phase acquired by a shift of a site. -/
def shiftPhase (t : ZMod N) (m : Fin N) : ℂ :=
  ZMod.stdAddChar (ZMod.finEquiv N m * t)

@[simp] theorem norm_shiftPhase (t : ZMod N) (m : Fin N) :
    ‖shiftPhase t m‖ = 1 := by
  simp [shiftPhase, ZMod.stdAddChar_apply]

theorem shiftPhase_mul_star (t : ZMod N) (m : Fin N) :
    shiftPhase t m * star (shiftPhase t m) = 1 := by
  simpa only [norm_shiftPhase, Complex.ofReal_one, one_pow, starRingEnd_apply] using
    Complex.mul_conj' (shiftPhase t m)

@[simp] theorem shift_neg_shift (t : ZMod N) (j : Fin N) : shift (-t) (shift t j) = j := by
  simp [shift, add_assoc]

theorem shift_bijective (t : ZMod N) : Function.Bijective (shift t) := by
  constructor
  · intro j k h
    simpa only [shift_neg_shift] using congrArg (shift (-t)) h
  · intro j
    exact ⟨shift (-t) j, by simpa only [neg_neg] using shift_neg_shift (-t) j⟩

theorem shift_siteAt (t : ZMod N) (j : Fin N) (s : Fin r) :
    shift t (siteAt j s) = siteAt (shift t j) s := by
  simp only [shift, siteAt, RingEquiv.apply_symm_apply]
  congr 1
  ac_rfl

theorem posPhase_shift (t : ZMod N) (m j : Fin N) :
    posPhase m (shift t j) = posPhase m j * shiftPhase t m := by
  simp only [posPhase, shift, shiftPhase, RingEquiv.apply_symm_apply, mul_add,
    AddChar.map_add_eq_mul]

section SupportedFamilies

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem siteAnn_shift (t : ZMod N) (a : Fin N → E) (j : Fin N) :
    siteAnn a (shift t j) = siteAnn (fun m => shiftPhase t m • a m) j := by
  simp only [siteAnn, kernel, posPhase_shift, smul_smul, mul_assoc]

omit [Module ℂ E] in
/-- Replace a sum over the ring by a sum over the unwrapped supported offsets. -/
theorem sum_supported (hr : r ≤ N) (j : Fin N) (F : Fin N → E)
    (hZero : ∀ x, (∀ s : Fin r, siteAt j s ≠ x) → F x = 0) :
    (∑ x, F x) = ∑ s : Fin r, F (siteAt j s) := by
  rw [← Finset.sum_image (f := F) (s := (Finset.univ : Finset (Fin r)))
    (g := siteAt j) (fun a _ b _ h => siteAt_injective hr j h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hZero x
  intro s hs
  exact hx (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩)

/-- A supported positive-phase sum has a common anchor phase and local powers. -/
theorem supported_posPhase_sum (hr : r ≤ N) (j m : Fin N) (F : Fin N → E)
    (hZero : ∀ x, (∀ s : Fin r, siteAt j s ≠ x) → F x = 0) :
    (∑ x, posPhase m x • F x) =
      posPhase m j • ∑ s : Fin r, node m ^ s.val • F (siteAt j s) := by
  rw [sum_supported hr j (fun x => posPhase m x • F x)
    (fun x hx => by rw [hZero x hx, smul_zero])]
  simp only [posPhase_siteAt, Finset.smul_sum, mul_smul]

/-- A supported negative-phase sum uses conjugated local powers. -/
theorem supported_negPhase_sum (hr : r ≤ N) (j m : Fin N) (F : Fin N → E)
    (hZero : ∀ x, (∀ s : Fin r, siteAt j s ≠ x) → F x = 0) :
    (∑ x, negPhase m x • F x) =
      negPhase m j • ∑ s : Fin r, star (node m ^ s.val) • F (siteAt j s) := by
  rw [sum_supported hr j (fun x => negPhase m x • F x)
    (fun x hx => by rw [hZero x hx, smul_zero])]
  simp only [negPhase_siteAt, Finset.smul_sum, mul_smul]

end SupportedFamilies

end C174Fourier

end

end
