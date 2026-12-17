/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativeDecoder
public import LeanPool.ConservedThermalRegister.NativeInformation

/-! # Entropy Decoder -/

@[expose] public section

namespace C200.Physical
open Finset U3
noncomputable section

/-- The genuine half-period toggles the lift bit in *both* directions. -/
theorem native_half_twice (d : ℕ) :
    ((((2 : ℤ) ^ d : ℤ) : G (d + 1)) + (((2 : ℤ) ^ d : ℤ) : G (d + 1))) = 0 := by
  rw [← Int.cast_add]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  push_cast
  rw [pow_succ]
  exact ⟨1, by ring⟩

/-- Exact endpoint mass at predecessor a is the sum of its two native lift masses. -/
theorem dropAtom (d : ℕ) (p : G (d + 1) → ℝ) (a : G d) :
    pushLaw p (nativeDrop d) a = p (dyadicPair d (a, false)) + p (dyadicPair d (a, true)) := by
  classical
  unfold pushLaw
  rw [← (dyadicPair d).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dyadicPair_drop]
  rw [sum_eq_single a]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

/-- Shannon's exact entropy decrement under native deletion equals the summed
binary conditional entropy of the fibers. No approximation of the thermal law enters. -/
theorem dropEntropySplit (d : ℕ) (p : G (d + 1) → ℝ) :
    Hfin p = Hfin (pushLaw p (nativeDrop d)) +
      ∑ a : G d, binaryFiber (p (dyadicPair d (a, false))) (p (dyadicPair d (a, true))) := by
  classical
  unfold Hfin binaryFiber
  rw [← (dyadicPair d).sum_comp (fun g => bitTerm (p g)), Fintype.sum_prod_type, ←sum_add_distrib]
  apply sum_congr rfl; intro a _
  rw [Fintype.sum_bool, dropAtom]; ring

/-- Half-shift TV on the cyclic register is the unsymmetrized sum of the
absolute differences within the genuine disjoint two-lift fibers. -/
theorem variation_pairSum (d : ℕ) (p : G (d + 1) → ℝ) :
    variation p (fun x => p (x + ((2 : ℤ) ^ d : ℤ))) =
     ∑ a : G d, |p (dyadicPair d (a, false)) - p (dyadicPair d (a, true))| := by
  classical
  unfold variation
  rw [← (dyadicPair d).sum_comp, Fintype.sum_prod_type]
  have aux (a : G d) :
      (∑ b : Bool, |p (dyadicPair d (a, b)) - p (dyadicPair d (a, b) + ((2 : ℤ) ^ d : ℤ))|) =
      2 * |p (dyadicPair d (a, false)) - p (dyadicPair d (a, true))| := by
    have h := dyadicPair_shift d a
    have hback : dyadicPair d (a, true) + ((2 : ℤ) ^ d : ℤ) = dyadicPair d (a, false) := by
      rw [h, add_assoc, native_half_twice, add_zero]
    rw [Fintype.sum_bool, hback, ← h, abs_sub_comm (p (dyadicPair d (a, true)))]; ring
  simp_rw [aux]
  rw [←mul_sum]; ring

/-- The manuscript's native bit increment b_j=1+h_(j−1)−h_j certifies the
separation used by the successive-lift decoder at exactly that level. -/
theorem bitIncrement_le_TV (d : ℕ) (p : G (d + 1) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) :
    1 + Hfin (pushLaw p (nativeDrop d)) - Hfin p ≤
      variation p (fun x => p (x + ((2 : ℤ) ^ d : ℤ))) := by
  classical
  let l := fun a : G d => p (dyadicPair d (a, false))
  let r := fun a : G d => p (dyadicPair d (a, true))
  have norm : ∑ a : G d, (l a + r a) = 1 := by
    simp_rw [show ∀ a, l a + r a = pushLaw p (nativeDrop d) a from fun a => (dropAtom d p a).symm]
    exact push_normalized _ p pn
  have point (a : G d) : l a + r a ≤ binaryFiber (l a) (r a) + |l a - r a| := by
    have h := fiber_overlap_floor (l a) (r a) (hp _) (hp _)
    rcases le_total (l a) (r a) with hl|hl
    · rw [min_eq_left hl] at h; rw [abs_of_nonpos (sub_nonpos.mpr hl)]; linarith
    · rw [min_eq_right hl] at h; rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith
  have h := sum_le_sum (s := univ) (fun a _ => point a)
  rw [norm, sum_add_distrib] at h
  rw [variation_pairSum, dropEntropySplit d p]
  dsimp only [l, r] at h
  linarith

/-- Lower bound C on the manuscript's sequence of coarse-grained entropy increments;
at zero depth there is no constraint. -/
def entropyMargins (C : ℝ) : (d : ℕ) → (G d → ℝ) → Prop
  | 0, _ => True
  | d + 1, p => C ≤ 1 + Hfin (pushLaw p (nativeDrop d)) - Hfin p ∧
    entropyMargins C d (pushLaw p (nativeDrop d))

/-- A lower bound on the actual per-depth entropy increments is sufficient for
an explicit whole-origin decoder on the entire common-origin signed-report experiment. -/
theorem native_origin_upper_of_entropy (K d : ℕ) (p : G d → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) {C : ℝ} (hC : 0 ≤ C) (hm : entropyMargins C d p) :
    experiment K p (fun g y => chargeLoss g (originDecoder K d p y)) ≤
      d * (Real.sqrt (1 - C ^ 2) ^ K / 2) := by
  apply native_origin_upper _ _ _ hp pn hC
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨hm.1.trans (bitIncrement_le_TV d p hp pn), ?_⟩
    apply ih _ _ (push_normalized _ p pn) hm.2
    intro y; classical
    unfold pushLaw; apply sum_nonneg; intro x _; split <;> first | exact hp _ | exact le_rfl
end
end C200.Physical
