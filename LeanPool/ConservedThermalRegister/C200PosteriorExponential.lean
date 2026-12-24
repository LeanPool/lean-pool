/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PosteriorProject

/-! # Native finite-depth posterior entropy bound with the sharp β^K rate -/

@[expose] public section

namespace C200.Physical
open U3 Finset Real
noncomputable section
private theorem lift_overlap (d K : ℕ) (p : G (d + 1) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) {C : ℝ} (hC : 0 ≤ C)
    (margin : C ≤ variation p (fun z => p (z + ((2 : ℤ) ^ d : ℤ)))) (a : G d) :
    (∑ y : Fin K → G (d + 1),
        binaryFiber (latentJoint p (dyadicPair d (a, false)) y)
          (latentJoint p (dyadicPair d (a, true)) y)) ≤
      haarMass d * (Real.sqrt (1 - C ^ 2)) ^ K :=
  by
  let g := dyadicPair d (a, false); let g' := dyadicPair d (a, true); let P := readLaw p g;
  let Q := readLaw p g'
  have pm (x) : 0 ≤ P x := hp _; have qm (x) : 0 ≤ Q x := hp _
  have haveTV : C ≤ variation P Q :=
    by
    change C ≤ variation (readLaw p g) (readLaw p (dyadicPair d (a, true)))
    rw [dyadicPair_shift, variation_read]; exact margin
  have e :=
    variation_overlap_circle P Q pm qm ((Equiv.subLeft g).sum_comp p |>.trans pn)
      ((Equiv.subLeft g').sum_comp p |>.trans pn)
  have sq := pow_le_pow_left₀ hC haveTV 2
  have b : overlap P Q ≤ Real.sqrt (1 - C ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [sq, e])
  have enn : 0 ≤ overlap P Q := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have k := pow_le_pow_left₀ enn b K
  have hn : 0 ≤ haarMass (d + 1) := by unfold haarMass; positivity
  have tw : haarMass (d + 1) * 2 = haarMass d := by simp [haarMass, pow_succ]; ring
  calc
    _ ≤
        ∑ y : Fin K → G (d + 1),
          haarMass (d + 1) * (2 * Real.sqrt (likelihood P y * likelihood Q y)) :=
      by
      apply sum_le_sum; intro y _
      change
        binaryFiber (haarMass (d + 1) * likelihood P y) (haarMass (d + 1) * likelihood Q y) ≤
          _
      rw [binaryFiber_scale]
      exact
        mul_le_mul_of_nonneg_left
          (binaryFiber_sqrt _ _ (prod_nonneg (fun i _ => pm (y i)))
            (prod_nonneg (fun i _ => qm (y i))))
          hn
    _ = haarMass d * (overlap P Q) ^ K :=
      by
      simp_rw [← mul_assoc, tw]; rw [← mul_sum]
      congr 1; exact overlap_iid K P Q pm qm
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by unfold haarMass; positivity)
/-- Chain-rule induction uses each actual predecessor as side information and subtracts
nothing for failures at earlier levels. With K shared reports the unnormalized full posterior
entropy is at most d β^K bits. The same observed K-vector is projected at every depth. -/
theorem native_origin_entropy_bound (K d : ℕ) (p : G d → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) {C : ℝ} (hC : 0 ≤ C) (m : nativeMargins C d p) :
    originGiven p K ≤ d * (Real.sqrt (1 - C ^ 2)) ^ K := by
  induction d with
  | zero =>
    let : Subsingleton (G 0) := by simp only [G, pow_zero]; infer_instance
    rw [joint_row]; simp [rowH, Hfin, Subsingleton.elim (α := G 0) _ 0]
  | succ d
    ih =>
    have pp (x) : 0 ≤ pushLaw p (nativeDrop d) x := by
      classical
        exact
        sum_nonneg
          (fun _ _ => by
            split <;>
              first
              | exact hp _
              | exact le_rfl)
    have old := ih _ pp (push_normalized _ _ pn) m.2
    have keep := predecessor_bound d K p hp
    have loss := sum_le_sum (s := univ) (fun a _ => lift_overlap d K p hp pn hC m.1 a)
    rw [← sum_mul, haar_normalized, one_mul, sum_comm] at loss
    rw [posterior_split, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (keep.trans old) loss
end
end C200.Physical
