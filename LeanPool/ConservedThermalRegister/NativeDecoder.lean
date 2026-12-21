/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativeExperiment

/-! # Native Decoder -/

@[expose] public section
namespace C200.Physical
open Finset U3
noncomputable section

/-- Zero-one loss for the *entire* estimated charge. -/
def chargeLoss {d : ℕ} (actual estimate : G d) : ℝ := if actual = estimate then 0 else 1

/-- Decide the next lift from the current estimated predecessor and the original K reports. -/
def liftTest (d : ℕ) (p : G (d + 1) → ℝ) {K : ℕ} (a : G d) (y : Fin K → G (d + 1)) :
    G (d + 1) := by
  classical
  let left := dyadicPair d (a, false)
  let right := dyadicPair d (a, true)
  exact if picksLeft (readLaw p left) (readLaw p right) y then left else right

/-- The reported law determines one explicit recursive successive-lift estimate. Only
the reported K full charges are arguments of the decoder, not the true predecessors. -/
def originDecoder (K : ℕ) : (d : ℕ) → (G d → ℝ) → (Fin K → G d) → G d
  | 0, _, _ => 0
  | d + 1, p, y => liftTest d p (originDecoder K d (pushLaw p (nativeDrop d)) (nativeDrop d ∘ y)) y

/-- The level margin is checked on the true native deletion of the endpoint law. -/
def nativeMargins (C : ℝ) : (d : ℕ) → (G d → ℝ) → Prop
  | 0, _ => True
  | d + 1, p => C ≤ variation p (fun x => p (x + ((2 : ℤ) ^ d : ℤ))) ∧
                nativeMargins C d (pushLaw p (nativeDrop d))

/-- The true-predecessor error in the original full experiment is precisely the
uniform, physically paired binary-test error, not the error conditional on prior guesses. -/
theorem native_oracle_equal (K d : ℕ) (p : G (d + 1) → ℝ) :
    experiment K p (fun g y => chargeLoss g (liftTest d p (nativeDrop d g) y)) =
      fairStepRisk K (AddMonoidHom.id _) p (dyadicPair d) := by
  classical
  have hpush : pushLaw p (AddMonoidHom.id (G (d + 1))) = p := by
    funext y; unfold pushLaw; rw [sum_eq_single y]
    · simp
    · intro x _ h; simp [h]
    · simp
  unfold experiment fairStepRisk
  congr 1
  apply sum_congr rfl; intro g _
  obtain ⟨⟨a, b⟩, rfl⟩ := (dyadicPair d).surjective g
  apply sum_congr rfl; intro z _
  congr 1
  simp only [hpush, AddMonoidHom.id_apply, Equiv.symm_apply_apply, dyadicPair_drop]
  have hne : dyadicPair d (a, false) ≠ dyadicPair d (a, true) := by simp
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals unfold liftTest
  all_goals split <;> rename_i dec <;> simp [dec, chargeLoss, hne, Ne.symm hne]

/-- The zero-one loss of the actual decoder is bounded pointwise by its coarse
loss plus the lift loss run at the true predecessor. This is the first-error step
and needs no independence whatsoever between decisions. -/
theorem native_first_error (K d : ℕ) (p : G (d + 1) → ℝ) (g : G (d + 1)) (y : Fin K → G (d + 1)) :
    chargeLoss g (originDecoder K (d + 1) p y) ≤
       chargeLoss (nativeDrop d g) (originDecoder K d (pushLaw p (nativeDrop d)) (nativeDrop d ∘
         y)) +
       chargeLoss g (liftTest d p (nativeDrop d g) y) := by
  classical
  let a := originDecoder K d (pushLaw p (nativeDrop d)) (nativeDrop d ∘ y)
  change chargeLoss g (liftTest d p a y) ≤ chargeLoss (nativeDrop d g) a + _
  by_cases h : nativeDrop d g = originDecoder K d (pushLaw p (nativeDrop d)) (nativeDrop d ∘ y)
  · change nativeDrop d g = a at h
    rw [← h]; simp [chargeLoss]
  · change nativeDrop d g ≠ a at h
    have hlo : 0 ≤ chargeLoss g (liftTest d p (nativeDrop d g) y) := by
      unfold chargeLoss; split <;> norm_num
    have hhi : chargeLoss g (liftTest d p a y) ≤ 1 := by unfold chargeLoss; split <;> norm_num
    have hone : chargeLoss (nativeDrop d g) a = 1 := ite_eq_right h
    rw [hone]; linarith

/-- Eq. (exact), ideal-channel upper inequality, with the TV margin stated on
the genuine U3 projected thermal laws. The same signed K-vector is reused through
the decode. No code/hold theorem or margin uniform in temperature is asserted. -/
theorem native_origin_upper (K d : ℕ) (p : G d → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) {C : ℝ} (hC : 0 ≤ C) (hm : nativeMargins C d p) :
    experiment K p (fun g y => chargeLoss g (originDecoder K d p y)) ≤
      d * (Real.sqrt (1 - C ^ 2) ^ K / 2) := by
  induction d with
  | zero =>
    let _ : Subsingleton (G 0) := by simp only [G, pow_zero]; infer_instance
    have hz (g : G 0) : g = 0 := Subsingleton.elim _ _
    simp [experiment, originDecoder, chargeLoss, hz]
  | succ d ih =>
    have pos (y) : 0 ≤ pushLaw p (nativeDrop d) y := by
      classical
      unfold pushLaw; apply sum_nonneg; intro x _; split <;> first | exact hp x | exact le_rfl
    have par := ih _ pos (push_normalized _ p pn) hm.2
    have loc := native_fairStep K d p hp pn hC hm.1
    rw [← native_oracle_equal] at loc
    have big := experiment_mono K p hp (native_first_error K d p)
    rw [experiment_add] at big
    have hd := experiment_drop K d p (fun a y => chargeLoss a (originDecoder K d (pushLaw p
      (nativeDrop d)) y))
    rw [hd] at big
    push_cast
    linarith
end
end C200.Physical
