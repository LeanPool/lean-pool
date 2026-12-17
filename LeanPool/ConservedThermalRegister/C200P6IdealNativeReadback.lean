/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.NativeDecoder
public import LeanPool.ConservedThermalRegister.ExactOrigin
public import LeanPool.ConservedThermalRegister.C200P6KernelNativeReadback

/-! # storage and readout Ideal Native Readback -/

@[expose] public section

noncomputable section
namespace C200.P6Ideal.Native
open C200.RegistrySurface
open scoped ENNReal

theorem address_eq {d : ℕ} (b : Fin d → Bool) : address b = U3.addr b :=
  by
  unfold address Q U3.addr U3.Q
  rw [C200.P6Physical.NativeKernel.raw_eq]
  rfl
theorem inverseApprox_eq (a : ℤ) (n : ℕ) : inverseApprox a n = U3.invApprox a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [inverseApprox, U3.invApprox, ih]
theorem predecessor_eq (d : ℕ) (z : G (d + 1)) :
    predecessor d z = C200.Physical.nativeDrop d z :=
  by
  change _ = U3.drop d z
  simp only [predecessor, U3.drop, U3.multiplier, inverseApprox_eq,
    C200.P6Physical.NativeKernel.recurrence_eq]
theorem lift_eq (d : ℕ) (a : G d) (b : Bool) :
    lift d a b = C200.Physical.dyadicPair d (a, b) :=
  by
  unfold lift
  rw [address_eq, show (@address d) = (@U3.addr d) from funext address_eq]
  change
    U3.addr (Fin.cons b (Function.invFun (@U3.addr d) a)) =
      U3.addr (Fin.cons b ((C200.Physical.addressEquiv d).symm a))
  congr 2
  apply (U3.addr_bijective d).injective
  rw [Function.rightInverse_invFun (U3.addr_bijective d).surjective]
  exact ((C200.Physical.addressEquiv d).apply_symm_apply a).symm
theorem pushMass_eq {A B : Type*} [Fintype A] (p : A → ℝ) (f : A → B) :
    pushMass p f = C200.Physical.pushLaw p f := by classical rfl
theorem experiment_eq (K d : ℕ) (p : G d → ℝ) (s : G d → (Fin K → G d) → ℝ) :
    experiment K d p s = C200.Physical.experiment K p s :=
  rfl
theorem loss_eq {d : ℕ} (g h : G d) : loss g h = C200.Physical.chargeLoss g h :=
  rfl
theorem liftTest_eq (d : ℕ) (p : G (d + 1) → ℝ) {K : ℕ} (a : G d) (y : Fin K → G (d + 1)) :
    liftTest d p a y = C200.Physical.liftTest d p a y :=
  by
  simp only [liftTest, C200.Physical.liftTest, lift_eq]
  rfl
theorem originDecoder_eq (K d : ℕ) (p : G d → ℝ) (y : Fin K → G d) :
    originDecoder K d p y = C200.Physical.originDecoder K d p y := by
  induction d with
  | zero => rfl
  | succ d
    ih =>
    have hd : predecessor d = (fun z => C200.Physical.nativeDrop d z) :=
      funext (predecessor_eq d)
    simp only [originDecoder, C200.Physical.originDecoder, liftTest_eq, hd, pushMass_eq, ih]
theorem rho_eq (w : ℤ → ℝ≥0∞) (K : ℕ) : rho w K = C200.Physical.rho w K :=
  rfl
theorem integerCharge_eq (w : ℤ → ℝ≥0∞) (d : ℕ) :
    integerCharge w d = C200.Physical.integerCharge w d :=
  by
  unfold integerCharge C200.Physical.integerCharge
  change epush _ _ = epush _ _
  congr 1
  funext x
  change ((raw d x : ℤ) : ZMod (2 ^ d)) = (U3.raw d x : ℤ)
  rw [C200.P6Physical.NativeKernel.raw_eq]
theorem chargeMass_eq (w : ℤ → ℝ≥0∞) (d : ℕ) :
    chargeMass w d = C200.Physical.chargeMass w d :=
  by
  funext g
  unfold chargeMass C200.Physical.chargeMass
  rw [integerCharge_eq]
theorem capacity_eq (w : ℤ → ℝ≥0∞) : integerCapacity w = C200.Physical.integerCapacity w :=
  by
  unfold integerCapacity C200.Physical.integerCapacity
  simp only [chargeMass_eq]
  rfl
end C200.P6Ideal.Native
