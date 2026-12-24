/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200SparseOperations

/-! # A non-resetting signed-counter experiment, including the real unobserved hold -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 Jump Finset
open scoped ENNReal NNReal

/-- At a read date add the signed accepted dry-contact ledger since the preceding
date and export its negative. By markRun_balance this is exactly the measurable
endpoint difference for every possible labeled raw trace, including rejections.
Neither the held state, blank state, nor elapsed times enter the decision. -/
def counterTest {d : ℕ} (P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) :
    (k : ℕ) → (Fin (d + 2) → ℤ) → G d → ((Fin k → G d) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, f => f (fun i => i.elim0)
  | k + 1, x, J, f =>
    ∑' y,
      P x y *
        counterTest P k y (J + (specimenCharge y - specimenCharge x))
          (fun os => f (Fin.cons (-(J + (specimenCharge y - specimenCharge x))) os))

theorem counterTest_eq {d : ℕ} (P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (k : ℕ)
    (x : Fin (d + 2) → ℤ) (J : G d) (f : (Fin k → G d) → ℝ≥0∞) :
    counterTest P k x J f =
      pathTest P k x (fun ys => f (fun i => specimenCharge x - J - specimenCharge (ys i))) :=
  by
  induction k generalizing x J with
  | zero => unfold counterTest pathTest; congr 1; funext i; exact i.elim0
  | succ k ih =>
    simp only [counterTest, pathTest]
    apply tsum_congr; intro y
    rw [ih]; congr 2
    funext ys
    congr 1; funext i
    revert i; apply Fin.cases
    · simp; abel
    · intro i; simp; abel

/-- A binary command at each dry coordinate, with a literal zero command
on each anchor. -/
def launchBits {d : ℕ} (cmd : Fin d → Bool) (x : Fin (d + 2) → ℤ) : Fin (d + 2) → ℤ :=
  fun i => x i + bit ((Fin.cons false (Fin.cons false cmd) : Fin (d + 2) → Bool) i)

theorem launchBits_eq {d : ℕ} (cmd : Fin d → Bool) (x : Fin (d + 2) → ℤ) :
    launchBits cmd x = writePoint (addr cmd) x :=
  by
  let e := Equiv.ofBijective (@addr d) (addr_bijective d)
  have eq : e.symm (addr cmd) = cmd := e.symm_apply_apply cmd
  unfold writePoint physicalBits launchBits
  rw [show (Equiv.ofBijective (@addr d) (addr_bijective d)).symm (addr cmd) = cmd from eq]

/-- Probability of a decision on actual ordered counter exports. Start one scalar
counter at zero *after* the real deterministic charge-conserving closed hold. -/
def streamExperiment {d : ℕ} (u T : ℝ) (holdTime : ℝ≥0)
    (P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (K : ℕ) (cmd : Fin d → Bool)
    (f : (Fin K → G d) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x,
    gibbsProduct u T x *
      ∑' h, oldHold u T holdTime (launchBits cmd x) h * counterTest P K h 0 f

/-- The complete finite joint law (every test, no comparison inequality) of
the genuine non-reset counter is exactly the endpoint functional used for coding.
The states no longer appear as side observations of a code or a decoder. -/
theorem streamExperiment_eq {d k : ℕ} (u T : ℝ) (t : ℝ≥0)
    (P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (cmd : Fin d → Bool)
    (f : (Fin (k + 1) → G d) → ℝ≥0∞) :
    streamExperiment u T t P (k + 1) cmd f =
      holdReadTest (gibbsProduct u T) (firstRead (fun x y => oldHold u T t x y) P (addr cmd))
        P k (fun x ys => f (specimenReports (addr cmd) x ys)) :=
  by
  unfold streamExperiment holdReadTest
  apply tsum_congr; intro x; congr 1
  let w := writePoint (addr cmd) x
  rw [launchBits_eq]; unfold firstRead ecompose
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]; apply tsum_congr; intro h
  rw [counterTest_eq, pathTest, ← ENNReal.tsum_mul_left]
  by_cases ch : specimenCharge h = specimenCharge w
  · apply tsum_congr; intro y
    rw [mul_assoc]; congr 2
    apply congrArg (pathTest P k y)
    funext ys; congr 1; funext i
    simpa only [sub_zero, specimenReports] using
      congrArg
        (fun z => z - specimenCharge ((Fin.cons y ys : Fin (k + 1) → Fin (d + 2) → ℤ) i))
        (ch.trans (writePoint_charge ..))
  · rw [show oldHold u T t (writePoint (addr cmd) x) h = 0 from
        oldHold_charge_support u T t ch]
    simp
end C200.Physical.Patch.Array
