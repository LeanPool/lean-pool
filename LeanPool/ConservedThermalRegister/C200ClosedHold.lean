/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200TaggedPhysicalPath

/-! # Native closed-hold jumps on the actual integer rotors -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 Finset Jump
open scoped ENNReal NNReal

/-- Exactly d original triples, and the two original anchors; the extra
read contacts are absent throughout the hold. -/
abbrev OldLabel (d : ℕ) :=
  Fin d ⊕ Fin 2

/-- Full raw column of an old signed generator. The two anchors (labels 0
and 1 in the right summand) do not change the dry charge. -/
def oldCol (d : ℕ) : OldLabel d → Fin (d + 2) → ℤ :=
  Sum.elim (fun j => triple (d + 2) j.val) (fun c => unit (d + 2) c.val)

/-- Physical old generator update at signed amplitude q; q=0 is rejection. -/
def oldStep {d : ℕ} (x : Fin (d + 2) → ℤ) (j : OldLabel d) (q : ℤ) : Fin (d + 2) → ℤ :=
  fun i => x i + q * oldCol d j i

theorem oldStep_charge {d : ℕ} (x : Fin (d + 2) → ℤ) (j : OldLabel d) (q : ℤ) :
    specimenCharge (oldStep x j q) = specimenCharge x :=
  by
  let dry := fun i : Fin d => x i.succ.succ
  cases j with
  | inl j =>
    let t : Move d := .triple j.val (by omega) q
    have e : (fun i : Fin d => oldStep x (.inl j) q i.succ.succ) = dry + displacement t :=
      by
      funext i
      change
        x i.succ.succ +
            q *
              (2 * (if j.val = i.val + 2 then 1 else 0) -
                  (if j.val + 1 = i.val + 2 then 1 else 0) +
                2 * (if j.val + 2 = i.val + 2 then 1 else 0)) =
          x i.succ.succ +
            (((if i.val + 2 = j.val then 2 * q else 0) +
                (if i.val + 2 = j.val + 1 then -q else 0)) +
              (if i.val + 2 = j.val + 2 then 2 * q else 0))
      split_ifs <;> omega
    unfold specimenCharge; rw [e, accepted_increment]; simp [t, mark, dry]
  | inr
    c =>
    have eq : oldStep x (.inr c) q ∘ (fun i : Fin d => i.succ.succ) = dry :=
      by
      funext i
      change x i.succ.succ + q * (if c.val = i.val + 2 then 1 else 0) = x i.succ.succ
      split_ifs <;> omega
    exact congrArg Q eq

/-- Uniform label before the independent sign draw; each original signed
proposal will be recovered by applying the total physical clock. -/
def oldLaw (d : ℕ) : PMF (OldLabel d) :=
  PMF.ofFintype (fun _ => ((d + 2 : ℕ) : ℝ≥0∞)⁻¹)
    (by classical simp [OldLabel, Fintype.card_sum, ENNReal.mul_inv_cancel])

/-- Continuous time at original per-direction rate one for each triple and
anchor, before any read contact is enabled. -/
def oldHold {d : ℕ} (u T : ℝ) (t : ℝ≥0) :=
  heat (nativeK u T (oldLaw d) (oldCol d)) ((2 * (d + 2 : ℕ) : ℕ) : ℝ≥0) t

/-- No loss of total probability or Gibbs invariance under this particular
closed hold, for every real nonnegative elapsed time. -/
theorem oldHold_stationary {d : ℕ} (u : ℝ) {T : ℝ} (tp : 0 < T) (t : ℝ≥0) :
    (∀ x : Fin (d + 2) → ℤ, ∑' y, oldHold u T t x y = 1) ∧
      ∀ y : Fin (d + 2) → ℤ,
        ∑' x, gibbsProduct u T x * oldHold u T t x y = gibbsProduct u T y :=
  by
  refine ⟨fun x => (oldHold u T t x).tsum_coe, ?_⟩
  intro y
  exact (native_markov u tp (oldLaw d) (oldCol d) _ 0 t y y).2.2.1

private theorem one_hold {d : ℕ} (u T : ℝ) {x y : Fin (d + 2) → ℤ}
    (diff : specimenCharge y ≠ specimenCharge x) :
    nativeK u T (oldLaw d) (oldCol d) x y = 0 :=
  by
  have ne : y ≠ x := fun e => diff (congrArg specimenCharge e)
  rw [nativeK, row_off_diag _ _ ne]
  have zero : proposal (oldLaw d) (oldCol d) (y - x) = 0 :=
    by
    rw [proposal, PMF.bind_apply]; apply tsum_eq_zero_iff.mpr
    intro i
    have p : y - x ≠ oldCol d i := by
      intro eq; apply diff
      have e : y = oldStep x i 1 := by
        rw [sub_eq_iff_eq_add.mp eq]; funext j
        simp [oldStep, add_comm]
      exact e ▸ oldStep_charge x i 1
    have n : y - x ≠ -oldCol d i := by
      intro eq; apply diff
      have e : y = oldStep x i (-1) := by
        rw [sub_eq_iff_eq_add.mp eq]; funext j
        simp [oldStep, add_comm]
      exact e ▸ oldStep_charge x i (-1)
    change
      _ *
          ((2 : ℝ≥0∞)⁻¹ * PMF.pure (oldCol d i) (y - x) +
            2⁻¹ * PMF.pure (-oldCol d i) (y - x)) =
        0
    rw [PMF.pure_apply_of_ne _ _ p, PMF.pure_apply_of_ne _ _ n]; simp
  rw [zero, zero_mul]

/-- The entire Poissonized closed process, not just each accepted move,
has support on the original held-charge sector for all real hold times. -/
theorem oldHold_charge_support {d : ℕ} (u T : ℝ) (t : ℝ≥0) {x y : Fin (d + 2) → ℤ}
    (diff : specimenCharge y ≠ specimenCharge x) : oldHold u T t x y = 0 :=
  by
  let K := nativeK u T (oldLaw d) (oldCol d)
  have hs (n : ℕ) :
    ∀ x y : Fin (d + 2) → ℤ, specimenCharge y ≠ specimenCharge x → steps K n x y = 0 := by
    induction n with
    | zero =>
      intro x y h
      exact PMF.pure_apply_of_ne _ _ (fun e => h (congrArg specimenCharge e))
    | succ n ih =>
      intro x y h; rw [steps, PMF.bind_apply]
      apply tsum_eq_zero_iff.mpr; intro z
      by_cases ez : specimenCharge z = specimenCharge x
      · rw [show K z y = 0 from one_hold u T (fun e => h (e.trans ez)), mul_zero]
      · rw [ih x z ez, zero_mul]
  unfold oldHold heat; rw [PMF.bind_apply]; apply tsum_eq_zero_iff.mpr
  intro n; rw [show steps K n x y = 0 from hs n x y diff, mul_zero]
end C200.Physical.Patch.Array
