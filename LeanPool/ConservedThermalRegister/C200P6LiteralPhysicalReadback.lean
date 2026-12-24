/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6LiteralReadReadback
public import LeanPool.ConservedThermalRegister.C200StreamObserver

/-! # storage and readout Literal Physical Readback -/

@[expose] public section

noncomputable section
namespace C200.P6Physical.NativePhysical

open C200.Physical.Patch
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem launch_eq {d : ℕ} (cmd : Fin d → Bool) (x : State d) :
    launch cmd x = C200.Physical.Patch.Array.launchBits cmd x :=
  rfl

theorem oldHold_eq {d : ℕ} (u T : ℝ) (t : ℝ≥0) (x y : State d) :
    oldHold u T t x y = C200.Physical.Patch.Array.oldHold u T t x y :=
  by
  have weights : (fun i : OldLabel d => C200.Physical.Patch.Array.oldLaw d i) = oldWeight :=
    by
    funext i
    exact PMF.ofFintype_apply _ _
  rw [oldHold, ← weights, C200.Physical.Patch.Array.oldHold, C200.Physical.Jump.nativeK]
  exact metropolisHeat_eq (gibbs u T) (C200.Physical.Patch.Array.oldLaw d) (oldMove d) _ _ x y

theorem readElapsed_eq (d m : ℕ) (u T η : ℝ) :
    readElapsed d m u T η = C200.Physical.Patch.Array.paperElapsed d m u T η :=
  rfl

theorem readTime_eq (d m : ℕ) (u T η : ℝ) :
    readTime d m u T η = C200.Physical.Patch.Array.paperTau d m u T η := by
  rw [readTime, C200.Physical.Patch.Array.paperTau, readElapsed_eq]

theorem counterTest_eq {d : ℕ} (P : Kernel (State d)) (K : ℕ) (x : State d)
    (acc : C200.RegistrySurface.G d) (f : (Fin K → C200.RegistrySurface.G d) → ℝ≥0∞) :
    counterTest P K x acc f = C200.Physical.Patch.Array.counterTest P K x acc f := by
  induction K generalizing x acc with
  | zero => rfl
  | succ K
    ih =>
    simp only [counterTest, C200.Physical.Patch.Array.counterTest, charge_eq]
    apply tsum_congr
    intro y
    rw [ih]

theorem streamExperiment_eq {d : ℕ} (u T : ℝ) (t : ℝ≥0) (P : Kernel (State d)) (K : ℕ)
    (cmd : Fin d → Bool) (f : (Fin K → C200.RegistrySurface.G d) → ℝ≥0∞) :
    streamExperiment u T t P K cmd f =
      C200.Physical.Patch.Array.streamExperiment u T t P K cmd f :=
  by
  simp only [streamExperiment, C200.Physical.Patch.Array.streamExperiment, gibbs_eq,
    oldHold_eq, launch_eq, counterTest_eq]

theorem paperRead_streamExperiment_eq {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T η : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hη1 : η ≤ 1) (t : ℝ≥0) (K : ℕ) (cmd : Fin d → Bool)
    (f : (Fin K → C200.RegistrySurface.G d) → ℝ≥0∞) :
    streamExperiment u T t (paperRead d m u T η) K cmd f =
      C200.Physical.Patch.Array.streamExperiment u T t
        (fun x y => C200.Physical.Patch.Array.paperRead hm hd u hT hη hη1 x y) K cmd f :=
  by
  have h :
    paperRead d m u T η = fun x y =>
      C200.Physical.Patch.Array.paperRead hm hd u hT hη hη1 x y :=
    funext fun x => funext fun y => paperRead_eq hm hd u hT hη hη1 x y
  rw [h, streamExperiment_eq]

private theorem dryMark_eq {d m : ℕ} (i : ReadLabel d m) :
    dryMark i = C200.Physical.Patch.Array.dryFlag (labelEquiv d m i) := by
  cases i with
  | inl j => rfl
  | inr
    c =>
    change
      decide (2 ≤ contactSite (patches d m) c) =
        decide
          (2 ≤ C200.Physical.Patch.Array.site (patches d m) (contactEquiv (patches d m) c))
    rw [contactSite_eq]

theorem extraAttempts_eq {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (t : ℝ≥0) :
    extraAttempts d m η t = C200.Physical.Patch.Array.extraAttempts hm hd hη hη1 t := by
  let flagged (i : C200.Physical.Patch.Array.PhysicalLabels d m) : ℝ≥0∞ :=
    if C200.Physical.Patch.Array.dryFlag i
      then C200.Physical.Patch.Array.attemptLaw hm hd η hη hη1 i else 0
  have hdry :
      (∑' i : ReadLabel d m, if dryMark i then readWeight η i else 0) = ∑ i, flagged i := by
    calc
      _ = ∑' i : ReadLabel d m, flagged (labelEquiv d m i) := by
        apply tsum_congr
        intro i
        simp only [flagged, dryMark_eq, readWeight_eq hm hd hη hη1]
      _ = ∑' i, flagged i := (labelEquiv d m).tsum_eq flagged
      _ = _ := by rw [tsum_fintype]
  simp only [extraAttempts, C200.Physical.Patch.Array.extraAttempts, readClock_eq d m hη,
    C200.Physical.Patch.Array.expectedFlags_eq, hdry, flagged]

theorem sparseOperatingAt_iff (K D : ℕ) (u T : ℝ) :
    SparseOperatingAt K D u T ↔ C200.Physical.Patch.Array.SparseOperatingAt K D u T :=
  Iff.rfl

theorem closedHoldAt_of_operatingAt (K D : ℕ) (u T : ℝ)
    (h : C200.Physical.Patch.Array.OperatingAt K D u T) : ClosedHoldAt D u T := by
  simpa only [ClosedHoldAt, gibbs_eq, oldHold_eq, charge_eq] using h.closedHold

theorem extraAttemptsAt_of_operatingAt (K D : ℕ) (u T : ℝ)
    (h : C200.Physical.Patch.Array.OperatingAt K D u T) : ExtraAttemptsAt K D u T :=
  by
  intro hD η hη hη1
  have eq := h.extra hD hη hη1
  dsimp only at eq ⊢
  have hb : logBudget D = C200.Physical.Patch.Array.logBudget D := rfl
  rw [readElapsed_eq, readTime_eq _ _ _ _ _, hb,
    extraAttempts_eq (C200.Physical.Patch.Array.logBudget_spec hD).1
      (C200.Physical.Patch.Array.logBudget_spec hD).2.1 hη hη1]
  exact eq

end C200.P6Physical.NativePhysical
