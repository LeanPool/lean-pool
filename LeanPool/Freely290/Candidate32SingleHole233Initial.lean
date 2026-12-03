/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate32Auxiliary233Rows

/-! # Candidate 32 single hole 233 initial

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 single hole 233 cost data used in the quadratic-form certificates. -/
def candidate32SingleHole233Cost (n : ℕ) : ℕ :=
  (4147 * (candidate32Auxiliary233Shifts ⟨n % 5124, Nat.mod_lt _ (by decide)⟩) ^ 2 +
      168) /
    169

private theorem candidate32SingleHole233OrdinaryBound {n : ℕ} (hn : n % 84 ≠ 14) :
    candidate32SingleHole233Cost n ≤ 221 :=
  by
  let r : Fin 5124 := ⟨n % 5124, Nat.mod_lt _ (by decide)⟩
  have h : r.val % 84 ≠ 14 := by dsimp [r]; omega
  have e :
    candidate32Auxiliary233Shifts r =
      candidate32Auxiliary233Ordinary ⟨r.val % 84, Nat.mod_lt _ (by decide)⟩ :=
    by simp only [candidate32Auxiliary233Shifts, ite_eq_right h]
  change (4147 * (candidate32Auxiliary233Shifts r) ^ 2 + 168) / 169 ≤ 221
  rw [e]
  exact
    (by decide +kernel :
        ∀ a, (4147 * (candidate32Auxiliary233Ordinary a) ^ 2 + 168) / 169 ≤ 221)
      _

private def candidate32SingleHole233Ordinary (u : Fin 221) : Fin 4 → ℤ :=
  (#[0, ![1, 0, 0, 0], ![0, -1, 0, 0], ![1, -1, 0, 0], 0, ![0, 0, -1, 0], ![2, -1, 0, 0],
          ![1, -1, -1, 0], 0, ![3, 0, 0, 0], ![2, -1, -1, 0], ![3, -1, 0, 0], 0,
          ![-2, -2, -1, -1], ![3, 0, -1, 0], ![3, -1, -1, 0], 0, ![3, -2, 0, 0],
          ![4, -1, 0, 0], ![1, -3, 0, 0], 0, ![4, 0, -1, 0], ![2, -3, 0, 0],
          ![1, 0, -1, -1], 0, ![5, 0, 0, 0], ![0, 3, -1, 0], 0, 0, 0, 0, 0, 0,
          ![5, -2, 0, 0], 0, 0, 0, 0, ![6, -1, 0, 0], 0, 0, 0, ![6, -1, -1, 0], 0, 0,
          ![5, -3, -1, 0], 0, 0, 0, 0, 0, 0, 0, ![3, -4, -2, 0], ![6, -3, 0, 0], 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, ![8, -1, 0, 0], 0, 0, 0, 0, 0, 0, 0, ![3, -4, -3, 0], 0,
          0, ![6, 4, -1, 0], 0, 0, 0, ![9, 0, 0, 0], 0, 0, 0, 0, 0, 0, 0, ![9, -2, 0, 0],
          0, 0, 0, 0, 0, 0, 0, 0, ![0, -7, 0, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![0, 7, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ![11, 0, -1, 0], 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ![7, 4, -3, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, ![-2, 7, -3, -1], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![12, -5, 0, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ![13, 4, -1, 0],
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 4 → ℤ)).getD
    u.val 0

private theorem candidate32SingleHole233OrdinaryChecked :
    ∀ u : Fin 221,
      u.val % 4 ≠ 0 →
        u.val % 84 ≠ 14 →
          u.val < candidate32SingleHole233Cost u.val →
            matrixValue candidate32Auxiliary233Matrix
                (candidate32SingleHole233Ordinary u) =
              (u.val : ℕ) :=
  by decide +kernel

private def candidate32SingleHole233Rare (u : Fin 516) : Fin 4 → ℤ :=
  (#[![3, 0, -1, 0], ![0, -7, 0, 0], ![-2, 7, -3, -1], ![15, 4, -1, 0], ![18, 3, -1, 0],
          ![18, 7, -1, 0], ![3, -16, -3, 0], ![24, 3, -1, 0], ![24, 7, -1, 0],
          ![27, 4, -1, 0], ![27, -8, -1, 0], ![6, -21, -5, 0], ![30, -7, -3, 0],
          ![30, -9, -4, 0], ![18, -21, -1, 0], 0, ![15, -24, -1, 0], 0, ![39, 0, -1, 0],
          ![3, 28, -1, 0], 0, 0, ![42, -7, 0, 0], ![24, 25, -3, 0], ![45, 0, -1, 0],
          ![45, 4, -3, 0], ![18, -31, -3, 0], 0, 0, ![0, -35, 0, 0], 0, 0, 0,
          ![36, 27, -1, 0], ![48, -17, -1, 0], ![36, -29, -1, 0], 0, ![39, 28, -1, 0], 0,
          ![57, 4, -1, 0], 0, ![39, 12, -17, 0], ![39, -32, -1, 0], ![60, 3, -1, 0], 0, 0,
          0, ![48, -29, -1, 0], 0, 0, ![42, -35, 0, 0], ![51, 28, -3, 0], ![66, 3, -1, 0],
          ![66, 7, -1, 0], ![6, 47, 1, -1], 0, 0, ![0, -49, 0, 0], ![69, -8, -1, 0], 0,
          ![69, 8, -5, 0], 0, 0, 0, 0, ![3, 52, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0,
          ![3, -56, -1, 0], 0, 0, ![6, -57, -1, 0], 0, 0, ![78, 15, -5, 0], 0, 0,
          ![39, 52, -1, 0], 0, 0, ![54, -47, -3, 0], 0, 0, 0, 0, 0, 0, 0, 0,
          ![27, 60, -1, 0], 0, 0, 0, 0, ![48, 55, -1, 0], 0, ![81, -32, -1, 0],
          ![90, -17, -1, 0], 0, 0, 0, 0, ![6, 67, -1, 0], 0, 0, 0, 0, ![84, -35, 0, 0], 0,
          0, 0, 0, ![99, -8, -1, 0], ![36, 65, 1, -1], 0, ![93, -28, -3, 0], 0, 0, 0, 0,
          ![75, 48, -5, 0], 0, 0, 0, 0, 0, 0, 0, 0, ![48, 67, -1, 0], 0, 0, 0, 0, 0,
          ![84, -49, 0, 0], 0, 0, ![90, -45, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![114, -7, -3, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![45, -80, -3, 0], 0, 0, 0, 0, ![54, 77, -3, 0], 0, 0, ![120, -21, -5, 0], 0, 0,
          0, 0, ![39, 84, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, ![12, -91, -3, 0], 0, 0, 0, 0,
          0, ![111, 48, -1, 0], 0, 0, ![108, -53, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![129, 28, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ![144, 7, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, ![129, 52, -1, 0], 0, 0, ![81, 88, -3, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, ![150, -21, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ![153, -36, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, ![165, 0, -1, 0], 0, 0, ![156, 33, -11, 0], 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, ![66, 109, -3, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, ![162, 55, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![183, -8, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![177, -56, -3, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![192, -31, -3, 0], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          ![186, 63, -1, 0], 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 4 → ℤ)).getD
    u.val 0

private theorem candidate32SingleHole233RareChecked :
    ∀ u : Fin 516,
      (84 * u.val + 14) < candidate32SingleHole233Cost (84 * u.val + 14) →
        matrixValue candidate32Auxiliary233Matrix (candidate32SingleHole233Rare u) =
          ((84 * u.val + 14) : ℕ) :=
  by decide +kernel

theorem candidate32SingleHole233Initial {n : ℕ} (h4 : n%4≠0) (hn : n<candidate32SingleHole233Cost n) :
    Represents candidate32Auxiliary233Matrix.toQuadraticForm' n := by
  by_cases h : n%84=14
  · have hb : n<43286 := lt_of_lt_of_le hn (candidate32Auxiliary233CostBound _)
    let u : Fin 516 := ⟨n/84,by omega⟩
    have e : 84*u.val+14=n := by dsimp [u]; omega
    have hc : 84*u.val+14<candidate32SingleHole233Cost (84*u.val+14) := by simpa only [e] using hn
    refine ⟨candidate32SingleHole233Rare u,?_⟩
    rw [← matrixValue_eq_form]
    simpa only [e] using candidate32SingleHole233RareChecked u hc
  · let u : Fin 221 := ⟨n,lt_of_lt_of_le hn (candidate32SingleHole233OrdinaryBound h)⟩
    exact ⟨candidate32SingleHole233Ordinary u,by rw [← matrixValue_eq_form]; exact candidate32SingleHole233OrdinaryChecked u h4 h hn⟩

end Freely290
