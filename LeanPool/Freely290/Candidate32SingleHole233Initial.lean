/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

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

/-- Certificate table entries 0 through 11. -/
private def candidate32SingleHole233RareRows00 : Fin 12 → (Fin 4 → ℤ) :=
  ![![3, 0, -1, 0],
    ![0, -7, 0, 0],
    ![-2, 7, -3, -1],
    ![15, 4, -1, 0],
    ![18, 3, -1, 0],
    ![18, 7, -1, 0],
    ![3, -16, -3, 0],
    ![24, 3, -1, 0],
    ![24, 7, -1, 0],
    ![27, 4, -1, 0],
    ![27, -8, -1, 0],
    ![6, -21, -5, 0]]

/-- Certificate table entries 12 through 23. -/
private def candidate32SingleHole233RareRows01 : Fin 12 → (Fin 4 → ℤ) :=
  ![![30, -7, -3, 0],
    ![30, -9, -4, 0],
    ![18, -21, -1, 0],
    0,
    ![15, -24, -1, 0],
    0,
    ![39, 0, -1, 0],
    ![3, 28, -1, 0],
    0,
    0,
    ![42, -7, 0, 0],
    ![24, 25, -3, 0]]

/-- Certificate table entries 24 through 35. -/
private def candidate32SingleHole233RareRows02 : Fin 12 → (Fin 4 → ℤ) :=
  ![![45, 0, -1, 0],
    ![45, 4, -3, 0],
    ![18, -31, -3, 0],
    0,
    0,
    ![0, -35, 0, 0],
    0,
    0,
    0,
    ![36, 27, -1, 0],
    ![48, -17, -1, 0],
    ![36, -29, -1, 0]]

/-- Certificate table entries 36 through 47. -/
private def candidate32SingleHole233RareRows03 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    ![39, 28, -1, 0],
    0,
    ![57, 4, -1, 0],
    0,
    ![39, 12, -17, 0],
    ![39, -32, -1, 0],
    ![60, 3, -1, 0],
    0,
    0,
    0,
    ![48, -29, -1, 0]]

/-- Certificate table entries 48 through 59. -/
private def candidate32SingleHole233RareRows04 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    ![42, -35, 0, 0],
    ![51, 28, -3, 0],
    ![66, 3, -1, 0],
    ![66, 7, -1, 0],
    ![6, 47, 1, -1],
    0,
    0,
    ![0, -49, 0, 0],
    ![69, -8, -1, 0],
    0]

/-- Certificate table entries 60 through 71. -/
private def candidate32SingleHole233RareRows05 : Fin 12 → (Fin 4 → ℤ) :=
  ![![69, 8, -5, 0],
    0,
    0,
    0,
    0,
    ![3, 52, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 72 through 83. -/
private def candidate32SingleHole233RareRows06 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    ![3, -56, -1, 0],
    0,
    0,
    ![6, -57, -1, 0],
    0,
    0,
    ![78, 15, -5, 0],
    0,
    0,
    ![39, 52, -1, 0]]

/-- Certificate table entries 84 through 95. -/
private def candidate32SingleHole233RareRows07 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    ![54, -47, -3, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ![27, 60, -1, 0]]

/-- Certificate table entries 96 through 107. -/
private def candidate32SingleHole233RareRows08 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    ![48, 55, -1, 0],
    0,
    ![81, -32, -1, 0],
    ![90, -17, -1, 0],
    0,
    0,
    0,
    0]

/-- Certificate table entries 108 through 119. -/
private def candidate32SingleHole233RareRows09 : Fin 12 → (Fin 4 → ℤ) :=
  ![![6, 67, -1, 0],
    0,
    0,
    0,
    0,
    ![84, -35, 0, 0],
    0,
    0,
    0,
    0,
    ![99, -8, -1, 0],
    ![36, 65, 1, -1]]

/-- Certificate table entries 120 through 131. -/
private def candidate32SingleHole233RareRows10 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    ![93, -28, -3, 0],
    0,
    0,
    0,
    0,
    ![75, 48, -5, 0],
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 132 through 143. -/
private def candidate32SingleHole233RareRows11 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    ![48, 67, -1, 0],
    0,
    0,
    0,
    0,
    0,
    ![84, -49, 0, 0],
    0,
    0]

/-- Certificate table entries 144 through 155. -/
private def candidate32SingleHole233RareRows12 : Fin 12 → (Fin 4 → ℤ) :=
  ![![90, -45, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 156 through 167. -/
private def candidate32SingleHole233RareRows13 : Fin 12 → (Fin 4 → ℤ) :=
  ![![114, -7, -3, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 168 through 179. -/
private def candidate32SingleHole233RareRows14 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    ![45, -80, -3, 0],
    0,
    0,
    0,
    0,
    ![54, 77, -3, 0]]

/-- Certificate table entries 180 through 191. -/
private def candidate32SingleHole233RareRows15 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    ![120, -21, -5, 0],
    0,
    0,
    0,
    0,
    ![39, 84, -1, 0],
    0,
    0,
    0,
    0]

/-- Certificate table entries 192 through 203. -/
private def candidate32SingleHole233RareRows16 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    ![12, -91, -3, 0],
    0,
    0,
    0,
    0,
    0,
    ![111, 48, -1, 0],
    0]

/-- Certificate table entries 204 through 215. -/
private def candidate32SingleHole233RareRows17 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    ![108, -53, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 216 through 227. -/
private def candidate32SingleHole233RareRows18 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    ![129, 28, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 228 through 239. -/
private def candidate32SingleHole233RareRows19 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 240 through 251. -/
private def candidate32SingleHole233RareRows20 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ![144, 7, -1, 0],
    0,
    0,
    0]

/-- Certificate table entries 252 through 263. -/
private def candidate32SingleHole233RareRows21 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ![129, 52, -1, 0]]

/-- Certificate table entries 264 through 275. -/
private def candidate32SingleHole233RareRows22 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    ![81, 88, -3, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 276 through 287. -/
private def candidate32SingleHole233RareRows23 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    ![150, -21, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 288 through 299. -/
private def candidate32SingleHole233RareRows24 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 300 through 311. -/
private def candidate32SingleHole233RareRows25 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ![153, -36, -1, 0],
    0,
    0]

/-- Certificate table entries 312 through 323. -/
private def candidate32SingleHole233RareRows26 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 324 through 335. -/
private def candidate32SingleHole233RareRows27 : Fin 12 → (Fin 4 → ℤ) :=
  ![![165, 0, -1, 0],
    0,
    0,
    ![156, 33, -11, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 336 through 347. -/
private def candidate32SingleHole233RareRows28 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    ![66, 109, -3, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 348 through 359. -/
private def candidate32SingleHole233RareRows29 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 360 through 371. -/
private def candidate32SingleHole233RareRows30 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 372 through 383. -/
private def candidate32SingleHole233RareRows31 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 384 through 395. -/
private def candidate32SingleHole233RareRows32 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    ![162, 55, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 396 through 407. -/
private def candidate32SingleHole233RareRows33 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    ![183, -8, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 408 through 419. -/
private def candidate32SingleHole233RareRows34 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 420 through 431. -/
private def candidate32SingleHole233RareRows35 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 432 through 443. -/
private def candidate32SingleHole233RareRows36 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 444 through 455. -/
private def candidate32SingleHole233RareRows37 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    ![177, -56, -3, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 456 through 467. -/
private def candidate32SingleHole233RareRows38 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    ![192, -31, -3, 0],
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 468 through 479. -/
private def candidate32SingleHole233RareRows39 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 480 through 491. -/
private def candidate32SingleHole233RareRows40 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 492 through 503. -/
private def candidate32SingleHole233RareRows41 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Certificate table entries 504 through 515. -/
private def candidate32SingleHole233RareRows42 : Fin 12 → (Fin 4 → ℤ) :=
  ![0,
    0,
    0,
    ![186, 63, -1, 0],
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

private def candidate32SingleHole233Rare (u : Fin 516) : Fin 4 → ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows00
            candidate32SingleHole233RareRows01)
          (Fin.append
            candidate32SingleHole233RareRows02
            (Fin.append
              candidate32SingleHole233RareRows03
              candidate32SingleHole233RareRows04)))
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows05
            candidate32SingleHole233RareRows06)
          (Fin.append
            candidate32SingleHole233RareRows07
            (Fin.append
              candidate32SingleHole233RareRows08
              candidate32SingleHole233RareRows09))))
      (Fin.append
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows10
            candidate32SingleHole233RareRows11)
          (Fin.append
            candidate32SingleHole233RareRows12
            (Fin.append
              candidate32SingleHole233RareRows13
              candidate32SingleHole233RareRows14)))
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows15
            (Fin.append
              candidate32SingleHole233RareRows16
              candidate32SingleHole233RareRows17))
          (Fin.append
            candidate32SingleHole233RareRows18
            (Fin.append
              candidate32SingleHole233RareRows19
              candidate32SingleHole233RareRows20)))))
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows21
            candidate32SingleHole233RareRows22)
          (Fin.append
            candidate32SingleHole233RareRows23
            (Fin.append
              candidate32SingleHole233RareRows24
              candidate32SingleHole233RareRows25)))
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows26
            (Fin.append
              candidate32SingleHole233RareRows27
              candidate32SingleHole233RareRows28))
          (Fin.append
            candidate32SingleHole233RareRows29
            (Fin.append
              candidate32SingleHole233RareRows30
              candidate32SingleHole233RareRows31))))
      (Fin.append
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows32
            candidate32SingleHole233RareRows33)
          (Fin.append
            candidate32SingleHole233RareRows34
            (Fin.append
              candidate32SingleHole233RareRows35
              candidate32SingleHole233RareRows36)))
        (Fin.append
          (Fin.append
            candidate32SingleHole233RareRows37
            (Fin.append
              candidate32SingleHole233RareRows38
              candidate32SingleHole233RareRows39))
          (Fin.append
            candidate32SingleHole233RareRows40
            (Fin.append
              candidate32SingleHole233RareRows41
              candidate32SingleHole233RareRows42)))))) u

private theorem candidate32SingleHole233RareChecked :
    ∀ u : Fin 516,
      (84 * u.val + 14) < candidate32SingleHole233Cost (84 * u.val + 14) →
        matrixValue candidate32Auxiliary233Matrix (candidate32SingleHole233Rare u) =
          ((84 * u.val + 14) : ℕ) :=
  by decide +kernel

theorem candidate32SingleHole233Initial {n : ℕ} (h4 : n % 4 ≠ 0)
    (hn : n < candidate32SingleHole233Cost n) :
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
    refine ⟨candidate32SingleHole233Ordinary u, ?_⟩
    rw [← matrixValue_eq_form]
    exact candidate32SingleHole233OrdinaryChecked u h4 h hn

end Freely290
