/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12PeriodicExamplesCore
public import LeanPool.Freely290.OneOneThreeNeighborSeven
public import LeanPool.Freely290.OneTwoThreeNeighborSeventeenTail
public import LeanPool.Freely290.OneTwoFiveNeighborEighteenTail

/-! # Candidate 12 additional periodic examples core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 periodic base 3 data used in the quadratic-form certificates. -/
def candidate12PeriodicBase3 :
    PeriodicTernaryRepresentation oneOneThreeNeighborSevenMatrix
    where
  modulus := 9
  modulus_pos := by decide
  good n := decide (n % 9 ≠ 0 ∧ n % 9 ≠ 6)
  periodic n := by simp only [Nat.mod_mod]
  represents n
    h := by
    have hg : n % 9 ≠ 0 ∧ n % 9 ≠ 6 := of_decide_eq_true h
    change Represents oneOneThreeNeighborSeven n
    apply (oneOneThreeNeighborSeven_represents_iff_not_forbidden n).mpr
    exact
      (oneOneThree_represents_iff_not_forbidden n).mp
        (regularDiagonal_represents_of_good (kind := .oneOneThree) hg)

/-- The candidate 12 periodic base 4 data used in the quadratic-form certificates. -/
def candidate12PeriodicBase4 :
    PeriodicTernaryRepresentation oneTwoThreeNeighborSeventeenMatrix
    where
  modulus := 289
  modulus_pos := by decide
  good
    n :=
    decide
      (n % 289 ≠ 0 ∧
        n % 289 ≠ 17 ∧
          n % 289 ≠ 34 ∧
            n % 289 ≠ 68 ∧
              n % 289 ≠ 136 ∧
                n % 289 ≠ 153 ∧ n % 289 ≠ 221 ∧ n % 289 ≠ 255 ∧ n % 289 ≠ 272)
  periodic n := by simp only [Nat.mod_mod]
  represents n
    h :=
    by
    have hg :
      n % 289 ≠ 0 ∧
        n % 289 ≠ 17 ∧
          n % 289 ≠ 34 ∧
            n % 289 ≠ 68 ∧
              n % 289 ≠ 136 ∧
                n % 289 ≠ 153 ∧ n % 289 ≠ 221 ∧ n % 289 ≠ 255 ∧ n % 289 ≠ 272 :=
      of_decide_eq_true h
    change Represents oneTwoThreeNeighborSeventeen n
    exact
      oneTwoThreeNeighborSeventeen_represents_of_mod_good hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
        hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.2

/-- The candidate 12 periodic base 5 data used in the quadratic-form certificates. -/
def candidate12PeriodicBase5 :
    PeriodicTernaryRepresentation oneTwoFiveNeighborEighteenMatrix
    where
  modulus := 49
  modulus_pos := by decide
  good n := decide (n % 49 ≠ 0 ∧ n % 49 ≠ 7 ∧ n % 49 ≠ 14 ∧ n % 49 ≠ 28)
  periodic n := by simp only [Nat.mod_mod]
  represents n
    h :=
    by
    have hg : n % 49 ≠ 0 ∧ n % 49 ≠ 7 ∧ n % 49 ≠ 14 ∧ n % 49 ≠ 28 := of_decide_eq_true h
    change Represents oneTwoFiveNeighborEighteen n
    exact
      oneTwoFiveNeighborEighteen_represents_of_mod_fortyNine_good hg.1 hg.2.1 hg.2.2.1
        hg.2.2.2

/-- The integral matrix for the candidate 12 periodic example 3 computation. -/
def candidate12PeriodicExample3Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, 0], ![0, 2, -1, -7], ![0, 0, 3, -2], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 3 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample3Embeddings : Fin 1 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 1, coefficient := 385,
      change := ![![1, 0, 1, 1], ![0, 1, -2, -16], ![0, 0, 0, -14], ![0, 0, -1, -7]] }]

/-- The finite residue data for candidate 12 periodic example 3. -/
def candidate12PeriodicExample3Rows : Fin 9 → PeriodicTernaryShiftRow 1 :=
  ![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 1, 8),
    (0, 0, 7), (0, 0, 8)]

/-- The candidate 12 periodic example 3 tail data used to prove representability. -/
def candidate12PeriodicExample3Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample3Matrix
      candidate12PeriodicBase3
    where
  count := 1
  embeddings := candidate12PeriodicExample3Embeddings
  embeddings_checked := by decide +kernel
  period := 9
  period_pos := by decide
  prime := 3
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 385
  rows := candidate12PeriodicExample3Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample3_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 385 < n) : Represents candidate12PeriodicExample3Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample3Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 4 computation. -/
def candidate12PeriodicExample4Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -4], ![0, 0, 3, -1], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 4 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample4Embeddings : Fin 1 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 1, coefficient := 697,
      change := ![![1, 0, -3, 9], ![0, 1, -1, 1], ![0, 0, -1, -11], ![0, 0, -1, 6]] }]

/-- The finite residue data for candidate 12 periodic example 4. -/
def candidate12PeriodicExample4Rows : Fin 289 → PeriodicTernaryShiftRow 1 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6),
            (0, 0, 7), (0, 0, 8), (0, 0, 9), (0, 0, 10), (0, 0, 11), (0, 0, 12), (0, 0, 13),
            (0, 0, 14), (0, 0, 15), (0, 0, 16), (0, 1, 187)])
          (![(0, 0, 18), (0, 0, 19), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24),
            (0, 0, 25), (0, 0, 26), (0, 0, 27), (0, 0, 28), (0, 0, 29), (0, 0, 30), (0, 0, 31),
            (0, 0, 32), (0, 0, 33), (0, 1, 204), (0, 0, 35)]))
        (Fin.append
          (![(0, 0, 36), (0, 0, 37), (0, 0, 38), (0, 0, 39), (0, 0, 40), (0, 0, 41), (0, 0, 42),
            (0, 0, 43), (0, 0, 44), (0, 0, 45), (0, 0, 46), (0, 0, 47), (0, 0, 48), (0, 0, 49),
            (0, 0, 50), (0, 0, 51), (0, 0, 52), (0, 0, 53)])
          (![(0, 0, 54), (0, 0, 55), (0, 0, 56), (0, 0, 57), (0, 0, 58), (0, 0, 59), (0, 0, 60),
            (0, 0, 61), (0, 0, 62), (0, 0, 63), (0, 0, 64), (0, 0, 65), (0, 0, 66), (0, 0, 67),
            (0, 1, 238), (0, 0, 69), (0, 0, 70), (0, 0, 71)])))
      (Fin.append
        (Fin.append
          (![(0, 0, 72), (0, 0, 73), (0, 0, 74), (0, 0, 75), (0, 0, 76), (0, 0, 77), (0, 0, 78),
            (0, 0, 79), (0, 0, 80), (0, 0, 81), (0, 0, 82), (0, 0, 83), (0, 0, 84), (0, 0, 85),
            (0, 0, 86), (0, 0, 87), (0, 0, 88), (0, 0, 89)])
          (![(0, 0, 90), (0, 0, 91), (0, 0, 92), (0, 0, 93), (0, 0, 94), (0, 0, 95), (0, 0, 96),
            (0, 0, 97), (0, 0, 98), (0, 0, 99), (0, 0, 100), (0, 0, 101), (0, 0, 102), (0, 0, 103),
            (0, 0, 104), (0, 0, 105), (0, 0, 106), (0, 0, 107)]))
        (Fin.append
          (![(0, 0, 108), (0, 0, 109), (0, 0, 110), (0, 0, 111), (0, 0, 112), (0, 0, 113),
            (0, 0, 114), (0, 0, 115), (0, 0, 116), (0, 0, 117), (0, 0, 118), (0, 0, 119),
            (0, 0, 120), (0, 0, 121), (0, 0, 122), (0, 0, 123), (0, 0, 124), (0, 0, 125)])
          (![(0, 0, 126), (0, 0, 127), (0, 0, 128), (0, 0, 129), (0, 0, 130), (0, 0, 131),
            (0, 0, 132), (0, 0, 133), (0, 0, 134), (0, 0, 135), (0, 2, 238), (0, 0, 137),
            (0, 0, 138), (0, 0, 139), (0, 0, 140), (0, 0, 141), (0, 0, 142), (0, 0, 143)]))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![(0, 0, 144), (0, 0, 145), (0, 0, 146), (0, 0, 147), (0, 0, 148), (0, 0, 149),
            (0, 0, 150), (0, 0, 151), (0, 0, 152), (0, 3, 238), (0, 0, 154), (0, 0, 155),
            (0, 0, 156), (0, 0, 157), (0, 0, 158), (0, 0, 159), (0, 0, 160), (0, 0, 161)])
          (![(0, 0, 162), (0, 0, 163), (0, 0, 164), (0, 0, 165), (0, 0, 166), (0, 0, 167),
            (0, 0, 168), (0, 0, 169), (0, 0, 170), (0, 0, 171), (0, 0, 172), (0, 0, 173),
            (0, 0, 174), (0, 0, 175), (0, 0, 176), (0, 0, 177), (0, 0, 178), (0, 0, 179)]))
        (Fin.append
          (![(0, 0, 180), (0, 0, 181), (0, 0, 182), (0, 0, 183), (0, 0, 184), (0, 0, 185),
            (0, 0, 186), (0, 0, 187), (0, 0, 188), (0, 0, 189), (0, 0, 190), (0, 0, 191),
            (0, 0, 192), (0, 0, 193), (0, 0, 194), (0, 0, 195), (0, 0, 196), (0, 0, 197)])
          (![(0, 0, 198), (0, 0, 199), (0, 0, 200), (0, 0, 201), (0, 0, 202), (0, 0, 203),
            (0, 0, 204), (0, 0, 205), (0, 0, 206), (0, 0, 207), (0, 0, 208), (0, 0, 209),
            (0, 0, 210), (0, 0, 211), (0, 0, 212), (0, 0, 213), (0, 0, 214), (0, 0, 215)])))
      (Fin.append
        (Fin.append
          (![(0, 0, 216), (0, 0, 217), (0, 0, 218), (0, 0, 219), (0, 0, 220), (0, 1, 102),
            (0, 0, 222), (0, 0, 223), (0, 0, 224), (0, 0, 225), (0, 0, 226), (0, 0, 227),
            (0, 0, 228), (0, 0, 229), (0, 0, 230), (0, 0, 231), (0, 0, 232), (0, 0, 233)])
          (![(0, 0, 234), (0, 0, 235), (0, 0, 236), (0, 0, 237), (0, 0, 238), (0, 0, 239),
            (0, 0, 240), (0, 0, 241), (0, 0, 242), (0, 0, 243), (0, 0, 244), (0, 0, 245),
            (0, 0, 246), (0, 0, 247), (0, 0, 248), (0, 0, 249), (0, 0, 250), (0, 0, 251)]))
        (Fin.append
          (![(0, 0, 252), (0, 0, 253), (0, 0, 254), (0, 3, 51), (0, 0, 256), (0, 0, 257),
            (0, 0, 258), (0, 0, 259), (0, 0, 260), (0, 0, 261), (0, 0, 262), (0, 0, 263),
            (0, 0, 264), (0, 0, 265), (0, 0, 266), (0, 0, 267), (0, 0, 268), (0, 0, 269)])
          (![(0, 0, 270), (0, 0, 271), (0, 2, 85), (0, 0, 273), (0, 0, 274), (0, 0, 275),
            (0, 0, 276), (0, 0, 277), (0, 0, 278), (0, 0, 279), (0, 0, 280), (0, 0, 281),
            (0, 0, 282), (0, 0, 283), (0, 0, 284), (0, 0, 285), (0, 0, 286), (0, 0, 287),
            (0, 0, 288)]))))

/-- The candidate 12 periodic example 4 tail data used to prove representability. -/
def candidate12PeriodicExample4Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample4Matrix
      candidate12PeriodicBase4
    where
  count := 1
  embeddings := candidate12PeriodicExample4Embeddings
  embeddings_checked := by decide +kernel
  period := 289
  period_pos := by decide
  prime := 17
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 6273
  rows := candidate12PeriodicExample4Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample4_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 6273 < n) : Represents candidate12PeriodicExample4Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample4Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 5 computation. -/
def candidate12PeriodicExample5Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -5], ![0, 0, 3, -2], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 5 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample5Embeddings : Fin 2 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 1, coefficient := 4641,
      change := ![![1, 0, 2, 4], ![0, 1, 1, -1], ![0, 0, 1, 35], ![0, 0, 1, -7]] },
    { scale := 9, coefficient := 4641,
      change := ![![3, 0, 6, 4], ![0, 3, 3, -1], ![0, 0, 3, 35], ![0, 0, 3, -7]] }]

/-- The finite residue data for candidate 12 periodic example 5. -/
def candidate12PeriodicExample5Rows : Fin 81 → PeriodicTernaryShiftRow 2 :=
  Fin.append
    (Fin.append
      (![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (1, 1, 7), (0, 0, 7),
        (0, 0, 8), (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (1, 1, 8),
        (0, 0, 7), (0, 0, 8), (0, 0, 0), (0, 0, 1)])
      (![(0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (1, 2, 1), (0, 0, 7), (0, 0, 8), (0, 0, 0),
        (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (1, 1, 1), (0, 0, 7), (0, 0, 8),
        (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3)]))
    (Fin.append
      (![(0, 0, 4), (0, 0, 5), (1, 1, 2), (0, 0, 7), (0, 0, 8), (0, 0, 0), (0, 0, 1), (0, 0, 2),
        (0, 0, 3), (0, 0, 4), (0, 0, 5), (1, 1, 3), (0, 0, 7), (0, 0, 8), (0, 0, 0), (0, 0, 1),
        (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5)])
      (Fin.append
        (![(1, 1, 4), (0, 0, 7), (0, 0, 8), (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4),
          (0, 0, 5), (1, 1, 5)])
        (![(0, 0, 7), (0, 0, 8), (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5),
          (1, 2, 7), (0, 0, 7), (0, 0, 8)])))

/-- The candidate 12 periodic example 5 tail data used to prove representability. -/
def candidate12PeriodicExample5Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample5Matrix
      candidate12PeriodicBase3
    where
  count := 2
  embeddings := candidate12PeriodicExample5Embeddings
  embeddings_checked := by decide +kernel
  period := 81
  period_pos := by decide
  prime := 3
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 18564
  rows := candidate12PeriodicExample5Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample5_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 18564 < n) : Represents candidate12PeriodicExample5Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample5Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 6 computation. -/
def candidate12PeriodicExample6Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -5], ![0, 0, 3, 1], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 6 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample6Embeddings : Fin 2 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 2, coefficient := 903,
      change := ![![0, 2, 2, 5], ![1, 0, 1, 4], ![0, 0, 1, -14], ![0, 0, 1, 7]] },
    { scale := 18, coefficient := 903,
      change := ![![0, 6, 6, 5], ![3, 0, 3, 4], ![0, 0, 3, -14], ![0, 0, 3, 7]] }]

/-- The finite residue data for candidate 12 periodic example 6. -/
def candidate12PeriodicExample6Rows : Fin 162 → PeriodicTernaryShiftRow 2 :=
  Fin.append
    (Fin.append
      (Fin.append
        (![(0, 0, 0), (0, 1, 8), (0, 0, 1), (1, 1, 4), (0, 0, 2), (0, 1, 1), (0, 0, 3), (0, 1, 2),
          (0, 0, 4), (0, 0, 0), (0, 0, 5), (0, 1, 4), (1, 2, 7), (0, 1, 5), (0, 0, 7), (0, 3, 3),
          (0, 0, 8), (0, 1, 7), (0, 0, 0), (0, 1, 8)])
        (![(0, 0, 1), (1, 1, 5), (0, 0, 2), (0, 1, 1), (0, 0, 3), (0, 1, 2), (0, 0, 4), (0, 0, 0),
          (0, 0, 5), (0, 1, 4), (1, 2, 8), (0, 1, 5), (0, 0, 7), (0, 3, 3), (0, 0, 8), (0, 1, 7),
          (0, 0, 0), (0, 1, 8), (0, 0, 1), (1, 5, 8)]))
      (Fin.append
        (![(0, 0, 2), (0, 1, 1), (0, 0, 3), (0, 1, 2), (0, 0, 4), (0, 0, 0), (0, 0, 5), (0, 1, 4),
          (1, 4, 1), (0, 1, 5), (0, 0, 7), (0, 3, 3), (0, 0, 8), (0, 1, 7), (0, 0, 0), (0, 1, 8),
          (0, 0, 1), (1, 1, 7), (0, 0, 2), (0, 1, 1)])
        (Fin.append
          (![(0, 0, 3), (0, 1, 2), (0, 0, 4), (0, 0, 0), (0, 0, 5), (0, 1, 4), (1, 2, 1),
            (0, 1, 5), (0, 0, 7), (0, 3, 3)])
          (![(0, 0, 8), (0, 1, 7), (0, 0, 0), (0, 1, 8), (0, 0, 1), (1, 1, 8), (0, 0, 2),
            (0, 1, 1), (0, 0, 3), (0, 1, 2), (0, 0, 4)]))))
    (Fin.append
      (Fin.append
        (![(0, 0, 0), (0, 0, 5), (0, 1, 4), (1, 2, 2), (0, 1, 5), (0, 0, 7), (0, 3, 3), (0, 0, 8),
          (0, 1, 7), (0, 0, 0), (0, 1, 8), (0, 0, 1), (1, 5, 2), (0, 0, 2), (0, 1, 1), (0, 0, 3),
          (0, 1, 2), (0, 0, 4), (0, 0, 0), (0, 0, 5)])
        (![(0, 1, 4), (1, 2, 3), (0, 1, 5), (0, 0, 7), (0, 3, 3), (0, 0, 8), (0, 1, 7), (0, 0, 0),
          (0, 1, 8), (0, 0, 1), (1, 1, 1), (0, 0, 2), (0, 1, 1), (0, 0, 3), (0, 1, 2), (0, 0, 4),
          (0, 0, 0), (0, 0, 5), (0, 1, 4), (1, 2, 4)]))
      (Fin.append
        (![(0, 1, 5), (0, 0, 7), (0, 3, 3), (0, 0, 8), (0, 1, 7), (0, 0, 0), (0, 1, 8), (0, 0, 1),
          (1, 1, 2), (0, 0, 2), (0, 1, 1), (0, 0, 3), (0, 1, 2), (0, 0, 4), (0, 0, 0), (0, 0, 5),
          (0, 1, 4), (1, 2, 5), (0, 1, 5), (0, 0, 7)])
        (Fin.append
          (![(0, 3, 3), (0, 0, 8), (0, 1, 7), (0, 0, 0), (0, 1, 8), (0, 0, 1), (1, 1, 3),
            (0, 0, 2), (0, 1, 1), (0, 0, 3)])
          (![(0, 1, 2), (0, 0, 4), (0, 0, 0), (0, 0, 5), (0, 1, 4), (1, 4, 7), (0, 1, 5),
            (0, 0, 7), (0, 3, 3), (0, 0, 8), (0, 1, 7)]))))

/-- The candidate 12 periodic example 6 tail data used to prove representability. -/
def candidate12PeriodicExample6Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample6Matrix
      candidate12PeriodicBase3
    where
  count := 2
  embeddings := candidate12PeriodicExample6Embeddings
  embeddings_checked := by decide +kernel
  period := 162
  period_pos := by decide
  prime := 3
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 22575
  rows := candidate12PeriodicExample6Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample6_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 22575 < n) : Represents candidate12PeriodicExample6Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample6Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 7 computation. -/
def candidate12PeriodicExample7Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -7], ![0, 0, 3, 4], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 7 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample7Embeddings : Fin 1 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 1, coefficient := 2941,
      change := ![![1, 0, 1, 3], ![0, 1, 1, -8], ![0, 0, 0, 34], ![0, 0, 1, -9]] }]

/-- The finite residue data for candidate 12 periodic example 7. -/
def candidate12PeriodicExample7Rows : Fin 289 → PeriodicTernaryShiftRow 1 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6),
            (0, 0, 7), (0, 0, 8), (0, 0, 9), (0, 0, 10), (0, 0, 11), (0, 0, 12), (0, 0, 13),
            (0, 0, 14), (0, 0, 15), (0, 0, 16), (0, 2, 102)])
          (![(0, 0, 18), (0, 0, 19), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24),
            (0, 0, 25), (0, 0, 26), (0, 0, 27), (0, 0, 28), (0, 0, 29), (0, 0, 30), (0, 0, 31),
            (0, 0, 32), (0, 0, 33), (0, 2, 119), (0, 0, 35)]))
        (Fin.append
          (![(0, 0, 36), (0, 0, 37), (0, 0, 38), (0, 0, 39), (0, 0, 40), (0, 0, 41), (0, 0, 42),
            (0, 0, 43), (0, 0, 44), (0, 0, 45), (0, 0, 46), (0, 0, 47), (0, 0, 48), (0, 0, 49),
            (0, 0, 50), (0, 0, 51), (0, 0, 52), (0, 0, 53)])
          (![(0, 0, 54), (0, 0, 55), (0, 0, 56), (0, 0, 57), (0, 0, 58), (0, 0, 59), (0, 0, 60),
            (0, 0, 61), (0, 0, 62), (0, 0, 63), (0, 0, 64), (0, 0, 65), (0, 0, 66), (0, 0, 67),
            (0, 3, 187), (0, 0, 69), (0, 0, 70), (0, 0, 71)])))
      (Fin.append
        (Fin.append
          (![(0, 0, 72), (0, 0, 73), (0, 0, 74), (0, 0, 75), (0, 0, 76), (0, 0, 77), (0, 0, 78),
            (0, 0, 79), (0, 0, 80), (0, 0, 81), (0, 0, 82), (0, 0, 83), (0, 0, 84), (0, 0, 85),
            (0, 0, 86), (0, 0, 87), (0, 0, 88), (0, 0, 89)])
          (![(0, 0, 90), (0, 0, 91), (0, 0, 92), (0, 0, 93), (0, 0, 94), (0, 0, 95), (0, 0, 96),
            (0, 0, 97), (0, 0, 98), (0, 0, 99), (0, 0, 100), (0, 0, 101), (0, 0, 102), (0, 0, 103),
            (0, 0, 104), (0, 0, 105), (0, 0, 106), (0, 0, 107)]))
        (Fin.append
          (![(0, 0, 108), (0, 0, 109), (0, 0, 110), (0, 0, 111), (0, 0, 112), (0, 0, 113),
            (0, 0, 114), (0, 0, 115), (0, 0, 116), (0, 0, 117), (0, 0, 118), (0, 0, 119),
            (0, 0, 120), (0, 0, 121), (0, 0, 122), (0, 0, 123), (0, 0, 124), (0, 0, 125)])
          (![(0, 0, 126), (0, 0, 127), (0, 0, 128), (0, 0, 129), (0, 0, 130), (0, 0, 131),
            (0, 0, 132), (0, 0, 133), (0, 0, 134), (0, 0, 135), (0, 1, 85), (0, 0, 137),
            (0, 0, 138), (0, 0, 139), (0, 0, 140), (0, 0, 141), (0, 0, 142), (0, 0, 143)]))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![(0, 0, 144), (0, 0, 145), (0, 0, 146), (0, 0, 147), (0, 0, 148), (0, 0, 149),
            (0, 0, 150), (0, 0, 151), (0, 0, 152), (0, 1, 102), (0, 0, 154), (0, 0, 155),
            (0, 0, 156), (0, 0, 157), (0, 0, 158), (0, 0, 159), (0, 0, 160), (0, 0, 161)])
          (![(0, 0, 162), (0, 0, 163), (0, 0, 164), (0, 0, 165), (0, 0, 166), (0, 0, 167),
            (0, 0, 168), (0, 0, 169), (0, 0, 170), (0, 0, 171), (0, 0, 172), (0, 0, 173),
            (0, 0, 174), (0, 0, 175), (0, 0, 176), (0, 0, 177), (0, 0, 178), (0, 0, 179)]))
        (Fin.append
          (![(0, 0, 180), (0, 0, 181), (0, 0, 182), (0, 0, 183), (0, 0, 184), (0, 0, 185),
            (0, 0, 186), (0, 0, 187), (0, 0, 188), (0, 0, 189), (0, 0, 190), (0, 0, 191),
            (0, 0, 192), (0, 0, 193), (0, 0, 194), (0, 0, 195), (0, 0, 196), (0, 0, 197)])
          (![(0, 0, 198), (0, 0, 199), (0, 0, 200), (0, 0, 201), (0, 0, 202), (0, 0, 203),
            (0, 0, 204), (0, 0, 205), (0, 0, 206), (0, 0, 207), (0, 0, 208), (0, 0, 209),
            (0, 0, 210), (0, 0, 211), (0, 0, 212), (0, 0, 213), (0, 0, 214), (0, 0, 215)])))
      (Fin.append
        (Fin.append
          (![(0, 0, 216), (0, 0, 217), (0, 0, 218), (0, 0, 219), (0, 0, 220), (0, 1, 170),
            (0, 0, 222), (0, 0, 223), (0, 0, 224), (0, 0, 225), (0, 0, 226), (0, 0, 227),
            (0, 0, 228), (0, 0, 229), (0, 0, 230), (0, 0, 231), (0, 0, 232), (0, 0, 233)])
          (![(0, 0, 234), (0, 0, 235), (0, 0, 236), (0, 0, 237), (0, 0, 238), (0, 0, 239),
            (0, 0, 240), (0, 0, 241), (0, 0, 242), (0, 0, 243), (0, 0, 244), (0, 0, 245),
            (0, 0, 246), (0, 0, 247), (0, 0, 248), (0, 0, 249), (0, 0, 250), (0, 0, 251)]))
        (Fin.append
          (![(0, 0, 252), (0, 0, 253), (0, 0, 254), (0, 1, 204), (0, 0, 256), (0, 0, 257),
            (0, 0, 258), (0, 0, 259), (0, 0, 260), (0, 0, 261), (0, 0, 262), (0, 0, 263),
            (0, 0, 264), (0, 0, 265), (0, 0, 266), (0, 0, 267), (0, 0, 268), (0, 0, 269)])
          (![(0, 0, 270), (0, 0, 271), (0, 3, 102), (0, 0, 273), (0, 0, 274), (0, 0, 275),
            (0, 0, 276), (0, 0, 277), (0, 0, 278), (0, 0, 279), (0, 0, 280), (0, 0, 281),
            (0, 0, 282), (0, 0, 283), (0, 0, 284), (0, 0, 285), (0, 0, 286), (0, 0, 287),
            (0, 0, 288)]))))

/-- The candidate 12 periodic example 7 tail data used to prove representability. -/
def candidate12PeriodicExample7Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample7Matrix
      candidate12PeriodicBase4
    where
  count := 1
  embeddings := candidate12PeriodicExample7Embeddings
  embeddings_checked := by decide +kernel
  period := 289
  period_pos := by decide
  prime := 17
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 26469
  rows := candidate12PeriodicExample7Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample7_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 26469 < n) : Represents candidate12PeriodicExample7Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample7Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 8 computation. -/
def candidate12PeriodicExample8Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -6], ![0, 0, 3, 2], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 8 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample8Embeddings : Fin 1 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 1, coefficient := 3045,
      change := ![![1, 2, -1, 17], ![0, 1, 0, -43], ![0, 0, 1, -4], ![0, 1, 0, -1]] }]

/-- The finite residue data for candidate 12 periodic example 8. -/
def candidate12PeriodicExample8Rows : Fin 49 → PeriodicTernaryShiftRow 1 :=
  ![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6),
    (0, 3, 42), (0, 0, 8), (0, 0, 9), (0, 0, 10), (0, 0, 11), (0, 0, 12), (0, 0, 13),
    (0, 2, 35), (0, 0, 15), (0, 0, 16), (0, 0, 17), (0, 0, 18), (0, 0, 19), (0, 0, 20),
    (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24), (0, 0, 25), (0, 0, 26), (0, 0, 27),
    (0, 1, 21), (0, 0, 29), (0, 0, 30), (0, 0, 31), (0, 0, 32), (0, 0, 33), (0, 0, 34),
    (0, 0, 35), (0, 0, 36), (0, 0, 37), (0, 0, 38), (0, 0, 39), (0, 0, 40), (0, 0, 41),
    (0, 0, 42), (0, 0, 43), (0, 0, 44), (0, 0, 45), (0, 0, 46), (0, 0, 47), (0, 0, 48)]

/-- The candidate 12 periodic example 8 tail data used to prove representability. -/
def candidate12PeriodicExample8Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample8Matrix
      candidate12PeriodicBase5
    where
  count := 1
  embeddings := candidate12PeriodicExample8Embeddings
  embeddings_checked := by decide +kernel
  period := 49
  period_pos := by decide
  prime := 7
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 27405
  rows := candidate12PeriodicExample8Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample8_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 27405 < n) : Represents candidate12PeriodicExample8Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample8Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 9 computation. -/
def candidate12PeriodicExample9Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -7], ![0, 0, 3, 2], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 9 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample9Embeddings : Fin 1 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 1, coefficient := 3077,
      change := ![![1, 0, 1, 21], ![0, 1, 1, 12], ![0, 0, 0, 34], ![0, 0, 1, 5]] }]

/-- The finite residue data for candidate 12 periodic example 9. -/
def candidate12PeriodicExample9Rows : Fin 289 → PeriodicTernaryShiftRow 1 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6),
            (0, 0, 7), (0, 0, 8), (0, 0, 9), (0, 0, 10), (0, 0, 11), (0, 0, 12), (0, 0, 13),
            (0, 0, 14), (0, 0, 15), (0, 0, 16), (0, 1, 119)])
          (![(0, 0, 18), (0, 0, 19), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24),
            (0, 0, 25), (0, 0, 26), (0, 0, 27), (0, 0, 28), (0, 0, 29), (0, 0, 30), (0, 0, 31),
            (0, 0, 32), (0, 0, 33), (0, 3, 85), (0, 0, 35)]))
        (Fin.append
          (![(0, 0, 36), (0, 0, 37), (0, 0, 38), (0, 0, 39), (0, 0, 40), (0, 0, 41), (0, 0, 42),
            (0, 0, 43), (0, 0, 44), (0, 0, 45), (0, 0, 46), (0, 0, 47), (0, 0, 48), (0, 0, 49),
            (0, 0, 50), (0, 0, 51), (0, 0, 52), (0, 0, 53)])
          (![(0, 0, 54), (0, 0, 55), (0, 0, 56), (0, 0, 57), (0, 0, 58), (0, 0, 59), (0, 0, 60),
            (0, 0, 61), (0, 0, 62), (0, 0, 63), (0, 0, 64), (0, 0, 65), (0, 0, 66), (0, 0, 67),
            (0, 1, 170), (0, 0, 69), (0, 0, 70), (0, 0, 71)])))
      (Fin.append
        (Fin.append
          (![(0, 0, 72), (0, 0, 73), (0, 0, 74), (0, 0, 75), (0, 0, 76), (0, 0, 77), (0, 0, 78),
            (0, 0, 79), (0, 0, 80), (0, 0, 81), (0, 0, 82), (0, 0, 83), (0, 0, 84), (0, 0, 85),
            (0, 0, 86), (0, 0, 87), (0, 0, 88), (0, 0, 89)])
          (![(0, 0, 90), (0, 0, 91), (0, 0, 92), (0, 0, 93), (0, 0, 94), (0, 0, 95), (0, 0, 96),
            (0, 0, 97), (0, 0, 98), (0, 0, 99), (0, 0, 100), (0, 0, 101), (0, 0, 102), (0, 0, 103),
            (0, 0, 104), (0, 0, 105), (0, 0, 106), (0, 0, 107)]))
        (Fin.append
          (![(0, 0, 108), (0, 0, 109), (0, 0, 110), (0, 0, 111), (0, 0, 112), (0, 0, 113),
            (0, 0, 114), (0, 0, 115), (0, 0, 116), (0, 0, 117), (0, 0, 118), (0, 0, 119),
            (0, 0, 120), (0, 0, 121), (0, 0, 122), (0, 0, 123), (0, 0, 124), (0, 0, 125)])
          (![(0, 0, 126), (0, 0, 127), (0, 0, 128), (0, 0, 129), (0, 0, 130), (0, 0, 131),
            (0, 0, 132), (0, 0, 133), (0, 0, 134), (0, 0, 135), (0, 1, 238), (0, 0, 137),
            (0, 0, 138), (0, 0, 139), (0, 0, 140), (0, 0, 141), (0, 0, 142), (0, 0, 143)]))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![(0, 0, 144), (0, 0, 145), (0, 0, 146), (0, 0, 147), (0, 0, 148), (0, 0, 149),
            (0, 0, 150), (0, 0, 151), (0, 0, 152), (0, 3, 204), (0, 0, 154), (0, 0, 155),
            (0, 0, 156), (0, 0, 157), (0, 0, 158), (0, 0, 159), (0, 0, 160), (0, 0, 161)])
          (![(0, 0, 162), (0, 0, 163), (0, 0, 164), (0, 0, 165), (0, 0, 166), (0, 0, 167),
            (0, 0, 168), (0, 0, 169), (0, 0, 170), (0, 0, 171), (0, 0, 172), (0, 0, 173),
            (0, 0, 174), (0, 0, 175), (0, 0, 176), (0, 0, 177), (0, 0, 178), (0, 0, 179)]))
        (Fin.append
          (![(0, 0, 180), (0, 0, 181), (0, 0, 182), (0, 0, 183), (0, 0, 184), (0, 0, 185),
            (0, 0, 186), (0, 0, 187), (0, 0, 188), (0, 0, 189), (0, 0, 190), (0, 0, 191),
            (0, 0, 192), (0, 0, 193), (0, 0, 194), (0, 0, 195), (0, 0, 196), (0, 0, 197)])
          (![(0, 0, 198), (0, 0, 199), (0, 0, 200), (0, 0, 201), (0, 0, 202), (0, 0, 203),
            (0, 0, 204), (0, 0, 205), (0, 0, 206), (0, 0, 207), (0, 0, 208), (0, 0, 209),
            (0, 0, 210), (0, 0, 211), (0, 0, 212), (0, 0, 213), (0, 0, 214), (0, 0, 215)])))
      (Fin.append
        (Fin.append
          (![(0, 0, 216), (0, 0, 217), (0, 0, 218), (0, 0, 219), (0, 0, 220), (0, 2, 51),
            (0, 0, 222), (0, 0, 223), (0, 0, 224), (0, 0, 225), (0, 0, 226), (0, 0, 227),
            (0, 0, 228), (0, 0, 229), (0, 0, 230), (0, 0, 231), (0, 0, 232), (0, 0, 233)])
          (![(0, 0, 234), (0, 0, 235), (0, 0, 236), (0, 0, 237), (0, 0, 238), (0, 0, 239),
            (0, 0, 240), (0, 0, 241), (0, 0, 242), (0, 0, 243), (0, 0, 244), (0, 0, 245),
            (0, 0, 246), (0, 0, 247), (0, 0, 248), (0, 0, 249), (0, 0, 250), (0, 0, 251)]))
        (Fin.append
          (![(0, 0, 252), (0, 0, 253), (0, 0, 254), (0, 2, 85), (0, 0, 256), (0, 0, 257),
            (0, 0, 258), (0, 0, 259), (0, 0, 260), (0, 0, 261), (0, 0, 262), (0, 0, 263),
            (0, 0, 264), (0, 0, 265), (0, 0, 266), (0, 0, 267), (0, 0, 268), (0, 0, 269)])
          (![(0, 0, 270), (0, 0, 271), (0, 1, 85), (0, 0, 273), (0, 0, 274), (0, 0, 275),
            (0, 0, 276), (0, 0, 277), (0, 0, 278), (0, 0, 279), (0, 0, 280), (0, 0, 281),
            (0, 0, 282), (0, 0, 283), (0, 0, 284), (0, 0, 285), (0, 0, 286), (0, 0, 287),
            (0, 0, 288)]))))

/-- The candidate 12 periodic example 9 tail data used to prove representability. -/
def candidate12PeriodicExample9Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample9Matrix
      candidate12PeriodicBase4
    where
  count := 1
  embeddings := candidate12PeriodicExample9Embeddings
  embeddings_checked := by decide +kernel
  period := 289
  period_pos := by decide
  prime := 17
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 27693
  rows := candidate12PeriodicExample9Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample9_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 27693 < n) : Represents candidate12PeriodicExample9Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample9Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 10 computation. -/
def candidate12PeriodicExample10Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -5], ![0, 0, 3, 5], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 10 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample10Embeddings : Fin 1 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 2, coefficient := 663,
      change := ![![0, 2, -2, 13], ![1, 0, -1, 6], ![0, 0, 1, 12], ![0, 0, -1, 5]] }]

/-- The finite residue data for candidate 12 periodic example 10. -/
def candidate12PeriodicExample10Rows : Fin 578 → PeriodicTernaryShiftRow 1 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 0, 0), (0, 1, 247), (0, 0, 1), (0, 1, 248), (0, 0, 2), (0, 1, 249), (0, 0, 3),
              (0, 1, 250), (0, 0, 4), (0, 1, 251), (0, 0, 5), (0, 1, 252), (0, 0, 6), (0, 1, 253),
              (0, 0, 7), (0, 1, 254), (0, 0, 8), (0, 3, 204)])
            (![(0, 0, 9), (0, 1, 256), (0, 0, 10), (0, 1, 257), (0, 0, 11), (0, 1, 258),
              (0, 0, 12), (0, 1, 259), (0, 0, 13), (0, 1, 260), (0, 0, 14), (0, 1, 261),
              (0, 0, 15), (0, 1, 262), (0, 0, 16), (0, 1, 263), (0, 4, 204), (0, 1, 264)]))
          (Fin.append
            (![(0, 0, 18), (0, 1, 265), (0, 0, 19), (0, 1, 266), (0, 0, 20), (0, 1, 267),
              (0, 0, 21), (0, 1, 268), (0, 0, 22), (0, 1, 269), (0, 0, 23), (0, 1, 270),
              (0, 0, 24), (0, 1, 271), (0, 0, 25), (0, 5, 119), (0, 0, 26), (0, 1, 273)])
            (![(0, 0, 27), (0, 1, 274), (0, 0, 28), (0, 1, 275), (0, 0, 29), (0, 1, 276),
              (0, 0, 30), (0, 1, 277), (0, 0, 31), (0, 1, 278), (0, 0, 32), (0, 1, 279),
              (0, 0, 33), (0, 1, 280), (0, 6, 238), (0, 1, 281), (0, 0, 35), (0, 1, 282)])))
        (Fin.append
          (Fin.append
            (![(0, 0, 36), (0, 1, 283), (0, 0, 37), (0, 1, 284), (0, 0, 38), (0, 1, 285),
              (0, 0, 39), (0, 1, 286), (0, 0, 40), (0, 1, 287), (0, 0, 41), (0, 1, 288),
              (0, 0, 42), (0, 3, 238), (0, 0, 43), (0, 1, 1), (0, 0, 44), (0, 1, 2)])
            (![(0, 0, 45), (0, 1, 3), (0, 0, 46), (0, 1, 4), (0, 0, 47), (0, 1, 5), (0, 0, 48),
              (0, 1, 6), (0, 0, 49), (0, 1, 7), (0, 0, 50), (0, 1, 8), (0, 0, 51), (0, 1, 9),
              (0, 0, 52), (0, 1, 10), (0, 0, 53), (0, 1, 11)]))
          (Fin.append
            (![(0, 0, 54), (0, 1, 12), (0, 0, 55), (0, 1, 13), (0, 0, 56), (0, 1, 14), (0, 0, 57),
              (0, 1, 15), (0, 0, 58), (0, 1, 16), (0, 0, 59), (0, 9, 85), (0, 0, 60), (0, 1, 18),
              (0, 0, 61), (0, 1, 19), (0, 0, 62), (0, 1, 20)])
            (![(0, 0, 63), (0, 1, 21), (0, 0, 64), (0, 1, 22), (0, 0, 65), (0, 1, 23), (0, 0, 66),
              (0, 1, 24), (0, 0, 67), (0, 1, 25), (0, 2, 187), (0, 1, 26), (0, 0, 69), (0, 1, 27),
              (0, 0, 70), (0, 1, 28), (0, 0, 71), (0, 1, 29)]))))
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 0, 72), (0, 1, 30), (0, 0, 73), (0, 1, 31), (0, 0, 74), (0, 1, 32), (0, 0, 75),
              (0, 1, 33), (0, 0, 76), (0, 5, 170), (0, 0, 77), (0, 1, 35), (0, 0, 78), (0, 1, 36),
              (0, 0, 79), (0, 1, 37), (0, 0, 80), (0, 1, 38)])
            (![(0, 0, 81), (0, 1, 39), (0, 0, 82), (0, 1, 40), (0, 0, 83), (0, 1, 41), (0, 0, 84),
              (0, 1, 42), (0, 0, 85), (0, 1, 43), (0, 0, 86), (0, 1, 44), (0, 0, 87), (0, 1, 45),
              (0, 0, 88), (0, 1, 46), (0, 0, 89), (0, 1, 47)]))
          (Fin.append
            (![(0, 0, 90), (0, 1, 48), (0, 0, 91), (0, 1, 49), (0, 0, 92), (0, 1, 50), (0, 0, 93),
              (0, 1, 51), (0, 0, 94), (0, 1, 52), (0, 0, 95), (0, 1, 53), (0, 0, 96), (0, 1, 54),
              (0, 0, 97), (0, 1, 55), (0, 0, 98), (0, 1, 56)])
            (![(0, 0, 99), (0, 1, 57), (0, 0, 100), (0, 1, 58), (0, 0, 101), (0, 1, 59),
              (0, 0, 102), (0, 1, 60), (0, 0, 103), (0, 1, 61), (0, 0, 104), (0, 1, 62),
              (0, 0, 105), (0, 1, 63), (0, 0, 106), (0, 1, 64), (0, 0, 107), (0, 1, 65)])))
        (Fin.append
          (Fin.append
            (![(0, 0, 108), (0, 1, 66), (0, 0, 109), (0, 1, 67), (0, 0, 110), (0, 5, 204),
              (0, 0, 111), (0, 1, 69), (0, 0, 112), (0, 1, 70), (0, 0, 113), (0, 1, 71),
              (0, 0, 114), (0, 1, 72), (0, 0, 115), (0, 1, 73), (0, 0, 116), (0, 1, 74)])
            (![(0, 0, 117), (0, 1, 75), (0, 0, 118), (0, 1, 76), (0, 0, 119), (0, 1, 77),
              (0, 0, 120), (0, 1, 78), (0, 0, 121), (0, 1, 79), (0, 0, 122), (0, 1, 80),
              (0, 0, 123), (0, 1, 81), (0, 0, 124), (0, 1, 82), (0, 0, 125), (0, 1, 83)]))
          (Fin.append
            (![(0, 0, 126), (0, 1, 84), (0, 0, 127), (0, 1, 85), (0, 0, 128), (0, 1, 86),
              (0, 0, 129), (0, 1, 87), (0, 0, 130), (0, 1, 88), (0, 0, 131), (0, 1, 89),
              (0, 0, 132), (0, 1, 90), (0, 0, 133), (0, 1, 91), (0, 0, 134), (0, 1, 92)])
            (![(0, 0, 135), (0, 1, 93), (0, 6, 51), (0, 1, 94), (0, 0, 137), (0, 1, 95),
              (0, 0, 138), (0, 1, 96), (0, 0, 139), (0, 1, 97), (0, 0, 140), (0, 1, 98),
              (0, 0, 141), (0, 1, 99), (0, 0, 142), (0, 1, 100), (0, 0, 143), (0, 1, 101),
              (0, 0, 144)])))))
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 0, 0), (0, 0, 145), (0, 1, 103), (0, 0, 146), (0, 1, 104), (0, 0, 147),
              (0, 1, 105), (0, 0, 148), (0, 1, 106), (0, 0, 149), (0, 1, 107), (0, 0, 150),
              (0, 1, 108), (0, 0, 151), (0, 1, 109), (0, 0, 152), (0, 1, 110), (0, 4, 51)])
            (![(0, 1, 111), (0, 0, 154), (0, 1, 112), (0, 0, 155), (0, 1, 113), (0, 0, 156),
              (0, 1, 114), (0, 0, 157), (0, 1, 115), (0, 0, 158), (0, 1, 116), (0, 0, 159),
              (0, 1, 117), (0, 0, 160), (0, 1, 118), (0, 0, 161), (0, 1, 119), (0, 0, 162)]))
          (Fin.append
            (![(0, 1, 120), (0, 0, 163), (0, 1, 121), (0, 0, 164), (0, 1, 122), (0, 0, 165),
              (0, 1, 123), (0, 0, 166), (0, 1, 124), (0, 0, 167), (0, 1, 125), (0, 0, 168),
              (0, 1, 126), (0, 0, 169), (0, 1, 127), (0, 0, 170), (0, 1, 128), (0, 0, 171)])
            (![(0, 1, 129), (0, 0, 172), (0, 1, 130), (0, 0, 173), (0, 1, 131), (0, 0, 174),
              (0, 1, 132), (0, 0, 175), (0, 1, 133), (0, 0, 176), (0, 1, 134), (0, 0, 177),
              (0, 1, 135), (0, 0, 178), (0, 3, 85), (0, 0, 179), (0, 1, 137), (0, 0, 180)])))
        (Fin.append
          (Fin.append
            (![(0, 1, 138), (0, 0, 181), (0, 1, 139), (0, 0, 182), (0, 1, 140), (0, 0, 183),
              (0, 1, 141), (0, 0, 184), (0, 1, 142), (0, 0, 185), (0, 1, 143), (0, 0, 186),
              (0, 1, 144), (0, 0, 187), (0, 1, 145), (0, 0, 188), (0, 1, 146), (0, 0, 189)])
            (![(0, 1, 147), (0, 0, 190), (0, 1, 148), (0, 0, 191), (0, 1, 149), (0, 0, 192),
              (0, 1, 150), (0, 0, 193), (0, 1, 151), (0, 0, 194), (0, 1, 152), (0, 0, 195),
              (0, 3, 102), (0, 0, 196), (0, 1, 154), (0, 0, 197), (0, 1, 155), (0, 0, 198)]))
          (Fin.append
            (![(0, 1, 156), (0, 0, 199), (0, 1, 157), (0, 0, 200), (0, 1, 158), (0, 0, 201),
              (0, 1, 159), (0, 0, 202), (0, 1, 160), (0, 0, 203), (0, 1, 161), (0, 0, 204),
              (0, 1, 162), (0, 0, 205), (0, 1, 163), (0, 0, 206), (0, 1, 164), (0, 0, 207)])
            (![(0, 1, 165), (0, 0, 208), (0, 1, 166), (0, 0, 209), (0, 1, 167), (0, 0, 210),
              (0, 1, 168), (0, 0, 211), (0, 1, 169), (0, 0, 212), (0, 1, 170), (0, 0, 213),
              (0, 1, 171), (0, 0, 214), (0, 1, 172), (0, 0, 215), (0, 1, 173), (0, 0, 216)]))))
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 1, 174), (0, 0, 217), (0, 1, 175), (0, 0, 218), (0, 1, 176), (0, 0, 219),
              (0, 1, 177), (0, 0, 220), (0, 1, 178), (0, 2, 51), (0, 1, 179), (0, 0, 222),
              (0, 1, 180), (0, 0, 223), (0, 1, 181), (0, 0, 224), (0, 1, 182), (0, 0, 225)])
            (![(0, 1, 183), (0, 0, 226), (0, 1, 184), (0, 0, 227), (0, 1, 185), (0, 0, 228),
              (0, 1, 186), (0, 0, 229), (0, 1, 187), (0, 0, 230), (0, 1, 188), (0, 0, 231),
              (0, 1, 189), (0, 0, 232), (0, 1, 190), (0, 0, 233), (0, 1, 191), (0, 0, 234)]))
          (Fin.append
            (![(0, 1, 192), (0, 0, 235), (0, 1, 193), (0, 0, 236), (0, 1, 194), (0, 0, 237),
              (0, 1, 195), (0, 0, 238), (0, 1, 196), (0, 0, 239), (0, 1, 197), (0, 0, 240),
              (0, 1, 198), (0, 0, 241), (0, 1, 199), (0, 0, 242), (0, 1, 200), (0, 0, 243)])
            (![(0, 1, 201), (0, 0, 244), (0, 1, 202), (0, 0, 245), (0, 1, 203), (0, 0, 246),
              (0, 1, 204), (0, 0, 247), (0, 1, 205), (0, 0, 248), (0, 1, 206), (0, 0, 249),
              (0, 1, 207), (0, 0, 250), (0, 1, 208), (0, 0, 251), (0, 1, 209), (0, 0, 252)])))
        (Fin.append
          (Fin.append
            (![(0, 1, 210), (0, 0, 253), (0, 1, 211), (0, 0, 254), (0, 1, 212), (0, 2, 85),
              (0, 1, 213), (0, 0, 256), (0, 1, 214), (0, 0, 257), (0, 1, 215), (0, 0, 258),
              (0, 1, 216), (0, 0, 259), (0, 1, 217), (0, 0, 260), (0, 1, 218), (0, 0, 261)])
            (![(0, 1, 219), (0, 0, 262), (0, 1, 220), (0, 0, 263), (0, 3, 170), (0, 0, 264),
              (0, 1, 222), (0, 0, 265), (0, 1, 223), (0, 0, 266), (0, 1, 224), (0, 0, 267),
              (0, 1, 225), (0, 0, 268), (0, 1, 226), (0, 0, 269), (0, 1, 227), (0, 0, 270)]))
          (Fin.append
            (![(0, 1, 228), (0, 0, 271), (0, 1, 229), (0, 2, 102), (0, 1, 230), (0, 0, 273),
              (0, 1, 231), (0, 0, 274), (0, 1, 232), (0, 0, 275), (0, 1, 233), (0, 0, 276),
              (0, 1, 234), (0, 0, 277), (0, 1, 235), (0, 0, 278), (0, 1, 236), (0, 0, 279)])
            (![(0, 1, 237), (0, 0, 280), (0, 1, 238), (0, 0, 281), (0, 1, 239), (0, 0, 282),
              (0, 1, 240), (0, 0, 283), (0, 1, 241), (0, 0, 284), (0, 1, 242), (0, 0, 285),
              (0, 1, 243), (0, 0, 286), (0, 1, 244), (0, 0, 287), (0, 1, 245), (0, 0, 288),
              (0, 1, 246)])))))

/-- The candidate 12 periodic example 10 tail data used to prove representability. -/
def candidate12PeriodicExample10Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample10Matrix
      candidate12PeriodicBase4
    where
  count := 1
  embeddings := candidate12PeriodicExample10Embeddings
  embeddings_checked := by decide +kernel
  period := 578
  period_pos := by decide
  prime := 17
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 53703
  rows := candidate12PeriodicExample10Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample10_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 53703 < n) : Represents candidate12PeriodicExample10Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample10Tail.represents_squarefree_tail hs hb

/-- The integral matrix for the candidate 12 periodic example 11 computation. -/
def candidate12PeriodicExample11Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -3], ![0, 2, -1, -6], ![0, 0, 3, 1], ![0, 0, 0, 10]]

/-- The candidate 12 periodic example 11 embeddings data used in the quadratic-form certificates.
-/
def candidate12PeriodicExample11Embeddings : Fin 1 → PeriodicTernaryEmbeddingData 4 :=
  ![{ scale := 2, coefficient := 765,
      change := ![![0, 2, 0, 9], ![1, 0, 1, 5], ![0, 0, 0, 17], ![0, 0, 1, 2]] }]

/-- The finite residue data for candidate 12 periodic example 11. -/
def candidate12PeriodicExample11Rows : Fin 578 → PeriodicTernaryShiftRow 1 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 0, 0), (0, 1, 196), (0, 0, 1), (0, 1, 197), (0, 0, 2), (0, 1, 198), (0, 0, 3),
              (0, 1, 199), (0, 0, 4), (0, 1, 200), (0, 0, 5), (0, 1, 201), (0, 0, 6), (0, 1, 202),
              (0, 0, 7), (0, 1, 203), (0, 0, 8), (0, 1, 204)])
            (![(0, 0, 9), (0, 1, 205), (0, 0, 10), (0, 1, 206), (0, 0, 11), (0, 1, 207),
              (0, 0, 12), (0, 1, 208), (0, 0, 13), (0, 1, 209), (0, 0, 14), (0, 1, 210),
              (0, 0, 15), (0, 1, 211), (0, 0, 16), (0, 1, 212), (0, 6, 119), (0, 1, 213)]))
          (Fin.append
            (![(0, 0, 18), (0, 1, 214), (0, 0, 19), (0, 1, 215), (0, 0, 20), (0, 1, 216),
              (0, 0, 21), (0, 1, 217), (0, 0, 22), (0, 1, 218), (0, 0, 23), (0, 1, 219),
              (0, 0, 24), (0, 1, 220), (0, 0, 25), (0, 3, 51), (0, 0, 26), (0, 1, 222)])
            (![(0, 0, 27), (0, 1, 223), (0, 0, 28), (0, 1, 224), (0, 0, 29), (0, 1, 225),
              (0, 0, 30), (0, 1, 226), (0, 0, 31), (0, 1, 227), (0, 0, 32), (0, 1, 228),
              (0, 0, 33), (0, 1, 229), (0, 2, 238), (0, 1, 230), (0, 0, 35), (0, 1, 231)])))
        (Fin.append
          (Fin.append
            (![(0, 0, 36), (0, 1, 232), (0, 0, 37), (0, 1, 233), (0, 0, 38), (0, 1, 234),
              (0, 0, 39), (0, 1, 235), (0, 0, 40), (0, 1, 236), (0, 0, 41), (0, 1, 237),
              (0, 0, 42), (0, 1, 238), (0, 0, 43), (0, 1, 239), (0, 0, 44), (0, 1, 240)])
            (![(0, 0, 45), (0, 1, 241), (0, 0, 46), (0, 1, 242), (0, 0, 47), (0, 1, 243),
              (0, 0, 48), (0, 1, 244), (0, 0, 49), (0, 1, 245), (0, 0, 50), (0, 1, 246),
              (0, 0, 51), (0, 1, 247), (0, 0, 52), (0, 1, 248), (0, 0, 53), (0, 1, 249)]))
          (Fin.append
            (![(0, 0, 54), (0, 1, 250), (0, 0, 55), (0, 1, 251), (0, 0, 56), (0, 1, 252),
              (0, 0, 57), (0, 1, 253), (0, 0, 58), (0, 1, 254), (0, 0, 59), (0, 3, 85), (0, 0, 60),
              (0, 1, 256), (0, 0, 61), (0, 1, 257), (0, 0, 62), (0, 1, 258)])
            (![(0, 0, 63), (0, 1, 259), (0, 0, 64), (0, 1, 260), (0, 0, 65), (0, 1, 261),
              (0, 0, 66), (0, 1, 262), (0, 0, 67), (0, 1, 263), (0, 6, 170), (0, 1, 264),
              (0, 0, 69), (0, 1, 265), (0, 0, 70), (0, 1, 266), (0, 0, 71), (0, 1, 267)]))))
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 0, 72), (0, 1, 268), (0, 0, 73), (0, 1, 269), (0, 0, 74), (0, 1, 270),
              (0, 0, 75), (0, 1, 271), (0, 0, 76), (0, 3, 102), (0, 0, 77), (0, 1, 273),
              (0, 0, 78), (0, 1, 274), (0, 0, 79), (0, 1, 275), (0, 0, 80), (0, 1, 276)])
            (![(0, 0, 81), (0, 1, 277), (0, 0, 82), (0, 1, 278), (0, 0, 83), (0, 1, 279),
              (0, 0, 84), (0, 1, 280), (0, 0, 85), (0, 1, 281), (0, 0, 86), (0, 1, 282),
              (0, 0, 87), (0, 1, 283), (0, 0, 88), (0, 1, 284), (0, 0, 89), (0, 1, 285)]))
          (Fin.append
            (![(0, 0, 90), (0, 1, 286), (0, 0, 91), (0, 1, 287), (0, 0, 92), (0, 1, 288),
              (0, 0, 93), (0, 3, 119), (0, 0, 94), (0, 1, 1), (0, 0, 95), (0, 1, 2), (0, 0, 96),
              (0, 1, 3), (0, 0, 97), (0, 1, 4), (0, 0, 98), (0, 1, 5)])
            (![(0, 0, 99), (0, 1, 6), (0, 0, 100), (0, 1, 7), (0, 0, 101), (0, 1, 8), (0, 0, 102),
              (0, 1, 9), (0, 0, 103), (0, 1, 10), (0, 0, 104), (0, 1, 11), (0, 0, 105), (0, 1, 12),
              (0, 0, 106), (0, 1, 13), (0, 0, 107), (0, 1, 14)])))
        (Fin.append
          (Fin.append
            (![(0, 0, 108), (0, 1, 15), (0, 0, 109), (0, 1, 16), (0, 0, 110), (0, 5, 85),
              (0, 0, 111), (0, 1, 18), (0, 0, 112), (0, 1, 19), (0, 0, 113), (0, 1, 20),
              (0, 0, 114), (0, 1, 21), (0, 0, 115), (0, 1, 22), (0, 0, 116), (0, 1, 23)])
            (![(0, 0, 117), (0, 1, 24), (0, 0, 118), (0, 1, 25), (0, 0, 119), (0, 1, 26),
              (0, 0, 120), (0, 1, 27), (0, 0, 121), (0, 1, 28), (0, 0, 122), (0, 1, 29),
              (0, 0, 123), (0, 1, 30), (0, 0, 124), (0, 1, 31), (0, 0, 125), (0, 1, 32)]))
          (Fin.append
            (![(0, 0, 126), (0, 1, 33), (0, 0, 127), (0, 5, 102), (0, 0, 128), (0, 1, 35),
              (0, 0, 129), (0, 1, 36), (0, 0, 130), (0, 1, 37), (0, 0, 131), (0, 1, 38),
              (0, 0, 132), (0, 1, 39), (0, 0, 133), (0, 1, 40), (0, 0, 134), (0, 1, 41)])
            (![(0, 0, 135), (0, 1, 42), (0, 2, 51), (0, 1, 43), (0, 0, 137), (0, 1, 44),
              (0, 0, 138), (0, 1, 45), (0, 0, 139), (0, 1, 46), (0, 0, 140), (0, 1, 47),
              (0, 0, 141), (0, 1, 48), (0, 0, 142), (0, 1, 49), (0, 0, 143), (0, 1, 50),
              (0, 0, 144)])))))
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 0, 0), (0, 0, 145), (0, 1, 52), (0, 0, 146), (0, 1, 53), (0, 0, 147),
              (0, 1, 54), (0, 0, 148), (0, 1, 55), (0, 0, 149), (0, 1, 56), (0, 0, 150),
              (0, 1, 57), (0, 0, 151), (0, 1, 58), (0, 0, 152), (0, 1, 59), (0, 4, 102)])
            (![(0, 1, 60), (0, 0, 154), (0, 1, 61), (0, 0, 155), (0, 1, 62), (0, 0, 156),
              (0, 1, 63), (0, 0, 157), (0, 1, 64), (0, 0, 158), (0, 1, 65), (0, 0, 159),
              (0, 1, 66), (0, 0, 160), (0, 1, 67), (0, 0, 161), (0, 3, 187), (0, 0, 162)]))
          (Fin.append
            (![(0, 1, 69), (0, 0, 163), (0, 1, 70), (0, 0, 164), (0, 1, 71), (0, 0, 165),
              (0, 1, 72), (0, 0, 166), (0, 1, 73), (0, 0, 167), (0, 1, 74), (0, 0, 168),
              (0, 1, 75), (0, 0, 169), (0, 1, 76), (0, 0, 170), (0, 1, 77), (0, 0, 171)])
            (![(0, 1, 78), (0, 0, 172), (0, 1, 79), (0, 0, 173), (0, 1, 80), (0, 0, 174),
              (0, 1, 81), (0, 0, 175), (0, 1, 82), (0, 0, 176), (0, 1, 83), (0, 0, 177),
              (0, 1, 84), (0, 0, 178), (0, 1, 85), (0, 0, 179), (0, 1, 86), (0, 0, 180)])))
        (Fin.append
          (Fin.append
            (![(0, 1, 87), (0, 0, 181), (0, 1, 88), (0, 0, 182), (0, 1, 89), (0, 0, 183),
              (0, 1, 90), (0, 0, 184), (0, 1, 91), (0, 0, 185), (0, 1, 92), (0, 0, 186),
              (0, 1, 93), (0, 0, 187), (0, 1, 94), (0, 0, 188), (0, 1, 95), (0, 0, 189)])
            (![(0, 1, 96), (0, 0, 190), (0, 1, 97), (0, 0, 191), (0, 1, 98), (0, 0, 192),
              (0, 1, 99), (0, 0, 193), (0, 1, 100), (0, 0, 194), (0, 1, 101), (0, 0, 195),
              (0, 1, 102), (0, 0, 196), (0, 1, 103), (0, 0, 197), (0, 1, 104), (0, 0, 198)]))
          (Fin.append
            (![(0, 1, 105), (0, 0, 199), (0, 1, 106), (0, 0, 200), (0, 1, 107), (0, 0, 201),
              (0, 1, 108), (0, 0, 202), (0, 1, 109), (0, 0, 203), (0, 1, 110), (0, 0, 204),
              (0, 1, 111), (0, 0, 205), (0, 1, 112), (0, 0, 206), (0, 1, 113), (0, 0, 207)])
            (![(0, 1, 114), (0, 0, 208), (0, 1, 115), (0, 0, 209), (0, 1, 116), (0, 0, 210),
              (0, 1, 117), (0, 0, 211), (0, 1, 118), (0, 0, 212), (0, 1, 119), (0, 0, 213),
              (0, 1, 120), (0, 0, 214), (0, 1, 121), (0, 0, 215), (0, 1, 122), (0, 0, 216)]))))
      (Fin.append
        (Fin.append
          (Fin.append
            (![(0, 1, 123), (0, 0, 217), (0, 1, 124), (0, 0, 218), (0, 1, 125), (0, 0, 219),
              (0, 1, 126), (0, 0, 220), (0, 1, 127), (0, 4, 170), (0, 1, 128), (0, 0, 222),
              (0, 1, 129), (0, 0, 223), (0, 1, 130), (0, 0, 224), (0, 1, 131), (0, 0, 225)])
            (![(0, 1, 132), (0, 0, 226), (0, 1, 133), (0, 0, 227), (0, 1, 134), (0, 0, 228),
              (0, 1, 135), (0, 0, 229), (0, 5, 204), (0, 0, 230), (0, 1, 137), (0, 0, 231),
              (0, 1, 138), (0, 0, 232), (0, 1, 139), (0, 0, 233), (0, 1, 140), (0, 0, 234)]))
          (Fin.append
            (![(0, 1, 141), (0, 0, 235), (0, 1, 142), (0, 0, 236), (0, 1, 143), (0, 0, 237),
              (0, 1, 144), (0, 0, 238), (0, 1, 145), (0, 0, 239), (0, 1, 146), (0, 0, 240),
              (0, 1, 147), (0, 0, 241), (0, 1, 148), (0, 0, 242), (0, 1, 149), (0, 0, 243)])
            (![(0, 1, 150), (0, 0, 244), (0, 1, 151), (0, 0, 245), (0, 1, 152), (0, 0, 246),
              (0, 9, 187), (0, 0, 247), (0, 1, 154), (0, 0, 248), (0, 1, 155), (0, 0, 249),
              (0, 1, 156), (0, 0, 250), (0, 1, 157), (0, 0, 251), (0, 1, 158), (0, 0, 252)])))
        (Fin.append
          (Fin.append
            (![(0, 1, 159), (0, 0, 253), (0, 1, 160), (0, 0, 254), (0, 1, 161), (0, 2, 170),
              (0, 1, 162), (0, 0, 256), (0, 1, 163), (0, 0, 257), (0, 1, 164), (0, 0, 258),
              (0, 1, 165), (0, 0, 259), (0, 1, 166), (0, 0, 260), (0, 1, 167), (0, 0, 261)])
            (![(0, 1, 168), (0, 0, 262), (0, 1, 169), (0, 0, 263), (0, 1, 170), (0, 0, 264),
              (0, 1, 171), (0, 0, 265), (0, 1, 172), (0, 0, 266), (0, 1, 173), (0, 0, 267),
              (0, 1, 174), (0, 0, 268), (0, 1, 175), (0, 0, 269), (0, 1, 176), (0, 0, 270)]))
          (Fin.append
            (![(0, 1, 177), (0, 0, 271), (0, 1, 178), (0, 2, 187), (0, 1, 179), (0, 0, 273),
              (0, 1, 180), (0, 0, 274), (0, 1, 181), (0, 0, 275), (0, 1, 182), (0, 0, 276),
              (0, 1, 183), (0, 0, 277), (0, 1, 184), (0, 0, 278), (0, 1, 185), (0, 0, 279)])
            (![(0, 1, 186), (0, 0, 280), (0, 1, 187), (0, 0, 281), (0, 1, 188), (0, 0, 282),
              (0, 1, 189), (0, 0, 283), (0, 1, 190), (0, 0, 284), (0, 1, 191), (0, 0, 285),
              (0, 1, 192), (0, 0, 286), (0, 1, 193), (0, 0, 287), (0, 1, 194), (0, 0, 288),
              (0, 1, 195)])))))

/-- The candidate 12 periodic example 11 tail data used to prove representability. -/
def candidate12PeriodicExample11Tail :
    FinitePeriodicTernaryTailCertificate candidate12PeriodicExample11Matrix
      candidate12PeriodicBase4
    where
  count := 1
  embeddings := candidate12PeriodicExample11Embeddings
  embeddings_checked := by decide +kernel
  period := 578
  period_pos := by decide
  prime := 17
  prime_prime := by decide
  prime_square_dvd := by decide
  bound := 61965
  rows := candidate12PeriodicExample11Rows
  rows_checked := by decide +kernel

theorem candidate12PeriodicExample11_squarefree_tail {n : ℕ} (hs : Squarefree n)
    (hb : 61965 < n) : Represents candidate12PeriodicExample11Matrix.toQuadraticForm' n :=
  candidate12PeriodicExample11Tail.represents_squarefree_tail hs hb

end Freely290
