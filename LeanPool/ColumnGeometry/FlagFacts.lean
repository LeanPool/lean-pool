/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.FlagCap

/-!
# Column labels of the specified generator

Packing the eight bits distinguishes the labels outside the four extra copies.
The sum of any three distinct doubled labels does not occur as a column.
-/

@[expose] public section

namespace Flag48
open LeanPool.ColumnGeometry LeanPool.ColumnGeometry.Sharp Finset Module

noncomputable section

open scoped Classical in
/-- The second position of each repeated pair. -/
def copies : Finset Position := {1, 3, 5, 7}

open scoped Classical in
/-- The eight bits of a column interpreted with the first bit least significant. -/
def packed (v : Fin 8 → K) : ℕ :=
  (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
  16 * (v 4).val + 32 * (v 5).val + 64 * (v 6).val + 128 * (v 7).val

open scoped Classical in
/-- First position of a label, or 48 when the label does not occur. -/
def idOf : ℕ → ℕ
  | 3 => 0
  | 2 => 2
  | 1 => 4
  | 7 => 6
  | 11 => 8
  | 19 => 9
  | 24 => 10
  | 35 => 11
  | 42 => 12
  | 52 => 13
  | 58 => 14
  | 62 => 15
  | 67 => 16
  | 72 => 17
  | 84 => 18
  | 91 => 19
  | 94 => 20
  | 100 => 21
  | 111 => 22
  | 108 => 23
  | 114 => 24
  | 113 => 25
  | 122 => 26
  | 125 => 27
  | 139 => 28
  | 151 => 29
  | 155 => 30
  | 165 => 31
  | 171 => 32
  | 177 => 33
  | 189 => 34
  | 188 => 35
  | 198 => 36
  | 201 => 37
  | 213 => 38
  | 218 => 39
  | 221 => 40
  | 227 => 41
  | 233 => 42
  | 238 => 43
  | 241 => 44
  | 246 => 45
  | 248 => 46
  | 255 => 47
  | _ => 48

open scoped Classical in
lemma back : ∀ i : Position, idOf (packed (fun r => rows r i)) +
    (if i ∈ copies then 1 else 0) = i.val := by decide +kernel

open scoped Classical in
lemma separation :
    ∀ i j : Position, (i ∈ copies ↔ j ∈ copies) →
    (∀ r, rows r i = rows r j) → i = j := by
  intro i j s e
  apply Fin.ext
  rw [← back i, ← back j, funext e]
  simp only [s]

open scoped Classical in
/-- Convert a repeated-pair index into its second position. -/
def odd (a : Fin 4) : Position := ⟨2 * a.val + 1, by omega⟩

open scoped Classical in
/-- Sum in one row of the four doubled labels, taken once each. -/
def xorAll (r : Fin 8) : K := rows r 1 + rows r 3 + rows r 5 + rows r 7

open scoped Classical in
lemma missing : ∀ a ∈ copies, ∀ b ∈ copies, ∀ c ∈ copies, a ≠ b → a ≠ c → b ≠ c →
    ∀ j, ∃ i, rows i a + rows i b + rows i c ≠ rows i j := by
  have unique : ∀ d : Fin 4, ∀ j, ∃ i, xorAll i + rows i (odd d) ≠ rows i j := by decide +kernel
  have rest : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ d : Fin 4, ∀ i, rows i (odd a) + rows i (odd b) + rows i (odd c) =
        xorAll i + rows i (odd d) := by decide +kernel
  have lift : ∀ i ∈ copies, ∃ t, odd t = i := by decide +kernel
  intro a ha b hb c hc ab ac bc j
  obtain ⟨u, rfl⟩ := lift _ ha
  obtain ⟨v, rfl⟩ := lift _ hb
  obtain ⟨w, rfl⟩ := lift _ hc
  obtain ⟨d, h⟩ := rest u v w (fun e => ab (congrArg odd e)) (fun e => ac (congrArg odd e))
    (fun e => bc (congrArg odd e))
  obtain ⟨i, t⟩ := unique d j
  exact ⟨i, by rw [h]; exact t⟩

end

end Flag48
