/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices

/-! Read and verify orbit routes stored in the flag coefficient table. -/

/- Each field holds the representative index of one route. The original
route witnesses remain the source of the gluing proofs. -/
@[expose] public section
namespace EN.Certificate.PackedOrbits
open VerifiedFlagAction

/-- Read the selected sixteen-bit representative number from a packed word. -/
def field (word j : ℕ) : ℕ := (word >>> (16 * j)) % 65536

/-- Check that successive packed fields match the stored route representatives. -/
def check {k : ℕ} (word : ℕ) : ℕ → List (Route k) → Bool
  | _, [] => true
  | j, r :: rs => (field word j == r.representative) && check word (j+1) rs

theorem check_spec {k : ℕ} (word j : ℕ) (rs : List (Route k))
    (h : check word j rs = true) (t : ℕ) (ht : t < rs.length) :
    field word (j+t) = (rs[t]?.getD default).representative := by
  induction rs generalizing j t with
  | nil => simp at ht
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    cases t with
    | zero => simpa using h.1
    | succ t =>
      have e : j + t.succ = j + 1 + t := by omega
      rw [List.getElem?_cons_succ, e]
      exact ih (j+1) h.2 t (by simpa using ht)

/-- Check the size of the array and all the recorded Boolean data it contains. -/
def valid {k : ℕ} (word width : ℕ) (row : Array (Route k)) : Bool :=
  (row.size == width) && check word 0 row.toList

theorem read_eq {k : ℕ} {word width : ℕ} {row : Array (Route k)}
    (h : valid word width row = true) (t : ℕ) (ht : t < width) :
    field word t = (row[t]?.getD default).representative := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  simpa using check_spec word 0 row.toList h.2 t (by simpa [h.1] using ht)

end EN.Certificate.PackedOrbits

namespace EN.Certificate.VerifiedFlagAction

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val]'(i.isLt))).isSome}

/-- The closed coefficient calculations read only the keys. Removing the other
    fields here avoids reconstructing the gluing witnesses at every use. -/
def pageKeys (pages : ℕ → List (List PatternKey)) (count : ℕ)
    (fallback : List PatternKey) (i : ℕ) : List PatternKey :=
  if i / 32 < count then ((pages (i / 32))[i % 32]?).getD fallback else fallback

/-- Check the complete ordered list of pages, including repetitions. No
    condition on the queried index or on the last page length is needed. -/
theorem pageKeys_eq {n count : ℕ}
    (pages : Array (RepresentativePage block root present))
    (fallback : Representative block root present)
    (table : ℕ → List (List PatternKey))
    (ht : (List.range count).map table =
      pages.toList.map (fun p => p.representatives.toList.map (fun r => r.keys)))
    (i : ℕ) :
    pageKeys table count fallback.keys i =
      (pagedRepresentative 32 pages fallback (⟨i, []⟩ : Route n)).keys := by
  have h := congrArg (fun xs => xs[i / 32]?) ht
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold pageKeys pagedRepresentative
  dsimp only
  by_cases hi : i / 32 < count
  · rw [List.getElem?_range hi] at h
    rw [ite_eq_left hi]
    cases hp : pages[i / 32]? with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      rw [h, List.getElem?_map, Array.getElem?_toList]
      simp only [Option.getD_some]
      cases p.representatives[i % 32]? <;> rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    rw [ite_eq_right hi]
    cases hp : pages[i / 32]? with
    | none => simp
    | some p => simp [hp] at h

end EN.Certificate.VerifiedFlagAction
