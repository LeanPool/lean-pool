/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Split
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Basic
import Mathlib.Tactic

/-!
# Intersections and tail exchange for finite paths

Paths with neighboring starts and reversed endpoint order must intersect on a common level.
Exchanging their tails preserves their combined weight and proves the path comparison behind
Lemma 2.1 of *Geodesics with a common direction in the planar corner growth model*.
-/

public section

open LPPDifferentiability
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem path_fst_step_bounds {u : Lattice} {d : ℕ × ℕ}
    (p : LPPDifferentiability.Path u d) (i : Fin (d.1 + d.2)) :
    (p.vertex i.castSucc).1 ≤ (p.vertex i.succ).1 ∧
      (p.vertex i.succ).1 ≤ (p.vertex i.castSucc).1 + 1 := by
  rcases p.step i with h | h <;> simp only [h, Prod.fst_add] <;> omega

/--
Paths with neighboring horizontal starts and reversed endpoint order meet: compare their first
coordinates on common levels (Lemma 2.1(a)).
-/
theorem paths_meet_of_east_start_and_endpoint_order
    {x : Lattice} {d e : ℕ × ℕ}
    (p : LPPDifferentiability.Path x d)
    (q : LPPDifferentiability.Path (x + e₁) e)
    (hLength : 0 < d.1 + d.2)
    (hEnd : (q.vertex (Fin.last (e.1 + e.2))).1 ≤
        (p.vertex (Fin.last (d.1 + d.2))).1 ∧
      (p.vertex (Fin.last (d.1 + d.2))).2 ≤
        (q.vertex (Fin.last (e.1 + e.2))).2) :
    ∃ i j, p.vertex i = q.vertex j := by
  by_contra! hAvoid
  -- At a common level, equality of first coordinates is a meeting.
  have hNe (k : ℕ) (hp : k + 1 ≤ d.1 + d.2) (hq : k ≤ e.1 + e.2) :
      (p.vertex ⟨k + 1, by omega⟩).1 ≠ (q.vertex ⟨k, by omega⟩).1 := by
    intro hFst
    apply hAvoid ⟨k + 1, by omega⟩ ⟨k, by omega⟩
    apply Prod.ext hFst
    have hpLevel := p.level ⟨k + 1, by omega⟩
    have hqLevel := q.level ⟨k, by omega⟩
    simp only [Nat.cast_add, Nat.cast_one, latticeEast,
      Prod.fst_add, Prod.snd_add] at hpLevel hqLevel
    omega
  -- Without a meeting, the left path stays strictly left at every common level.
  have hLeft : ∀ k : ℕ, ∀ hp : k + 1 ≤ d.1 + d.2, ∀ hq : k ≤ e.1 + e.2,
      (p.vertex ⟨k + 1, by omega⟩).1 < (q.vertex ⟨k, by omega⟩).1 := by
    intro k
    induction k with
    | zero =>
        intro hp hq
        have hBound := (path_fst_step_bounds p ⟨0, hLength⟩).2
        change (p.vertex ⟨1, by omega⟩).1 ≤ (p.vertex 0).1 + 1 at hBound
        rw [p.start] at hBound
        have hNotEqual := hNe 0 hp hq
        change (p.vertex ⟨1, by omega⟩).1 < (q.vertex 0).1
        change (p.vertex ⟨1, by omega⟩).1 ≠ (q.vertex 0).1 at hNotEqual
        rw [q.start] at hNotEqual ⊢
        simp only [latticeEast, Prod.fst_add] at hNotEqual ⊢
        omega
    | succ k ih =>
        intro hp hq
        let i : Fin (d.1 + d.2) := ⟨k + 1, by omega⟩
        let j : Fin (e.1 + e.2) := ⟨k, by omega⟩
        have hPrevious : (p.vertex i.castSucc).1 < (q.vertex j.castSucc).1 :=
          ih (by omega) (by omega)
        have hNotEqual : (p.vertex i.succ).1 ≠ (q.vertex j.succ).1 :=
          hNe (k + 1) hp hq
        have hpBound := (path_fst_step_bounds p i).2
        have hqBound := (path_fst_step_bounds q j).1
        change (p.vertex i.succ).1 < (q.vertex j.succ).1
        omega
  -- At the lower terminal level the endpoint order forces the opposite inequality.
  by_cases hLower : d.1 + d.2 ≤ e.1 + e.2 + 1
  · have hLeftLast := hLeft (d.1 + d.2 - 1) (by omega) (by omega)
    have hLastIndex : (⟨d.1 + d.2 - 1 + 1, by omega⟩ : Fin (d.1 + d.2 + 1)) =
        Fin.last (d.1 + d.2) := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hLastIndex] at hLeftLast
    have hBound := q.fst_monotone (Fin.le_last ⟨d.1 + d.2 - 1, by omega⟩)
    dsimp only at hBound
    exact (not_lt_of_ge (hBound.trans hEnd.1)) hLeftLast
  · have hLeftLast := hLeft (e.1 + e.2) (by omega) (by omega)
    change (p.vertex ⟨e.1 + e.2 + 1, by omega⟩).1 <
      (q.vertex (Fin.last (e.1 + e.2))).1 at hLeftLast
    have hBound := p.snd_monotone (Fin.le_last ⟨e.1 + e.2 + 1, by omega⟩)
    dsimp only at hBound
    have hpLevel := p.level ⟨e.1 + e.2 + 1, by omega⟩
    have hqLevel := q.level (Fin.last (e.1 + e.2))
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one,
      latticeEast, Prod.fst_add, Prod.snd_add] at hpLevel hqLevel
    have hSnd := hBound.trans hEnd.2
    omega

/--
Exchange the actual tails at a common vertex. Their combined weight is bounded by passage to the
exchanged endpoints (Lemma 2.1).
-/
theorem pathWeight_add_le_crossed_lastPassage
    (ω : Environment) {u w : Lattice} {d e d' e' : ℕ × ℕ}
    (p : LPPDifferentiability.Path u d) (q : LPPDifferentiability.Path w e)
    (i : Fin (d.1 + d.2 + 1)) (j : Fin (e.1 + e.2 + 1))
    (hMeet : p.vertex i = q.vertex j)
    (hd' : u + ((d'.1 : ℤ), (d'.2 : ℤ)) = w + ((e.1 : ℤ), (e.2 : ℤ)))
    (he' : w + ((e'.1 : ℤ), (e'.2 : ℤ)) = u + ((d.1 : ℤ), (d.2 : ℤ))) :
    pathWeight ω p + pathWeight ω q ≤
      lastPassage ω u d' + lastPassage ω w e' := by
  let a := p.splitDisplacement i
  let b := q.splitDisplacement j
  have ha : a ≤ d := p.splitDisplacement_le i
  have hb : b ≤ e := q.splitDisplacement_le j
  have hJoin : u + ((a.1 : ℤ), (a.2 : ℤ)) = w + ((b.1 : ℤ), (b.2 : ℤ)) :=
    (p.split_vertex i).symm.trans (hMeet.trans (q.split_vertex j))
  -- The new paths retain the literal suffix traces, including the joining site.
  let qTail : LPPDifferentiability.Path (u + ((a.1 : ℤ), (a.2 : ℤ))) (e - b) :=
    { vertex := (q.suffix j).vertex
      start := (q.suffix j).start.trans ((q.split_vertex j).trans hJoin.symm)
      finish := by rw [hJoin]; exact (q.suffixForConcat j).finish
      step := (q.suffix j).step }
  let pTail : LPPDifferentiability.Path (w + ((b.1 : ℤ), (b.2 : ℤ))) (d - a) :=
    { vertex := (p.suffix i).vertex
      start := (p.suffix i).start.trans ((p.split_vertex i).trans hJoin)
      finish := by rw [← hJoin]; exact (p.suffixForConcat i).finish
      step := (p.suffix i).step }
  -- Endpoint arithmetic identifies the two concatenated displacements.
  have hJoin₁ := congrArg Prod.fst hJoin
  have hJoin₂ := congrArg Prod.snd hJoin
  have hd'₁ := congrArg Prod.fst hd'
  have hd'₂ := congrArg Prod.snd hd'
  have he'₁ := congrArg Prod.fst he'
  have he'₂ := congrArg Prod.snd he'
  simp only [Prod.fst_add, Prod.snd_add] at hJoin₁ hJoin₂ hd'₁ hd'₂ he'₁ he'₂
  have hDisp₁ : a + (e - b) = d' := by
    apply Prod.ext
    · have h := hb.1
      simp only [Prod.fst_add, Prod.fst_sub]
      omega
    · have h := hb.2
      simp only [Prod.snd_add, Prod.snd_sub]
      omega
  have hDisp₂ : b + (d - a) = e' := by
    apply Prod.ext
    · have h := ha.1
      simp only [Prod.fst_add, Prod.fst_sub]
      omega
    · have h := ha.2
      simp only [Prod.snd_add, Prod.snd_sub]
      omega
  -- Terminal exclusion makes tail exchange preserve the total collected weight.
  have hCross₁ := pathWeight_le_lastPassage ω ((p.prefixPath i).concat qTail)
  have hCross₂ := pathWeight_le_lastPassage ω ((q.prefixPath j).concat pTail)
  rw [pathWeight_concat, hDisp₁] at hCross₁
  rw [pathWeight_concat, hDisp₂] at hCross₂
  change pathWeight ω (p.prefixPath i) + pathWeight ω (q.suffix j) ≤
    lastPassage ω u d' at hCross₁
  change pathWeight ω (q.prefixPath j) + pathWeight ω (p.suffix i) ≤
    lastPassage ω w e' at hCross₂
  rw [pathWeight_split ω p i, pathWeight_split ω q j]
  linarith only [hCross₁, hCross₂]

end LPP.NoThreeGeodesics
