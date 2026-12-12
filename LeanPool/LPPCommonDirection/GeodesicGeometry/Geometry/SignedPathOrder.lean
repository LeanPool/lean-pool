/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathOrder
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SignedCocyclePath
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import Lean.Elab.Tactic.Omega

/-!
# Horizontal order of signed cocycle paths

Opposite orders on east and north increments prevent two selected paths with the same tie rule
from crossing. This supports the path comparison (2.13) in Section 2.3 of arXiv:1908.09040v3,
used in the stationary directedness argument of Remark A.5.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.GeodesicGeometry

private theorem signedCocyclePath_level
    (B : Lattice → Lattice → ℝ) (right : Bool) (x : Lattice) (n : ℕ) :
    (signedCocyclePath B right x n).1 +
        (signedCocyclePath B right x n).2 = x.1 + x.2 + (n : ℤ) := by
  cases right with
  | true =>
      simpa [signedCocyclePath] using rightmostCocyclePath_level B x n
  | false =>
      simpa [signedCocyclePath, Prod.swap, add_comm, add_left_comm, add_assoc] using
        rightmostCocyclePath_level
          (fun u v => B u.swap v.swap) x.swap n

/-- The signed successor takes an east step exactly under the prescribed east
tie rule: east uses a weak comparison and north uses a strict comparison.
Source: `eq:tiebreak-t` in Geodesics with a common direction. -/
theorem signedCocycleSuccessor_eq_east_iff
    (B : Lattice → Lattice → ℝ) (right : Bool) (x : Lattice) :
    signedCocycleSuccessor B right x = x + ((1 : ℤ), 0) ↔
      (if right then
        B x (x + ((1 : ℤ), 0)) ≤ B x (x + (0, 1))
      else
        B x (x + ((1 : ℤ), 0)) < B x (x + (0, 1))) := by
  cases right with
  | true =>
      simp [signedCocycleSuccessor, rightmostCocycleSuccessor]
  | false =>
      -- Swapping coordinates turns the east choice into a strict comparison.
      have hEast : (x.swap + ((1 : ℤ), 0)).swap = x + (0, 1) := by
        apply Prod.ext <;> simp
      have hNorth : (x.swap + (0, (1 : ℤ))).swap = x + ((1 : ℤ), 0) := by
        apply Prod.ext <;> simp
      have hTest :
          (fun u v => B u.swap v.swap) x.swap
              (x.swap + ((1 : ℤ), 0)) ≤
            (fun u v => B u.swap v.swap) x.swap
              (x.swap + (0, (1 : ℤ))) ↔
          B x (x + (0, 1)) ≤ B x (x + ((1 : ℤ), 0)) := by
        change B x.swap.swap ((x.swap + ((1 : ℤ), 0)).swap) ≤
            B x.swap.swap ((x.swap + (0, (1 : ℤ))).swap) ↔ _
        rw [Prod.swap_swap, hEast, hNorth]
      change (x.swap + (if
          (fun u v => B u.swap v.swap) x.swap
              (x.swap + ((1 : ℤ), 0)) ≤
            (fun u v => B u.swap v.swap) x.swap
              (x.swap + (0, (1 : ℤ))) then
          ((1 : ℤ), 0) else (0, (1 : ℤ)))).swap =
        x + ((1 : ℤ), 0) ↔
          B x (x + ((1 : ℤ), 0)) < B x (x + (0, 1))
      by_cases h : B x (x + (0, 1)) ≤ B x (x + ((1 : ℤ), 0))
      · have hCond :
            (fun u v => B u.swap v.swap) x.swap
                (x.swap + ((1 : ℤ), 0)) ≤
              (fun u v => B u.swap v.swap) x.swap
                (x.swap + (0, (1 : ℤ))) := hTest.mpr h
        have hNot : ¬ (B x (x + ((1 : ℤ), 0)) < B x (x + (0, 1))) :=
          not_lt_of_ge h
        have hNe : x + (0, 1) ≠ x + ((1 : ℤ), 0) := by
          intro hEq
          have hFirst := congrArg Prod.fst hEq
          simp at hFirst
        rw [ite_eq_left hCond]
        rw [hEast]
        constructor
        · intro hEq
          exact False.elim (hNe hEq)
        · intro hLt
          exact False.elim (hNot hLt)
      · have hLt : B x (x + ((1 : ℤ), 0)) < B x (x + (0, 1)) :=
          lt_of_not_ge h
        have hCond : ¬ ((fun u v => B u.swap v.swap) x.swap
            (x.swap + ((1 : ℤ), 0)) ≤
          (fun u v => B u.swap v.swap) x.swap (x.swap + (0, (1 : ℤ)))) := by
          intro hCond
          exact h (hTest.mp hCond)
        rw [ite_eq_right hCond]
        rw [hNorth]
        constructor
        · intro _
          exact hLt
        · intro _
          rfl

private theorem signedCocycleSuccessor_east_of_edge_order
    (B C : Lattice → Lattice → ℝ) (right : Bool) (x : Lattice)
    (hEast : C x (x + ((1 : ℤ), 0)) ≤ B x (x + ((1 : ℤ), 0)))
    (hNorth : B x (x + (0, 1)) ≤ C x (x + (0, 1)))
    (hB : signedCocycleSuccessor B right x = x + ((1 : ℤ), 0)) :
    signedCocycleSuccessor C right x = x + ((1 : ℤ), 0) := by
  cases right with
  | true =>
      have hTest := (signedCocycleSuccessor_eq_east_iff B true x).mp hB
      apply (signedCocycleSuccessor_eq_east_iff C true x).mpr
      exact le_trans (le_trans hEast hTest) hNorth
  | false =>
      have hTest := (signedCocycleSuccessor_eq_east_iff B false x).mp hB
      apply (signedCocycleSuccessor_eq_east_iff C false x).mpr
      exact lt_of_le_of_lt hEast (lt_of_lt_of_le hTest hNorth)

private theorem iterate_fst_mono_same_level
    (f g : Lattice → Lattice)
    (hfstep : ∀ z, f z = z + ((1 : ℤ), 0) ∨ f z = z + (0, 1))
    (hgstep : ∀ z, g z = z + ((1 : ℤ), 0) ∨ g z = z + (0, 1))
    (hEast : ∀ z, f z = z + ((1 : ℤ), 0) → g z = z + ((1 : ℤ), 0))
    (x y : Lattice)
    (hlevelF : ∀ n, (f^[n] x).1 + (f^[n] x).2 =
      x.1 + x.2 + (n : ℤ))
    (hlevelG : ∀ n, (g^[n] y).1 + (g^[n] y).2 =
      y.1 + y.2 + (n : ℤ))
    (hlevel : x.1 + x.2 = y.1 + y.2)
    (hfirst : x.1 ≤ y.1) (n : ℕ) :
    (f^[n] x).1 ≤ (g^[n] y).1 := by
  induction n with
  | zero => simpa using hfirst
  | succ n ih =>
      -- Equal local times keep the two current vertices on one level.
      have hlevelF' := hlevelF n
      have hlevelG' := hlevelG n
      have hlevel_n : (f^[n] x).1 + (f^[n] x).2 =
          (g^[n] y).1 + (g^[n] y).2 := by
        have hF := hlevelF'
        have hG := hlevelG'
        omega
      by_cases hEqual : (f^[n] x).1 = (g^[n] y).1
      · have hSecond : (f^[n] x).2 = (g^[n] y).2 := by omega
        have hVertex : f^[n] x = g^[n] y := Prod.ext hEqual hSecond
        have hNextF : f^[n + 1] x = f (f^[n] x) := by
          simp only [Function.iterate_succ_apply']
        have hNextG : g^[n + 1] y = g (g^[n] y) := by
          simp only [Function.iterate_succ_apply']
        rcases hfstep (f^[n] x) with hFEast | hFNorth
        -- At a shared vertex, the edge order prevents an east/north crossing.
        · have hGEast := hEast (f^[n] x) hFEast
          rw [hNextF, hNextG, ← hVertex, hFEast, hGEast]
        · have hGstep := hgstep (g^[n] y)
          rw [← hVertex] at hGstep
          rw [hNextF, hNextG, ← hVertex, hFNorth]
          rcases hGstep with hGEast | hGNorth
          · rw [hGEast]
            simp only [Prod.fst_add]
            omega
          · rw [hGNorth]
      -- At distinct vertices, each path moves horizontally by zero or one.
      · have hStrict : (f^[n] x).1 < (g^[n] y).1 := by omega
        have hNextF : f^[n + 1] x = f (f^[n] x) := by
          simp only [Function.iterate_succ_apply']
        have hNextG : g^[n + 1] y = g (g^[n] y) := by
          simp only [Function.iterate_succ_apply']
        have hFUpper : (f^[n + 1] x).1 ≤ (f^[n] x).1 + 1 := by
          rw [hNextF]
          rcases hfstep (f^[n] x) with he | hn
          · rw [he]
            simp only [Prod.fst_add]
            omega
          · rw [hn]
            simp only [Prod.fst_add]
            omega
        have hGLower : (g^[n] y).1 ≤ (g^[n + 1] y).1 := by
          rw [hNextG]
          rcases hgstep (g^[n] y) with he | hn
          · rw [he]
            simp only [Prod.fst_add]
            omega
          · rw [hn]
            simp only [Prod.fst_add]
            omega
        have hGap : (f^[n] x).1 + 1 ≤ (g^[n] y).1 := by omega
        calc
          (f^[n + 1] x).1 ≤ (f^[n] x).1 + 1 := hFUpper
          _ ≤ (g^[n] y).1 := hGap
          _ ≤ (g^[n + 1] y).1 := hGLower

/-- If the east edge decreases and the north edge increases from one field to
the other, their signed paths with the same tie rule remain in horizontal
order from roots on one level. This supports the comparison (2.13) in
Section 2.3 of arXiv:1908.09040v3 and the directedness argument in Remark A.5. -/
theorem signedCocyclePath_fst_mono_same_level
    (B C : Lattice → Lattice → ℝ) (right : Bool)
    (hEast : ∀ z, C z (z + ((1 : ℤ), 0)) ≤ B z (z + ((1 : ℤ), 0)))
    (hNorth : ∀ z, B z (z + (0, 1)) ≤ C z (z + (0, 1)))
    (x y : Lattice) (hlevel : x.1 + x.2 = y.1 + y.2)
    (hfirst : x.1 ≤ y.1) (n : ℕ) :
    (signedCocyclePath B right x n).1 ≤
      (signedCocyclePath C right y n).1 := by
  -- Express the signed paths as iterates of their selected successors.
  let f : Lattice → Lattice := signedCocycleSuccessor B right
  let g : Lattice → Lattice := signedCocycleSuccessor C right
  have hfstep : ∀ z, f z = z + ((1 : ℤ), 0) ∨ f z = z + (0, 1) := by
    intro z
    simpa [f] using signedCocycleSuccessor_step B right z
  have hgstep : ∀ z, g z = z + ((1 : ℤ), 0) ∨ g z = z + (0, 1) := by
    intro z
    simpa [g] using signedCocycleSuccessor_step C right z
  have hEastChoice : ∀ z, f z = z + ((1 : ℤ), 0) →
      g z = z + ((1 : ℤ), 0) := by
    intro z hz
    exact signedCocycleSuccessor_east_of_edge_order B C right z
      (hEast z) (hNorth z) (by simpa [f] using hz)
  have hPathB : ∀ k, signedCocyclePath B right x k = f^[k] x := by
    intro k
    simpa [f] using signedCocyclePath_eq_iterate B right x k
  have hPathC : ∀ k, signedCocyclePath C right y k = g^[k] y := by
    intro k
    simpa [g] using signedCocyclePath_eq_iterate C right y k
  -- Transfer levels using the existing rightmost path-level result.
  have hlevelF : ∀ k, (f^[k] x).1 + (f^[k] x).2 =
      x.1 + x.2 + (k : ℤ) := by
    intro k
    rw [← hPathB k]
    exact signedCocyclePath_level B right x k
  have hlevelG : ∀ k, (g^[k] y).1 + (g^[k] y).2 =
      y.1 + y.2 + (k : ℤ) := by
    intro k
    rw [← hPathC k]
    exact signedCocyclePath_level C right y k
  -- Apply the same-tie noncrossing induction to the two successor maps.
  calc
    (signedCocyclePath B right x n).1 = (f^[n] x).1 :=
      congrArg Prod.fst (hPathB n)
    _ ≤ (g^[n] y).1 :=
      iterate_fst_mono_same_level f g hfstep hgstep hEastChoice
        x y hlevelF hlevelG hlevel hfirst n
    _ = (signedCocyclePath C right y n).1 :=
      congrArg Prod.fst (hPathC n).symm

end LPP.GeodesicGeometry
