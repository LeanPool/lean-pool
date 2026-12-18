/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialSpace

/-!
# Coordinates on a triangular tile, allowing a repeated vertex
-/
@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Tile

variable {K L X : Type*} [TopologicalSpace X]

open scoped Classical in
/-- Place a weight at one vertex and assign zero to all other vertices. -/
def wt (a : K) (s : ℝ) (i : K) := if i = a then s else 0
@[simp] theorem wt_zero (a : K) : wt a 0 = 0 := by ext; simp [wt]
@[simp] theorem at_wt (a : K) (s : ℝ) : wt a s a = s := by simp [wt]
theorem off {a b : K} (h : a ≠ b) (s : ℝ) : wt b s a = 0 := ite_eq_right h

theorem add (a : K) (s t : ℝ) : wt a s + wt a t = wt a (s + t) := by
  ext i
  by_cases h : i = a <;> simp [wt,h]

theorem continuous_wt (a : K) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => wt a (f x)) := by
  refine continuous_pi fun i => ?_
  unfold wt
  split
  · exact hf
  · exact continuous_const

theorem mem {M : Simplices K L} {l : L} {a b c : K} {s t u : ℝ}
    (ha : a ∈ M.face l) (hb : b ∈ M.face l) (hc : c ∈ M.face l)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (one : s + t + u = 1) :
    wt a s + wt b t + wt c u ∈ M.simplex l := by
  classical
  refine ⟨fun i => ?_,?_,?_⟩
  · exact add_nonneg (add_nonneg (ite_nonneg hs le_rfl) (ite_nonneg ht le_rfl))
      (ite_nonneg hu le_rfl)
  · simpa [wt,Finset.sum_add_distrib,ha,hb,hc] using one
  · intro i hi
    have ea : i ≠ a := fun e => hi (e.symm ▸ ha)
    have eb : i ≠ b := fun e => hi (e.symm ▸ hb)
    have ec : i ≠ c := fun e => hi (e.symm ▸ hc)
    simp [wt,ea,eb,ec]

open scoped Classical in
theorem cover {M : Simplices K L} {l : L} {a b c : K}
    (eq : M.face l = {a,b,c}) (ac : a ≠ c) (bc : b ≠ c) (y : M.simplex l) :
    ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s+t+u = 1 ∧ y.val = wt a s + wt b t + wt c u := by
  obtain ⟨nn,one,zero⟩ := y.property
  rw [eq] at one zero
  by_cases ab : a = b
  · subst b
    refine ⟨y.val a,0,y.val c,nn _,le_rfl,nn _,?_,?_⟩
    · simpa [Finset.sum_insert,ac] using one
    · ext i
      by_cases ha : i = a
      · subst i
        simp [wt,ac]
      by_cases hc : i = c
      · subst i
        simp [wt,ac.symm]
      simp [zero i (by simp [ha,hc]),wt,ha,hc]
  refine ⟨y.val a,y.val b,y.val c,nn _,nn _,nn _,?_,?_⟩
  · simpa [Finset.sum_insert,ab,ac,bc,add_assoc] using one
  · ext i
    by_cases ha : i = a
    · subst i
      simp [wt,ab,ac]
    by_cases hb : i = b
    · subst i
      simp [wt,Ne.symm ab,bc]
    by_cases hc : i = c
    · subst i
      simp [wt,ac.symm,bc.symm]
    simp [zero i (by simp [ha,hb,hc]),wt,ha,hb,hc]

theorem continuous_tile {M : Simplices K L} (l : L) (f : X → M.Space)
    (hf : Continuous fun x => (f x).val) (hc : ∀ x, (f x).val ∈ M.simplex l) :
    Continuous f :=
  (M.continuous_chart l).comp (hf.subtype_mk hc)

end WhiteheadDirect.Tile
