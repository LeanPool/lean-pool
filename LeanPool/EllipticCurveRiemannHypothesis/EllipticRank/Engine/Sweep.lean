/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Splice
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.IPredTelescope
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Obs

/-! # Sweeping over finite sets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

open HX IPred

variable {I : NSA.Obj} {G : Scale}

open scoped Classical in
/-- The subset of `t` of elements `i` for which `p` holds at `i`. -/
@[internal] def portion (t : HFinset I) (p : IPred (ISub (HFinset.pred t))) : HFinset I :=
  ★(t.filter fun i => ∃ h : i ∈ t, p ⟨i,h⟩)

open scoped Classical in
theorem portion_le (t : HFinset I) (p) : portion t p ≤ t := by
  standardize; exact Finset.filter_subset ..

open scoped Classical in
/-- Telescope by adding indices in increasing level order. -/
theorem sweep (o : Obs G) (t : HFinset I) (ht : o.q.Light t)
    (lvl : I ⟶ᵢ ℕˢ)
    (μ : (r : HFinset I) → r ≤ t → G.R)
    (step : ∀ r (l : r ≤ t) i (mi : i ∈ t) (_ : i ∉ r)
      (_ : ∀ j ∈ t, lvl j < lvl i → j ∈ r)
      (_ : ∀ j ∈ r, lvl j ≤ lvl i),
      o.Vanish (μ (r ⊔ {i}) (sup_le l (only_iff.mpr mi)) - μ r l))
    (law : Legal μ := by legal) : o.Vanish (μ t le_rfl - μ ⊥ bot_le) := by
  let J := ISub (HFinset.pred t)
  have : G.Small J := o.small J
  obtain ⟨p,ir,tr,tot,lo⟩ : ∃ p : J ⟶ᵢ IPred J, (∀ i, i ∉ p i) ∧
      (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
      (∀ i j, i ∉ p j → j ∉ p i → i = j) ∧
      (∀ i j, lvl (ival i) < lvl (ival j) → i ∈ p j) := by
    unfold J
    standardize
    let J := {i // i ∈ t}
    let : LinearOrder J := WellOrderingRel.isWellOrder.linearOrder
    let f (x : J) := toLex (lvl x.val,x)
    exact ⟨fun y x => f x < f y, fun _ => lt_irrefl _, fun _ _ _ => lt_trans,
      fun x y a b => congrArg (fun z => (ofLex z).2)
        (le_antisymm (le_of_not_gt b) (le_of_not_gt a)),
      fun _ _ h => Prod.Lex.left _ _ h⟩
  have emp : portion t emptyP = ⊥ := by standardize; ext; simp
  have full : portion t fullP = t := by standardize; ext; simp
  let f (q : IPred J) := μ (portion t q) (portion_le ..)
  have : Legal f := by unfold f; legal
  have bills (i : J) : o.Vanish (f (plus i (p i)) - f (p i)) := by
    let r := portion t (p i)
    have E : ival i ∈ t ∧ ival i ∉ r ∧
        (∀ j ∈ t, lvl j < lvl (ival i) → j ∈ r) ∧
        (∀ j ∈ r, lvl j ≤ lvl (ival i)) ∧
        portion t (plus i (p i)) = r ⊔ {ival i} := by
      unfold r
      unfold J at *
      standardize with lo ir tr
      refine ⟨i.property, by simpa [i.property] using ir i, ?_, ?_, ?_⟩
      · intro j m h; exact Finset.mem_filter.mpr ⟨m,m,lo ⟨j,m⟩ i h⟩
      · intro j m
        obtain ⟨_,k,n⟩ := Finset.mem_filter.mp m
        exact le_of_not_gt fun h => ir i (tr i ⟨j,k⟩ i (lo _ _ h) n)
      · ext j
        by_cases m : j = i.val
        · simp [m,i.property]
        · simp [Subtype.ext_iff,m]
    obtain ⟨mi,n,b,a,e⟩ := E
    simpa only [f,e] using step r (portion_le ..) (ival i) mi n b a
  have aux (v : IPred J → G.R) (lv : Legal v)
      (h : ∀ i : J, (v (plus i (p i)) - v (p i) : G.R) ≤ₐ[o.q.v] 0) :
      (v fullP - v emptyP : G.R) ≤ₐ[o.q.v] 0 := by
    rw [← sum_chain p ir tr tot v]
    exact Scale.sum_nonpos_thru o.le _ (by legal) h
  have a := aux (fun j => f j / o.unit) (by legal)
      (fun i => by rw [← sub_div]; rtrop only [bills i])
  have b := aux (fun j => - (f j / o.unit)) (by legal)
    (fun i => by rw [← neg_sub', ← sub_div]; rtrop only [bills i])
  rw [← sub_div] at a
  rw [← neg_sub', ← sub_div] at b
  simp only [f,full,emp] at a b
  rtrop only [a,b]

open scoped Classical in
theorem sweepAny (o : Obs G) (t : HFinset I) (ht : o.q.Light t)
    (μ : (r : HFinset I) → r ≤ t → G.R)
    (step : ∀ r (l : r ≤ t) i (mi : i ∈ t) (_ : i ∉ r),
      o.Vanish (μ (r ⊔ {i}) (sup_le l (only_iff.mpr mi)) - μ r l))
    (law : Legal μ := by legal) : o.Vanish (μ t le_rfl - μ ⊥ bot_le) :=
  sweep o t ht ★(fun _ => 0) μ (fun r l i m n _ _ => step r l i m n) law

end OAI.NumberTheory.EllipticRank.Engine
