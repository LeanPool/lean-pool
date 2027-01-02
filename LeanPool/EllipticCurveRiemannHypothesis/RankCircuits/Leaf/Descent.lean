/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.Tree
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Extrema
public import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Field

/-! # Weighted trees internalized -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA

variable {g : Scale}

/-- Maximum principle (cf. Dynamo.absorb). Only need strict descent
of rank; no quantitative gap, no internal selection of child. -/
theorem NSA.rankDescent {I : Obj} [Testable I]
    {p : I → Prop} (lp : Legal p)
    {r : I → ℝˢ} (lr : Legal r) (rm : ∀ i, p i → g.Mod (r i))
    {f : I → g.R} (lf : Legal f)
    {b : g.R}
    (step : ∀ i, p i → b < f i → ∃ j, p j ∧ g.res (r j) < g.res (r i) ∧ f i ≤ f j) :
    ∀ i, p i → f i ≤ b := by
  classical
  intro k pk
  by_contra! hi
  let : Nonempty I := ⟨k⟩
  let m i := if p i then i else k
  have lm : Legal m := by unfold m; legal
  have pm i : p (m i) := by unfold m; split <;> assumption
  let d i := g.res (r (m i))
  have ld : Legal d := by
    unfold d; exact Scale.legal_res_of_mod (by legal) (fun i => rm _ (pm i))
  obtain ⟨z,hz⟩ := ld.exists_min
  let a := (f k - b) / (d k - d z + 1)
  have ap : 0 < a := by cash [hz k]
  have ls : Legal (fun i => f (m i) - a * d i) := by legal
  obtain ⟨i,h⟩ := ls.exists_max
  have vk := h k
  rw [show m k = k from ite_eq_left pk] at vk
  have bad : b < f (m i) := by cash [hz i, hz k]
  obtain ⟨j,pj,jd,jf⟩ := step _ (pm i) bad
  have e : m j = j := ite_eq_left pj
  have dj : d j < d i := by unfold d; rwa [e]
  have vj := h j
  rw [e] at vj
  cash -zeta

namespace Leaf

/-- Internal trees: `Hy Tree`. -/
abbrev HTree := Hy Tree
/-- Internal weights: elements of the closed unit interval. -/
abbrev HWeight := Hy (Set.Icc (0:ℝ) 1)

/-- The value of an internal weight as a standard real. -/
@[internal] def HWeight.val (w : HWeight) : ℝˢ := ★(w.val)
/-- The residue of the weight `w` at scale `g`. -/
def HWeight.res (w : HWeight) (g : Scale) : g.R := g.res w.val
theorem HWeight.bounds (w : HWeight) : 0 ≤ w.val ∧ w.val ≤ 1 := by
  standardize; exact w.property

theorem HWeight.res_bounds (w : HWeight) (g : Scale) :
    0 ≤ w.res g ∧ w.res g ≤ 1 := by
  unfold HWeight.res; rtrop [w.bounds]

@[legal] theorem HWeight.legal_res : Legal (fun w : HWeight => w.res g) := by
  exact Scale.legal_res_of_mod (by legal) (fun w => by trop [HWeight.bounds w])

namespace HTree

/-- The empty tree. -/
@[internal] def nil : HTree := std .nil
/-- The tree with root weight `w` above the tree `t`. -/
@[internal] def cons (w : HWeight) (t : HTree) : HTree := ★(t.cons w)
/-- The depth of the tree `t`. -/
@[internal] def ht (t : HTree) : ℕˢ := ★(t.depth)
/-- The size of the tree `t`. -/
@[internal] def size (t : HTree) : ℕˢ := ★(t.size)

/-- The concatenation of the trees `s` and `t`. -/
@[internal] def append (s t : HTree) : HTree := ★(s.append t)
/-- The uniform tree of depth `n`. -/
@[internal] def uniform (n : ℕˢ) : HTree := ★(Tree.uniform n)

@[simp] theorem ht_nil : nil.ht = 0 := by standardize; rfl
@[simp] theorem ht_cons (w t) : (cons w t).ht = t.ht + 1 := by standardize; rfl
@[simp] theorem ht_uniform (n) : (uniform n).ht = n := by standardize; simp
@[simp] theorem ht_append (s t) : (append s t).ht = s.ht + t.ht := by
  standardize
  induction s with
  | nil => simp [Tree.append,Tree.depth]
  | cons _ _ ih => simp [Tree.append,Tree.depth,ih]; omega

@[simp] theorem size_nil : nil.size = 1 := by standardize; rfl
@[simp] theorem size_cons (w t) : (cons w t).size = 2 * t.size := by standardize; simp
theorem size_pos (t : HTree) : 0 < t.size := by standardize; exact pow_pos (by decide) _
@[simp] theorem size_append (s t) : (append s t).size = s.size * t.size := by
  have h := ht_append s t
  standardize with h
  rw [Tree.size,h,pow_add]; rfl

theorem casesTree (t : HTree) : t = nil ∨ ∃ w s, t = cons w s := by
  standardize
  cases t <;> simp

/-- Address reindex for leaves. -/
abbrev Map := ℕˢ ⟶ᵢ ℕˢ

/-- The map `i ↦ k (2*i)`, the even half of `k`. -/
@[internal] def left (k : Map) : Map := ★(fun i => k (2*i))
/-- The map `i ↦ k (2*i+1)`, the odd half of `k`. -/
@[internal] def right (k : Map) : Map := ★(fun i => k (2*i+1))

@[simp] theorem left_apply (k : Map) (i : ℕˢ) : left k i = k (2*i) := by standardize; rfl
@[simp] theorem right_apply (k : Map) (i : ℕˢ) : right k i = k (2*i+1) := by standardize; rfl

end HTree
end Leaf
end OAI.NumberTheory.RankCircuits
