/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TriangleWord
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BalanceCollapse

/-!
# Integral independence of the triangles and vertex paths

A cochain realizing prescribed values on the triangles can be corrected
by a vertex coboundary to realize arbitrary values on the paths out of
the base vertex. The correction vanishes around every triangle.
-/

@[expose] public section

open CyclicTowers.Presentation Multiplicative

namespace WhiteheadDirect

noncomputable section

variable {V E F : Type*} (a b : E → V) (x y z : F → E)
    (v : V) (path : {i : V // i ≠ v} → FreeGroup E)
    (hx : ∀ j, a (x j) = a (z j)) (hxy : ∀ j, b (x j) = a (y j))
    (hy : ∀ j, b (y j) = b (z j))
    (hp : ∀ i, (incidence a b (path i)).toAdd =
      Finsupp.single i.val 1 - Finsupp.single v 1)
    (hw : ∀ w : F → ℤ, ∃ d : E → ℤ, ∀ j, -d (z j) + (d (y j) + d (x j)) = w j)

include hx hxy hy in
theorem incidence_triangle (j : F) : (incidence a b (triangle x y z j)).toAdd = 0 := by
  simp [incidence,triangle,hx,hxy,hy]

include hx hxy hy hp hw in
theorem triangle_weights (w : F ⊕ {i : V // i ≠ v} → ℤ) :
    ∃ c : E → ℤ, ∀ i, weight c (Sum.elim (triangle x y z) path i) = ofAdd (w i) := by
  classical
  obtain ⟨d,hd⟩ := hw (fun j => w (.inl j))
  let p (u : V) := if h : u ≠ v then w (.inr ⟨u,h⟩) - (weight d (path ⟨u,h⟩)).toAdd else 0
  let L := Finsupp.linearCombination ℤ p
  let q := weight d * (AddMonoidHom.toMultiplicative L.toAddMonoidHom).comp (incidence a b)
  let c (e : E) := (q (FreeGroup.of e)).toAdd
  have eq : weight c = q := by
    refine FreeGroup.ext_hom _ _ fun e => ?_
    rw [weight_of]
    rfl
  refine ⟨c,fun i => ?_⟩
  rw [eq]
  apply Multiplicative.toAdd.injective
  change (weight d _).toAdd + L (incidence a b _).toAdd = w i
  cases i with
  | inl j =>
    rw [Sum.elim_inl,incidence_triangle a b x y z hx hxy hy j,map_zero,add_zero]
    simpa [triangle] using hd j
  | inr i =>
    rw [Sum.elim_inr,hp,map_sub]
    simp [L,p,i.property]

include hx hxy hy hp hw in
theorem triangle_boundary :
    Function.Injective (boundary ℤ (Sum.elim (triangle x y z) path)) := by
  classical
  choose c hc using fun j => triangle_weights a b x y z v path hx hxy hy hp hw
    (fun i => if i = j then 1 else 0)
  apply Deletion.injective_of_coordinates _ c
  intro i j
  by_cases h : i = j <;> simpa [h] using hc j i

end
end WhiteheadDirect
