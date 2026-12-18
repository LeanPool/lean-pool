/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Mesh
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AmbientEmbedding
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveAmbient
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TriangleBoundary

/-!
# Embedding a nerve presentation in an ambient mesh

A strictly increasing refinement on vertices preserves the ordering of
each edge and each triangle. It therefore takes each oriented triangle
word exactly to the corresponding mesh word, with no change of basepoint.
-/

@[expose] public section

open CyclicTowers.Presentation
namespace WhiteheadDirect.Mesh
universe u

variable {X Y : Type*} {I : Type} {J : Type u} [LinearOrder I] [LinearOrder J]
    (U : I → Set X) (V : J → Set Y)

theorem ambient (f : I → J) (mono : StrictMono f)
    (refines : ∀ x, ∃ y, ∀ i, x ∈ U i → y ∈ V (f i)) {v : J}
    (path : {i : J // i ≠ v} → FreeGroup (E V))
    (hp : ∀ i, (incidence (a V) (b V) (path i)).toAdd =
      Finsupp.single i.val 1 - Finsupp.single v 1)
    (triv : Subsingleton (Old (Sum.elim (rel V) path)))
    (weights : ∀ w : F V → ℤ, ∃ d : E V → ℤ, ∀ j,
      -d (ac V j) + (d (bc V j) + d (ab V j)) = w j) :
    Ambient.{u} (Nerve.relation U) := by
  let edge (e : Nerve.Edge U id) : E V :=
    ⟨(f e.val.1, f e.val.2), mono e.property.1, by
      obtain ⟨x, h, k⟩ := e.property.2
      obtain ⟨y, hy⟩ := refines x
      exact ⟨y, hy _ h, hy _ k⟩⟩
  let face (j : Nerve.Face U id) : F V :=
    ⟨(f j.val.1, f j.val.2.1, f j.val.2.2), mono j.property.1, mono j.property.2.1, by
      obtain ⟨x, ⟨h, k⟩, l⟩ := j.property.2.2
      obtain ⟨y, hy⟩ := refines x
      exact ⟨y, ⟨hy _ h, hy _ k⟩, hy _ l⟩⟩
  refine Ambient.of_embedding (Nerve.relation U) (Sum.elim (rel V) path)
    (fun j => .inl (face j)) edge ?_ ?_ ?_ ?_ triv
  · intro j k h
    have e := Sum.inl.inj h
    exact Subtype.ext (Prod.ext (mono.injective (congrArg (fun t : F V => t.val.1) e))
      (Prod.ext (mono.injective (congrArg (fun t : F V => t.val.2.1) e))
        (mono.injective (congrArg (fun t : F V => t.val.2.2) e))))
  · intro j k h
    exact Subtype.ext (Prod.ext (mono.injective (congrArg (a V) h))
      (mono.injective (congrArg (b V) h)))
  · intro j
    rw [Nerve.relation, map_mul, map_inv, map_mul,
      FreeGroup.map.of, FreeGroup.map.of, FreeGroup.map.of]
    rfl
  · exact triangle_boundary (a V) (b V) (ab V) (bc V) (ac V) v path
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp weights

end WhiteheadDirect.Mesh
