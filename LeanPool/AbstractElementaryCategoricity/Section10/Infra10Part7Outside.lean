/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Forces

/-!
Every entry of a list independent over `P(B)` lies outside the image of `B`.
A point of the image would be a point of `B`, and adjoining it again would duplicate the list.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_7_outside (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (N : Model K.τ)
    (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (hB : K.Mem B.M) (hN : K.Mem N) (hg : K.Strong g)
    (hcard : D.lam0 ≤ Model.card B.M)
    (xs : List N.carrier)
    (hpts : ∀ x ∈ xs, InPointSet D N (g.comp B.copy) x)
    (hindep : ∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
      FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs))
    (i : Fin xs.length) : ∀ y, g y ≠ xs.get i := by
  intro y hy
  have hxmem : xs.get i ∈ xs := List.get_mem xs i
  have hyP : InPointSet D B.M B.copy y :=
    point_of_image K D hD B.M N B.copy (g.comp B.copy) g hB hN B.copy_strong hg rfl
      hcard hls0 (by simpa [hy] using hpts _ hxmem)
  have hIy := finiteIndependent_singleton D hD B.M B.copy hB hyP
  have hboth := hindep [y] hIy
  have hnodup : (g y :: xs).Nodup := by simpa using hboth.nodup
  exact (List.nodup_cons.mp hnodup).1 (by simp [hy])

end
end AEC
