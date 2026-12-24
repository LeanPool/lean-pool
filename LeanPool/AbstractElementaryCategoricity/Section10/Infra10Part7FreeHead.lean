/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7Outside

/-!
The first entry of a nonempty list independent over `P(B)` lies outside the image of `B`.
The identity extension of `N` is the freeness witness at that index.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_7_free_head (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (N : Model K.τ)
    (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (hB : K.Mem B.M) (hN : K.Mem N) (hg : K.Strong g)
    (hcard : D.lam0 ≤ Model.card B.M)
    (xs : List N.carrier) (_hne : xs ≠ [])
    (hpts : ∀ x ∈ xs, InPointSet D N (g.comp B.copy) x)
    (hindep : ∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
      FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs))
    (i : Fin xs.length) (hi : i.val = 0) :
    ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
      (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N'.carrier)
      (b : Language.Embedding K.τ B.M.carrier M'.carrier),
      K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
      (∀ x, k (b x) = h (g x)) ∧
      (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
      ∀ y, k y ≠ h (xs.get i) := by
  have hempty : FiniteIndependent D B.M B.copy [] := by
    refine ⟨List.nodup_nil, fun _ h => by simp at h, ?_⟩
    intro N0 f0 _ ys _ _ _ _ _ hys
    have hnil : ys = [] := List.map_eq_nil_iff.mp hys
    simpa [hnil] using D.empty N0 f0
  have hxs : FiniteIndependent D N (g.comp B.copy) xs := by
    simpa using hindep [] hempty
  refine ⟨N, Language.Embedding.refl K.τ N.carrier, B.M, g,
      Language.Embedding.refl K.τ B.M.carrier, hN, hB, K.strong_refl _ hN, hg,
      K.strong_refl _ hB, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro j hj
    exfalso
    have hlt : j.val < i.val := hj
    rw [hi] at hlt
    exact Nat.not_lt_zero _ hlt
  · intro y hy
    exact infra_10_7_outside K D hD hls0 B N g hB hN hg hcard xs hpts hindep i y
      (by simpa using hy)

end
end AEC
