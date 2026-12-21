/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EquivariantOpenExtension

/-!
# Open extension and pullback along equivariant homeomorphisms

Public module ID: M1795.

The covariant extension along a homeomorphism is the proper pullback along its
inverse. The comparison uses the original controlled triple characterization,
so it also applies to the actual sphere pole charts and their symmetries.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle Topology

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
  [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]

/-- Proper pullback by a homeomorphism is open extension through its actual inverse. -/
theorem equivariantSupportTripleKZeroPullback_eq_openPushforward_symm
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (hi : ∀ (g : G) (y : Y), e.symm (g • y) = g • e.symm y) :
    equivariantSupportTripleKZeroPullback ⟨e, e.continuous⟩ he e.isProperMap =
      equivariantSupportTripleKZeroOpenPushforward ⟨e.symm, e.symm.continuous⟩
        e.symm.isOpenEmbedding hi :=
  by
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let k : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have hcomp : k.comp f = ContinuousMap.id X := by
    ext x
    exact e.symm_apply_apply x
  have hpull := equivariantSupportTripleKZeroPullback_comp k f hi he
    e.symm.isProperMap e.isProperMap
  have hid : equivariantSupportTripleKZeroPullback (k.comp f)
      (fun g x ↦ (congrArg k (he g x)).trans (hi g (f x)))
      (e.symm.isProperMap.comp e.isProperMap) =
        AddMonoidHom.id (EquivariantSupportTripleKZero G X) := by
    simpa only [hcomp] using
      (equivariantSupportTripleKZeroPullback_id (G := G) (X := X))
  -- A restriction through the onto open map is the very same proper pullback triple.
  apply (existsUnique_equivariantSupportTripleKZeroOpenPushforward k
    e.symm.isOpenEmbedding hi).unique
  · intro a ha
    have hclass := equivariantSupportTripleKZeroPullback_apply k hi e.symm.isProperMap a
    change equivariantSupportTripleKZeroPullback f he e.isProperMap
      (a.openRestrict k e.symm.isOpenEmbedding hi ha).kZeroClass = a.kZeroClass
    rw [show (a.openRestrict k e.symm.isOpenEmbedding hi ha).kZeroClass =
      equivariantSupportTripleKZeroPullback k hi e.symm.isProperMap a.kZeroClass
        from hclass.symm]
    have h := DFunLike.congr_fun (hpull.symm.trans hid) a.kZeroClass
    exact h
  · exact equivariantSupportTripleKZeroOpenPushforward_class _ _ _

/-- Open pushforward along either route of a commuting square gives the same class. -/
theorem equivariantSupportTripleKZeroOpenPushforward_comp_eq_of_square
    {K A B C D : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K]
    [TopologicalSpace A] [MulAction K A] [ContinuousSMul K A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace B] [MulAction K B] [ContinuousSMul K B] [LocallyCompactSpace B] [T2Space B]
    [TopologicalSpace C] [MulAction K C] [ContinuousSMul K C] [LocallyCompactSpace C] [T2Space C]
    [TopologicalSpace D] [MulAction K D] [ContinuousSMul K D] [LocallyCompactSpace D] [T2Space D]
    (i : C(A, B)) (j : C(B, D)) (k : C(A, C)) (f : C(C, D))
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hk : IsOpenEmbedding k) (hf : IsOpenEmbedding f)
    (hie : ∀ (g : K) (z : A), i (g • z) = g • i z)
    (hje : ∀ (g : K) (z : B), j (g • z) = g • j z)
    (hke : ∀ (g : K) (z : A), k (g • z) = g • k z)
    (hfe : ∀ (g : K) (z : C), f (g • z) = g • f z)
    (hsquare : j.comp i = f.comp k) (w : EquivariantSupportTripleKZero K A) :
    equivariantSupportTripleKZeroOpenPushforward j hj hje
        (equivariantSupportTripleKZeroOpenPushforward i hi hie w) =
      equivariantSupportTripleKZeroOpenPushforward f hf hfe
        (equivariantSupportTripleKZeroOpenPushforward k hk hke w) := by
  have hleft := DFunLike.congr_fun
    (equivariantSupportTripleKZeroOpenPushforward_functoriality.2 i hi hie j hj hje) w
  have hright := DFunLike.congr_fun
    (equivariantSupportTripleKZeroOpenPushforward_functoriality.2 k hk hke f hf hfe) w
  exact hleft.symm.trans (by simpa only [hsquare, AddMonoidHom.comp_apply] using hright)

/-- Proper pullback by homeomorphisms commutes with open pushforward across a commuting square. -/
theorem equivariantSupportTripleKZeroPullback_openPushforward_commutes
    {K X Y U V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] [LocallyCompactSpace Y] [T2Space Y]
    [TopologicalSpace U] [MulAction K U] [ContinuousSMul K U] [LocallyCompactSpace U] [T2Space U]
    [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V] [LocallyCompactSpace V] [T2Space V]
    (c : X ≃ₜ Y) (d : U ≃ₜ V) (j : C(U, X)) (k : C(V, Y))
    (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (hc : ∀ (g : K) (z : X), c (g • z) = g • c z)
    (hd : ∀ (g : K) (z : U), d (g • z) = g • d z)
    (hje : ∀ (g : K) (z : U), j (g • z) = g • j z)
    (hke : ∀ (g : K) (z : V), k (g • z) = g • k z)
    (hsquare : ∀ z, c (j z) = k (d z)) (w : EquivariantSupportTripleKZero K V) :
    equivariantSupportTripleKZeroPullback ⟨c, c.continuous⟩ hc c.isProperMap
        (equivariantSupportTripleKZeroOpenPushforward k hk hke w) =
      equivariantSupportTripleKZeroOpenPushforward j hj hje
        (equivariantSupportTripleKZeroPullback ⟨d, d.continuous⟩ hd d.isProperMap w) := by
  have hci (g : K) (z : Y) : c.symm (g • z) = g • c.symm z := by
    apply c.injective
    rw [c.apply_symm_apply, hc, c.apply_symm_apply]
  have hdi (g : K) (z : V) : d.symm (g • z) = g • d.symm z := by
    apply d.injective
    rw [d.apply_symm_apply, hd, d.apply_symm_apply]
  let ci : C(Y, X) := ⟨c.symm, c.symm.continuous⟩
  let di : C(V, U) := ⟨d.symm, d.symm.continuous⟩
  have hcomp : ci.comp k = j.comp di := by
    apply ContinuousMap.ext
    intro z
    apply c.injective
    change c (c.symm (k z)) = c (j (d.symm z))
    rw [c.apply_symm_apply, hsquare, d.apply_symm_apply]
  rw [equivariantSupportTripleKZeroPullback_eq_openPushforward_symm c hc hci,
    equivariantSupportTripleKZeroPullback_eq_openPushforward_symm d hd hdi]
  exact equivariantSupportTripleKZeroOpenPushforward_comp_eq_of_square
    k ci di j hk c.symm.isOpenEmbedding d.symm.isOpenEmbedding hj hke hci hdi hje hcomp w

end AtiyahSinger.ComplexBundle
