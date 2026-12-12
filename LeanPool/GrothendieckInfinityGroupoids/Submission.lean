/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GrothendieckInfinityGroupoids.GlobularSum
public import LeanPool.GrothendieckInfinityGroupoids.Homotopy
public import LeanPool.GrothendieckInfinityGroupoids.Topological
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nonempty_of_hasPushouts.{u, v} :
    ∀ {K : Type u} [CategoryTheory.Category.{v, u} K]
      [CategoryTheory.Limits.HasPushouts.{v, u} K]
      (D : LeanPool.GrothendieckInfinityGroupoids.CoglobularObject.{u, v} K),
      Nonempty (LeanPool.GrothendieckInfinityGroupoids.GlobularSums D) :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.GlobularSums.nonempty_of_hasPushouts

public theorem problem_exists_inverse.{u, v, w} :
    ∀ (C : LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.{u, v})
      (X :
        CategoryTheory.Functor.{u, w, v, w + 1}
          (LeanPool.GrothendieckInfinityGroupoids.GlobularExtension.Obj.{v, u}
              C.toGlobularExtension)ᵒᵖ
          (Type w))
      {n : ℕ} (c : C.Cell X (n + 1)),
      ∃ (c' : C.Cell X (n + 1)),
        C.cellSrc X n c' = C.cellTgt X n c ∧ C.cellTgt X n c' = C.cellSrc X n c :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.exists_inverse

public theorem problem_exists_comp.{u, v, w} :
    ∀ (C : LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.{u, v})
      (X :
        CategoryTheory.Functor.{u, w, v, w + 1}
          (LeanPool.GrothendieckInfinityGroupoids.GlobularExtension.Obj.{v, u}
              C.toGlobularExtension)ᵒᵖ
          (Type w)),
      LeanPool.GrothendieckInfinityGroupoids.IsGlobularPresheaf C.toGlobularExtension X →
        ∀ {n : ℕ} (u v : C.Cell X (n + 1)),
          C.cellTgt X n u = C.cellSrc X n v →
            ∃ (w : C.Cell X (n + 1)),
              C.cellSrc X n w = C.cellSrc X n u ∧ C.cellTgt X n w = C.cellTgt X n v :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.exists_comp

public theorem problem_cellJoined_equivalence.{u, v, w} :
    ∀ {C : LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.{u, v}}
      {X :
        CategoryTheory.Functor.{u, w, v, w + 1}
          (LeanPool.GrothendieckInfinityGroupoids.GlobularExtension.Obj.{v, u}
              C.toGlobularExtension)ᵒᵖ
          (Type w)},
      LeanPool.GrothendieckInfinityGroupoids.IsGlobularPresheaf C.toGlobularExtension X →
        ∀ (n : ℕ), Equivalence (C.CellJoined X n) :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.cellJoined_equivalence

public theorem problem_comp.{u, v, w} :
    ∀ {C : LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.{u, v}}
      {X Y Z :
        CategoryTheory.Functor.{u, w, v, w + 1}
          (LeanPool.GrothendieckInfinityGroupoids.GlobularExtension.Obj.{v, u}
              C.toGlobularExtension)ᵒᵖ
          (Type w)},
      LeanPool.GrothendieckInfinityGroupoids.IsGlobularPresheaf C.toGlobularExtension Z →
        ∀ {φ : X ⟶ Y} {ψ : Y ⟶ Z},
          C.IsWeakEquivalence φ →
            C.IsWeakEquivalence ψ → C.IsWeakEquivalence (CategoryTheory.CategoryStruct.comp φ ψ) :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.PseudoCoherator.IsWeakEquivalence.comp

public theorem problem_isGlobularPresheaf_piPresheaf.{u, v} :
    ∀ (C : LeanPool.GrothendieckInfinityGroupoids.GlobularExtension.{u, v})
      (R : CategoryTheory.Functor.{v, 0, u, 1} C.Obj TopCat),
      LeanPool.GrothendieckInfinityGroupoids.IsGlobularFunctor C
          LeanPool.GrothendieckInfinityGroupoids.stdDisks R →
        ∀ (X : TopCat.{0}),
          LeanPool.GrothendieckInfinityGroupoids.IsGlobularPresheaf C
            ((LeanPool.GrothendieckInfinityGroupoids.piPresheaf C R).obj X) :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.isGlobularPresheaf_piPresheaf

public theorem problem_cellJoined_zero_piPresheaf_iff.{u, v} :
    ∀ {C : LeanPool.GrothendieckInfinityGroupoids.GlobularExtension.{u, v}}
      {R : CategoryTheory.Functor.{v, 0, u, 1} C.Obj TopCat}
      (hR :
        LeanPool.GrothendieckInfinityGroupoids.IsGlobularFunctor C
          LeanPool.GrothendieckInfinityGroupoids.stdDisks R)
      {X : TopCat.{0}} (a b : R.obj (C.disks.disk 0) ⟶ X),
      C.CellJoined ((LeanPool.GrothendieckInfinityGroupoids.piPresheaf C R).obj X) 0 a b ↔
        Joined (LeanPool.GrothendieckInfinityGroupoids.cellPoint hR a)
          (LeanPool.GrothendieckInfinityGroupoids.cellPoint hR b) :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.cellJoined_zero_piPresheaf_iff

public theorem problem_bijectiveOnComponents_piPresheaf_iff.{u, v} :
    ∀ {C : LeanPool.GrothendieckInfinityGroupoids.GlobularExtension.{u, v}}
      {R : CategoryTheory.Functor.{v, 0, u, 1} C.Obj TopCat},
      LeanPool.GrothendieckInfinityGroupoids.IsGlobularFunctor C
          LeanPool.GrothendieckInfinityGroupoids.stdDisks R →
        ∀ {X Y : TopCat.{0}} (f : X ⟶ Y),
          C.BijectiveOnComponents
              ((LeanPool.GrothendieckInfinityGroupoids.piPresheaf C R).map f) ↔
            Function.Bijective (LeanPool.GrothendieckInfinityGroupoids.mapZerothHomotopy f) :=
  _root_.LeanPool.GrothendieckInfinityGroupoids.bijectiveOnComponents_piPresheaf_iff
