/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Twist
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.Presentation

/-!
Box product ample twists: high extension, presentations,
separation of variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

section Box

variable [Fintype I] (x : I → (X ⟶ M))

/-- Exterior product of twice theta in the given coordinate system. -/
def boxL : Line X := ∑ i, (2 • theta).pull (x i)

lemma pull_boxL (f : Y ⟶ X) :
    (boxL x).pull f = boxL (fun i => f ≫ x i) := by
  rw [boxL, boxL, line_pull_sum]
  simp_rw [← Line.pull_comp]

lemma boxL_eq :
    boxL x = 2 • ∑ i, theta.pull (x i) := by
  simp only [boxL, Line.pull_nsmul, Finset.smul_sum]

/-- Exterior products of sections, in the `n`th box twist. -/
def boxGen (n : ℕ) (s : I → (n • (2 • theta)).sects) : X.Fn :=
  ∏ i, (x i).comap (s i).val

lemma boxGen_mem (n : ℕ) (s : I → (n • (2 • theta)).sects) :
    boxGen x n s ∈ (n • boxL x).sects := by
  rw [boxGen, boxL, Finset.smul_sum]
  apply Line.prod_mem
  intro i _
  rw [← Line.pull_nsmul]
  exact Line.comap_mem _ _ (s i).property

end Box

instance : IsIso (axes (axis (I := I))) := inferInstanceAs (IsIso (𝟙 _))

open Filter

/-- Properties of box-product ample twists on powers of the curve: presentability, spanning by box
generators and injectivity statements. -/
class AmpleFacts : Prop where
  presentable (I : Type) [Fintype I] : C11.Presentable (mp I)
  span {X : Space KB} {I : Type} [Fintype I] (x : I → (X ⟶ M)) [IsIso (axes x)]
      (n : ℕ) :
      (n • boxL x).sects.restrictScalars KB =
        Submodule.span KB (Set.range (boxGen x n))
  mono {X : Space KB} {I : Type} [Fintype I] (x : I → (X ⟶ M)) [IsIso (axes x)]
      {a : Type} [Fintype a] [DecidableEq a] (U : Bundle X a) :
      ∀ᶠ n : ℕ in atTop, ∃ d : ℕ,
        ∃ f ∈ U.hom ((Bundle.free X (Fin d)).twist (n • boxL x)), Mat.SplitMono f
  epi {X : Space KB} {I : Type} [Fintype I] (x : I → (X ⟶ M)) [IsIso (axes x)]
      {a : Type} [Fintype a] [DecidableEq a] (U : Bundle X a) :
      ∀ᶠ n : ℕ in atTop, ∃ d : ℕ,
        ∃ f ∈ ((Bundle.free X (Fin d)).twist (-(n • boxL x))).hom U, Mat.SplitEpi f
  extend {X : Space KB} {I : Type} [Fintype I] (x : I → (X ⟶ M)) [IsIso (axes x)]
      {a b c : Type} [Fintype a] [DecidableEq a]
      [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
      {U : Bundle X a} {V : Bundle X b} (W : Bundle X c)
      {f} (hf : f ∈ U.hom V) (he : Mat.SplitMono f) :
      ∀ᶠ n : ℕ in atTop, ∀ g ∈ U.hom (W.twist (n • boxL x)),
        ∃ h ∈ V.hom (W.twist (n • boxL x)), h * f = g
  lift {X : Space KB} {I : Type} [Fintype I] (x : I → (X ⟶ M)) [IsIso (axes x)]
      {a b c : Type} [Fintype a] [DecidableEq a]
      [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
      {U : Bundle X a} {V : Bundle X b} (W : Bundle X c)
      {f} (hf : f ∈ U.hom V) (he : Mat.SplitEpi f) :
      ∀ᶠ n : ℕ in atTop, ∀ g ∈ (W.twist (-(n • boxL x))).hom V,
        ∃ h ∈ (W.twist (-(n • boxL x))).hom U, f * h = g

end OAI.NumberTheory.BSD.RADCOM.C11EC
