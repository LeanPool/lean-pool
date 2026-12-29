/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.FamilyShear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Relative
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.PositiveProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Provider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR

/-! Relative cohomology of stage lines. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable [Fintype I] {F : Type} [Field F]

namespace Scene.Label

open scoped Matrix

variable {s : Stage I} (t : Label s)
variable {u v : BVec} {P : Parallel u} {Q : Parallel v} {E : Finset Γ}

lemma middle_bundle (h : t.B.det < 0) :
    ∃ U : Bundle surf (middle t.B), Shear t.B U ∧
      (U.pull (aff 0 s.Aᵀ)).Realizes t.line 1 := by
  obtain ⟨U,hU⟩ := Line.Relative.realize (t.width.relative_indefinite h) proj_surf
  exact ⟨U,t.width.shear hU, realizes_transpose hU s.A⟩

lemma specialization (q : FiberPt (mp I) F) :
    Wide q.φ (q.fiber t.line) t.B :=
  t.width.wide_aff ..

lemma positive_vanish (h : Pos P E t.B) (q : FiberPt (mp I) F) :
    Subsingleton ((q.fiber t.line + P.Z.base q.φ).H 1) :=
  (((t.specialization q).add (P.width.wide _)).pos h.ample).1 1 (by decide)

lemma negative_vanish (h : Neg Q E t.B) (q : FiberPt (mp I) F) :
    Subsingleton ((q.fiber t.line - Q.Z.base q.φ).H 1) :=
  (((t.specialization q).add (Q.width.wide _).neg).negDef h.ample 1 (by decide) : _)

lemma negative_bundle
    (h : Neg Q E t.B) (j : Fin Q.k) :
    ∃ N : Bundle (mp I) (Fin (-qval t.B v).toNat),
      N.Realizes (t.line.pull ((Q.g j).prod (𝟙 _))) 1 := by
  rw [negative_pull]
  exact Line.Relative.realize ((t.width.pull_path ..).relative_neg _ _ h.val_neg) proj_M

end Scene.Label

namespace Stack.ValidAt

variable {w : I → ℤ} {s : Stack w} {T : Matrix I I ℤ}

lemma vanish (h : s.ValidAt T) (hs : T.IsSymm) (i : Fin s.k)
    (q : FiberPt (mp I) F) :
    Subsingleton ((q.fiber (s.testLine T i)).H 1) :=
  (((h.isTwist hs i).degree_family _ _ q).pos (h.pos i)).1 1 (by decide)

end Stack.ValidAt
end OAI.NumberTheory.BSD.RADCOM.C11EC
