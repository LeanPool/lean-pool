/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Sections
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.Arrows
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.Shape

/-!
# Morphisms and sections

Nodes-to-sections extension and left exactness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet

variable {T : Tower} {C : Sheet} {k : Kinds}
  {W V Z : Grid T C} {s : Shape k} {rw : Bool} {m n l : ℝ}
  {f g : Face → HMat ℕ → C.Arr} {F G P : Face} {A : HMat ℕ}

open scoped Classical in
/-- Morphism into sections extended from nodes. -/
def liftSections (W : Grid T C) (s : Shape k) (Z : Grid T C)
    (f : Face → HMat ℕ → C.Arr) (F : Face) (A : HMat ℕ) : C.Arr :=
  if s.Node F then f F A
  else @Classical.epsilon _ ⟨f F A⟩ fun g =>
    (g :ₒ W.X F A ⟶ (Z.sections s).X F A) ∧
    ∀ ⦃N⦄, Star s.Node F N →
      (Z.sections s).res F N A ⊚ g = f N A ⊚ W.res F N A

open scoped Classical in
/-- Induced morphism on sections. -/
def sectionsMap (W : Grid T C) (s : Shape k) (Z : Grid T C)
    (f : Face → HMat ℕ → C.Arr) : Face → HMat ℕ → C.Arr :=
  (W.sections s).liftSections s Z f

open scoped Classical in
theorem liftSections_node (W Z : Grid T C) (f) (hf : s.Node F) (A) :
    W.liftSections s Z f F A = f F A :=
  ite_eq_left hf

open scoped Classical in
theorem sectionsMap_node (W Z : Grid T C) (f) (hf : s.Node F) (A) :
    W.sectionsMap s Z f F A = f F A :=
  ite_eq_left hf

open scoped Classical in
theorem AgreeNodes.arrow {d} (a : W.AgreeNodes d Z) {e : Edge T} (h : d e.srcF) :
    W.arrow e = Z.arrow e := by
  cases e <;> simp only [srcF_wall, srcF_mark, srcF_res] at h
  · rw [arrow_wall, arrow_wall, a.d_eq h]
  · rw [arrow_mark, arrow_mark, a.mark h]
  · rw [arrow_res, arrow_res, a.res h]

open scoped Classical in
theorem Hom.agreeNodes_src {D : GridDom} (h : W.Hom D Z f) (a : V.AgreeNodes D.Node W) :
    V.Hom D Z f where
  on hn ha := by rw [a.X hn]; exact h.on hn ha
  comm b := by rw [a.arrow b.srcF, h.comm b]

variable [T.Laws] [C.Length] [C.Ab] [C.Linear KB] [C.Complete] [C.HonestMeets]

namespace Hom

variable (h : W.Hom (s.dom rw) Z f)
include h

variable (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
include w z

end Hom

namespace Iso

variable (i : W.Iso (s.dom rw) Z f)
  (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
include i w z

end Iso

namespace Hom

section Im

variable (h : W.Hom (s.dom rw) Z f)
  (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
  (mono : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).Mono)
include h w z mono

end Im

variable (hw : W.Hom (s.dom rw) V f) (hv : V.Hom (s.dom rw) Z g)
  (w : W.IsGrid s rw m) (v : V.IsGrid s rw n) (z : Z.IsGrid s rw l)
  (mono : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).Mono)
  (ex : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → Exact (f F A) (g F A))
include hw hv w v z mono ex

end Hom

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
