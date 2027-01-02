/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Root

/-!
# Slot programs

Program for a word of site slots at a cursor. This extends `Root` by allowing
a coefficient of rank other than one, with corresponding normalization.

The operators `rename`, `peel` transport a left-hand subword template
contravariantly to the whole word (resp. reindexed, with a spectator).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

/-- Geometry and coefficient at the cursor. -/
structure Prog (s : Kit) (Ω : Samples) where
  /-- The site geometry at the cursor. -/
  geo : SiteGeo Ω
  /-- The coefficient object at the cursor, of positive rank. -/
  Cf : s.N.Ob
  pos : 0 < Cf.rk
  /-- Normalizing factor. Kept in data to distinguish root programs definitionally. -/
  wt (C : Type) : ℝ := Cf.rk ^ Nat.card C
  wt_eq (C) : wt C = Cf.rk ^ Nat.card C := by intros; rfl

variable {s : Kit} {Ω : Samples}

/-- The program of a root, with unit coefficient and weight one. -/
@[instance_reducible] def Root.prog (r : Root s) : Prog s r.Ω where
  geo := r.geo
  Cf := r.Cf
  pos := by rw [r.rk_Cf]; exact zero_lt_one
  wt _ := 1
  wt_eq C := by rw [r.rk_Cf, one_pow]

namespace Prog
variable (g : Prog s Ω)

theorem wt_pos (C : Type) : 0 < g.wt C := g.wt_eq C ▸ pow_pos g.pos _

/-- The scale of the program on the word `C` with coefficient `Y`. -/
abbrev scale (C : Type) [Fintype C] (Y : s.N.Ob) : Scale s :=
  ⟨g.Cf.letter C Y, g.wt C, g.wt_pos C⟩

/-- The type of templates on the word `C`: terms on the repeated pins over the letter coefficient.
-/
abbrev Tpl (C : Type) [Fintype C] (Y : s.N.Ob) :=
  Term s (g.geo.P.repeat C) (g.Cf.letter C Y)

/-- The template given by the external cut `U`. -/
def exterior (C : Type) [Fintype C] (Y : s.N.Ob) (U : s.N.Cut) : g.Tpl C Y :=
  Term.extCut s _ _ ((Finset.univ.ten fun _ : C => g.Cf).full * U)

variable {C D C' J : Type} [Fintype C] [Fintype D] [Fintype C'] [Fintype J]
variable {Y : s.N.Ob}

/-- The stage of the program at the placement `a` with coefficient `Y`. -/
abbrev stage (a : D ↪ C) (Y : s.N.Ob) :
    Stage s (Ω.power C) (a : D → C) :=
  ⟨g.geo.word a, g.scale C Y⟩

/-- The image of a template under the arrow `f` on the external coefficient. -/
def image (Z : s.N.Ob) (f : s.N.Arr) (T : g.Tpl C Y) : g.Tpl C Z :=
  T.map _ (g.Cf.withCoeff C f)

/-- The preimage of a template under the arrow `f` on the external coefficient. -/
def preimage (Z : s.N.Ob) (f : s.N.Arr) (T : g.Tpl C Y) : g.Tpl C Z :=
  T.comap _ (g.Cf.withCoeff C f)

/-- The template amplified by an extra external coefficient `Z`. -/
def amp (Z : s.N.Ob) (T : g.Tpl C Y) : g.Tpl C (Y * Z) :=
  (T.amp Z).cast (g.Cf.letter_mul C Y Z).symm

/-- The template with its slots renamed by the equivalence `e`. -/
def rename (e : C ≃ J) (T : g.Tpl C Y) : g.Tpl J Y :=
  (T.lift (g.geo.P.repeatEmb e.toEmbedding)).map _ (g.Cf.rename e Y).inv

/-- The template on a left subword transported to the whole word with spectator coefficient `Z`. -/
def peel (e : C ⊕ C' ≃ J) (Z : s.N.Ob) (T : g.Tpl C Y) : g.Tpl J (Y * Z) :=
  ((T.lift (g.geo.P.repeatEmb (Function.Embedding.inl.trans e.toEmbedding))).amp
    (g.Cf.letter C' Z)).map _ (g.Cf.peel e Y Z).inv

end Prog
end OAI.NumberTheory.BSD.RADCOM.C10
