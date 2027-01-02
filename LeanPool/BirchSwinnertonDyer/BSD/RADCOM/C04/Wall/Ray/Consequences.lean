/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Shift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Ray
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.RayProof

/-! # Consequences of `WallRayTheory` -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

namespace WallRep

variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
  {A : HMat ℕ} {p q : Wall J} {v : QRow ℕ} {a c t : ℝ}
variable [ℓ.Strict] [Nontrivial J]

theorem Grows.mono (g : W.Grows D ℓ p.v)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (hA : D.Valid A) (hp : D.Step p) : (W.d p A).Mono :=
  (g hA).mono dc loc l cv hA hp

theorem Regular.lex (r : W.Regular D ℓ)
    (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D) : W.Lex D :=
  fun _ _ _ hA hp => cv.pullback dc r.isLocal l (r.shape hA hp.ray) hA hp

theorem Regular.lex_iff_cover (r : W.Regular D ℓ)
    (dc : D.Closed) (l : W.Laws D) : W.Lex D ↔ W.Cover D :=
  ⟨r.cover dc l, r.lex dc l⟩

theorem Regular.markLex_iff_cover (r : W.Regular D ℓ)
    (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D)
    {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} [T.BasicLaws]
    (pc : D.MarkClosed P) (ps : D.MarkSteps P) (ml : W.MarkLaws D P m) :
    m.Lex D P ↔ W.MarkCover D P m :=
  ⟨r.markCover dc pc ps ml, r.markLex dc l cv pc ps ml⟩

end WallRep
end OAI.NumberTheory.BSD.RADCOM
