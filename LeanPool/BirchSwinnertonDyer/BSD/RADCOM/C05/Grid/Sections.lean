/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Foundations
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.CompleteCongr
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Spec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof

/-! # Completion of grids by sections -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet

variable {k : Kinds} {T : Tower} {C : Sheet}

open scoped Classical in
/-- The section grid is regular, its objects are limits over the node star, and restrictions at
large faces are monomorphisms. -/
structure SectionsSpec [C.Linear KB] (W : Grid T C) (s : Shape k) (rw : Bool) : Prop where
  regular : (W.sections s).Regular (s.all rw)
  limit {F A} : s.IsFace F → s.Valid rw A →
    W.IsLimit (Star s.Node F) A ((W.sections s).X F A)
      (fun G => (W.sections s).res F G A)
  mono {F P A} : s.Large F P A → s.Valid rw A →
    ((W.sections s).res F P A).Mono

open scoped Classical in
/-- The statement that every grid on a suitable sheet satisfies the section specification. -/
class SectionsTheory : Prop where
  spec {k : Kinds} {T : Tower} [T.Laws] {C : Sheet}
    [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]
    {W : Grid T C} {s : Shape k} {rw m} :
    W.IsGrid s rw m → W.SectionsSpec s rw

variable {W : Grid T C} {s : Shape k} {rw : Bool} {m : ℝ}
variable {F G P : Face} {A B : HMat ℕ}

section Nodes
variable (W)

open scoped Classical in
/-- Agreement at nodes. -/
theorem agree_sections (s : Shape k) : (W.sections s).AgreeNodes s.Node W :=
  W.agreeNodes_complete _

open scoped Classical in
theorem sections_X (hf : s.Node F) : (W.sections s).X F = W.X F :=
  (W.agree_sections s).X hf

open scoped Classical in
theorem sections_wall (hf : s.Node F) : (W.sections s).wall F = W.wall F :=
  (W.agree_sections s).wall hf

open scoped Classical in
theorem sections_d (hf : s.Node F) : (W.sections s).d F = W.d F :=
  (W.agree_sections s).d_eq hf

open scoped Classical in
theorem sections_mark (hf : s.Node F) : (W.sections s).mark F = W.mark F :=
  (W.agree_sections s).mark hf

open scoped Classical in
theorem sections_res (hf : s.Node F) : (W.sections s).res F = W.res F :=
  (W.agree_sections s).res hf

open scoped Classical in
@[simp] theorem sections_idem (s : Shape k) : (W.sections s).sections s = W.sections s :=
  W.complete_idem _

open scoped Classical in
@[simp] theorem vol_sections [C.Length] (s : Shape k) : (W.sections s).vol s = W.vol s := by
  unfold vol
  rw [sections_idem]

end Nodes

variable [C.Length]

open scoped Classical in
theorem vol_nonneg (W : Grid T C) (s : Shape k) (F : Face) (A : HMat ℕ) :
    0 ≤ W.vol s F A := Ob.rk_nonneg _

open scoped Classical in
theorem ratio_eq_one_iff (hm : 0 < m) (hp : 0 < s.cap F A) :
    W.ratio s m F A = 1 ↔ W.vol s F A = m * s.cap F A := by
  rw [ratio, div_eq_one_iff_eq (mul_pos hm hp).ne']

variable [T.Laws] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]

namespace IsGrid

variable (g : W.IsGrid s rw m)
include g

end IsGrid

namespace IsGrid

variable (g : W.IsGrid s rw m)
include g

open scoped Classical in
omit [T.Laws] [C.Complete] [C.HonestMeets] [C.Ab] in
theorem ratio_nonneg (hf : s.IsFace F) (A) : 0 ≤ W.ratio s m F A :=
  div_nonneg (W.vol_nonneg ..) (mul_nonneg g.mass_nonneg (hf.cap_nonneg A))

end IsGrid

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
