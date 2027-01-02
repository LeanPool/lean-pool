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
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.SectionsHom
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Construction
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Sections.Consequences

/-! # Consequences of `SectionsTheory` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet

variable {T : Tower} {C : Sheet} {k : Kinds}
  {W V Z : Grid T C} {s : Shape k} {rw : Bool} {m n l : ℝ}
  {f g : Face → HMat ℕ → C.Arr} {F G P : Face} {A : HMat ℕ}

variable [T.Laws] [C.Length] [C.Ab] [C.Linear KB] [C.Complete] [C.HonestMeets]

namespace Hom

variable (h : W.Hom (s.dom rw) Z f)
include h

open scoped Classical in
theorem liftSections_spec (w : W.Laws (s.all rw)) (z : Z.IsGrid s rw n)
    (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.liftSections s Z f F A :ₒ W.X F A ⟶ (Z.sections s).X F A) ∧
    ∀ ⦃N⦄, Star s.Node F N →
      (Z.sections s).res F N A ⊚ W.liftSections s Z f F A =
        f N A ⊚ W.res F N A := by
  unfold liftSections
  split
  · next hn =>
    rw [Z.sections_X hn, Z.sections_res hn]
    exact ⟨h.on hn ha, fun _ i => (h.res hn i.1 i.2 ha).symm⟩
  · refine Classical.epsilon_spec <| (z.isLimit hf ha).lift_arr (Y := W.X F A) (f :=
      fun N => f N A ⊚ W.res F N A)
      (fun _ i => (h.on i.1 ha).comp (w.res_on hf i.1.face i.2 ha)) ?_
    intro N M i j r
    rw [← Arr.comp_assoc, ← h.res i.1 j.1 r ha, Arr.comp_assoc,
      w.res_trans hf i.1.face j.1.face i.2 r ha]

open scoped Classical in
theorem liftSections (w : W.Laws (s.all rw)) (z : Z.IsGrid s rw n) :
    W.Hom (s.all rw) (Z.sections s) (W.liftSections s Z f) where
  on hf ha := (h.liftSections_spec w z hf ha).1
  comm {e} b := by
    have z' := z.sections_regular.toLaws
    have hn : s.IsFace e.tgtF := b.tgtF
    have hb : s.Valid rw e.tgtA := b.tgtA (s.all_closed rw)
    obtain ⟨P, hp⟩ := hn.exists_large hb
    have vs := h.liftSections_spec w z b.srcF b.srcA
    have vt := h.liftSections_spec w z hn hb
    have := z'.res_on hn hp.point.face hp.refines hb
    have := z'.typed b
    have := vt.1
    apply (z.res_mono hp hb).cancel (by wt) (by wt)
    rw [← Arr.comp_assoc, vt.2 ⟨hp.point.node, hp.refines⟩, Arr.comp_assoc,
      ← Arr.comp_assoc _ ((Z.sections s).arrow _)]
    have pn := hp.point.node
    have r := hp.refines
    cases b with
    | wall hf ha hs =>
      simp only [srcF_wall, srcA_wall, tgtF_wall, tgtA_wall, arrow_wall] at r vs ⊢
      rw [w.res_d hf pn.face r ha hs, z'.res_d hf pn.face r ha hs, Z.sections_d pn,
        ← Arr.comp_assoc, h.d pn ha hs, Arr.comp_assoc, ← vs.2 ⟨pn,r⟩, Arr.comp_assoc]
    | mark hf ha hs ht =>
      simp only [srcF_mark, srcA_mark, tgtF_mark, tgtA_mark, arrow_mark] at r vs ⊢
      rw [w.res_mark hf pn.face r ha hs ht, z'.res_mark hf pn.face r ha hs ht, Z.sections_mark pn,
        ← Arr.comp_assoc, h.mark pn ha hs ht, Arr.comp_assoc, ← vs.2 ⟨pn,r⟩, Arr.comp_assoc]
    | res hf hg rf ha =>
      simp only [srcF_res, srcA_res, tgtF_res, tgtA_res, arrow_res] at r vs ⊢
      rw [w.res_trans hf hg pn.face rf r ha, z'.res_trans hf hg pn.face rf r ha,
        vs.2 ⟨pn, r.trans rf⟩]

open scoped Classical in
theorem sections (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n) :
    (W.sections s).Hom (s.all rw) (Z.sections s) (W.sectionsMap s Z f) :=
  (h.agreeNodes_src (W.agree_sections s)).liftSections w.sections_regular.toLaws z

variable (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
include w z

open scoped Classical in
theorem res_sectionsMap (hf : s.IsFace F) (hg : s.Node G) (r : G.Refines F)
    (ha : s.Valid rw A) :
    (Z.sections s).res F G A ⊚ W.sectionsMap s Z f F A =
      f G A ⊚ (W.sections s).res F G A :=
  ((h.agreeNodes_src (W.agree_sections s)).liftSections_spec
    w.sections_regular.toLaws z hf ha).2 ⟨hg,r⟩

open scoped Classical in
theorem sections_mono
    (mono : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).Mono)
    (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.sectionsMap s Z f F A).Mono := by
  obtain ⟨P, hp⟩ := hf.exists_large ha
  have mo := (mono hp.point.node ha).comp (w.res_mono hp ha)
    (((w.isLimit hf ha).on ⟨hp.point.node,hp.refines⟩).tgt.trans
      (h.on hp.point.node ha).src.symm)
  rw [← h.res_sectionsMap w z hf hp.point.node hp.refines ha] at mo
  exact mo.of_comp

open scoped Classical in
theorem vol_le
    (mono : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).Mono)
    (hf : s.IsFace F) (ha : s.Valid rw A) :
    W.vol s F A ≤ Z.vol s F A := by
  have r := (h.sections_mono w z mono hf ha).rk_le
  rw [((h.sections w z).on hf ha).src, ((h.sections w z).on hf ha).tgt] at r
  exact r

end Hom

namespace Iso

variable (i : W.Iso (s.dom rw) Z f)
  (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
include i w z

open scoped Classical in
theorem vol_eq (hf : s.IsFace F) (ha : s.Valid rw A) :
    W.vol s F A = Z.vol s F A := by
  have j := i.symm (s.dom_closed rw) w.typed z.typed
  exact le_antisymm
    (i.toHom.vol_le w z (fun _ _ hn hb => (i.iso hn hb).mono) hf ha)
    (j.toHom.vol_le z w (fun _ _ hn hb => (j.iso hn hb).mono) hf ha)

open scoped Classical in
theorem sections :
    (W.sections s).Iso (s.all rw) (Z.sections s) (W.sectionsMap s Z f) where
  toHom := i.toHom.sections w z
  iso hf ha := by
    have on := (i.toHom.sections w z).on hf ha
    apply (i.toHom.sections_mono w z (fun _ _ hn hb => (i.iso hn hb).mono) hf ha).iso_of_le
    rw [on.src, on.tgt]
    exact (i.vol_eq w z hf ha).ge

end Iso

namespace Hom

section Im

variable (h : W.Hom (s.dom rw) Z f)
  (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
  (mono : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).Mono)
include h w z mono

open scoped Classical in
/-- A section is from the subobject iff it is nodewise. -/
theorem mem_im_sections
    (hf : s.IsFace F) (ha : s.Valid rw A) (x : C.El) :
    x ∈ (W.sectionsMap s Z f F A).im ↔
      x ∈ ((Z.sections s).X F A).full ∧
      ∀ ⦃N⦄, Star s.Node F N → (Z.sections s).res F N A x ∈ (f N A).im := by
  have on := (h.sections w z).on hf ha
  rw [Arr.mem_im, on.src]
  constructor
  · rintro ⟨y, -, rfl⟩
    refine ⟨on.apply_mem _, fun N i => ?_⟩
    rw [← Arr.comp_apply, h.res_sectionsMap w z hf i.1 i.2 ha, Arr.comp_apply]
    exact Arr.apply_mem_im ..
  rintro ⟨hx, hi⟩
  have ex (N) (i : Star s.Node F N) :
      ∃ y ∈ (W.X N A).full, f N A y = (Z.sections s).res F N A x := by
    rw [← (h.on i.1 ha).src]
    exact Arr.mem_im.mp (hi i)
  choose! y hy e using ex
  have cy : W.Compatible (Star s.Node F) A y := by
    refine ⟨hy _, ?_⟩
    intro N M i j r
    apply (mono j.1 ha).inj
    · rw [(h.on j.1 ha).src]
      exact (w.res_on i.1 j.1 r ha).apply_mem _
    · rw [(h.on j.1 ha).src]
      exact hy M j
    rw [← Arr.comp_apply, h.res i.1 j.1 r ha, Arr.comp_apply, e N i, ← Arr.comp_apply,
      (z.isLimit hf ha).res i j r, e M j]
  obtain ⟨y', hy', e'⟩ := (w.isLimit hf ha).lift cy
  refine ⟨y', hy', (z.isLimit hf ha).ext (on.apply_mem _) hx ?_⟩
  intro N i
  rw [← Arr.comp_apply, h.res_sectionsMap w z hf i.1 i.2 ha, Arr.comp_apply, e' i, e N i]

end Im

open scoped Classical in
theorem ker_sections (h : W.Hom (s.dom rw) Z f)
    (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
    (hp : s.Large F P A) (ha : s.Valid rw A) :
    (W.sectionsMap s Z f F A).ker =
      ((W.sections s).res F P A).comap (f P A).ker := by
  have i : Star s.Node F P := ⟨hp.point.node, hp.refines⟩
  have := (w.isLimit hp.face ha).on i
  have := (z.isLimit hp.face ha).on i
  have := h.on hp.point.node ha
  have := (h.sections w z).on hp.face ha
  rwₒ [← (z.res_mono hp ha).ker_comp,
    h.res_sectionsMap w z hp.face hp.point.node hp.refines ha, Arr.ker_comp]

open scoped Classical in
theorem mem_ker_sections (h : W.Hom (s.dom rw) Z f)
    (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
    (hf : s.IsFace F) (ha : s.Valid rw A) (x : C.El) :
    x ∈ (W.sectionsMap s Z f F A).ker ↔
      x ∈ ((W.sections s).X F A).full ∧
      ∀ ⦃N⦄, Star s.Node F N → (W.sections s).res F N A x ∈ (f N A).ker := by
  constructor
  · rw [Arr.mem_ker, ((h.sections w z).on hf ha).src]
    rintro ⟨hx, hz⟩
    refine ⟨hx, fun N i => ?_⟩
    rw [Arr.mem_ker, (h.on i.1 ha).src, ← Arr.comp_apply,
      ← h.res_sectionsMap w z hf i.1 i.2 ha, Arr.comp_apply, hz, map_zero]
    exact ⟨((w.isLimit hf ha).on i).apply_mem _, rfl⟩
  · obtain ⟨P, hp⟩ := hf.exists_large ha
    have i : Star s.Node F P := ⟨hp.point.node, hp.refines⟩
    rintro ⟨hx, hn⟩
    rw [h.ker_sections w z hp ha, Arr.mem_comap, ((w.isLimit hf ha).on i).src]
    exact ⟨hx, hn i⟩

variable (hw : W.Hom (s.dom rw) V f) (hv : V.Hom (s.dom rw) Z g)
  (w : W.IsGrid s rw m) (v : V.IsGrid s rw n) (z : Z.IsGrid s rw l)
  (mono : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).Mono)
  (ex : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → Exact (f F A) (g F A))
include hw hv w v z mono ex

open scoped Classical in
theorem sections_exact (hf : s.IsFace F) (ha : s.Valid rw A) :
    Exact (W.sectionsMap s V f F A) (V.sectionsMap s Z g F A) := by
  refine ⟨((hw.sections w v).on hf ha).tgt.trans ((hv.sections v z).on hf ha).src.symm, ?_⟩
  ext x
  rw [hw.mem_im_sections w v mono hf ha, hv.mem_ker_sections v z hf ha]
  refine and_congr_right' (forall_congr' fun _ => forall_congr' fun i => ?_)
  rw [(ex i.1 ha).eq]

open scoped Classical in
theorem vol_le_add (hf : s.IsFace F) (ha : s.Valid rw A) :
    V.vol s F A ≤ W.vol s F A + Z.vol s F A := by
  have a := (hw.sections w v).on hf ha
  have b := (hv.sections v z).on hf ha
  have c := hw.sections_exact hv w v z mono ex hf ha
  unfold vol
  rw [← a.src, ← b.tgt, ← a.tgt, c.rk_eq]
  exact add_le_add (Arr.len_le_src _) (Arr.len_le_tgt _)

open scoped Classical in
/-- Evaluation cut of sections for the subobject. -/
theorem map_im_res (hp : s.Large F P A) (ha : s.Valid rw A) :
    (f P A).map ((W.sections s).res F P A).im =
      ((V.sections s).res F P A).im ⊓ (f P A).im := by
  have c := hw.sections_exact hv w v z mono ex hp.face ha
  rw [← Arr.im_comp, ← hw.res_sectionsMap w v hp.face hp.point.node hp.refines ha,
    Arr.im_comp, c.eq, hv.ker_sections v z hp ha, Arr.map_comap, (ex hp.point.node ha).eq]

end Hom

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
