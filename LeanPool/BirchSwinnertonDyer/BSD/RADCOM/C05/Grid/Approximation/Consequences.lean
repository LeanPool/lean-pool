/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.SectionsHom
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.TestOps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Operations
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Approximation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Construction
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.SectionsHom.Consequences

/-! # Consequences of `SectionsTheory`, `VolumeTheory` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet Filter Topology

variable {k : Kinds}

variable {s : Shape k} {F G : Face} {A : HMat ℕ} {rw : Bool} {m : ℝ}
  {T : Tower} {C : Sheet} {W Z : Grid T C}

variable [T.Laws] [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]

variable [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Compatible KB]

theorem IsGrid.vol_tensorLeft (w : W.IsGrid s rw m) (X : C.Ob)
    (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.tensorLeft X).vol s F A = X.rk * W.vol s F A := by
  obtain ⟨q⟩ := VolumeTheory.exists_tests hf
  refine tendsto_nhds_unique (q.tendsto (w.tensorLeft X) ha)
    (((q.tendsto w ha).const_mul _).congr fun n => ?_)
  exact ((q.valid n).len_tensorLeft w.typed ha X).symm

theorem IsGrid.vol_tensorRight (w : W.IsGrid s rw m) (X : C.Ob)
    (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.tensorRight X).vol s F A = W.vol s F A * X.rk := by
  obtain ⟨q⟩ := VolumeTheory.exists_tests hf
  refine tendsto_nhds_unique (q.tendsto (w.tensorRight X) ha)
    (((q.tendsto w ha).mul_const _).congr fun n => ?_)
  exact ((q.valid n).len_tensorRight w.typed ha X).symm

namespace Iso

variable {n : ℝ} {X : C.Ob}
  {f : Face → HMat ℕ → C.Arr}
  (i : (W.tensorRight X).Iso (s.dom rw) Z f)
  (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
include i w z

/-- Tensor compatibility of sections. At nodes the components are the given
ones (`liftSections_node`). -/
theorem sections_tensorRight :
    ((W.sections s).tensorRight X).Iso (s.all rw) (Z.sections s)
      (((W.sections s).tensorRight X).liftSections s Z f) := by
  have h := i.toHom.agreeNodes_src ((W.agree_sections s).tensorRight X)
  have wt := w.sections_regular.toLaws.tensorRight (s.all_closed rw) X
  refine ⟨h.liftSections wt z, ?_⟩
  intro F A hf ha
  change s.IsFace F at hf
  obtain ⟨P, large⟩ := hf.exists_large ha
  obtain ⟨on, ev⟩ := h.liftSections_spec wt z hf ha
  have mo : (((W.sections s).tensorRight X).res F P A).Mono :=
    (w.res_mono large ha).mul (Ob.mono_id _)
  have prod := (i.iso large.point.node ha).mono.comp mo
    ((wt.res_on hf large.point.face large.refines ha).tgt.trans
      (h.on large.point.node ha).src.symm)
  rw [← ev ⟨large.point.node, large.refines⟩] at prod
  apply prod.of_comp.iso_of_le
  rw [on.src, on.tgt, tensorRight_X, Ob.rk_mul]
  change Z.vol s F A ≤ W.vol s F A * X.rk
  rw [← w.vol_tensorRight X hf ha, i.vol_eq (w.tensorRight X) z hf ha]

theorem map_im_res_tensorRight (hf : s.IsFace F) (hg : s.Node G) (r : G.Refines F)
    (ha : s.Valid rw A) :
    (f G A).map (((W.sections s).res F G A).im * X.full) =
      ((Z.sections s).res F G A).im := by
  have t := i.sections_tensorRight w z
  have eq := t.res hf hg.face r ha
  rw [liftSections_node _ _ _ hg] at eq
  have e : (((W.sections s).tensorRight X).res F G A).im =
      ((W.sections s).res F G A).im * X.full := by
    change ((W.sections s).res F G A * X.id).im = _
    rw [Arr.im_mul, Ob.im_id]
  rw [← e, ← Arr.im_comp, eq, (t.iso hf ha).epi.im_comp]
  exact (t.on hf ha).tgt.trans (z.sections_regular.res_on hf hg.face r ha).src.symm

end Iso
end OAI.NumberTheory.BSD.RADCOM.C05.Grid
