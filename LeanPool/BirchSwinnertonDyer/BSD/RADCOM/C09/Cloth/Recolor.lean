/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Cloth.Net

/-! # Retagging and recoloring tapes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Weaver
open Sheet Ob Arr Cut Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}

section Retag
variable (L) (r s t w : ℝ)

open scoped Classical in
/-- Canonical retagging. -/
def retag (r s w : ℝ) : W.C.Arr :=
  (L.spool w).enter s ⊚ ((L.spool w).enter r).inv

open scoped Classical in
theorem retag_on : L.retag r s w :ₒ (L.tape r w).obj ⟶ (L.tape s w).obj := by
  change _ :ₒ (L.spool w).tag r ⟶ (L.spool w).tag s
  unfold retag
  constructor <;> simp

open scoped Classical in
theorem iso_retag : (L.retag r s w).Iso :=
  (iso_enter ..).comp (iso_enter ..).inv (by simp)

open scoped Classical in
theorem retag_self : L.retag r r w = (L.tape r w).obj.id := by
  rw [retag, (iso_enter ..).comp_inv, tgt_enter]; rfl

open scoped Classical in
theorem retag_enter : L.retag r s w ⊚ (L.spool w).enter r = (L.spool w).enter s := by
  rw [retag, comp_assoc, (iso_enter ..).inv_comp, src_enter, comp_id]; simp

open scoped Classical in
theorem retag_comp : L.retag s t w ⊚ L.retag r s w = L.retag r t w := by
  rw [show L.retag r s w = _ from retag.eq_def L r s w, ← comp_assoc, retag_enter]; rfl

open scoped Classical in
/-- Retagging on generic fiber. -/
def retagG (r s w : ℝ) : W.G.Arr :=
  W.η.arr (L.retag r s w)

open scoped Classical in
theorem retagG_on : L.retagG r s w :ₒ W.η.ob (L.tape r w).obj ⟶ W.η.ob (L.tape s w).obj :=
  W.η.arr_on (L.retag_on ..)

open scoped Classical in
theorem iso_retagG : (L.retagG r s w).Iso :=
  W.η.iso_arrT (L.iso_retag ..)

open scoped Classical in
theorem retagG_enter : L.retagG r s w ⊚ (W.η.ob (L.spool w)).enter r =
    (W.η.ob (L.spool w)).enter s := by
  rw [retagG, ← W.η.arr_enterT, ← W.η.arr_compT, retag_enter, W.η.arr_enterT]
  exact (tgt_enter ..).trans (L.retag_on r s w).src.symm

open scoped Classical in
theorem retagG_mask (l h) :
    (L.retagG r s w).map (L.mask r w l h) = L.mask s w l h := by
  rw [mask, ← Arr.map_comp, retagG_enter]; rfl

open scoped Classical in
theorem retagG_ker (P) :
    (L.retagG r s w).map ((L.tape r w).ker P) = (L.tape s w).ker P := by
  change (L.retagG r s w).map (((W.η.ob (L.spool w)).enter r).map (L.ker w P)) = _
  rw [← Arr.map_comp, retagG_enter]; rfl

open scoped Classical in
theorem retagG_shade (P) :
    (L.retagG r s w).map ((L.shade r w).ker P) = (L.shade s w).ker P := by
  change (L.retagG r s w).map (((W.η.ob (L.spool w)).enter r).map (L.second w P)) = _
  rw [← Arr.map_comp, retagG_enter]; rfl

open scoped Classical in
theorem retagG_diag [L.Ready] (r' s' w') (P) :
    (L.retagG r s w * L.retagG r' s' w').map ((L.tape r w).diag (L.tape r' w') P) =
      (L.tape s w).diag (L.tape s' w') P :=
  (Ready.algebra ..).map_iso (Ready.basic ..) (Ready.basic ..)
    (L.retagG_on ..) (L.iso_retagG ..) (L.retagG_ker _ _ _)
    (L.retagG_on ..) (L.iso_retagG ..) (L.retagG_ker _ _ _) P

end Retag

namespace Cloth
variable (c : L.Cloth ι) (d : ι ↪ ℝ)

open scoped Classical in
omit [W.Strict] in
@[simp] theorem recolor_width : (c.recolor d).width = c.width := rfl
open scoped Classical in
omit [W.Strict] in
@[simp] theorem recolor_color : (c.recolor d).color = d := rfl
open scoped Classical in
omit [W.Strict] in
theorem recolor_pull (f : J ↪ ι) :
    (c.recolor d).pull f = (c.pull f).recolor (f.trans d) := rfl

open scoped Classical in
/-- Change color in one slot. -/
def dye (i : ι) : W.C.Arr := L.retag (c.color i) (d i) (c.width i)
open scoped Classical in
/-- The image under `W.η` of the dye arrow at index `i`. -/
def dyeG (i : ι) : W.G.Arr := W.η.arr (c.dye d i)

open scoped Classical in
theorem dye_on (i) : c.dye d i :ₒ (c.slot i).obj ⟶ ((c.recolor d).slot i).obj :=
  L.retag_on ..

open scoped Classical in
theorem iso_dye (i) : (c.dye d i).Iso := L.iso_retag ..

open scoped Classical in
theorem dyeG_on (i) : c.dyeG d i :ₒ c.fiber i ⟶ (c.recolor d).fiber i :=
  W.η.arr_on (c.dye_on ..)

open scoped Classical in
theorem iso_dyeG (i) : (c.dyeG d i).Iso := W.η.iso_arrT (c.iso_dye ..)

open scoped Classical in
theorem pairwise_dye : Pairwise (Commute on c.dye d) := by
  intro i j hij
  apply commute_of_apart
  · rw [(c.dye_on d i).src, (c.dye_on d j).src]
    exact c.apart hij
  · rw [(c.dye_on d i).tgt, (c.dye_on d j).tgt]
    exact (c.recolor d).apart hij

open scoped Classical in
theorem dyeG_mask (i l h) :
    (c.dyeG d i).map (c.mask i l h) = (c.recolor d).mask i l h :=
  L.retagG_mask ..

open scoped Classical in
theorem dyeG_needle (b i P) :
    (c.dyeG d i).map (c.needle b i P) = (c.recolor d).needle b i P := by
  cases b
  · exact L.retagG_ker ..
  · exact L.retagG_shade ..

open scoped Classical in
theorem dyeG_diag [L.Ready] (i j P) :
    (c.dyeG d i * c.dyeG d j).map ((c.slot i).diag (c.slot j) P) =
      ((c.recolor d).slot i).diag ((c.recolor d).slot j) P :=
  L.retagG_diag ..

variable [Finite ι]

open scoped Classical in
/-- Recolor the product. -/
def paint : W.C.Arr := batch (c.dye d)
open scoped Classical in
/-- The image under `W.η` of the paint arrow. -/
def paintG : W.G.Arr := W.η.arr (c.paint d)

open scoped Classical in
theorem paint_on : c.paint d :ₒ c.obj ⟶ (c.recolor d).obj := by
  constructor
  · rw [paint,batch,src_ten]
    exact Finset.ten_congr' (fun i _ => (c.dye_on d i).src)
  · rw [paint,batch,tgt_ten]
    exact Finset.ten_congr' (fun i _ => (c.dye_on d i).tgt)

open scoped Classical in
theorem iso_paint : (c.paint d).Iso :=
  iso_ten fun i _ => c.iso_dye d i

open scoped Classical in
theorem paint_self : c.paint c.color = c.obj.id := by
  rw [obj, batch, id_ten]
  exact Finset.ten_congr' (fun i _ => L.retag_self ..)

open scoped Classical in
theorem paint_comp (e : ι ↪ ℝ) : (c.recolor d).paint e ⊚ c.paint d = c.paint e := by
  rw [paint, batch, paint, batch, ten_comp_ten]
  · exact Finset.ten_congr' (fun i _ => L.retag_comp ..)
  · exact fun i _ => (c.dye_on d i).tgt.trans ((c.recolor d).dye_on e i).src.symm

open scoped Classical in
theorem paint_reindex [Finite J] (h : Function.Surjective f) :
    c.paint d = (c.pull f).paint (f.trans d) :=
  batch_reindex (c.pairwise_dye d) h

open scoped Classical in
theorem paint_split [Finite J] [Finite K] (e : Divides f g) :
    c.paint d = (c.pull f).paint (f.trans d) * (c.pull g).paint (g.trans d) :=
  batch_split (c.pairwise_dye d) e

open scoped Classical in
theorem paint_peel [Finite J] {i} (e : Removes i f) :
    c.paint d = c.dye d i * (c.pull f).paint (f.trans d) :=
  batch_peel (c.pairwise_dye d) e

open scoped Classical in
theorem paint_pair {i j} (h : i ≠ j) :
    c.paint d = c.dye d i * c.dye d j *
      (c.erase₂ i j).paint ((Function.Embedding.subtype _).trans d) :=
  batch_peel_pair (c.pairwise_dye d) h

open scoped Classical in
theorem paintG_on : c.paintG d :ₒ c.baseOb ⟶ (c.recolor d).baseOb :=
  W.η.arr_on (c.paint_on ..)

open scoped Classical in
theorem iso_paintG : (c.paintG d).Iso := W.η.iso_arrT (c.iso_paint ..)

open scoped Classical in
theorem paintG_batch : c.paintG d = batch (c.dyeG d) :=
  Finset.map_ten' _ W.η.arr_one W.η.arr_mulT _ _

open scoped Classical in
theorem paintG_peel [Finite J] {i} (e : Removes i f) :
    c.paintG d = c.dyeG d i * (c.pull f).paintG (f.trans d) := by
  rw [paintG, c.paint_peel d e, W.η.arr_mulT]; rfl

open scoped Classical in
theorem paintG_pair {i j} (h : i ≠ j) :
    c.paintG d = c.dyeG d i * c.dyeG d j *
      (c.erase₂ i j).paintG ((Function.Embedding.subtype _).trans d) := by
  rw [paintG, c.paint_pair d h, W.η.arr_mulT, W.η.arr_mulT]; rfl

open scoped Classical in
theorem paintG_full : (c.paintG d).map c.full = (c.recolor d).full := by
  change (c.paintG d).map c.baseOb.full = (c.recolor d).baseOb.full
  rw [map_full (c.paintG_on d).src, (c.iso_paintG d).epi.im, (c.paintG_on d).tgt]

open scoped Classical in
theorem paintG_map_batch {u : ι → W.G.Cut} (h : ∀ i, u i ≤ (c.fiber i).full) :
    (c.paintG d).map (batch u) = batch (fun i => (c.dyeG d i).map (u i)) := by
  rw [paintG_batch]
  refine Arr.map_ten fun i _ => ?_
  rw [(c.dyeG_on d i).src]; exact h i

open scoped Classical in
theorem paintG_cyl {i U} (hu : U ≤ (c.fiber i).full) :
    (c.paintG d).map (c.cyl i U) = (c.recolor d).cyl i ((c.dyeG d i).map U) := by
  rw [c.cyl_peel (removesSubtype i), c.paintG_peel d (removesSubtype i), map_mul_cut]
  · rw [paintG_full]; rfl
  · rw [(c.dyeG_on d i).src]; exact hu
  · rw [(paintG_on ..).src]; exact le_rfl

variable [L.Ready]

open scoped Classical in
theorem paintG_kAt (b) [L.Mode b] (i P) :
    (c.paintG d).map (c.kAt b i P) = (c.recolor d).kAt b i P := by
  rw [kAt, c.paintG_cyl d (c.needle_le ..), c.dyeG_needle]; rfl

open scoped Classical in
theorem paintG_kAll (b) [L.Mode b] (F) :
    (c.paintG d).map (c.kAll b F) = (c.recolor d).kAll b F := by
  rw [kAll, c.paintG_map_batch d (fun _ => c.needle_le ..)]
  simp_rw [c.dyeG_needle]; rfl

open scoped Classical in
theorem paintG_kernels (F) :
    (c.paintG d).map (c.kernels F) = (c.recolor d).kernels F :=
  c.paintG_kAll d false F

open scoped Classical in
theorem paintG_shades [L.Shaded] (F) :
    (c.paintG d).map (c.shades F) = (c.recolor d).shades F :=
  c.paintG_kAll d true F

open scoped Classical in
theorem paintG_edge {i j} (h : i ≠ j) (P) :
    (c.paintG d).map (c.edge i j P) = (c.recolor d).edge i j P := by
  rw [edge, c.paintG_pair d h, map_mul_cut]
  · rw [dyeG_diag, paintG_full]; rfl
  · rw [src_mul, (c.dyeG_on d i).src, (c.dyeG_on d j).src]; exact c.diag_le ..
  · rw [(paintG_on ..).src]; exact le_rfl

open scoped Classical in
omit [L.Ready] in
theorem paintG_len {X} (h : X ≤ c.full) : len ((c.paintG d).map X) = len X := by
  apply (c.iso_paintG d).mono.len_map
  rw [(c.paintG_on d).src]; exact h

variable [W.Metric]

open scoped Classical in
theorem paintG_sec (E) : (c.paintG d).map (c.sec E) = (c.recolor d).sec E := by
  unfold sec
  rw [(c.iso_paintG d).mono.map_meets, c.paintG_full]
  exact congrArg _ (funext fun ij => c.paintG_edge d ij.property _)

open scoped Classical in
theorem len_sec_recolor (E) : len ((c.recolor d).sec E) = len (c.sec E) := by
  rw [← c.paintG_sec, c.paintG_len d (c.sec_le E)]

open scoped Classical in
theorem len_sec_eq {e : L.Cloth ι} (h : c.width = e.width) (E) :
    len (c.sec E) = len (e.sec E) := by
  have eq : c.recolor e.color = e := Cloth.ext rfl h
  rw [← c.len_sec_recolor e.color, eq]

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
