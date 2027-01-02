/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Loss
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Pivot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Service
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Install
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Functor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.PinProducts
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.TrayProducts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Sweep.Proof

/-! # The rank law from critical parameters -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Kernel

open Pivot

variable {J : Type} [Fintype J]

omit [Fintype J] in
open scoped Classical in
private lemma peel_last [Finite J]
    (M : HMat (J ⊕ Unit)) (X : QMat (J ⊕ Unit) Empty) (D : HMat Empty)
    (hm : M.ul.PosDef) {c : ℝ} (hc : 0 < c) (hr : M.reduce = .scalar c) :
    Sweep.Peel (M.block X D) (.inr ()) M.ul.det c 0 0 := by
  cases nonempty_fintype J
  refine Sweep.peel_iff.mpr ⟨hc, J, inferInstance, .inl, ?_, ?_⟩
  · rintro (j|q) <;> simp [Set.mem_range]
  let g : Empty ⊕ Unit → Unit := fun _ => ()
  have he : (M.block X D).select (Sweep.peelMap Sum.inl (.inr ())) =
      M.select (Sum.map id g) := by
    ext x y : 2
    rw [HMat.select_apply, HMat.select_apply]
    rcases x with j|(e|q) <;> rcases y with j'|(e'|q') <;>
      first | rfl | cases e | cases e'
  change (let N := (M.block X D).select (Sweep.peelMap Sum.inl (.inr ()))
          N.ul.PosDef ∧ M.ul.det = N.ul.det ∧ N.reduce = .aug 0 0 c)
  rw [he]
  dsimp only
  rw [HMat.ul_select_sum_map, HMat.select_id]
  refine ⟨hm, rfl, ?_⟩
  refine (M.reduce_select (.refl _) g).trans ?_
  rw [hr]
  ext (e|q) (e'|q') : 2
  · cases e
  · cases e
  · cases e'
  · rw [HMat.select_apply]; rfl

open scoped Classical in
private lemma peel_prefix {P : HMat J} (hp : P.PosDef) (q : J)
    (X : QMat (prior q ⊕ Unit) Empty) (D : HMat Empty) :
    Sweep.Peel ((P.select (step q)).block X D) (.inr ())
      (P.select (step q)).ul.det (pivots P q) 0 0 := by
  have hp' := hp.select (step q).injective
  apply peel_last _ _ _ hp'.ul (pivots_pos hp q)
  apply ratio hp'
  rw [← HMat.select_inl, HMat.select_select]
  exact det_step hp q

variable (s : Kit) [s.OfSky] [s.AtomLaw] [s.Calib]
variable {I : Type} [Fintype I] {d : Desk} (f : I ↪ d.I)
    (R : Pins I) (t : R.J ↪ Shade)

open scoped Classical in
private lemma critical_aux
    (hd : d.P.base.PosDef) (hs : Sep (pinTint d.paint) t)
    (hp : (R.res (d.seen f)).PosDef)
    (hp1 : R.res (d.seen f) ≤ 1) :
    len (d.sectionCut s f (R.atom t) ⊓
      ((d.board s).id * s.pinProject R t (pivots (R.res (d.seen f)))).ker) ≤ 0 := by
  let r := pivots (R.res (d.seen f))
  let B := Solo.nil I
  let : IsEmpty B.atom.K := inferInstanceAs (IsEmpty Empty)
  have he : pinArr s d B R t r = (d.board s).id * s.pinProject R t r := by
    rw [pinArr, s.tray_empty, Ob.id_one, mul_one]
  rw [← he]
  refine (ker_sum s ix 1 r _ _ (fun _ => 0) (pin_typed s f B R t hs r)
    (by rw [pinArr_one, src_pinArr]) ?_).trans (by simp)
  intro S j h
  have hr : r j ∈ Set.Ioc (0 : ℝ) 1 := ⟨pivots_pos hp j, pivots_le_one hp hp1 j⟩
  have hk : Keep S j (step j) (.inr ()) := by
    refine ⟨rfl, ?_⟩
    rintro (k|_)
    · exact fun hk => (mem_prior.mp k.property).not_ge (h.before _ hk)
    · exact h.fresh
  apply (pin_loss_le s f B R t hd hs hk r hr
    (m := ((R.res (d.seen f)).select (step j)).ul.det)
    (c := r j) (b := 0) (C := 0) (by rw [res_select]; exact peel_prefix hp j ..)).trans
  rw [s.sweepLaw.bill_zero hr.1 le_rfl, mul_zero]

open scoped Classical in
lemma rankLaw : s.RankLaw where
  len_core := s.len_core_of_calib
  len_joint := s.len_joint_of_calib
  locallyLipschitz_vol := s.locallyLipschitz_vol_of_sky
  critical {d I _ f R t A} j hd hp := by
    have hp1 := R.res_le_one (X := d.seen f) (hd.inv.select f.injective).nonneg
    intro r
    rw [j.canonical s, ← s.tgt_pinProject]
    apply saturate_cylinder s (s.pinProject R t r) (d.core_le s) _
      (critical_aux s f R t hd j.sep hp hp1)
    · rw [Desk.sectionCut, s.len_combine_pins hd, hp.detP_eq, s.tgt_pinProject,
        s.rk_pinWindows R t _ (pivots_pos hp) (pivots_le_one hp hp1),
        Finset.prod_pow, prod_pivots hp]
    · rw [s.src_pinProject, ← s.panel_pins]
      exact Desk.sectionCut_le s f j.sep

end Kernel

end OAI.NumberTheory.BSD.RADCOM.C10
