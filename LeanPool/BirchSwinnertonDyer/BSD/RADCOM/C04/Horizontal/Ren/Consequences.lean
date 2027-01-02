/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.RenDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.UnaryAPI
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Ren
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.BlockLA
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Ren.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Positive.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Integral
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Lin
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Ren
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof

/-! # Consequences of `MarkerAPI` -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet

variable {s t : Finset ℕ} {A B : HMat ℕ} {P Q : QMat ℕ ℕ} {f g : ℕ → ℕ}

variable (W : Coh) [W.Coords] (E : Curve)

lemma hpull_cut (ha : A.PD s) (hp : CanPull A P) :
    W.hpull E A (QMat.diagId s * P) = W.hpull E A P := by
  rw [← W.hpull_comp E (CanPull.diagId ha) (by rw [ha.on.pull_diagId]; exact hp),
    W.hpull_diagId E ha, ha.on.pull_diagId, Arr.comp_id (W.hpull_on ..).src]

lemma hpull_congr (ha : A.PD s) (hp : CanPull A P) (hq : CanPull A Q)
    (he : QMat.diagId s * P = QMat.diagId s * Q) :
    W.hpull E A P = W.hpull E A Q := by
  rw [← W.hpull_cut E ha hp, ← W.hpull_cut E ha hq, he]

lemma hren_eq (ha : A.PD s) (hf : CanRen s f) :
    W.hren E A f = W.hpull E A (.selectOn s f) := by
  rw [hren, ha.epsilon]
  apply W.lift_eta (W.neutral_horiz E ha).bundle (W.neutral_horiz E (hf.pd ha)).bundle
  rw [ha.on.ren_eq]
  exact W.hpull_on ..

lemma hren_eq_of_subset (ha : A.PD s) (hf : CanRen t f) (h : s ⊆ t) :
    W.hren E A f = W.hpull E A (.selectOn t f) := by
  rw [W.hren_eq E ha (hf.mono h),
    ← W.hpull_cut E ha (hf.pull_of_subset ha h), QMat.diagId_mul_selectOn,
    Finset.inter_eq_left.mpr h]

lemma hren_id (ha : A.PD s) :
    W.hren E A id = (W.horiz E A).id := by
  rw [W.hren_eq E ha (.id s), QMat.selectOn_id, W.hpull_diagId E ha]

lemma hren_comp (ha : A.PD s) (hf : CanRen s f) (hg : CanRen (s.image f) g) :
    W.hren E (A.ren f) g ⊚ W.hren E A f = W.hren E A (g ∘ f) := by
  have hm : Set.MapsTo f s (s.image f) := fun _ hi => Finset.mem_image_of_mem _ hi
  have hg' := hg.pull (hf.pd ha)
  rw [W.hren_eq E ha hf, W.hren_eq E (hf.pd ha) hg, W.hren_eq E ha (hg.comp hf)]
  rw [ha.on.ren_eq] at hg' ⊢
  rw [W.hpull_comp E (hf.pull ha) hg', QMat.selectOn_mul hm]

lemma hren_inv (ha : A.PD s) (hf : CanRen s f) (h : Set.LeftInvOn g f s) :
    W.hren E (A.ren f) g ⊚ W.hren E A f = (W.horiz E A).id := by
  rw [W.hren_comp E ha hf (hf.inv h), W.hren_congr E ha (f := g ∘ f) (g := id) h,
    W.hren_id E ha]

lemma hren_iso (ha : A.PD s) (hf : CanRen s f) : (W.hren E A f).Iso := by
  let g := Function.invFunOn f (s : Set ℕ)
  have h : Set.LeftInvOn g f s := hf.inj.leftInvOn_invFunOn
  refine ⟨Arr.mono_of_left_inv (g := W.hren E (A.ren f) g) ?_,
    Arr.epi_of_right_inv (g := W.hren E (A.ren f) g) ?_⟩
  · rw [W.hren_inv E ha hf h, src_hren]
  · have h' := W.hren_inv E (hf.pd ha) (hf.inv h) (CanRen.rightInv h)
    rw [HMat.ren_ren, ha.on.ren_congr (f := g ∘ f) (g := id) h, HMat.ren_id] at h'
    rw [h', tgt_hren]

lemma hren_tensor (ha : A.PD s) (hb : B.PD t) (hd : Disjoint s t)
    (hf : CanRen (s ∪ t) f) :
    W.hren E (A+B) f = W.hren E A f * W.hren E B f := by
  rw [W.hren_eq E (ha.add_union hb) hf, W.hren_eq_of_subset E ha hf Finset.subset_union_left,
    W.hren_eq_of_subset E hb hf Finset.subset_union_right]
  have hs := hf.mono Finset.subset_union_left
  have ht := hf.mono Finset.subset_union_right
  refine W.hpull_tensor E ha hb hd hf.integral ?_ ?_ (hf.disjoint hd) hs.card.symm ht.card.symm
  · rw [← (ha.on.mono Finset.subset_union_left).ren_eq]; exact hs.pd ha
  · rw [← (hb.on.mono Finset.subset_union_right).ren_eq]; exact ht.pd hb

lemma Map.arr_hren {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
    (E : Curve) (ha : A.PD s) (hf : CanRen s f) :
    F.c.arr (W.hren E A f) = V.hren E A f := by
  rw [W.hren_eq E ha hf, V.hren_eq E ha hf, F.arr_hpull E (hf.pull ha)]

lemma hren_mark (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {x}
    (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B - A)) (hf : CanRen s f) :
    W.hren T.E B f ⊚ W.mark T A B x =
      W.mark T (A.ren f) (B.ren f) (T.ren f x) ⊚ W.hren T.E A f := by
  rw [W.hren_eq _ ha hf, W.hren_eq _ hb hf, ha.on.ren_eq, hb.on.ren_eq,
    T.ren_eq hx (hb.on.sub ha.on) hf.color]
  refine W.hpull_mark T ha hb hx hf.integral hf.card.symm ?_ ?_
  · rw [← ha.on.ren_eq]; exact hf.pd ha
  · rw [← hb.on.ren_eq]; exact hf.pd hb

open CategoryTheory AG.Space

lemma deck_hren (ha : A.PD s) (hf : CanRen s f)
    {x : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) :
    W.deck E (A.ren f) x ⊚ W.hren E A f =
      W.hren E A f ⊚ W.deck E A (x ≫ E.lin kbI color color (.selectOn s f)) := by
  rw [W.hren_eq E ha hf, ha.on.ren_eq]
  exact W.deck_hpull E (hf.pull ha) hx

lemma deck_cut (ha : A.PD s)
    {x : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) :
    W.deck E A x = W.deck E A (x ≫ E.lin kbI color color (.diagId s)) := by
  have h := W.deck_hpull E (CanPull.diagId ha) hx
  rwa [W.hpull_diagId E ha, ha.on.pull_diagId, Arr.comp_id (W.deck_on ..).src,
    Arr.id_comp (W.deck_on ..).tgt] at h

lemma deck_congr (ha : A.PD s)
    {x y : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) (hy : IsOfFinAddOrder y)
    (he : ∀ i ∈ s, x ≫ E.axis KB color i = y ≫ E.axis KB color i) :
    W.deck E A x = W.deck E A y := by
  rw [W.deck_cut E ha hx, W.deck_cut E ha hy]
  apply congrArg (W.deck E A)
  apply Curve.axes_ext
  intro i
  rw [Category.assoc, Category.assoc, E.lin_axis_diagId]
  split
  · exact he i (by assumption)
  · rw [Hom.comp_zero, Hom.comp_zero]

end OAI.NumberTheory.BSD.RADCOM.Coh
