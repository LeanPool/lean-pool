/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part1Remaining
import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part2Above
import LeanPool.AbstractElementaryCategoricity.Section7.GeneralProposition7Part3
import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme
import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sCfProjectMixed
import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWpTransfer
import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftFree
import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedTrans
import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType

/-! # Projection isolation -/

@[expose] public section

namespace AEC.SchemeProjection

universe u
open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- Restrict the retained tuple along the supplied coordinate map. -/
def RetainedOver.marginal {μ} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (t : P.RetainedOver hμ X) {α β : Type u} (e : t.idx ≃ α ⊕ β) : P.RetainedOver hμ X :=
  { t with idx := α, val := fun j => t.val (e.symm (.inl j)) }

private theorem same_marginal {μ} {hμ : μ ∈ D.eligible} {X : D.Object μ hμ}
    {t s : TupleOver K S' D hμ X} {I α β : Type u} {a : t.idx ≃ I} {b : s.idx ≃ I}
    (h : SameGaloisType t s a b) (e : I ≃ α ⊕ β) :
    SameGaloisType (t.marginal (a.trans e)) (s.marginal (b.trans e)) (Equiv.refl α)
      (Equiv.refl α) := by
  obtain ⟨l, hl, H, f, g, hf, hg, comm, val⟩ := h
  exact ⟨l, hl, H, f, g, hf, hg, comm, fun j => val (e.symm (.inl j))⟩

/-- For an extension along the image of a full arrow, a free marginal forces the joint
extension to be free: lift its type and apply same-level Lemma 7.2 before projecting back. -/
theorem isolated_on_image [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (hD : IsWorkingPackage D) (cmp : P.Comparison)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass C.eligible R) :
    ∃ T, EligibleSubclass R T ∧ ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ C.eligible) (X Y : C.Object μ hμ)
      (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ Y)) (hf : C.permitted X Y f)
      (p : P.RetainedOver hμ X) (s : TupleOver K S' D (P.levels hμ) (P.obj Y))
      (a : p.idx ≃ s.idx) {α β : Type u} (e : p.idx ≃ α ⊕ β),
      p.ν = μ → s.ν = μ → #p.idx < μ → IsRelativelyIsolated p.toFull e →
      SameGaloisType p.toProj (s.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf)) a
        (Equiv.refl _) →
      General.IsTiedFreeMixed (P.arr X Y f hf) (p.toProj.marginal e)
        (s.marginal (a.symm.trans e)) (Equiv.refl α) →
      General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj s a := by
  have hRD : EligibleSubclass D.eligible R := ⟨fun _ h => P.levels (hR.1 h), hR.2⟩
  obtain ⟨U, hU, tail, _, _, reflRes, tied, _⟩ := infra_9_1_remaining C D hC hD P cmp R hR
  obtain ⟨V, hV, onto⟩ := P.surjectiveOnTypes hC hD R hR
  obtain ⟨F, hF, force⟩ := infra_72_tied_of_isolated_scheme C hC R hR
  obtain ⟨A, hA, amalg⟩ := infra_79s_amalgam_subclass D hD R hRD
  refine ⟨(U ∩ V) ∩ (F ∩ A), (hU.inter hV).inter (hF.inter hA), ?_⟩
  rintro μ ⟨⟨u, v⟩, l, d⟩ hμ X Y f hf p s a α β e hp hs hi iso extn free
  let g := P.arr X Y f hf
  have hg := P.arr_permitted X Y f hf
  have ha := amalg μ d (P.levels hμ)
  have hsidx : #s.idx < μ := (mk_congr a).symm.trans_lt hi
  obtain ⟨t, et, ht, mt⟩ := onto μ v hμ Y s hsidx
  let z : P.RetainedOver hμ Y := { t with idx := s.idx, val := fun j => t.val (et.symm j) }
  have mz : SameGaloisType z.toProj s (Equiv.refl s.idx) (Equiv.refl _) := by
    obtain ⟨k, hk, H, f₁, f₂, h₁, h₂, sq, vals⟩ := mt
    exact ⟨k, hk, H, f₁, f₂, h₁, h₂, sq, vals⟩
  have lifted := (reflRes μ u μ u X Y f hf p z a hp hsidx).mpr
    (infra_79s_trans_at hD ha hs hp.le ht.le extn (infra_79s_sameGalois_restrict g hg mz).symm)
  let b := a.symm.trans e
  have hm : SameGaloisType (z.toProj.marginal b) (s.marginal b) (Equiv.refl α) (Equiv.refl α) :=
    same_marginal mz b
  have hα : #α < μ := (mk_le_of_injective (e.symm.injective.comp
    (Sum.inl_injective (β := β)))).trans_lt hi
  have zFree : General.IsTiedFreeMixed g (p.toProj.marginal e) (z.toProj.marginal b)
    (Equiv.refl α) :=
    infra_79s_tiedFreeMixed_right_congr g _ _ free hm.symm hα hs.ge ht.ge
  have fullMarg := (tied μ u μ u le_rfl X Y f hf (p.marginal P e) (z.marginal P b)
    (Equiv.refl α) hp ht hα).mpr zFree
  have fullJoint := force X Y f hf p.toFull z.toFull a e rfl l hi hp ht iso lifted fullMarg
  have projJoint := (tied μ u μ u le_rfl X Y f hf p z a hp ht hi).mp fullJoint
  have H := infra_79s_tiedFreeMixed_right_congr g
    (q := p.toProj) (qB := z.toProj) (qB' := s) a (Equiv.refl s.idx) projJoint mz hi ht.ge hs.ge
  exact (Equiv.trans_refl a) ▸ H

/-- At sufficiently closed levels a comparison projection preserves relative isolation of a
bounded retained joint tuple. Corollary 9.2 embeds the bad extension into a projected base;
free extension along this embedding preserves its free marginal and its nonfree joint. -/
theorem projects_isolation [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (hD : IsWorkingPackage D) (cmp : P.Comparison)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass C.eligible R) :
    ∃ T, EligibleSubclass R T ∧ ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ C.eligible) (X : C.Object μ hμ)
      (p : P.RetainedOver hμ X) {α β : Type u} (e : p.idx ≃ α ⊕ β),
      p.ν = μ → #p.idx < μ → IsRelativelyIsolated p.toFull e → IsRelativelyIsolated p.toProj e := by
  have hRD : EligibleSubclass D.eligible R := ⟨fun _ h => P.levels (hR.1 h), hR.2⟩
  obtain ⟨I, hI, image⟩ := P.isolated_on_image hC hD cmp R hR
  obtain ⟨U, hU, tail, embed⟩ := infra_9_2_above C D hC hD P cmp R hR
  obtain ⟨_, V, hV, alt⟩ := general_proposition_7_3 D hD R hRD
  obtain ⟨F, hF, lift⟩ := infra_79s_lift_free D hD R hRD
  obtain ⟨J, hJ, coord⟩ := infra_713s_cf_project_mixed D hD R hRD
  obtain ⟨A, hA, amalg⟩ := infra_79s_amalgam_subclass D hD R hRD
  refine ⟨((I ∩ U) ∩ V) ∩ ((F ∩ J) ∩ A),
    ((hI.inter hU).inter hV).inter ((hF.inter hJ).inter hA), ?_⟩
  rintro μ ⟨⟨⟨i, u⟩, v⟩, ⟨l, j⟩, d⟩ hμ X p α β e hp hi iso
  rcases alt μ v _ p.toProj e hp hi with ⟨⟨_, _, _, frag⟩, _⟩ | ⟨bad, _⟩
  · exact IsRelativelyIsolated.of_fragment frag
  obtain ⟨B, f, hf, q, a, hq, extn, marg, nonfree⟩ := bad
  obtain ⟨Y, g, hg, k, hk, square⟩ := embed μ u X B f hf
  have sq : f.comp k = P.arr X Y g hg := SystemArrow.ext square
  have hqidx : #q.idx < μ := (mk_congr a).symm.trans_lt hi
  obtain ⟨H, b, hb, val, restricts, tied⟩ := lift μ μ l l _ _ le_rfl k hk q hq hqidx
  let s := asTuple b hb val
  let m := a.symm.trans e
  have tm : General.IsTiedFreeMixed k (q.marginal m) (s.marginal m) (Equiv.refl α) :=
    coord μ μ j j _ _ le_rfl k hk q s (Equiv.refl _) hq hqidx rfl tied
      (fun t => m.symm (.inl t)) (m.symm.injective.comp Sum.inl_injective)
  have mf : General.IsTiedFreeMixed (P.arr X Y g hg) (p.toProj.marginal e) (s.marginal m)
    (Equiv.refl α) := by
    rw [← sq]
    exact infra_79s_tied_trans hD f hf k hk _ _ _ _ _ le_rfl le_rfl marg tm
  have ex : SameGaloisType p.toProj (s.restrict (P.arr X Y g hg)
    (P.arr_permitted X Y g hg)) a (Equiv.refl _) := by
    have res := infra_79s_sameGalois_restrict f hf restricts
    have ht := infra_79s_trans_at hD (amalg μ d (P.levels hμ)) (p := p.toProj) (r1 :=
      q.restrict f hf)
      (r2 := (s.restrict k hk).restrict f hf) hq hp.le le_rfl extn res
    obtain ⟨ρ, hρ, Z, x, y, hx, hy, comm, vals⟩ := ht
    refine ⟨ρ, hρ, Z, x, y, hx, hy, fun w => ?_, vals⟩
    ext t
    change x.onVertex w (p.toProj.incl.onVertex w t) =
      y.onVertex w (b.onVertex w ((P.arr X Y g hg).onVertex w t))
    rw [← sq]
    exact DFunLike.congr_fun (comm w) t
  have joint := image μ i hμ X Y g hg p s a e hp rfl hi iso ex mf
  rw [← sq] at joint
  have back := infra_713s_tiedFreeMixed_restrict f k hk p.toProj hi s a joint
  have free := infra_79s_tiedFreeMixed_right_congr f (q := p.toProj) (qB := s.restrict k hk)
    (qB' := q) a (Equiv.refl q.idx) back restricts.symm hi le_rfl hq.ge
  exact (nonfree ((Equiv.trans_refl a) ▸ free)).elim

end AEC.SchemeProjection
