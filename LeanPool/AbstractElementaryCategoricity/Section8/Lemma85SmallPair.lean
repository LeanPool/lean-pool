/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Countable
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sDescent
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRpFamily

/-! # Small marked pairs containing prescribed entries for Lemma 8.5 -/

@[expose] public section

namespace AEC.MarkedChain85.RawUnion

universe u

open Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

/-- In a commuting square inside a marked pair, the lifted mark realizes the
prescription over the smaller base, without requiring the smaller pair to be marked. -/
theorem realizes_of_square (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {M : MarkedPair K S W P} (hap : AmalgamationAt W M.hμ)
    {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} (hle : ν ≤ M.μ)
    {A V : W.Object ν hν} (a : ObjectArrow A M.X) (t : ObjectArrow V M.Y) (g : ObjectArrow A V)
    (ha : W.permitted A M.X a) (ht : W.permitted V M.Y t) (hg : W.permitted A V g)
    (hs : g.comp t = a.comp M.incl) (b : M.bIdx → Occurrence K S (W.asSystem hν V))
    (hb : ∀ i, t.mapOcc (b i) = M.b i) :
    ∃ e, SameGaloisType (asTuple g hg b) (P.assign hν A) e (Equiv.refl _) := by
  let e := (P.arity hν A).trans (P.arity M.hμ M.X).symm
  let p := (P.assign M.hμ M.X).restrict a ha
  have hr : SameGaloisType (asTuple g hg b) p M.realEq (Equiv.refl _) := by
    obtain ⟨ρ, hρ, H, l, r, hl, hr, hc, hv⟩ := M.realizes
    change ObjectArrow M.Y H at l
    have hc' : M.incl.comp l = (P.assign M.hμ M.X).incl.comp r := SystemArrow.ext hc
    refine ⟨ρ, hρ, H, t.comp l, r, W.comp _ _ ht hl, hr, ?_, fun i => ?_⟩
    · have h : g.comp (t.comp l) = (a.comp (P.assign M.hμ M.X).incl).comp r := by
        rw [← SystemArrow.comp_assoc, hs, SystemArrow.comp_assoc, hc', SystemArrow.comp_assoc]
      exact fun v => congrArg (fun z => z.onVertex v) h
    · exact (congrArg l.mapOcc (hb _)).trans (hv i)
  have h := infra_79s_trans_at hW hap (p := asTuple g hg b) (r1 := p) (r2 := P.assign hν A)
    (P.assign_level M.hμ M.X) hle ((P.assign_level hν A).le.trans hle) hr (hTA _ _ a ha).1.symm
  exact ⟨M.realEq.trans e.symm, infra_79s_sameGalois_reindex h e.symm _ _
    (fun i => Equiv.symm_trans_apply M.realEq e.symm i) (fun i => (e.symm_apply_apply i).symm)⟩

/-- A subpair of a large marked pair with the *specified* base and top images.
Unlike an abstract downward Löwenheim--Skolem witness, this includes a marked
arrow and both prescribed sets, so successive choices can retain all old entries. -/
theorem infra_85_small_marked_cover [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ {ν : Cardinal.{u}} (_hν : ν ∈ W.eligible) (M : MarkedPair K S W P),
        ν ∈ R → M.μ ∈ R → ν ≤ M.μ →
        ∀ (s : Set (Occurrence K S (W.asSystem M.hμ M.X)))
          (t : Set (Occurrence K S (W.asSystem M.hμ M.Y))), #s ≤ ν → #t ≤ ν →
          ∃ (N : MarkedPair K S W P) (m : MarkedArrow K S W P N M),
            N.μ = ν ∧ s ⊆ Set.range m.onX.mapOcc ∧ t ⊆ Set.range m.onY.mapOcc := by
  obtain ⟨Rd, hd, descend⟩ := infra_79s_descent W hW T5 hT5
  obtain ⟨Rr, hr, family⟩ := infra_79s_rp_family W hW T5 hT5
  obtain ⟨Ra, ha, amalg⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨_, (hd.inter hr).inter ha, ?_⟩
  rintro ν hν M ⟨⟨hνd, hνr⟩, -⟩ ⟨⟨hMd, hMr⟩, hMa⟩ hle s t hs ht
  have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity _ _)).symm
  have hν0 := W.eligible_infinite _ hν
  have hm := (lt_aleph0_of_finite M.bIdx).trans_le hν0
  obtain ⟨ι, r, hp, hι, hfix⟩ := family ν M.μ hνr hMr hν M.hμ hle M.X M.Y M.incl M.incl_arrow
  obtain ⟨A, V, g, hg, hsq, hA, hV, hR⟩ := exists_retraction_closed_pair (hν := hν)
    hW.2.1 hW.1 hle M.incl M.incl_arrow hι.le r s hs (t ∪ Set.range M.b)
    ((mk_union_le _ _).trans (add_le_of_le hν0 ht (mk_range_le.trans hm.le)))
  have hmarks (i) : ∃ o, V.into.mapOcc o = M.b i := hV (Or.inr (Set.mem_range_self i))
  choose b hb using hmarks
  obtain ⟨e, he⟩ := realizes_of_square hW hTA (amalg _ hMa _) hle A.into V.into g
    A.permitted V.permitted hg hsq b hb
  have hdom := descend ν M.μ hνd hMd hν M.hμ hle M.X M.Y A.obj V.obj A.into V.into M.incl g
    A.permitted V.permitted M.incl_arrow hg (fun v => (congrArg (fun a => a.onVertex v) hsq).symm)
    r hι hp hfix (by
      intro v i x
      obtain ⟨⟨w, y⟩, heq⟩ := hR i ⟨_, Set.mem_range_self (⟨v, x⟩ : Occurrence K S _), rfl⟩
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.mp heq
      exact ⟨y, eq_of_heq heq⟩) b M.b hm (fun i => (hb i).symm)
    (fun c hc => M.dominated _ c (hc.trans_le hle))
  let N : MarkedPair K S W P := ⟨ν, hν, A.obj, V.obj, g, hg, M.bIdx, b, e, he, hdom⟩
  exact ⟨N, ⟨A.into, V.into, A.permitted, V.permitted, hsq, Equiv.refl _, hb⟩,
    rfl, hA, fun x hx => hV (Or.inl hx)⟩

end AEC.MarkedChain85.RawUnion
