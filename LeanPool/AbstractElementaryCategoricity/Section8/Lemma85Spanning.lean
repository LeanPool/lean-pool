/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Recursion

/-!
# Whole-base transfer for tuples spanning the chain

A tuple not contained in one stage is transferred by `infra_85_countable_transfer`
when the chain has a cofinal `ω`-sequence of stages. Otherwise induction on
cofinality supplies marked unions at the proper limits of a cofinal subchain.
-/

@[expose] public section

namespace AEC

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

namespace MarkedChain85.RawUnion

private def TransferAtCof (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (μ δ : Cardinal.{u}) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [Nonempty I], Order.cof I = δ →
    ∀ (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
      (j : General.ObjectArrow U.X B) (hj : W.permitted U.X B j)
      (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
      SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
        (Equiv.refl _) (Equiv.refl _) → AllDominated j hj _ b → U.TransfersTo B j hj b

/-- Choose the eligible levels before inducting on cofinality. The induction
hypothesis marks the actual raw union of each nonempty proper prefix. The
small comparison chain keeps a permitted arrow at level `ν`; the final
retractions compare only the mark and the requested tuple, of total size `< ν`. -/
theorem infra_85_uncountable_transfer [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) →
        AllDominated j hj _ b →
        (¬ ∃ s : ℕ → I, Monotone s ∧ ∀ x, ∃ n, x ≤ s n) →
        ∀ (α : Type u) (d : α → Occurrence K S (W.asSystem C.eligible U.Y)),
          #α < μ → ¬ U.InOneStage d → U.TransfersTupleTo B j hj b d := by
  classical
  obtain ⟨Cl⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨Rs, hs, stage⟩ := infra_85_requested_stage hW harr hfix hiso hTA hcompIso hElig T5 hT5
  obtain ⟨Rl, hl, descend⟩ := infra_85_mark_limit_square hW hTA T5 hT5
  obtain ⟨Rt, ht, types⟩ := infra_85_types_of_retractions hW T5 hT5 Cl
  obtain ⟨Rr, he, hsub, ret⟩ := infra_72s_ret_subclass W hW T5 hT5
  have hr : EligibleSubclass T5 Rr := ⟨hsub, he.2⟩
  have hcl : EligibleSubclass T5 (testingClosed Cl Order.succ) := by
    refine ⟨fun _ h => h.1.1, fun κ => ?_, testingClosed_countablySupClosed Cl hT5.2.2 _⟩
    obtain ⟨μ, hκ, h, h0, hg⟩ :=
      general_closedTail_under Cl.P T5 hT5.2.1 hT5.2.2 Order.succ κ
    exact ⟨μ, hκ, h, h0, hg⟩
  let R := ((Rs ∩ Rl) ∩ Rt) ∩ testingClosed Cl Order.succ
  have hR : EligibleSubclass T5 R := ((hs.inter hl).inter ht).inter hcl
  obtain ⟨Rm, hm, mark⟩ := infra_85_union_mark_subclass hW hTA T5 hT5
  obtain ⟨Rc, hc, compare⟩ := infra_85_comparison_object (P := P) hW T5 hT5 Cl
  obtain ⟨Ro, ho, one⟩ := infra_85_stage_transfer hW hTA T5 hT5
  refine ⟨_, ((hR.lim.inter hr).inter (hm.inter hc)).inter ho, ?_⟩
  rintro μ ⟨⟨⟨⟨hμR, hlim⟩, hμr⟩, hμm, hμc⟩, hμo⟩
  obtain ⟨⟨⟨hμs, hμl⟩, hμt⟩, -⟩ := hμR
  have small {κ : Cardinal.{u}} (hκ : κ < μ) : ∃ ν ∈ R, κ < ν ∧ ν < μ := by
    have hn : (R ∩ Set.Iio μ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h0 : sSup (∅ : Set Cardinal.{u}) = μ := h ▸ hlim.1
      rw [csSup_empty] at h0
      exact hlim.2.ne (bot_eq_zero'.symm.trans h0)
    obtain ⟨ν, ⟨hν, hle⟩, hlt⟩ := exists_lt_of_lt_csSup hn (hlim.1.symm ▸ hκ)
    exact ⟨ν, hν, hlt, hle⟩
  have allCof (δ : Cardinal.{u}) : TransferAtCof W P μ δ := by
    induction δ using WellFoundedLT.induction with
    | ind δ ih =>
      intro I _ _ hδ C U B j hj b hb hd α d hα
      have hmU := mark μ hμm I C U
      by_cases hspan : U.InOneStage d
      · exact one μ hμo I C U B j hj b hmU hb hd α d hα hspan
      obtain ⟨ν, hνR, hαν, hνμ⟩ := small hα
      have hν := hT5.1 (hR.1 hνR)
      obtain ⟨⟨⟨hνs, hνl⟩, hνt⟩, hνcl⟩ := hνR
      obtain ⟨J, _, _, _, s, hs, hcof, hcard, hprefix⟩ := regular_cofinal_subchain I
      have hJ : #J ≤ ν := hcard.le.trans ((U.cof_le_of_spans d hspan).trans hαν.le)
      have : NoMaxOrder J := ⟨fun k => by
        by_contra! hk
        apply hspan
        have avail a : d a ∈ Set.range (U.legY (s k)).mapOcc := by
          obtain ⟨i, y, hy⟩ := U.coversY (d a).1 (d a).2
          obtain ⟨_, ⟨l, rfl⟩, hi⟩ := hcof i
          exact U.range_legY_mono (hi.trans (hs.monotone (hk l)))
            ⟨⟨_, y⟩, congrArg (Sigma.mk (d a).1) hy⟩
        exact ⟨s k, fun a => (avail a).choose, fun a => (avail a).choose_spec⟩⟩
      have makePrefix (k : J) : ∃ D : U.MarkedPrefix, Nonempty (Set.Iio k) →
          Set.range D.x.mapOcc = ⋃ i : Set.Iio k, Set.range (U.legX (s i.val)).mapOcc ∧
          Set.range D.y.mapOcc = ⋃ i : Set.Iio k, Set.range (U.legY (s i.val)).mapOcc := by
        by_cases hn : Nonempty (Set.Iio k)
        · let := hn
          let s' (i : Set.Iio k) := s i.val
          have hs' : Monotone s' := fun _ _ h => hs.monotone h
          have hlt := (hprefix k).trans_eq hδ
          have hsize := (hprefix k).le.trans ((U.cof_le_of_spans d hspan).trans hα.le)
          let C' := C.subchain s' hs' hsize
          obtain ⟨V⟩ := C'.rawUnion_nonempty hW.1
          obtain ⟨e, he⟩ := mark μ hμm _ C' V
          obtain ⟨B', j', hj', b', hd', hb'⟩ := compare μ hμc _ C' V
          have ht' := ih _ ((Order.cof_le_cardinalMk (Set.Iio k)).trans_lt hlt) _ rfl C' V B' j'
            hj' b' hb' hd'
          have hdom := V.dominated_of_transfer hW (ret μ hμr).1 hd' ht'
          obtain ⟨x, y, hx, hy, sq, -, -, rx, ry, mk⟩ := U.subchain_legs s' hs' hsize V
          exact ⟨⟨V.toMarked e he hdom, rfl, x, y, hx, hy, sq, C.markEquiv (s' C'.origin), mk⟩,
            fun _ => ⟨rx, ry⟩⟩
        · exact ⟨U.stagePrefix (s k), fun h => (hn h).elim⟩
      choose D hD using makePrefix
      have rt (k : J) := exists_retractions85 (D k).level hνμ.le (ret μ hμr).2
        ((D k).x.comp U.incl) (W.comp _ _ (D k).hx U.incl_arrow)
      let r k := (rt k).some
      obtain ⟨rT⟩ := exists_retractions85 rfl hνμ.le (ret μ hμr).2 U.incl U.incl_arrow
      obtain ⟨rB⟩ := exists_retractions85 rfl hνμ.le (ret μ hμr).2 j hj
      obtain ⟨p, coh, mk, entries, req⟩ := infra_85_comparison_chain hW hνμ.le hJ s hs.monotone
        D (fun k hn => (hD k hn).1) (fun k hn => (hD k hn).2) r rT rB d hαν.le
        (stage hν U B j hj b hνs hμs hνμ hmU hb hd)
        (fun k q hmk hA hV => descend U q (D k) hνl hμl hνμ.le hmk hA hV (r k).r
          (mk_out ν) (r k).hr (r k).fixes)
      exact infra_85_final_square hW hνμ.le hJ s hs.monotone hcof hj rT rB d hαν p coh mk entries
        req
        (types hνt hμt hνμ.le hνcl U.incl j U.incl_arrow hj)
  intro I _ _ C U B j hj b _ hb hd _ α d hα _
  exact allCof (Order.cof I) I rfl C U B j hj b hb hd α d hα

/-- Transfer for a tuple not contained in any stage: split on whether the chain
has a cofinal `ω`-sequence of stages. -/
theorem infra_85_spanning_transfer [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) →
        AllDominated j hj _ b →
        ∀ (α : Type u) (d : α → Occurrence K S (W.asSystem C.eligible U.Y)),
          #α < μ → ¬ U.InOneStage d → U.TransfersTupleTo B j hj b d := by
  obtain ⟨Rc, hc, countable⟩ := infra_85_countable_transfer (P := P) hW hTA T5 hT5
  obtain ⟨Ru, hu, uncountable⟩ :=
    infra_85_uncountable_transfer hW harr hfix hiso hTA hcompIso hElig T5 hT5
  refine ⟨Rc ∩ Ru, hc.inter hu, ?_⟩
  rintro μ ⟨hμc, hμu⟩ I _ _ C U B j hj b hr hm hd α d hα hspan
  by_cases h : ∃ s : ℕ → I, Monotone s ∧ ∀ x, ∃ n, x ≤ s n
  · exact countable μ hμc I C U B j hj b hr hm h α d hα
  · exact uncountable μ hμu I C U B j hj b hr hm hd h α d hα hspan

/-- Choose the transfer levels before the chain; both cases then use the same
comparison object and the same realization of the prescribed mark. -/
theorem infra_85_transfers_to_by_cases [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ R, EligibleSubclass W.eligible R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) →
        AllDominated j hj _ b → U.TransfersTo B j hj b := by
  obtain ⟨Rs, hs, stage⟩ := infra_85_stage_transfer hW hTA W.eligible hElig
  obtain ⟨Rl, hl, spanning⟩ :=
    infra_85_spanning_transfer hW harr hfix hiso hTA hcompIso hElig W.eligible hElig
  refine ⟨Rs ∩ Rl, hs.inter hl, ?_⟩
  rintro μ ⟨hμs, hμl⟩ I _ _ C U B j hj b hr hm hd α d hα
  by_cases h : U.InOneStage d
  · exact stage μ hμs I C U B j hj b hr hm hd α d hα h
  · exact spanning μ hμl I C U B j hj b hr hm hd α d hα h

end MarkedChain85.RawUnion

end AEC
