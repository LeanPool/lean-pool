/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Successor
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEsLists

/-! # Extending a comparison arrow at a successor in Lemma 8.5 -/

@[expose] public section

namespace AEC.MarkedChain85.RawUnion

universe u

open Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
  {C : MarkedChain85 W P μ I} {U : C.RawUnion} {B : W.Object μ C.eligible}
  {j : ObjectArrow U.X B} {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}

/-- Equation (9) initializes the joint comparisons before any new entry is placed. -/
private theorem OldComparison.emptyTests (L : U.OldComparison B j b) (hj : W.permitted U.X B j)
    (hνμ : L.M.μ ≤ μ)
    (htypes : ∀ {γ : Type u} (u : γ → Occurrence K S (W.asSystem L.M.hμ L.M.Y)), #γ < L.M.μ →
      SameGaloisType (asTuple U.incl U.incl_arrow (L.t.mapOcc ∘ u))
        (asTuple j hj (L.f.mapOcc ∘ u)) (Equiv.refl _) (Equiv.refl _)) :
    L.Tests (PEmpty.elim : PEmpty.{u+1} → _) PEmpty.elim := by
  intro γ δ u z hsz
  have hlen : #(γ ⊕ δ) < μ := by simpa using hsz.trans_le hνμ
  have hd := infra_79s_diagramEq_of_sameGalois (htypes u ((self_le_add_right _ _).trans_lt hsz))
    z hlen hlen
  let e : PEmpty.{u+1} ⊕ (γ ⊕ δ) → γ ⊕ δ := Sum.elim PEmpty.elim (fun i => i)
  apply infra_613s_diagramEq_of_eq (diagEq_comp_map e _ _ hlen (by simpa using hlen) hd)
  · rintro (a | (i | i))
    · exact a.elim
    · rfl
    · rfl
  · rintro (a | (i | i))
    · exact a.elim
    · rfl
    · rfl

private theorem coverPlacements {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {X : W.Object ν hν} (base : ObjectArrow X B) (hb : W.permitted X B base)
    (hdown : HasMixedDownward W) (hle : ν ≤ μ) {α : ℕ → Type u} (hα : ∀ n, #(α n) < ν)
    (w : ∀ n, α n → Occurrence K S (W.asSystem C.eligible B)) :
    ∃ (N : W.Object ν hν) (k : ObjectArrow N B) (g : ObjectArrow X N)
      (d : ∀ n, α n → Occurrence K S (W.asSystem hν N)),
      W.permitted N B k ∧ W.permitted X N g ∧ g.comp k = base ∧
      ∀ n l, w n l = k.mapOcc (d n l) := by
  let Z (n : ULift.{u} ℕ) := Set.range (w n.down)
  have hν0 := W.eligible_infinite _ hν
  have hω : #(ULift.{u} ℕ) ≤ ν := by simpa [mk_uLift, mk_nat, lift_aleph0] using hν0
  have him : #(⋃ n, Z n) ≤ ν := (mk_iUnion_le Z).trans ((mul_le_mul' hω
    (ciSup_le' fun n => show #(Z n) ≤ ν from mk_range_le.trans (hα n.down).le)).trans
      (mul_eq_self hν0).le)
  let pars := Set.range base.mapOcc ∪ ⋃ n, Z n
  have hpars : #pars ≤ ν := (mk_union_le _ _).trans (add_le_of_le hν0
    (mk_range_le.trans (cardOcc X)) him)
  obtain ⟨N, k, hk, hN⟩ := hdown.downward C.eligible hν B pars Subtype.val hle hpars
  obtain ⟨g, hg, hgk⟩ := infra_85_factorImage_mixed base k hb hk
    (fun o => hN ⟨_, Or.inl (Set.mem_range_self o)⟩)
  have lift (n) (l : α n) : ∃ z, w n l = k.mapOcc z :=
    hN ⟨_, Or.inr (Set.mem_iUnion.mpr ⟨ULift.up n, Set.mem_range_self l⟩)⟩
  choose d hd using lift
  exact ⟨N, k, g, d, hk, hg, hgk, hd⟩

/-- Glue the placements in the actual comparison object. A single level-`ν`
subobject of `B` contains the countable exhaustion and the base arrow. Restrict
each whole-base witness to this square and use the strong exhaustions of 7.5. -/
theorem infra_85_successor_arrow [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I] {C : MarkedChain85 W P μ I}
        (U : C.RawUnion) (B : W.Object μ C.eligible) (j : ObjectArrow U.X B)
        (hj : W.permitted U.X B j) (b : (C.pair C.origin).bIdx →
          Occurrence K S (W.asSystem C.eligible B))
        (L : U.OldComparison B j b), L.M.μ ∈ R → μ ∈ R → L.M.μ < μ →
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) → AllDominated j hj _ b →
        ∀ {X Y : W.Object L.M.μ L.M.hμ} (incl : ObjectArrow X Y) (a : ObjectArrow X U.X)
          (t : ObjectArrow Y U.Y), W.permitted X Y incl → W.permitted X U.X a →
          W.permitted Y U.Y t → incl.comp t = a.comp U.incl →
          U.InOneStage (Sum.elim L.t.mapOcc t.mapOcc) →
          ∃ f : ObjectArrow Y B, W.permitted Y B f ∧ incl.comp f = a.comp j ∧
            ∀ y o, t.mapOcc y = L.t.mapOcc o → f.mapOcc y = L.f.mapOcc o := by
  classical
  obtain ⟨R1, h1, place⟩ := infra_85_successor_place hW harr hfix hiso hTA hcompIso hElig T5 hT5
  obtain ⟨R2, h2, types⟩ := infra_85_comparison_types (P := P) hW hTA T5 hT5
  obtain ⟨R3, h3, lists⟩ := infra_75s_es_lists W hW T5 hT5
  refine ⟨_, (h1.inter h2).inter h3, ?_⟩
  rintro μ I _ _ C U B j hj b L ⟨⟨hν1, hν2⟩, hν3⟩ ⟨⟨hμ1, hμ2⟩, -⟩ hνμ hr hb hd
    X Y incl a t hi ha ht hsq ⟨i, src, hsrc⟩
  obtain ⟨α, c, e, hα, hc, hcov, glue⟩ := lists L.M.μ hν3 L.M.hμ X Y incl hi
  let v n := t.mapOcc ∘ c n
  let State n := {w : α n → Occurrence K S (W.asSystem C.eligible B) //
    L.Tests (v n) w ∧ SameGaloisType (asTuple U.incl U.incl_arrow (v n)) (asTuple j hj w)
      (Equiv.refl _) (Equiv.refl _) ∧ ∀ k o, v n k = L.t.mapOcc o → w k = L.f.mapOcc o}
  have extend {β : Type u} (q : β → Occurrence K S (W.asSystem L.M.hμ Y))
      (w : β → Occurrence K S (W.asSystem C.eligible B)) (hβ : #β < L.M.μ)
      (h : L.Tests (t.mapOcc ∘ q) w) (n : ℕ) :
      ∃ s : State n, ∀ k l, c n k = q l → s.val k = w l := by
    let x := Sum.elim L.t.mapOcc (t.mapOcc ∘ q)
    let y := Sum.elim L.f.mapOcc w
    obtain ⟨d, hv, htest, hgal⟩ := place U B j hj b L hν1 hμ1 hνμ hr hb hd x y Sum.inl rfl rfl
      (v n) (WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite _ C.eligible)
        ((cardOcc L.M.Y).trans_lt hνμ) (hβ.trans hνμ)) (hα n) (by
          refine ⟨i, Sum.elim (Sum.elim (fun o => src (.inl o)) (fun k => src (.inr (q k))))
            (fun k => src (.inr (c n k))), ?_⟩
          rintro ((o | k) | k)
          · exact hsrc (.inl o)
          · exact hsrc (.inr (q k))
          · exact hsrc (.inr (c n k))) (fun p hp => h.local hνμ.le hβ p hp)
    exact ⟨⟨d, htest, hgal, fun k o => hv k (.inl o)⟩,
      fun k l he => hv k (.inr l) (congrArg t.mapOcc he)⟩
  obtain ⟨hreal, heq⟩ := L.mark_types hj hr hb
  obtain ⟨s0, -⟩ := extend (PEmpty.elim : PEmpty.{u+1} → _) PEmpty.elim
    (by simpa using (aleph0_pos.trans_le (W.eligible_infinite _ L.M.hμ)))
    (by
      rw [show t.mapOcc ∘ (PEmpty.elim : PEmpty.{u+1} → _) = PEmpty.elim from
        funext fun i => i.elim]
      exact L.emptyTests hj hνμ.le (types L.M hν2 hμ2 hνμ.le L.a U.incl j L.t L.f L.ha
        U.incl_arrow hj L.ht L.hf L.squareT L.squareB hreal heq)) 0
  have step (n : ℕ) (s : State n) : ∃ s' : State (n+1), ∀ k, s'.val (e n k) = s.val k := by
    obtain ⟨s', hs'⟩ := extend (c n) s.val (hα n) s.property.1 (n+1)
    exact ⟨s', fun k => hs' _ _ (hc n k)⟩
  let st : ∀ n, State n := Nat.rec s0 (fun n s => (step n s).choose)
  have hret (n) (k) : (st (n+1)).val (e n k) = (st n).val k := (step n (st n)).choose_spec k
  obtain ⟨N, k, g, d, hk, hg, hgk, hdl⟩ := coverPlacements (C := C) (B :=
    B) (a.comp j) (W.comp _ _ ha hj)
    hW.2.1 hνμ.le hα (fun n => (st n).val)
  obtain ⟨f, hf, hfg, hfc, -⟩ := glue N g hg (PEmpty.elim : PEmpty.{u+1} → _) PEmpty.elim d
    (fun n l => k.mapOcc_injective ((hdl _ _).symm.trans ((hret n l).trans (hdl n l)))) (by
      intro n
      obtain ⟨ρ, hρ, H, l, r, hl, hr', hbase, hval⟩ := (st n).property.2.1
      change ObjectArrow U.Y H at l
      change ObjectArrow B H at r
      have hbase' : U.incl.comp l = j.comp r := SystemArrow.ext hbase
      refine ⟨ρ, hρ, H, t.comp l, k.comp r, W.comp _ _ ht hl, W.comp _ _ hk hr', ?_, ?_⟩
      · intro w
        have he : incl.comp (t.comp l) = g.comp (k.comp r) := by
          rw [← SystemArrow.comp_assoc, hsq, SystemArrow.comp_assoc, hbase',
            ← SystemArrow.comp_assoc, ← hgk, SystemArrow.comp_assoc]
        exact congrArg (fun z => z.onVertex w) he
      · rintro (z | z)
        · exact z.elim
        · exact (hval z).trans (congrArg r.mapOcc (hdl n z)))
  refine ⟨f.comp k, W.comp _ _ hf hk, ?_, ?_⟩
  · rw [← SystemArrow.comp_assoc, hfg, hgk]
  · intro y o hy
    obtain ⟨n, l, rfl⟩ := hcov y
    exact (congrArg k.mapOcc (hfc n l)).trans ((hdl n l).symm.trans ((st n).property.2.2 l o hy))

end AEC.MarkedChain85.RawUnion
