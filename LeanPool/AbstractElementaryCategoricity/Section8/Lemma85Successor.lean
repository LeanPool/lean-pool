/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Placement
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Countable
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sUniformFragment
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Core

/-! # Successor placement inside a stage of a marked chain -/

@[expose] public section

namespace AEC.MarkedChain85.RawUnion

universe u

open Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

/-- Place one list from the current stage while preserving the previous assignments
on overlaps and matching every old test of size `≤ κ` over the entire union base.
The input comparisons use only diagrams on lists shorter than `ν`, even when the
old top has size exactly `ν`. The same levels work for every stage and test. -/
theorem infra_85_successor_tests [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ {ν μ : Cardinal.{u}}, ν ∈ R → μ ∈ R → ν < μ →
      ∀ {I : Type u} [LinearOrder I] [Nonempty I] {C : MarkedChain85 W P μ I}
        (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : ObjectArrow U.X B) (hj : W.permitted U.X B j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) → AllDominated j hj _ b →
        ∀ {O α : Type u} (x : O → Occurrence K S (W.asSystem C.eligible U.Y))
          (y : O → Occurrence K S (W.asSystem C.eligible B))
          (mark : (C.pair C.origin).bIdx → O), x ∘ mark = U.mark → y ∘ mark = b →
        ∀ (v : α → Occurrence K S (W.asSystem C.eligible U.Y)) (κ : Cardinal.{u}),
          #O < μ → #α < ν → κ < ν → U.InOneStage (Sum.elim x v) →
          (∀ {β : Type u} (p : β → O ⊕ Occurrence K S (W.asSystem C.eligible U.X)), #β < ν →
            W.DiagramEq U.Y B (Sum.elim x U.incl.mapOcc ∘ p) (Sum.elim y j.mapOcc ∘ p)) →
          ∃ w : α → Occurrence K S (W.asSystem C.eligible B),
            (∀ a o, v a = x o → w a = y o) ∧
            ∀ {γ : Type u} (u : γ → O), #γ ≤ κ →
              SameGaloisType (asTuple U.incl U.incl_arrow
                (seqJoint U.mark (seqJoint (x ∘ u) v)))
                (asTuple j hj (seqJoint b (seqJoint (y ∘ u) w)))
                (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨D⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨h, Rf, hf, fragment⟩ := infra_73s_uniform_fragment W hW T5 hT5
  obtain ⟨Ra, ha, amalg⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  obtain ⟨Rs, hs, stage⟩ := infra_85_stage_transfer (P := P) hW hTA T5 hT5
  let cost := closureBound h h
  obtain ⟨Rc, hc, -, closed⟩ := infra_general_tail_closed_under_subclass hT5 D.C cost
  have hD := D.subclass.tail (Order.succ #(SigLab D.fs))
  refine ⟨_, (((hD.inter hf).inter ha).inter hs).inter
    (show EligibleSubclass T5 (Rc ∩ T5) from
      ⟨Set.inter_subset_right, (hc.inter hT5).2⟩), ?_⟩
  rintro ν μ ⟨⟨⟨⟨hνD, -⟩, -⟩, -⟩, hνc, -⟩ ⟨⟨⟨⟨hμD, hμf⟩, hμa⟩, hμs⟩, -⟩
    hνμ I _ _ C U B j hj b hr hb hd O α x y mark hx hy v κ hO hα hκ ⟨i, t, ht⟩ hlocal
  have hν0 := (closed ν hνc).1
  have hνsl := (testingClosed_mem_eligible D.C D.g (D.mem hνD.1)).1.working.strongLimit
  have hμsl := (testingClosed_mem_eligible D.C D.g (D.mem hμD.1)).1.working.strongLimit
  have : Finite (C.pair C.origin).bIdx := Finite.of_equiv _
    ((C.pair C.origin).realEq.trans (P.arity _ _)).symm
  have hm := (lt_aleph0_of_finite (C.pair C.origin).bIdx).le
  let σ := max ℵ₀ (max #α κ)
  have hσ0 : ℵ₀ ≤ σ := le_max_left _ _
  have hασ : #α ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hκσ : κ ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  have hσν : σ < ν := max_lt hν0 (max_lt hα hκ)
  let lam := max σ (max (cost σ) #(SigLab D.fs))
  have hσlam : σ ≤ lam := le_max_left _ _
  have hcost : cost σ ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlab : #(SigLab D.fs) ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
  have hlamν : lam < ν := max_lt hσν (max_lt ((closed ν hνc).2 σ hσ0 hσν)
    ((Order.lt_succ _).trans_le hνD.2))
  let χ : Cardinal.{u} := 2 ^ lam
  have hlamχ : lam < χ := cantor _
  have hχν : χ < ν := hνsl.2 hlamν
  have hpow : χ ^ σ = χ := by
    dsimp [χ]; rw [← power_mul, mul_eq_left (hσ0.trans hσlam) hσlam (aleph0_pos.trans_le hσ0).ne']
  obtain ⟨w, hw, htypes⟩ := infra_85_place_isolated_tests D.N U.incl j U.incl_arrow hj
    x y mark v hσ0 hασ (hσlam.trans_lt hlamχ) (hκσ.trans (hσlam.trans hlamχ.le))
    (hm.trans (hσ0.trans (hσlam.trans hlamχ.le))) (hχν.trans hνμ) hO hμsl (hlab.trans hlamχ.le) hpow
    (by rw [hx, hy]; exact hb) (fun p hp => hlocal p (hp.trans_lt hχν)) (by
      intro s hs
      let d := seqJoint (x ∘ (Subtype.val : s → O)) v
      have hlen : #(s ⊕ α) ≤ σ := by
        simpa using add_le_of_le hσ0 (hs.trans hκσ) hασ
      have htotal : #((C.pair C.origin).bIdx ⊕ (s ⊕ α)) ≤ σ := by
        simpa only [mk_sum, lift_id] using add_le_of_le hσ0 (hm.trans hσ0) hlen
      have hdμ := hlen.trans_lt (hσν.trans hνμ)
      have hstage : U.InOneStage d := by
        refine ⟨i, Sum.elim (fun a => t (.inl a.val)) (fun a => t (.inr a)), ?_⟩
        rintro (a | a)
        · exact ht (.inl a.val)
        · exact ht (.inr a)
      have hi := U.isolated_of_transferred_tuple hW (amalg μ hμa C.eligible) hd hdμ
        (stage μ hμs I C U B j hj b hr hb hd _ d hdμ hstage)
      obtain ⟨ι, Z, hι, hZ⟩ := fragment μ hμf C.eligible
        (asTuple U.incl U.incl_arrow (seqJoint U.mark d)) (Equiv.refl _) rfl
        (htotal.trans_lt (hσν.trans hνμ)) hi
      rw [hx]
      exact ⟨ι, Z, hι.trans ((le_sup_left.trans (le_closureBound h h
        (add_le_of_le hσ0 htotal hσ0))).trans (hcost.trans hlamχ.le)), hZ⟩)
  refine ⟨w, hw, fun {γ} u hu => ?_⟩
  rw [← hx, ← hy]
  exact htypes u hu

/-- Equation (9) after gluing the new arrow. Even if `u` spans the countable
exhaustion, it belongs to the completed small marked pair. Push its isolating
fragment to `C` and compare the two readings through that pair. -/
theorem infra_85_comparison_types [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ (M : MarkedPair K S W P) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
        {C T B : W.Object μ hμ}, M.μ ∈ R → μ ∈ R → M.μ ≤ μ →
        ∀ (aC : ObjectArrow M.X C) (cT : ObjectArrow C T) (cB : ObjectArrow C B)
          (t : ObjectArrow M.Y T) (f : ObjectArrow M.Y B)
          (_haC : W.permitted M.X C aC) (hcT : W.permitted C T cT)
          (hcB : W.permitted C B cB) (_ht : W.permitted M.Y T t) (_hf : W.permitted M.Y B f),
          M.incl.comp t = aC.comp cT → M.incl.comp f = aC.comp cB →
          (∃ e, SameGaloisType (asTuple cT hcT (t.mapOcc ∘ M.b)) (P.assign hμ C)
            e (Equiv.refl _)) →
          SameGaloisType (asTuple cT hcT (t.mapOcc ∘ M.b)) (asTuple cB hcB (f.mapOcc ∘ M.b))
            (Equiv.refl _) (Equiv.refl _) →
          ∀ {α : Type u} (u : α → Occurrence K S (W.asSystem M.hμ M.Y)), #α < M.μ →
            SameGaloisType (asTuple cT hcT (t.mapOcc ∘ u)) (asTuple cB hcB (f.mapOcc ∘ u))
              (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨R, hR, push⟩ := infra_85_isolating_fragment_of_mixed hW T5 hT5
  refine ⟨R, hR, ?_⟩
  intro M μ hμ C T B hMR hμR hle aC cT cB t f haC hcT hcB ht hf hst hsf
    ⟨e, he⟩ hm α u hα
  let p := asTuple M.incl M.incl_arrow (seqJoint M.b u)
  let q := asTuple cT hcT (seqJoint (t.mapOcc ∘ M.b) (t.mapOcc ∘ u))
  let q' := asTuple cB hcB (seqJoint (f.mapOcc ∘ M.b) (f.mapOcc ∘ u))
  have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity _ _)).symm
  have hp : #p.idx < M.μ := WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite _ M.hμ)
    ((lt_aleph0_of_finite M.bIdx).trans_le (W.eligible_infinite _ M.hμ)) hα
  obtain ⟨ι, Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated (M.dominated α u hα)
  have hmark := infra_82_mark_tied_general P hTA hle M.incl M.incl_arrow cT hcT aC haC t ht
    hst M.b (t.mapOcc ∘ M.b) (Equiv.refl _) M.realEq M.realizes e he (fun _ => rfl)
  have hext : SameGaloisType p (q.restrict aC haC) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, T, t, SystemArrow.refl _, ht, W.structural_iso _ _ _ (W.isStructIso_refl _),
      fun v => congrArg (fun g => g.onVertex v) hst, ?_⟩
    rintro (k | i) <;> rfl
  have hiso := push aC haC p q (Equiv.refl _) (Equiv.refl _) Z hle hMR hμR hp
    rfl rfl hZ hext hmark
  have hlen := WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite _ M.hμ) hp hZ.1
  have ds := W.diagram_preserved _ T t ht (typeJoint (p := p) Z) hlen (hlen.trans_le hle)
  have db := W.diagram_preserved _ B f hf (typeJoint (p := p) Z) hlen (hlen.trans_le hle)
  have hg := hiso.2 q' (Equiv.refl _) rfl hm (by
    apply infra_613s_diagramEq_of_eq (W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ ds) db)
    · rintro ((k | i) | z)
      · rfl
      · rfl
      · exact congrArg (fun g => g.mapOcc (Z z)) hst
    · rintro ((k | i) | z)
      · rfl
      · rfl
      · exact congrArg (fun g => g.mapOcc (Z z)) hsf)
  obtain ⟨ρ, hρ, H, g, g', hg, hg', hc, hv⟩ := hg
  exact ⟨ρ, hρ, H, g, g', hg, hg', hc, fun i => hv (.inr i)⟩

/-- The two readings of the *old* marked pair, with the same base leg and mark
coordinates. These data are unchanged throughout a successor exhaustion. -/
structure OldComparison {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
    {C : MarkedChain85 W P μ I} (U : C.RawUnion) (B : W.Object μ C.eligible)
    (j : ObjectArrow U.X B) (b : (C.pair C.origin).bIdx →
      Occurrence K S (W.asSystem C.eligible B)) where
  /-- The old marked pair used to anchor the comparison with the union. -/
  M : MarkedPair K S W P
  /-- The arrow from the old base into the union's base. -/
  a : ObjectArrow M.X U.X
  /-- The arrow from the old upper object into the union's upper object. -/
  t : ObjectArrow M.Y U.Y
  /-- The arrow comparing the old upper object with the target. -/
  f : ObjectArrow M.Y B
  ha : W.permitted M.X U.X a
  ht : W.permitted M.Y U.Y t
  hf : W.permitted M.Y B f
  squareT : M.incl.comp t = a.comp U.incl
  squareB : M.incl.comp f = a.comp j
  /-- Identify the old pair's mark indices with the mark at the chosen origin. -/
  e : M.bIdx ≃ (C.pair C.origin).bIdx
  markT : ∀ i, t.mapOcc (M.b i) = U.mark (e i)
  markB : ∀ i, f.mapOcc (M.b i) = b (e i)

variable {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
  {C : MarkedChain85 W P μ I} {U : C.RawUnion} {B : W.Object μ C.eligible}
  {j : ObjectArrow U.X B} {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}

/-- Comparisons maintained between two successive placements: the candidate
list, a tuple of the old top, and a tuple of the entire union base, jointly. -/
def OldComparison.Tests (L : U.OldComparison B j b)
    {α : Type u} (v : α → Occurrence K S (W.asSystem C.eligible U.Y))
    (w : α → Occurrence K S (W.asSystem C.eligible B)) : Prop :=
  ∀ {γ δ : Type u} (u : γ → Occurrence K S (W.asSystem L.M.hμ L.M.Y))
    (z : δ → Occurrence K S (W.asSystem C.eligible U.X)), #γ + #δ < L.M.μ →
    W.DiagramEq U.Y B (Sum.elim v (Sum.elim (L.t.mapOcc ∘ u) (U.incl.mapOcc ∘ z)))
      (Sum.elim w (Sum.elim (L.f.mapOcc ∘ u) (j.mapOcc ∘ z)))

theorem OldComparison.mark_types (L : U.OldComparison B j b) (hj : W.permitted U.X B j)
    (hr : ∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
      (P.assign C.eligible U.X) e (Equiv.refl _))
    (hb : SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
      (Equiv.refl _) (Equiv.refl _)) :
    (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow (L.t.mapOcc ∘ L.M.b))
      (P.assign C.eligible U.X) e (Equiv.refl _)) ∧
    SameGaloisType (asTuple U.incl U.incl_arrow (L.t.mapOcc ∘ L.M.b))
      (asTuple j hj (L.f.mapOcc ∘ L.M.b)) (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨e, ρ, hρ, H, g, g', hg, hg', hc, hv⟩ := hr
  refine ⟨⟨L.e.trans e, ρ, hρ, H, g, g', hg, hg', hc, fun i => ?_⟩, ?_⟩
  · refine (congrArg g.mapOcc (L.markT _)).trans ?_
    exact (congrArg (g.mapOcc ∘ U.mark) (L.e.apply_symm_apply (e.symm i))).trans (hv i)
  · obtain ⟨ρ, hρ, H, g, g', hg, hg', hc, hv⟩ := hb
    refine ⟨ρ, hρ, H, g, g', hg, hg', hc, fun i => ?_⟩
    exact (congrArg g.mapOcc (L.markT i)).trans
      ((hv (L.e i)).trans (congrArg g'.mapOcc (L.markB i)).symm)

/-- Read a tagged query on the old top, the previous list and the union base
from one joint test. In particular neither parameter list needs a default entry. -/
theorem OldComparison.Tests.local {L : U.OldComparison B j b}
    {α : Type u} {v : α → Occurrence K S (W.asSystem C.eligible U.Y)}
    {w : α → Occurrence K S (W.asSystem C.eligible B)} (h : L.Tests v w)
    (hνμ : L.M.μ ≤ μ) (hα : #α < L.M.μ) {β : Type u}
    (p : β → (Occurrence K S (W.asSystem L.M.hμ L.M.Y) ⊕ α) ⊕
      Occurrence K S (W.asSystem C.eligible U.X)) (hβ : #β < L.M.μ) :
    W.DiagramEq U.Y B (Sum.elim (Sum.elim L.t.mapOcc v) U.incl.mapOcc ∘ p)
      (Sum.elim (Sum.elim L.f.mapOcc w) j.mapOcc ∘ p) := by
  let γ := {q : β × Occurrence K S (W.asSystem L.M.hμ L.M.Y) // p q.1 = .inl (.inl q.2)}
  let δ := {q : β × Occurrence K S (W.asSystem C.eligible U.X) // p q.1 = .inr q.2}
  have hg : #γ ≤ #β := mk_le_of_injective (f := fun a : γ => a.val.1) (by
    rintro ⟨⟨i, x⟩, hi⟩ ⟨⟨_, y⟩, hj⟩ rfl
    exact Subtype.ext (Prod.ext rfl (Sum.inl.inj (Sum.inl.inj (hi.symm.trans hj)))))
  have hd : #δ ≤ #β := mk_le_of_injective (f := fun a : δ => a.val.1) (by
    rintro ⟨⟨i, x⟩, hi⟩ ⟨⟨_, y⟩, hj⟩ rfl
    exact Subtype.ext (Prod.ext rfl (Sum.inr.inj (hi.symm.trans hj))))
  have hlen := add_lt_of_lt (W.eligible_infinite _ L.M.hμ) (hg.trans_lt hβ) (hd.trans_lt hβ)
  have hdg := h (fun a : γ => a.val.2) (fun a : δ => a.val.2) hlen
  obtain ⟨θ, hθ, hv⟩ := (W.diagram_iso _ _ _ _ (WorkingScheme.sum_mk_lt_of_lt
    (W.eligible_infinite _ C.eligible) (hα.trans_le hνμ) (by simpa using hlen.trans_le hνμ))).1 hdg
  refine (W.diagram_iso _ _ _ _ (hβ.trans_le hνμ)).2 ⟨θ, hθ, fun i => ?_⟩
  change Sum.elim (Sum.elim L.f.mapOcc w) j.mapOcc (p i) =
    θ.mapOcc (Sum.elim (Sum.elim L.t.mapOcc v) U.incl.mapOcc (p i))
  cases he : p i with
  | inl a =>
    cases a with
    | inl x => exact hv (.inr (.inl ⟨(i, x), he⟩))
    | inr x => exact hv (.inl x)
  | inr x => exact hv (.inr (.inr ⟨(i, x), he⟩))

/-- The two-part testing upgrade at a successor. Entries already assigned (old
top, earlier placements and fixed base entries) may be among the `O` parameters.
All the `Tests` are for the *same* placement `w`. -/
theorem infra_85_successor_place [CategoricalUnbounded K]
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
        ∀ {O α : Type u} (x : O → Occurrence K S (W.asSystem C.eligible U.Y))
          (y : O → Occurrence K S (W.asSystem C.eligible B))
          (old : Occurrence K S (W.asSystem L.M.hμ L.M.Y) → O),
          x ∘ old = L.t.mapOcc → y ∘ old = L.f.mapOcc →
          ∀ (v : α → Occurrence K S (W.asSystem C.eligible U.Y)),
          #O < μ → #α < L.M.μ → U.InOneStage (Sum.elim x v) →
          (∀ {β : Type u} (p : β → O ⊕ Occurrence K S (W.asSystem C.eligible U.X)), #β < L.M.μ →
            W.DiagramEq U.Y B (Sum.elim x U.incl.mapOcc ∘ p) (Sum.elim y j.mapOcc ∘ p)) →
          ∃ w, (∀ a o, v a = x o → w a = y o) ∧ L.Tests v w ∧
            SameGaloisType (asTuple U.incl U.incl_arrow v) (asTuple j hj w)
              (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨Rp, hp, place⟩ := infra_85_successor_tests (P := P) hW hTA T5 hT5
  obtain ⟨Rq, hq, types⟩ := infra_85_comparison_types (P := P) hW hTA T5 hT5
  obtain ⟨Ra, ha, amalg⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  obtain ⟨R8, h8, k, test⟩ := infra_84_testing_subclass W P hW harr hfix hiso hTA hcompIso hElig
  have h8' : EligibleSubclass T5 (R8 ∩ T5) := ⟨Set.inter_subset_right, (h8.inter hT5).2⟩
  refine ⟨_, ((hp.inter hq).inter ha).inter h8', ?_⟩
  rintro μ I _ _ C U B j hj b L ⟨⟨⟨hνp, hνq⟩, -⟩, hν8, -⟩ ⟨⟨⟨hμp, hμq⟩, hμa⟩, hμ8, -⟩
    hνμ hr hb hd O α x y old hx hy v hO hα hi hl
  let mark := old ∘ L.M.b ∘ L.e.symm
  have hmT : x ∘ mark = U.mark := by
    funext a
    exact (congrFun hx _).trans ((L.markT _).trans (congrArg U.mark (L.e.apply_symm_apply a)))
  have hmB : y ∘ mark = b := by
    funext a
    exact (congrFun hy _).trans ((L.markB _).trans (congrArg b (L.e.apply_symm_apply a)))
  obtain ⟨hk, htest⟩ := test L.M.μ hν8 #α hα
  obtain ⟨w, hw, htypes⟩ := place hνp hμp hνμ U B j hj b hr hb hd x y mark hmT hmB
    v _ hO hα hk hi hl
  obtain ⟨⟨e, hreal⟩, heq⟩ := L.mark_types hj hr hb
  have hreal' : SameGaloisType (asTuple j hj (L.f.mapOcc ∘ L.M.b)) (P.assign C.eligible U.X)
      e (Equiv.refl _) := by
    apply General.isolation_trans hW (amalg μ hμa C.eligible)
      (q := asTuple U.incl U.incl_arrow (L.t.mapOcc ∘ L.M.b)) rfl rfl (P.assign_level _ _) _ hreal
    obtain ⟨ρ, hρ, H, g, g', hg, hg', hc, hv⟩ := heq.symm
    exact ⟨ρ, hρ, H, g, g', hg, hg', hc, fun i => hv (e.symm i)⟩
  let idM : MarkedArrow K S W P L.M L.M :=
    ⟨SystemArrow.refl _, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ _ (W.isStructIso_refl _), rfl, Equiv.refl _, fun _ => rfl⟩
  have hwhole : SameGaloisType (asTuple U.incl U.incl_arrow v) (asTuple j hj w)
      (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, H, g, g', hg, hg', hc, hv⟩ :=
      htypes (PEmpty.elim : PEmpty.{u+1} → O) (by simp)
    exact ⟨ρ, hρ, H, g, g', hg, hg', hc, fun i => hv (.inr (.inr i))⟩
  refine ⟨w, hw, htest μ hμ8 hνμ L.M L.M rfl rfl idM (fun _ => Function.bijective_id)
    (fun _ => Function.bijective_id) U.X U.Y B L.a L.a U.incl j L.t L.f L.ha L.ha
    U.incl_arrow hj L.ht L.hf rfl L.squareT L.squareB ⟨_, hreal⟩ ⟨_, hreal'⟩ ?_
    v w le_rfl ?_, hwhole⟩
  · intro γ u hu
    have : Finite L.M.bIdx := Finite.of_equiv _ (L.M.realEq.trans (P.arity _ _)).symm
    have hh := types L.M hνq hμq hνμ.le L.a U.incl j L.t L.f L.ha U.incl_arrow hj L.ht L.hf
      L.squareT L.squareB ⟨_, hreal⟩ heq (Sum.elim u L.M.b)
      (WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite _ L.M.hμ) hu
        ((lt_aleph0_of_finite L.M.bIdx).trans_le (W.eligible_infinite _ L.M.hμ)))
    obtain ⟨ρ, hρ, H, g, g', hg, hg', hc, hv⟩ := hh
    refine ⟨ρ, hρ, H, g, g', hg, hg', hc, ?_⟩
    rintro (a | i)
    · exact hv (.inl a)
    · exact hv (.inr i)
  · intro γ δ u z hsz
    obtain ⟨ρ, hρ, H, g, g', hg, hg', hc, hv⟩ :=
      htypes (old ∘ u) ((self_le_add_right _ _).trans hsz)
    let xs := Sum.elim v (Sum.elim (L.t.mapOcc ∘ u) (U.incl.mapOcc ∘ z))
    let ys := Sum.elim w (Sum.elim (L.f.mapOcc ∘ u) (j.mapOcc ∘ z))
    have hlen : #(α ⊕ (γ ⊕ δ)) < μ := WorkingScheme.sum_mk_lt_of_lt
      (W.eligible_infinite _ C.eligible) (hα.trans hνμ) (by simpa using hsz.trans_lt (hk.trans hνμ))
    have hxy : g.mapOcc ∘ xs = g'.mapOcc ∘ ys := by
      funext a
      rcases a with a | (i | i)
      · exact hv (.inr (.inr a))
      · exact (congrArg g.mapOcc (congrFun hx (u i))).symm.trans
          ((hv (.inr (.inl i))).trans (congrArg g'.mapOcc (congrFun hy (u i))))
      · exact congrArg (Sigma.mk (z i).1) (DFunLike.congr_fun (hc (z i).1) (z i).2)
    have ds := W.diagram_preserved _ H g hg xs hlen (infra_79s_lt_of_arrow g xs hlen)
    have db := W.diagram_preserved _ H g' hg' ys hlen (infra_79s_lt_of_arrow g' ys hlen)
    change W.DiagramEq U.Y H xs (g.mapOcc ∘ xs) at ds
    rw [hxy] at ds
    exact W.diagram_trans _ _ _ _ _ _ ds (W.diagram_symm _ _ _ _ db)

end AEC.MarkedChain85.RawUnion
