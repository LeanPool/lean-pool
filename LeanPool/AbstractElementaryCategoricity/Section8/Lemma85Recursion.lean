/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Stage

/-! # The well-ordered comparison chain for Lemma 8.5 -/

@[expose] public section

namespace AEC

universe u

open Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- Use the same `ν` indices for every family, including those at proper prefixes. -/
structure Retractions85 {κ μ : Cardinal.{u}} {hκ : κ ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object κ hκ} {T : W.Object μ hμ} (e : ObjectArrow A T) (ν : Cardinal.{u}) where
  /-- The retractions from the upper object back to its base, indexed by the prescribed cardinal. -/
  r : ν.out → ObjectArrow T A
  hr : ∀ ξ, W.permitted T A (r ξ)
  fixes : ∀ a, Finite {ξ // (r ξ).mapOcc (e.mapOcc a) ≠ a}

theorem exists_retractions85 {κ μ ν : Cardinal.{u}} {hκ : κ ∈ W.eligible}
    {hμ : μ ∈ W.eligible} (heq : κ = μ) (hle : ν ≤ μ)
    (ret : ∀ (A B : W.Object μ hμ) (e : ObjectArrow A B), W.permitted A B e →
      Nonempty (ApproximateRetraction K S W hμ A B e))
    {A : W.Object κ hκ} {B : W.Object μ hμ} (e : ObjectArrow A B) (he : W.permitted A B e) :
    Nonempty (Retractions85 e ν) := by
  subst κ
  obtain ⟨R⟩ := ret A B e he
  obtain ⟨f⟩ := (le_def ν.out R.index).mp ((mk_out ν).le.trans (hle.trans_eq R.index_card.symm))
  refine ⟨fun ξ => R.retr (f ξ), fun ξ => R.retr_arrow _, fun a => ?_⟩
  have := R.almost_id a
  apply Finite.of_injective (fun i => (⟨f i.val, fun h =>
    i.property (Sigma.ext rfl (heq_of_eq h))⟩ :
    {i : R.index // (R.retr i).onVertex a.1 (e.onVertex a.1 a.2) ≠ a.2}))
  exact fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h))

namespace MarkedChain85.RawUnion

variable {P : StationaryPrescription K S W} {μ ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
  {I : Type u} [LinearOrder I] [Nonempty I] {C : MarkedChain85 W P μ I}
  {U : C.RawUnion} {B : W.Object μ C.eligible} {j : ObjectArrow U.X B}
  {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}
  {J : Type u} [LinearOrder J]

private theorem boundedUnion85 {A : Type u} (hinf : ℵ₀ ≤ ν) (s t : Set A)
    (hs : #s ≤ ν) (ht : #t ≤ ν) : #(s ∪ t : Set A) ≤ ν :=
  (mk_union_le _ _).trans ((add_le_add hs ht).trans (add_eq_self hinf).le)

private theorem boundedFamily85 {A F : Type u} (hinf : ℵ₀ ≤ ν) (hF : #F ≤ ν)
    (s : F → Set A) (hs : ∀ i, #(s i) ≤ ν) : #(⋃ i, s i) ≤ ν :=
  (mk_iUnion_le _).trans (mul_le_of_le hinf hF (ciSup_le' hs))

/-- Choose each value using only the preceding values. Invalid input histories
need no extension; the resulting history is valid by well-founded induction. -/
private theorem chooseStages85 [WellFoundedLT J] {X : Type*} [Nonempty X]
    (P0 : (k : J) → (Set.Iio k → X) → X → Prop)
    (step : ∀ k (p : Set.Iio k → X),
      (∀ i, P0 i.val (fun a => p ⟨a.val, a.property.trans i.property⟩) (p i)) →
      ∃ x, P0 k p x) :
    ∃ p : J → X, ∀ k, P0 k (fun i => p i.val) (p k) := by
  classical
  let F (k : J) (p : ∀ i : J, i < k → X) :=
    if h : ∃ x, P0 k (fun i => p i.val i.property) x then h.choose else Classical.arbitrary X
  let seq := wellFounded_lt.fix F
  refine ⟨seq, fun k => WellFoundedLT.induction (motive := fun k => P0 k (fun i =>
    seq i.val) (seq k)) k ?_⟩
  intro k ih
  have h := step k (fun i => seq i.val) (fun i => ih i.val i.property)
  change P0 k _ (wellFounded_lt.fix F k)
  rw [WellFounded.fix_eq]
  change P0 k _ (if h' : ∃ x, P0 k (fun i => seq i.val) x then h'.choose else Classical.arbitrary X)
  simpa only [dite_true, dite_eq_left h] using h.choose_spec

/-- Schedule requests made by the *chosen* arrows. At a proper open limit,
use the marked prefix and just its source retractions to recover the old map. -/
theorem infra_85_comparison_chain [WellFoundedLT J] [Nonempty J] (hW : IsWorkingPackage W)
    (hle : ν ≤ μ) (hJ : #J ≤ ν) (s : J → I) (hs : Monotone s)
    (D : J → U.MarkedPrefix)
    (hDX : ∀ k, Nonempty (Set.Iio k) →
      Set.range (D k).x.mapOcc = ⋃ i : Set.Iio k, Set.range (U.legX (s i.val)).mapOcc)
    (hDY : ∀ k, Nonempty (Set.Iio k) →
      Set.range (D k).y.mapOcc = ⋃ i : Set.Iio k, Set.range (U.legY (s i.val)).mapOcc)
    (r : ∀ k, Retractions85 ((D k).x.comp U.incl) ν)
    (rT : Retractions85 U.incl ν) (rB : Retractions85 j ν)
    {α : Type u} (d : α → Occurrence K S (W.asSystem C.eligible U.Y)) (hα : #α ≤ ν)
    (stage : ∀ (i : I) (a : Set _) (v : Set _), #a ≤ ν → #v ≤ ν →
      a ⊆ Set.range (U.legX i).mapOcc → v ⊆ Set.range (U.legY i).mapOcc →
      ∀ old : Option (U.OldComparison B j b),
        (∀ L ∈ old, L.M.μ = ν ∧ Set.range L.t.mapOcc ⊆ v) →
        ∃ p : ComparisonSquare85 hν U.incl j, (∃ L, Represents (b := b) L p) ∧
          a ⊆ p.A.image ∧ v ⊆ p.V.image ∧ p.A.image ⊆ Set.range (U.legX i).mapOcc ∧
          p.V.image ⊆ Set.range (U.legY i).mapOcc ∧
          ∀ L ∈ old, ∀ z y, L.t.mapOcc z = p.V.into.mapOcc y → L.f.mapOcc z = p.f.mapOcc y)
    (markLimit : ∀ (k : J) (p : ComparisonSquare85 hν U.incl j), U.CarriesMark p b →
      p.A.image ⊆ Set.range (D k).x.mapOcc → p.V.image ⊆ Set.range (D k).y.mapOcc →
      (∀ ξ, (D k).x.mapOcc '' (((r k).r ξ).mapOcc '' p.V.image) ⊆ p.A.image) →
      ∃ L, Represents (b := b) L p) :
    ∃ p : J → ComparisonSquare85 hν U.incl j, (∀ i k, i ≤ k → (p i).Extends (p k)) ∧
      (∀ i, U.CarriesMark (p i) b) ∧
      (∀ i, Set.range d ∩ Set.range (U.legY (s i)).mapOcc ⊆ (p i).V.image) ∧
      ∀ i k, i < k → ∀ ξ,
        (((rT.r ξ).mapOcc '' (p i).V.image) ∪ ((rB.r ξ).mapOcc '' Set.range (p i).f.mapOcc)) ∩
          Set.range (U.legX (s k)).mapOcc ⊆ (p k).A.image := by
  classical
  let X := ComparisonSquare85 hν U.incl j
  let base (i : J) := Set.range (U.legX (s i)).mapOcc
  let top (i : J) := Set.range (U.legY (s i)).mapOcc
  have bm : Monotone base := fun _ _ h => U.range_legX_mono (hs h)
  have tm : Monotone top := fun _ _ h => U.range_legY_mono (hs h)
  let req (p : X) := (⋃ ξ, ((rT.r ξ).mapOcc '' p.V.image ∪
    (rB.r ξ).mapOcc '' Set.range p.f.mapOcc)) ∪
    ⋃ k : J, ⋃ ξ, (D k).x.mapOcc '' (((r k).r ξ).mapOcc '' p.V.image)
  have inf := W.eligible_infinite _ hν
  have hξ := (mk_out ν).le
  have hreq (p : X) : #(req p) ≤ ν :=
    boundedUnion85 inf _ _ (boundedFamily85 inf hξ _ fun _ =>
      boundedUnion85 inf _ _ (mk_image_le.trans p.V.card_image_le)
        (mk_image_le.trans (mk_range_le.trans (cardOcc p.V.obj))))
      (boundedFamily85 inf hJ _ fun _ => boundedFamily85 inf hξ _ fun _ =>
        mk_image_le.trans (mk_image_le.trans p.V.card_image_le))
  let good (k : J) (p : Set.Iio k → X) (q : X) : Prop :=
    (∃ L, Represents (b := b) L q) ∧ q.A.image ⊆ base k ∧ q.V.image ⊆ top k ∧
    Set.range d ∩ top k ⊆ q.V.image ∧
    ∀ i, (p i).Extends q ∧ req (p i) ∩ base k ⊆ q.A.image
  have hx : Nonempty X := by
    obtain ⟨q, _⟩ := stage (s (Classical.arbitrary J)) ∅ ∅ (by simp) (by simp)
      (Set.empty_subset _) (Set.empty_subset _) none (by simp)
    exact ⟨q⟩
  have step (k : J) (p : Set.Iio k → X)
      (hp : ∀ i : Set.Iio k, good i.val (fun a => p ⟨a.val, a.property.trans i.property⟩) (p i)) :
      ∃ q, good k p q := by
    have hpre : #(Set.Iio k) ≤ ν :=
      (mk_le_of_injective (Subtype.val_injective (p := fun i : J => i < k))).trans hJ
    have coh (i l : Set.Iio k) (h : i ≤ l) : (p i).Extends (p l) := by
      rcases lt_or_eq_of_le h with h | rfl
      · exact ((hp l).2.2.2.2 ⟨i.val, h⟩).1
      · exact ⟨Set.Subset.rfl, Set.Subset.rfl, fun x y hh => congrArg (p i).f.mapOcc
          ((p i).V.into.mapOcc_injective hh)⟩
    let a := ((⋃ i, (p i).A.image) ∪ ⋃ i, req (p i)) ∩ base k
    let v := (⋃ i, (p i).V.image) ∪ (Set.range d ∩ top k)
    have ha : #a ≤ ν := (mk_le_mk_of_subset Set.inter_subset_left).trans
      (boundedUnion85 inf _ _ (boundedFamily85 inf hpre _ fun i => (p i).A.card_image_le)
        (boundedFamily85 inf hpre _ fun i => hreq (p i)))
    have hv : #v ≤ ν := boundedUnion85 inf _ _
      (boundedFamily85 inf hpre _ fun i => (p i).V.card_image_le)
      ((mk_le_mk_of_subset Set.inter_subset_left).trans (mk_range_le.trans hα))
    have hva : v ⊆ top k := Set.union_subset (Set.iUnion_subset fun i =>
      (hp i).2.2.1.trans (tm i.property.le)) Set.inter_subset_right
    have old : ∃ old : Option (U.OldComparison B j b),
        (∀ L ∈ old, L.M.μ = ν ∧ Set.range L.t.mapOcc ⊆ v) ∧
        ∀ i (x : Occurrence K S (W.asSystem hν (p i).V.obj)),
          ∃ L ∈ old, ∃ z, L.t.mapOcc z = (p i).V.into.mapOcc x ∧
            L.f.mapOcc z = (p i).f.mapOcc x := by
      by_cases hn : Nonempty (Set.Iio k)
      · let := hn
        by_cases hm : ∃ m : Set.Iio k, ∀ i, i ≤ m
        · obtain ⟨m, hm⟩ := hm
          obtain ⟨L, hL⟩ := (hp m).1
          refine ⟨some L, ?_, fun i x => ?_⟩
          · simpa only [Option.mem_some_iff, forall_eq'] using
              (show L.M.μ = ν ∧ Set.range L.t.mapOcc ⊆ v from
                ⟨hL.1, hL.2.2.1 ▸ (Set.subset_iUnion (fun i =>
                  (p i).V.image) m).trans Set.subset_union_left⟩)
          · obtain ⟨y, hy⟩ := (coh i m (hm i)).2.1 (Set.mem_range_self x)
            obtain ⟨z, hz⟩ := (show (p m).V.into.mapOcc y ∈ Set.range L.t.mapOcc from
              hL.2.2.1 ▸ Set.mem_range_self y)
            exact ⟨L, rfl, z, hz.trans hy,
              (hL.2.2.2 _ _ hz).trans ((coh i m (hm i)).2.2 _ _ hy.symm).symm⟩
        · have : NoMaxOrder (Set.Iio k) := ⟨fun i => by
            by_contra! h
            exact hm ⟨i, h⟩⟩
          obtain ⟨q, ext, hA, hV, -⟩ :=
            ComparisonSquare85.exists_union hW hle U.incl_arrow hpre p coh
          let i0 := Classical.arbitrary (Set.Iio k)
          obtain ⟨_, hL0⟩ := (hp i0).1
          obtain ⟨L, hL⟩ := markLimit k q (hL0.carries.mono (ext i0))
            (hA ▸ hDX k hn ▸ Set.iUnion_mono fun i => (hp i).2.1)
            (hV ▸ hDY k hn ▸ Set.iUnion_mono fun i => (hp i).2.2.1) (by
              rintro ξ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hV ▸ hx)
              let z := (D k).x.mapOcc (((r k).r ξ).mapOcc x)
              have hz : z ∈ req (p i) := Or.inr (Set.mem_iUnion.mpr
                ⟨k, Set.mem_iUnion.mpr ⟨ξ, ⟨_, ⟨_, hi, rfl⟩, rfl⟩⟩⟩)
              have hav : z ∈ ⋃ i : Set.Iio k, base i.val := hDX k hn ▸ Set.mem_range_self _
              obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hav
              obtain ⟨m, hm⟩ := exists_gt (max i l)
              have him := (le_max_left i l).trans_lt hm
              exact (ext m).1 (((hp m).2.2.2.2 ⟨i.val, him⟩).2
                ⟨hz, bm (show l.val ≤ m.val from (le_max_right i l).trans hm.le) hl⟩))
          refine ⟨some L, ?_, fun i x => ?_⟩
          · intro L' h
            obtain rfl : L = L' := Option.mem_some_iff.mp h
            exact ⟨hL.1, hL.2.2.1 ▸ hV ▸ Set.subset_union_left⟩
          · obtain ⟨y, hy⟩ := (ext i).2.1 (Set.mem_range_self x)
            obtain ⟨z, hz⟩ := (show q.V.into.mapOcc y ∈ Set.range L.t.mapOcc from hL.2.2.1 ▸
              Set.mem_range_self y)
            exact ⟨L, rfl, z, hz.trans hy, (hL.2.2.2 _ _ hz).trans ((ext i).2.2 _ _ hy.symm).symm⟩
      · exact ⟨none, by simp, fun i => (hn ⟨i⟩).elim⟩
    obtain ⟨L, hL, old⟩ := old
    obtain ⟨q, hq, qa, qv, qA, qV, agrees⟩ := stage (s k) a v ha hv Set.inter_subset_right hva L hL
    refine ⟨q, hq, qA, qV, Set.subset_union_right.trans qv, fun i => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · exact fun x hx => qa ⟨Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩), bm i.property.le ((hp i).2.1 hx)⟩
    · exact (Set.subset_iUnion (fun i => (p i).V.image) i).trans (Set.subset_union_left.trans qv)
    · intro x y he
      obtain ⟨l, hl, z, hz, hz'⟩ := old i x
      exact hz'.symm.trans (agrees l hl z y (hz.trans he))
    · exact fun x hx => qa ⟨Or.inr (Set.mem_iUnion.mpr ⟨i, hx.1⟩), hx.2⟩
  obtain ⟨p, hp⟩ := chooseStages85 good step
  refine ⟨p, ?_, fun i => (hp i).1.choose_spec.carries, fun i => (hp i).2.2.2.1, ?_⟩
  · intro i k h
    rcases lt_or_eq_of_le h with h | rfl
    · exact ((hp k).2.2.2.2 ⟨i, h⟩).1
    · exact ⟨Set.Subset.rfl, Set.Subset.rfl, fun x y hh =>
      congrArg (p i).f.mapOcc ((p i).V.into.mapOcc_injective hh)⟩
  · exact fun i k h ξ x hx => ((hp k).2.2.2.2 ⟨i, h⟩).2 ⟨Or.inl (Set.mem_iUnion.mpr ⟨ξ,
    hx.1⟩), hx.2⟩

/-- At the final limit both retraction families are needed, but no marked
structure on the ambient union is assumed. -/
theorem infra_85_final_square [Nonempty J] [NoMaxOrder J] (hW : IsWorkingPackage W)
    (hle : ν ≤ μ) (hJ : #J ≤ ν) (s : J → I) (hs : Monotone s) (hcof : IsCofinal (Set.range s))
    (hj : W.permitted U.X B j) (rT : Retractions85 U.incl ν) (rB : Retractions85 j ν)
    {α : Type u} (d : α → Occurrence K S (W.asSystem C.eligible U.Y)) (hα : #α < ν)
    (p : J → ComparisonSquare85 hν U.incl j) (coh : ∀ i k, i ≤ k → (p i).Extends (p k))
    (mark : ∀ i, U.CarriesMark (p i) b)
    (entries : ∀ i, Set.range d ∩ Set.range (U.legY (s i)).mapOcc ⊆ (p i).V.image)
    (req : ∀ i k, i < k → ∀ ξ,
      (((rT.r ξ).mapOcc '' (p i).V.image) ∪ ((rB.r ξ).mapOcc '' Set.range (p i).f.mapOcc)) ∩
        Set.range (U.legX (s k)).mapOcc ⊆ (p k).A.image)
    (types : ∀ (F : RetractedComparison85 hν U.incl j) {γ : Type u}
      (z : γ → Occurrence K S (W.asSystem hν F.U)), #γ < ν →
      SameGaloisType (asTuple U.incl U.incl_arrow (F.toT.mapOcc ∘ z))
        (asTuple j hj (F.toB.mapOcc ∘ z)) (Equiv.refl _) (Equiv.refl _)) :
    U.TransfersTupleTo B j hj b d := by
  obtain ⟨q, ext, -, hV, hB⟩ := ComparisonSquare85.exists_union hW hle U.incl_arrow hJ p coh
  have close (i : J) (ξ : ν.out) {x}
      (hx : x ∈ (rT.r ξ).mapOcc '' (p i).V.image ∪ (rB.r ξ).mapOcc '' Set.range (p i).f.mapOcc) :
      x ∈ q.A.image := by
    obtain ⟨v, x⟩ := x
    obtain ⟨i0, y, hy⟩ := U.coversX v x
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hcof i0
    obtain ⟨k, hk⟩ := exists_gt (max i l)
    exact (ext k).1 (req i k ((le_max_left ..).trans_lt hk) ξ
      ⟨hx, U.range_legX_mono (hl.trans (hs ((le_max_right ..).trans hk.le)))
        ⟨⟨v, y⟩, congrArg (Sigma.mk v) hy⟩⟩)
  have vertex {v} {z : ((W.asSystem C.eligible U.X).obj v).carrier} (h : ⟨v, z⟩ ∈ q.A.image) :
      ∃ y, q.A.into.onVertex v y = z := by
    obtain ⟨⟨w, a⟩, ha⟩ := h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp ha
    exact ⟨a, eq_of_heq he⟩
  have fixed {T : W.Object μ C.eligible} {e : ObjectArrow U.X T} (r : Retractions85 e ν)
      (a : Occurrence K S (W.asSystem C.eligible U.X)) :
      Finite {i // (r.r i).onVertex a.1 (e.onVertex a.1 a.2) ≠ a.2} := by
    have := r.fixes a
    apply Finite.of_injective (fun i => (⟨i.val, fun h => i.property (infra_75s_occ_snd h)⟩ :
      {i // (r.r i).mapOcc (e.mapOcc a) ≠ a}))
    intro x y h
    exact Subtype.ext (show x.val = y.val from congrArg (fun z => z.val) h)
  let F : RetractedComparison85 hν U.incl j :=
    { A := q.A.obj, U := q.V.obj, incl := q.g, incl_arrow := q.hg
      toC := q.A.into, toT := q.V.into, toB := q.f
      toC_arrow := q.A.permitted, toT_arrow := q.V.permitted, toB_arrow := q.hf
      squareT := q.squareT.symm, squareB := q.squareB.symm
      rIdx := ν.out, rCard := mk_out ν, rT := rT.r, rB := rB.r
      rT_arrow := rT.hr, rB_arrow := rB.hr, fixesT := fixed rT, fixesB := fixed rB
      imagesT := fun v ξ a => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show q.V.into.mapOcc ⟨v, a⟩ ∈ ⋃ i, (p i).V.image from
          hV ▸ Set.mem_range_self _)
        exact vertex (close i ξ (Or.inl ⟨_, hi, rfl⟩))
      imagesB := fun v ξ a => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show q.f.mapOcc ⟨v, a⟩ ∈ ⋃ i,
          Set.range (p i).f.mapOcc from
          hB ▸ Set.mem_range_self _)
        exact vertex (close i ξ (Or.inr ⟨_, hi, rfl⟩)) }
  let i0 := Classical.arbitrary J
  choose om hom hbm using (mark i0).mono (ext i0)
  have hd (a : α) : d a ∈ q.V.image := by
    obtain ⟨i, y, hy⟩ := U.coversY (d a).1 (d a).2
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcof i
    exact (ext k).2.1 (entries k ⟨Set.mem_range_self a, U.range_legY_mono hk
      ⟨⟨_, y⟩, congrArg (Sigma.mk (d a).1) hy⟩⟩)
  choose od hod using hd
  have : Finite (C.pair C.origin).bIdx := Finite.of_equiv _
    ((C.pair C.origin).realEq.trans (P.arity _ _)).symm
  have hinf := W.eligible_infinite _ hν
  obtain ⟨ρ, hρ, H, l, r, hl, hr, hc, hv⟩ := types F (Sum.elim om od)
    (WorkingScheme.sum_mk_lt_of_lt hinf ((lt_aleph0_of_finite _).trans_le hinf) hα)
  refine ⟨fun a => q.f.mapOcc (od a), ρ, hρ, H, l, r, hl, hr, hc, ?_⟩
  rintro (k | a)
  · have h := hv (Sum.inl k)
    change l.mapOcc (q.V.into.mapOcc (om k)) = r.mapOcc (q.f.mapOcc (om k)) at h
    rwa [hom k, hbm k] at h
  · have h := hv (Sum.inr a)
    change l.mapOcc (q.V.into.mapOcc (od a)) = r.mapOcc (q.f.mapOcc (od a)) at h
    rwa [hod a] at h

end MarkedChain85.RawUnion
end AEC
