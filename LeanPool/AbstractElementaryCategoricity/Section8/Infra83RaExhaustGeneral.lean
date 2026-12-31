/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.RemoveArity83
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.NestedLists83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83VertexLsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section4.Prop43BAF
public import LeanPool.AbstractElementaryCategoricity.Section8.OrderColimit83


/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: exhausting lists of uniformly bounded horizontal arity.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The inclusion of finite suborders `s ⊆ t` of `I`. -/
def finsetIncl83 {I : Type u} [LinearOrder I] {s t : Finset I} (h : s ⊆ t) :
    {x // x ∈ s} ↪o {x // x ∈ t} :=
  OrderEmbedding.ofStrictMono (fun x => ⟨x.val, h x.property⟩) (fun _ _ hab => hab)

instance instNonemptyIdx83 {I : Type u} (s : OCol83.Idx I) :
    Nonempty {x // x ∈ s.val} :=
  s.property.to_subtype

/-- **Exhausting lists** (proof of Lemma 8.3, aec.tex 3388-3390): "Choose nested bounded lists
exhausting Y_H in countably many steps. They may be chosen so that at each step every entry uses at
most a fixed finite number of horizontal indices: increase a cardinal bound cofinally to λ and the
finite index-arity bound at the same time. Every term has finite arity. Include also full
enumerations of small vertex witness models for finite index sets in the corresponding bounded part
of H. Their enumerated entries still have uniformly finite horizontal arity per entry, independently
of term depth." Stage `n` has size below `#I`, its entries have horizontal support at most `q n`
(`Template83G.HorizSupport`), and the vertex witness models (values of `F^b` on finite suborders)
are each enumerated inside one stage (`StageCover83`).
Bounded stages use `Template83G.smallF` (values of `F^b` on finite suborders are bounded) and
`EvalCol83G.hTL` (`ℵ₀ < #I`); countable cofinality is `hcof`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): second piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_exhaust_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (_hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (hcof : Ordinal.cof (#I).ord = ℵ₀) :
    ∃ (α : ℕ → Type u) (c : ∀ n, α n → Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
      (e : ∀ n, α n → α (n + 1)) (q : ℕ → ℕ),
      (∀ n, #(α n) < #I) ∧ (∀ n i, c (n + 1) (e n i) = c n i) ∧ (∀ o, ∃ n i, c n i = o) ∧
      (∀ n i, D.HorizSupport I hI (q n) (c n i)) ∧ StageCover83 c := by
  classical
  have : Finite S.Vertex := S.vertexFinite
  have hω : ℵ₀ < #I := (D.hTL _ hI).1
  obtain ⟨κ, hκ, hsmall⟩ := D.smallF I hI
  -- the pieces: the elements supported in a finite suborder `J` (the image of `F^b(J)`)
  let Piece : Finset I → Set (Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) := fun J =>
    {o | ∃ (_ : Nonempty {x // x ∈ J}), ∃ x, D.eY I hI o.1
      ((D.F.onOrder (OrderEmbedding.subtype (· ∈ J))).onVertex (Sum.inr o.1) x) = o.2}
  have hPcard : ∀ J, #(Piece J) ≤ max ℵ₀ κ := by
    intro J
    by_cases hJ : J.Nonempty
    · have : Nonempty {x // x ∈ J} := hJ.to_subtype
      have hsub : Piece J ⊆ Set.range (fun p : Σ v,
        ((D.F.present {x // x ∈ J}).obj (Sum.inr v)).carrier =>
          (⟨p.1, D.eY I hI p.1 ((D.F.onOrder (OrderEmbedding.subtype (· ∈ J))).onVertex
            (Sum.inr p.1) p.2)⟩ : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))) := by
        rintro ⟨v, y⟩ ⟨_, x, hx⟩
        exact ⟨⟨v, x⟩, by simp only at hx ⊢; rw [hx]⟩
      refine (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans ?_)
      rw [Cardinal.mk_sigma]
      refine (Cardinal.sum_le_sum _ (fun _ => κ) (fun v => hsmall J v)).trans ?_
      rw [Cardinal.sum_const']
      exact (mul_le_mul' ((Cardinal.mk_lt_aleph0 _).le.trans (le_max_left _ _))
        (le_max_right _ _)).trans (Cardinal.mul_eq_self (le_max_left _ _)).le
    · have h0 : #(Piece J) = 0 :=
        Cardinal.mk_eq_zero_iff.2 ⟨fun ⟨o, ⟨⟨x⟩, _⟩⟩ => hJ ⟨x.val, x.property⟩⟩
      rw [h0]
      exact zero_le
  -- 3388: an exhaustion of `I` by countably many sets of size below `#I` (countable cofinality)
  obtain ⟨A, hAk, hAs, hAc⟩ := exists_countable_set_exhaustion (X := I) rfl hω.le hcof
  obtain ⟨hNk, hNs, hNJ⟩ := infra_83_nested_lists hω (max_lt hω hκ) A
    (monotone_nat_of_le_succ hAs) hAc hAk Piece hPcard
  refine ⟨fun n => ↥(nestedList83 A Piece n), fun n i => i.val,
    fun n i => ⟨i.val, hNs n i.property⟩,
    fun n => n, hNk, fun n i => rfl, fun o => ?_, fun n i => ?_, ?_⟩
  · -- exhaustion: every element has finite support (3387 "Every term has finite arity")
    obtain ⟨s, hne, y, hy⟩ := D.finitary I hI o
    have ho : o ∈ Piece s := ⟨hne, y, by rw [hy]; exact Language.Equiv.apply_symm_apply _ _⟩
    obtain ⟨n, hn⟩ := hNJ s
    exact ⟨n, ⟨o, hn ho⟩, rfl⟩
  · -- entries of stage `n` use at most `n` horizontal indices (3389)
    obtain ⟨⟨J, hJA, hJc⟩, hne, x, hx⟩ := Set.mem_iUnion.1 i.property
    unfold Template83G.HorizSupport
    exact ⟨J, hne, hJc, x, hx⟩
  · -- 3390: the vertex witness models `F^b(s)` over finite `s`, each inside one stage
    intro v
    let Sys : DirectedSystem K.τ :=
      { ι := OCol83.Idx I
        nonempty := ⟨⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩⟩
        rel := fun s t => s.val ⊆ t.val
        refl := fun s => Finset.Subset.refl _
        trans := fun h1 h2 => h1.trans h2
        directed := fun s t => ⟨OCol83.up s t, Finset.subset_union_left, Finset.subset_union_right⟩
        obj := fun s => (D.F.present {x // x ∈ s.val}).obj (Sum.inr v)
        map := fun {s t} hst => (D.F.onOrder (finsetIncl83 hst)).onVertex (Sum.inr v)
        map_refl := fun s => by
          ext x
          have e : finsetIncl83 (Finset.Subset.refl s.val) = (OrderIso.refl _).toOrderEmbedding :=
            RelEmbedding.ext fun _ => rfl
          change (D.F.onOrder (finsetIncl83 (Finset.Subset.refl s.val))).onVertex (Sum.inr v) x = x
          rw [e]
          exact D.F.onOrder_id _ x
        map_trans := fun {s t w} h1 h2 => by
          ext x
          have e : finsetIncl83 (h1.trans h2) = (finsetIncl83 h1).trans (finsetIncl83 h2) :=
            RelEmbedding.ext fun _ => rfl
          change (D.F.onOrder (finsetIncl83 (h1.trans h2))).onVertex (Sum.inr v) x = _
          rw [e]
          exact D.F.onOrder_comp _ _ _ x }
    let g : ∀ j : OCol83.Idx I, (Sys.obj j).carrier ↪[K.τ]
        ((W.asSystem (D.hT.1 hI) (D.Y I hI)).obj v).carrier := fun j =>
      (D.eY I hI v).toEmbedding.comp
        ((D.F.onOrder (OrderEmbedding.subtype (· ∈ j.val))).onVertex (Sum.inr v))
    refine ⟨Sys, g, fun j => (D.F.present _).inK _, fun hjk => (D.F.onOrder _).onVertex_strong _,
      fun j => K.strong_trans _ _ ((D.F.onOrder _).onVertex_strong _)
        (strong_equiv83 ((D.F.present I).inK _) _), fun {j k} hjk => ?_, fun a => ?_, fun j => ?_⟩
    · ext y
      have e : OrderEmbedding.subtype (· ∈ j.val) =
          (finsetIncl83 hjk).trans (OrderEmbedding.subtype (· ∈ k.val)) :=
        RelEmbedding.ext fun _ => rfl
      change D.eY I hI v ((D.F.onOrder (OrderEmbedding.subtype (· ∈ k.val))).onVertex (Sum.inr v)
        ((D.F.onOrder (finsetIncl83 hjk)).onVertex (Sum.inr v) y)) =
        D.eY I hI v ((D.F.onOrder (OrderEmbedding.subtype (· ∈ j.val))).onVertex (Sum.inr v) y)
      rw [e]
      exact (congrArg (D.eY I hI v) (D.F.onOrder_comp _ _ _ y)).symm
    · obtain ⟨s, ⟨x0⟩, y, hy⟩ := D.finitary I hI ⟨v, a⟩
      refine ⟨⟨s, ⟨x0.val, x0.property⟩⟩, y, ?_⟩
      change D.eY I hI v _ = a
      exact (congrArg (D.eY I hI v) hy).trans (Language.Equiv.apply_symm_apply _ _)
    · obtain ⟨n, hn⟩ := hNJ j.val
      exact ⟨n, fun y => ⟨⟨_, hn ⟨inferInstance, y, rfl⟩⟩, rfl⟩⟩

end
end AEC
