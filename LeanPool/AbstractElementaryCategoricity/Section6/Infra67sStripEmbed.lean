/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, fresh strip at
  the source level
- step: at a sufficiently closed level `ν`, every same-level extension of a well-ordered
  presentation `G(J)` embeds over `G(J)` into `G(J ⊕ₗ F)`, where `F = ℕ ×ₗ ν` is a fresh convex
  strip appended after `J`
- excerpt: aec.tex 2761 (Proposition 6.15) "Put A = G(J). Insert into J a fresh convex strip of
  size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting
  object by A⁺. Then every same-level extension of A embeds into A⁺ over A. In particular this
  applies to G = F and to well-ordered presentations."
- note: Interpretation (proof route of Corollary 6.7), not a repair: Proposition 6.15 at the source
  level `ν` for the strip appended at the end of `J` (the substrips are the fibres `{n} × ν`); used
  by `infra_67s_amalgam_at_mu` to amalgamate a level-`ν` extension with a presentation suborder of
  a chart of `N` and to keep that suborder fixed. Proof: `infra_615_stripTower_of_strip` and
  `general_615_tower_exhaust`, exactly as in the approximate-retraction tail
  `infra_72_testing_tail`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Well-ordered orders are padded, hence admissible for the padded presentation `F`. -/
instance infra_67s_padded_of_wf (J : Type u) [LinearOrder J] [WellFoundedLT J] :
    Fact (IsPadded J) := ⟨ret_padded J⟩

/-- The order `J` followed by a fresh strip `F`. -/
abbrev stripAppend (J F : Type u) : Type u := J ⊕ₗ F

instance stripAppend_nonempty (J F : Type u) [Nonempty J] :
    Nonempty (stripAppend J F) := ⟨toLex (Sum.inl (Classical.arbitrary J))⟩

/-- The left summand inclusion `J ↪o J ⊕ₗ F`. -/
def stripInl (J F : Type u) [LinearOrder J] [LinearOrder F] : J ↪o stripAppend J F :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x)) (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h)

/-- The right summand inclusion `F ↪o J ⊕ₗ F`. -/
def stripInr (J F : Type u) [LinearOrder J] [LinearOrder F] : F ↪o stripAppend J F :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inr x)) (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h)

/-- A level-`ν` order followed by the strip `ℕ ×ₗ ν` still has size `ν`. -/
theorem stripAppend_card {J : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (hJ : #J = ν) : #(stripAppend J (RetFiber ν)) = ν := by
  change #(J ⊕ RetFiber ν) = ν
  rw [mk_sum, lift_id, lift_id, hJ, freshOrder_card hν, add_eq_self hν]

/-- **Fresh strip after a padded order (`infra_67s_strip_embed_padded`).** Proposition 6.15
(aec.tex 2761) at a level `ν` of the testing tail for a padded `J` and an arbitrary strip order `F`
appended after it, whose countably many disjoint convex substrips `V n` of size `ν` are padded:
"Put A = G(J). Insert into J a fresh convex strip of size µ with countably many disjoint convex
substrips, each of size µ ... Then every same-level extension of A embeds into A⁺ over A"; the
orders used are padded (aec.tex 3345 "We may take J, Z, and a further order W, to be padded dense
orders"). The well-ordered case `infra_67s_strip_embed` is the instance `F = ℕ ×ₗ ν`.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): generalised from
`infra_67s_strip_embed` (shared code) for the samples of Lemma 8.3. -/
theorem infra_67s_strip_embed_padded_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J F : Type u) [LinearOrder J] [Nonempty J] [Fact (IsPadded J)]
    [LinearOrder F] [Fact (IsPadded (stripAppend J F))]
    (hJ : #J = ν) (hF : #F = ν) (hJp : #(stripAppend J F) = ν) (V : ℕ → Set F)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = ν) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVp : ∀ n, IsPadded ↥(V n)) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J F) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J F) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J F) hJp v
          ((W.template.onOrder (stripInl J F)).onVertex v x) := by
  classical
  have hνs := tail.mem hνT
  have hνC : ν ∈ tail.C.tail := hνs.1
  have hν0 : ℵ₀ < ν := hνs.2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < ν → tail.g σ < ν := hνs.2.2
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(tail.fs.Lab v) < ν :=
    (le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt
      (tail.lab hνT)
  let emb := stripInl J F
  let inr := stripInr J F
  let strip : Set (stripAppend J F) := Set.range inr
  let V' : ℕ → Set (stripAppend J F) := fun n => inr '' V n
  have hinr : ∀ c : stripAppend J F, (∃ a : J, c = emb a) ∨ ∃ b : F, c = inr b := by
    intro c
    rcases h : ofLex c with a | b
    · exact Or.inl ⟨a, by rw [← toLex_ofLex c, h]; rfl⟩
    · exact Or.inr ⟨b, by rw [← toLex_ofLex c, h]; rfl⟩
  have hlt : ∀ (a : J) (b : F), emb a < inr b := fun a b => Sum.Lex.inl_lt_inr a b
  have hs : IsConvexRegion strip := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ c hac hcb
    rcases hinr c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact absurd hac (not_le.2 (hlt a x))
    · exact ⟨b, rfl⟩
  have hsc : #strip = ν := by
    rw [mk_range_eq _ inr.injective]; exact hF
  have hV' : ∀ n, IsConvexRegion (V' n) ∧ #(V' n) = ν ∧ V' n ⊆ strip := by
    intro n
    refine ⟨?_, ?_, Set.image_subset_range _ _⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c hac hcb
      rcases hinr c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact absurd hac (not_le.2 (hlt a x))
      · exact ⟨b, (hV n).1 x hx y hy b (inr.le_iff_le.mp hac) (inr.le_iff_le.mp hcb), rfl⟩
    · rw [mk_image_eq inr.injective, (hV n).2]
  have hd : Pairwise (Function.onFun Disjoint V') := fun m n hmn =>
    (Set.disjoint_image_iff inr.injective).mpr (hVd hmn)
  have hc : Set.range emb ∪ strip = Set.univ := by
    apply Set.eq_univ_of_forall
    intro c
    rcases hinr c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hds : Disjoint (Set.range emb) strip := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact absurd hb (ne_of_gt (hlt a b))
  obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip J hJ (stripAppend J F) emb strip V' hJp
    hs hsc hV' hd hc hds
  have : ∀ n, Fact (IsPadded ↥(Tw.X n)) := fun n =>
    ⟨tail.N.adm_mono J _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
  have hfresh : ∀ n, IsPadded ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
    rw [hfr n]
    refine General.isPadded_of_embedding (hVp n)
      (OrderEmbedding.ofStrictMono (fun x => ⟨inr x.val, x.val, x.property, rfl⟩)
        (fun a b h => inr.strictMono h)) ?_
    change #↥(inr '' V n) = #↥(V n)
    exact mk_image_eq inr.injective
  obtain ⟨g₀, hg₀, hcomm⟩ := General.general_615_tower_exhaust hW tail.C hνC hν0 hlab tail.N
    (tail.bound hν) hclosed Tw hfresh hJp f hf
  refine ⟨g₀, hg₀, fun v x => ?_⟩
  have hcomm' := hcomm v x
  rwa [hTw] at hcomm'

theorem infra_67s_strip_embed_padded {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J F : Type u) [LinearOrder J] [Nonempty J] [Fact (IsPadded J)]
    [LinearOrder F] [Fact (IsPadded (stripAppend J F))]
    (hJ : #J = ν) (hF : #F = ν) (hJp : #(stripAppend J F) = ν) (V : ℕ → Set F)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = ν) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVp : ∀ n, IsPadded ↥(V n)) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J F) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J F) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J F) hJp v
          ((W.template.onOrder (stripInl J F)).onVertex v x) :=
  infra_67s_strip_embed_padded_core hW.core tail hνT hν J F hJ hF hJp V hV hVd hVp B f hf

/-- **Fresh strip at the source level (`infra_67s_strip_embed`).** Proposition 6.15 at a level
`ν` of the testing tail, for the strip `ℕ ×ₗ ν` appended after a well-ordered `J` of size `ν`:
every permitted extension `f : G(J) → B` at level `ν` has a permitted `g : B → G(J ⊕ₗ F)` with
`f ≫ g` the presentation arrow of `J ↪o J ⊕ₗ F`. -/
theorem infra_67s_strip_embed_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J (RetFiber ν)) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J (RetFiber ν)) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J (RetFiber ν)) hJp v
          ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x) := by
  classical
  have hνinf := W.eligible_infinite ν hν
  refine infra_67s_strip_embed_padded_core hW tail hνT hν J (RetFiber ν) hJ (freshOrder_card
    hνinf) hJp
    (fun n => retFiberIn n '' Set.univ) (fun n => ⟨retFiberIn_convex n (by simp [IsConvexRegion]),
      by rw [mk_image_eq (retFiberIn n).injective, mk_univ, mk_lvlOrder hνinf]⟩) ?_
    (fun n => ret_padded _) B f hf
  intro m n hmn
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, hab⟩
  exact hmn (congrArg (fun x : RetFiber ν => (ofLex x).1) hab).symm

theorem infra_67s_strip_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J (RetFiber ν)) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J (RetFiber ν)) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J (RetFiber ν)) hJp v
          ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x) :=
  infra_67s_strip_embed_core hW.core tail hνT hν J hJ hJp B f hf

end
end AEC
