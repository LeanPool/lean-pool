/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sSbStep
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sSbRegular

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the θ⁺-chain of level-λ pairs A_α ≤ U_α inside R_i, S_i, with copies of every bounded list
  from the chain inside the chain
- excerpt: aec.tex 2987-2995 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects
  inside R_i, S_i. Keep I_p in every base and b in every top. At successor stage α + 1, take a
  tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i.
  Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using
  the first closure requirement. The requests have cardinality λ. ... Let c have length at most θ
  in U. Regularity of θ^+ puts (b, c) inside some U_α. The next base contains λ copies of its type
  over X_i, with the exception estimates above."
- note: piece of `infra_78s_sh_build`. The pairs are recorded with their arrows into X_i ≤ Y_i and
  increasing images (the union is taken in `infra_78s_sb_union`); the copies clause is stated for
  every list of length ≤ θ whose entries lie in the images of the chain ("Regularity of θ^+ puts
  (b, c) inside some U_α"). Interpretation (not a repair): lists with repeated entries are handled
  by enumerating `U_α × Θ` (`|Θ| = λ`), so that every bounded list is an injective sub-list of a
  requested one (the single-model repetition lists, `infra78BkRep`). Assembled (Dec 8) by
  well-founded recursion on θ⁺ from `infra_78s_sb_step` (one step, applied at every stage α to I_p
  ∪ the earlier base images and b ∪ the earlier top images) and `infra_78s_sb_regular` (regularity
  of θ⁺). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The θ⁺-chain of pairs.** -/
theorem infra_78s_sb_chain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : TupleOver K S W hμ X} (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (hθμ : θ < μ)
    (hidx : #p.idx ≤ θ) (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ)
    (i : (Order.succ ρ).ord.ToType) (h1 : M.Req1 i) (h2 : M.Req2 i) :
    ∃ (A U : (Order.succ θ).ord.ToType → W.Object μ hμ)
      (fa : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ (M.Xs i)))
      (fu : ∀ α, SystemArrow K S (W.asSystem hμ (U α)) (W.asSystem hκ (M.Ys i)))
      (incl : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (U α))),
      (∀ α, W.permitted (X := A α) (Y := M.Xs i) (fa α)) ∧
      (∀ α, W.permitted (X := U α) (Y := M.Ys i) (fu α)) ∧
      (∀ α, W.permitted (X := A α) (Y := U α) (incl α)) ∧
      (∀ α, SystemArrow.comp (incl α) (fu α) = SystemArrow.comp (fa α) (M.j i)) ∧
      (∀ α β, α ≤ β → Set.range (fa α).mapOcc ⊆ Set.range (fa β).mapOcc) ∧
      (∀ α β, α ≤ β → Set.range (fu α).mapOcc ⊆ Set.range (fu β).mapOcc) ∧
      (∀ α, Set.range (fu α).mapOcc ⊆ M.Sb i) ∧
      (∀ α a k, ∃ y, (fa α).mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
      (∀ α a, ∃ y, (fu α).mapOcc y = M.b i a) ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, ∃ α y, (fu α).mapOcc y = d a) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, ∃ α y, (fa α).mapOcc y = fam k a) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := by
  classical
  have hμ0 := W.eligible_infinite μ hμ
  have hcard : #(Order.succ θ).ord.ToType = Order.succ θ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hιμ : #(Order.succ θ).ord.ToType ≤ μ := hcard.trans_le (Order.succ_le_of_lt hθμ)
  -- "Keep I_p in every base and b in every top."
  let anc : Set (Occurrence K S (W.asSystem hκ (M.Xs i))) :=
    Set.range (fun ka : seq.κIndex × p.idx => (M.ι i).mapOcc (seq.family ka.1 ka.2))
  let bset : Set (Occurrence K S (W.asSystem hκ (M.Ys i))) := Set.range (M.b i)
  have hanc : #anc ≤ μ := Cardinal.mk_range_le.trans seq.concat_bounded.le
  have hbset : #bset ≤ μ := Cardinal.mk_range_le.trans (hidx.trans hθμ.le)
  have hancR : anc ⊆ M.R i := by rintro _ ⟨ka, rfl⟩; exact M.anchors i ka.1 ka.2
  have hbS : bset ⊆ M.Sb i := by rintro _ ⟨a, rfl⟩; exact M.b_mem i a
  -- the requests at stage α: the earlier images
  let A0 : ∀ α : (Order.succ θ).ord.ToType,
      (∀ β, β < α → General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i)) →
        Set (Occurrence K S (W.asSystem hκ (M.Xs i))) := fun α IH =>
    anc ∪ ⋃ β : {β // β < α}, Set.range (IH β.val β.property).fa.mapOcc
  let B0 : ∀ α : (Order.succ θ).ord.ToType,
      (∀ β, β < α → General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i)) →
        Set (Occurrence K S (W.asSystem hκ (M.Ys i))) := fun α IH =>
    bset ∪ ⋃ β : {β // β < α}, Set.range (IH β.val β.property).fv.mapOcc
  have hA0 : ∀ α IH, A0 α IH ⊆ M.R i := fun α IH =>
    Set.union_subset hancR (Set.iUnion_subset fun β => (IH β.val β.property).rA)
  have hB0 : ∀ α IH, B0 α IH ⊆ M.Sb i := fun α IH =>
    Set.union_subset hbS (Set.iUnion_subset fun β => (IH β.val β.property).rV)
  have hcA0 : ∀ α IH, #(A0 α IH) ≤ μ := fun α IH => by
    refine (Cardinal.mk_union_le _ _).trans ((add_le_add hanc ?_).trans (add_eq_self hμ0).le)
    refine (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' ((mk_subtype_le _).trans hιμ)
      (ciSup_le' fun β => Cardinal.mk_range_le.trans (General.cardOcc _))).trans
      (mul_eq_self hμ0).le)
  have hcB0 : ∀ α IH, #(B0 α IH) ≤ μ := fun α IH => by
    refine (Cardinal.mk_union_le _ _).trans ((add_le_add hbset ?_).trans (add_eq_self hμ0).le)
    refine (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' ((mk_subtype_le _).trans hιμ)
      (ciSup_le' fun β => Cardinal.mk_range_le.trans (General.cardOcc _))).trans
      (mul_eq_self hμ0).le)
  -- "At successor stage α + 1 ... using the first closure requirement" (one step at every stage)
  have hstep := fun α IH => infra_78s_sb_step hW θ hθ hθμ seq M i h1 h2 (A0 α IH) (B0 α IH)
    (hA0 α IH) (hB0 α IH) (hcA0 α IH) (hcB0 α IH)
  choose F hF using hstep
  obtain ⟨st, hst⟩ : ∃ st : (Order.succ θ).ord.ToType →
      General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i), ∀ α, st α = F α (fun β _ => st β) :=
    ⟨fun α => (wellFounded_lt (α := (Order.succ θ).ord.ToType)).fix F α,
      fun α => WellFounded.fix_eq _ _ _⟩
  have spec : ∀ α, A0 α (fun β _ => st β) ⊆ Set.range (st α).fa.mapOcc ∧
      B0 α (fun β _ => st β) ⊆ Set.range (st α).fv.mapOcc ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, d a ∈ B0 α (fun β _ => st β)) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, fam k a ∈ Set.range (st α).fa.mapOcc) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := fun α => by
    rw [hst α]
    exact hF α (fun β _ => st β)
  refine ⟨fun α => (st α).A, fun α => (st α).V, fun α => (st α).fa, fun α => (st α).fv,
    fun α => (st α).incl, fun α => (st α).hfa, fun α => (st α).hfv, fun α => (st α).hincl,
    fun α => (st α).sq, ?_, ?_, fun α => (st α).rV, ?_, ?_, ?_⟩
  · intro α β hαβ
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact subset_rfl
    · intro z hz
      exact (spec β).1 (Or.inr (Set.mem_iUnion.2 ⟨⟨α, hlt⟩, hz⟩))
  · intro α β hαβ
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact subset_rfl
    · intro z hz
      exact (spec β).2.1 (Or.inr (Set.mem_iUnion.2 ⟨⟨α, hlt⟩, hz⟩))
  · intro α a k
    exact (spec α).1 (Or.inl ⟨(a, k), rfl⟩)
  · intro α a
    exact (spec α).2.1 (Or.inl ⟨a, rfl⟩)
  · intro J d hJ hd
    choose αa ya hya using hd
    -- "Regularity of θ^+ puts (b, c) inside some U_α."
    obtain ⟨α, hα⟩ := infra_78s_sb_regular hθ αa hJ
    obtain ⟨κI, fam, hκI, hfam, hexc⟩ := (spec α).2.2 d hJ
      (fun a => Or.inr (Set.mem_iUnion.2 ⟨⟨αa a, hα a⟩, ya a, hya a⟩))
    exact ⟨κI, fam, hκI, fun k a => by
      obtain ⟨y, hy⟩ := hfam k a
      exact ⟨α, y, hy⟩, hexc⟩

end
end AEC
