/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: one step of the θ⁺-chain: a level-λ pair inside R_i, S_i holding the requested sets, with λ
  copies in its base of every bounded list from the requested top set
- excerpt: aec.tex 2988-2990 "At successor stage α + 1, take a tuple enumerating U_α. By the second
  closure requirement it has λ approximation copies in R_i. Include every coordinate of these
  copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement.
  The requests have cardinality λ."
- note: piece of `infra_78s_sb_chain`. Planned proof: closure requirement 2 on the list enumerating
  `B0 × Θ` (`|Θ| = λ`; every bounded list from `B0`, repetitions allowed, is an injective sub-list
  of it), cut to λ copies; closure requirement 1 on `A0 ∪` (their coordinates) and `B0`.
  Interpretation (not a repair): the requested sets are arbitrary at-most-λ subsets of R_i, S_i (at
  a successor they are A_α ∪ I_p and U_α ∪ b; the chain also applies the step at limits, to the
  union of the earlier images, which the paper's "At proper limits take unions" then contains).
  Proved (Dec 8) along this plan, with `Θ = μ.out`; the bounded list `d` is the reindexing of the
  enumeration of `B0 × Θ` along the injection `a ↦ (d a, g a)`, and its copies are the restricted
  copies (`WorkingScheme.diagramEq_precomp`, as in `ApproximationSequence.subtuple_uniform`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- A level-`λ` pair `A ≤ V` inside a level-`κ` pair `X_i ≤ Y_i`, with images inside the
bookkeeping sets `R_i`, `S_i` ("level-λ subobjects inside R_i, S_i"). -/
structure General.SbPair78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {hκ : κ ∈ W.eligible} {Xi Yi : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (R : Set (Occurrence K S (W.asSystem hκ Xi))) (Sb : Set (Occurrence K S (W.asSystem hκ Yi)))
      where
  /-- The smaller object on the source side of the chosen pair. -/
  A : W.Object μ hμ
  /-- The smaller object on the target side of the chosen pair. -/
  V : W.Object μ hμ
  /-- Embed the smaller source into the source of the ambient stage. -/
  fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi)
  /-- Embed the smaller target into the target of the ambient stage. -/
  fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ Yi)
  /-- The arrow from the smaller source to the smaller target. -/
  incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)
  hfa : W.permitted (X := A) (Y := Xi) fa
  hfv : W.permitted (X := V) (Y := Yi) fv
  hincl : W.permitted (X := A) (Y := V) incl
  sq : SystemArrow.comp incl fv = SystemArrow.comp fa j
  rA : Set.range fa.mapOcc ⊆ R
  rV : Set.range fv.mapOcc ⊆ Sb

/-- **One step of the θ⁺-chain.** -/
theorem infra_78s_sb_step {W : WorkingScheme K S} (_hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : TupleOver K S W hμ X} (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (hθμ : θ < μ)
    (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ)
    (i : (Order.succ ρ).ord.ToType) (h1 : M.Req1 i) (h2 : M.Req2 i)
    (A0 : Set (Occurrence K S (W.asSystem hκ (M.Xs i))))
    (B0 : Set (Occurrence K S (W.asSystem hκ (M.Ys i))))
    (hA : A0 ⊆ M.R i) (hB : B0 ⊆ M.Sb i) (hcA : #A0 ≤ μ) (hcB : #B0 ≤ μ) :
    ∃ P : General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i),
      A0 ⊆ Set.range P.fa.mapOcc ∧ B0 ⊆ Set.range P.fv.mapOcc ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, d a ∈ B0) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, fam k a ∈ Set.range P.fa.mapOcc) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := by
  classical
  have hμ0 : ℵ₀ ≤ μ := hθ.trans hθμ.le
  let J0 := (↥B0) × (Quotient.out μ)
  have hJ0 : #J0 ≤ μ := by
    simp only [J0, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_out]
    exact (mul_le_mul' hcB le_rfl).trans (Cardinal.mul_eq_self hμ0).le
  let d0 : J0 → Occurrence K S (W.asSystem hκ (M.Ys i)) := fun x => x.1.val
  obtain ⟨κI0, fam0, hκ0, -, hfamR, hexc0⟩ := h2 d0 hJ0 (fun x => hB x.1.property)
  obtain ⟨κs, hκs⟩ := Cardinal.le_mk_iff_exists_set.1 hκ0
  let A0' := A0 ∪ Set.range (fun x : κs × J0 => fam0 x.1.val x.2)
  have hcA' : #A0' ≤ μ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine (add_le_add hcA (Cardinal.mk_range_le.trans ?_)).trans (Cardinal.add_eq_self hμ0).le
    simp only [Cardinal.mk_prod, Cardinal.lift_id, hκs]
    exact (mul_le_mul' le_rfl hJ0).trans (Cardinal.mul_eq_self hμ0).le
  have hA' : A0' ⊆ M.R i :=
    Set.union_subset hA (Set.range_subset_iff.2 fun x => hfamR _ _)
  obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, hA0, hB0, hrA, hrV⟩ :=
    h1 A0' B0 hA' hB hcA' hcB
  refine ⟨⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, hrA, hrV⟩,
    fun x hx => hA0 (Or.inl hx), hB0, ?_⟩
  intro J d hJ hd
  have hJμ : #J ≤ #(Quotient.out μ) := by rw [Cardinal.mk_out]; exact hJ.trans hθμ.le
  obtain ⟨g⟩ := Cardinal.le_def _ _ |>.1 hJμ
  let e : J → J0 := fun a => (⟨d a, hd a⟩, g a)
  have he : Function.Injective e := fun a b h => g.injective (Prod.mk.inj h).2
  refine ⟨κs, fun k a => fam0 k.val (e a), hκs.ge, fun k a => hA0 (Or.inr ⟨(k, e a), rfl⟩), ?_⟩
  intro ι Z hι
  refine le_trans ?_ (hexc0 Z hι)
  have himp : ∀ k : κI0,
      W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
        (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d0) Z) (seqJoint (fam0 k) Z) →
      W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
        (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z)
        (seqJoint (fun a => fam0 k (e a)) Z) := by
    intro k hgood
    have hpre := WorkingScheme.diagramEq_precomp _ _ _ _ (jointReindex e)
      (jointReindex_injective e he) hgood
    have hL : (fun x => typeJoint (p := asTuple (M.j i) (M.j_arrow i) d0) Z (jointReindex e x)) =
        typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z := by
      funext x; cases x <;> rfl
    have hR : (fun x => seqJoint (fam0 k) Z (jointReindex e x)) =
        seqJoint (fun a => fam0 k (e a)) Z := by
      funext x; cases x <;> rfl
    exact cast (congrArg₂ (fun a b => W.DiagramEq (X := M.Ys i) (Y := M.Xs i) a b) hL hR) hpre
  exact Cardinal.mk_le_of_injective
    (f := fun k => ⟨k.val.val, fun hgood => k.property (himp _ hgood)⟩)
    (fun k l h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val) h)))

end
end AEC
