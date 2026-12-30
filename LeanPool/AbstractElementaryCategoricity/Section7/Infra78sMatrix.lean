/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme — the data of the matrix
- excerpt: aec.tex 2948-2969 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a
  single fixed b in all the upper objects. The invariant on the marked marginal is
  tp(b/X_i) = tp(b/X_0)^fr_{X_i}. (5) For i < ρ^+, we also keep increasing continuous sets
  R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i. They are
  bookkeeping sets, not additional structure on the objects. Here are the two closure requirements
  at a stage i with cf(i) > λ. 1. Any specified at-most-λ sets of base and top parameters from
  R_i, S_i are contained in a pair A ≤ V of level-λ subobjects of X_i ≤ Y_i, with A ⊆ R_i and
  V ⊆ S_i. 2. Every tuple d of length at most λ from S_i has a sequence of at least λ copies
  inside R_i computing its actual type over X_i on all tests of size less than λ. For every
  subtuple and each such parameter test Z, all but at most |Z| + ℵ_0 of the copies give its joint
  D-diagram."
- note: definitions only (no proof obligations); used by the stubs of `infra_78s_pair`. The stage
  index is `(ρ⁺).ord.ToType` (stages `i < ρ⁺`), as in the single-model matrix
  (`AEC/Section7/MatrixEngine.lean`). Interpretation (not a repair): the mark is stated over the
  original `X` along `ι i : X → X_i` (the presentation arrow `X → X_0` followed by the chain), as
  in the single-model proof (`infra_78_stage_transport`): (5) is read as "the mark in `Y_i` is the
  tied free lift of `p` along `X → X_i`", which is (5) composed with the seed ("choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p", 2944).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The cofinality of a stage `i < ρ⁺` of the matrix ("a stage i with cf(i) > λ"). -/
noncomputable def General.stageCof78 {ρ : Cardinal.{u}} (i : (Order.succ ρ).ord.ToType) :
    Cardinal.{u} :=
  (Ordinal.ToType.toOrd i).val.cof

/-- "a bounded approximation list I_p in X which determines p at a sufficient testing arity"
(aec.tex 2938): the list is long, its test size is below the level, and diagrams over queries of
size at most its test size determine the type over `X`. -/
def General.Determines78 {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {p : TupleOver K S W hμ X} (seq : ApproximationSequence p) : Prop :=
  seq.τ < μ ∧ seq.τ + ℵ₀ < #seq.κIndex ∧
  ∀ (q : TupleOver K S W hμ X) (e : p.idx ≃ q.idx), q.ν = μ →
    (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ X)), #β ≤ seq.τ →
      W.DiagramEq (X := p.host) (Y := q.host) (typeJoint (p := p) Z)
        (alignJoint e.symm (typeJoint (p := q) Z))) →
    SameGaloisType p q (Equiv.refl _) e.symm

/-- **The Prop 7.8 matrix** (aec.tex 2948-2985) over `X` (level `μ`) and the marginal `p`, at
level `κ`, with stages `i < ρ⁺`: continuous pairs `X_i ≤ Y_i`, arrows `X → X_i`, the fixed mark
`b` (moved along the `Y`-chain), the bookkeeping sets `R_i ⊆ X_i`, `S_i ⊆ Y_i` (increasing,
continuous, of size `≤ ρ`, `R_i ⊆ S_i`, `I_p ⊆ R_i`, `b ⊆ S_i`) and invariant (5). -/
structure General.Matrix78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) where
  /-- The sequence of source objects of the generalized matrix. -/
  Xs : (Order.succ ρ).ord.ToType → W.Object κ hκ
  /-- The sequence of target objects of the generalized matrix. -/
  Ys : (Order.succ ρ).ord.ToType → W.Object κ hκ
  /-- The transition arrows within the sequence of source objects. -/
  stX : ∀ i k, i ≤ k → SystemArrow K S (W.asSystem hκ (Xs i)) (W.asSystem hκ (Xs k))
  /-- The transition arrows within the sequence of target objects. -/
  stY : ∀ i k, i ≤ k → SystemArrow K S (W.asSystem hκ (Ys i)) (W.asSystem hκ (Ys k))
  stX_arrow : ∀ i k (h : i ≤ k), W.permitted (X := Xs i) (Y := Xs k) (stX i k h)
  stY_arrow : ∀ i k (h : i ≤ k), W.permitted (X := Ys i) (Y := Ys k) (stY i k h)
  stX_id : ∀ i, stX i i le_rfl = SystemArrow.refl _
  stY_id : ∀ i, stY i i le_rfl = SystemArrow.refl _
  stX_comp : ∀ i k l (h1 : i ≤ k) (h2 : k ≤ l),
    SystemArrow.comp (stX i k h1) (stX k l h2) = stX i l (h1.trans h2)
  stY_comp : ∀ i k l (h1 : i ≤ k) (h2 : k ≤ l),
    SystemArrow.comp (stY i k h1) (stY k l h2) = stY i l (h1.trans h2)
  /-- `X_i ≤ Y_i`. -/
  j : ∀ i, SystemArrow K S (W.asSystem hκ (Xs i)) (W.asSystem hκ (Ys i))
  j_arrow : ∀ i, W.permitted (X := Xs i) (Y := Ys i) (j i)
  j_sq : ∀ i k (h : i ≤ k), SystemArrow.comp (stX i k h) (j k) = SystemArrow.comp (j i) (stY i k h)
  /-- `X → X_0 → X_i` (presentation arrow, then the chain). -/
  ι : ∀ i, SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ (Xs i))
  ι_arrow : ∀ i, W.permitted (X := X) (Y := Xs i) (ι i)
  ι_comp : ∀ i k (h : i ≤ k), SystemArrow.comp (ι i) (stX i k h) = ι k
  /-- "a single fixed b in all the upper objects". -/
  b : ∀ i, p.idx → Occurrence K S (W.asSystem hκ (Ys i))
  b_comp : ∀ i k (h : i ≤ k) a, b k a = (stY i k h).mapOcc (b i a)
  /-- The source-side designated occurrences at each stage. -/
  R : ∀ i, Set (Occurrence K S (W.asSystem hκ (Xs i)))
  /-- The target-side designated occurrences at each stage. -/
  Sb : ∀ i, Set (Occurrence K S (W.asSystem hκ (Ys i)))
  R_card : ∀ i, #(R i) ≤ ρ
  S_card : ∀ i, #(Sb i) ≤ ρ
  R_mono : ∀ i k (h : i ≤ k), (stX i k h).mapOcc '' R i ⊆ R k
  S_mono : ∀ i k (h : i ≤ k), (stY i k h).mapOcc '' Sb i ⊆ Sb k
  R_sub_S : ∀ i, (j i).mapOcc '' R i ⊆ Sb i
  /-- `I_p ⊆ R_i`. -/
  anchors : ∀ i a k, (ι i).mapOcc (seq.family a k) ∈ R i
  /-- `b ⊆ S_i`. -/
  b_mem : ∀ i a, b i a ∈ Sb i
  /-- Continuity of the pairs at limits. -/
  contX : ∀ i, Order.IsSuccLimit i → ∀ x : Occurrence K S (W.asSystem hκ (Xs i)),
    ∃ k, ∃ hk : k < i, ∃ y, (stX k i hk.le).mapOcc y = x
  contY : ∀ i, Order.IsSuccLimit i → ∀ x : Occurrence K S (W.asSystem hκ (Ys i)),
    ∃ k, ∃ hk : k < i, ∃ y, (stY k i hk.le).mapOcc y = x
  /-- Continuity of the bookkeeping sets at limits. -/
  R_cont : ∀ i, Order.IsSuccLimit i → ∀ x ∈ R i, ∃ k, ∃ hk : k < i, ∃ y ∈ R k,
    (stX k i hk.le).mapOcc y = x
  S_cont : ∀ i, Order.IsSuccLimit i → ∀ x ∈ Sb i, ∃ k, ∃ hk : k < i, ∃ y ∈ Sb k,
    (stY k i hk.le).mapOcc y = x
  /-- The mark realizes `p` over `X` ("a realization b of the free lift of p", 2944). -/
  mark_type : ∀ i, SameGaloisType p ((asTuple (j i) (j_arrow i) (b i)).restrict (ι i) (ι_arrow i))
    (Equiv.refl _) (Equiv.refl _)
  /-- Invariant (5), read over `X` along `X → X_i`. -/
  inv5 : ∀ i, General.IsTiedFreeMixed (ι i) p (asTuple (j i) (j_arrow i) (b i)) (Equiv.refl _)

namespace General.Matrix78

variable {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- The joint `(b, d)` of the mark with a list `d` from `Y_i`, as a tuple over `X_i`. -/
abbrev joint (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType)
    {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))) :
    TupleOver K S W hκ (M.Xs i) :=
  asTuple (M.j i) (M.j_arrow i) (seqJoint (M.b i) d)

/-- **Closure requirement 1** at stage `i` (aec.tex 2963): "Any specified at-most-λ sets of base
and top parameters from R_i, S_i are contained in a pair A ≤ V of level-λ subobjects of
X_i ≤ Y_i, with A ⊆ R_i and V ⊆ S_i." -/
def Req1 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ (A0 : Set (Occurrence K S (W.asSystem hκ (M.Xs i))))
    (B0 : Set (Occurrence K S (W.asSystem hκ (M.Ys i)))),
    A0 ⊆ M.R i → B0 ⊆ M.Sb i → #A0 ≤ μ → #B0 ≤ μ →
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ (M.Ys i)))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := M.Xs i) fa ∧ W.permitted (X := V) (Y := M.Ys i) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa (M.j i) ∧
      A0 ⊆ Set.range fa.mapOcc ∧ B0 ⊆ Set.range fv.mapOcc ∧
      Set.range fa.mapOcc ⊆ M.R i ∧ Set.range fv.mapOcc ⊆ M.Sb i

/-- **Closure requirement 2** at stage `i` (aec.tex 2965): "Every tuple d of length at most λ from
S_i has a sequence of at least λ copies inside R_i computing its actual type over X_i on all tests
of size less than λ. For every subtuple and each such parameter test Z, all but at most
|Z| + ℵ_0 of the copies give its joint D-diagram." (The subtuple clause follows from the displayed
one, as in `ApproximationSequence.subtuple_uniform`.) -/
def Req2 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ → (∀ a, d a ∈ M.Sb i) →
    ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
      μ ≤ #κI ∧ #(κI × J) < κ ∧ (∀ k a, fam k a ∈ M.R i) ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
        #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
          (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤ #ι + ℵ₀

/-- **The successor dichotomy** at stage `i` (aec.tex 2973): "if some list d of length at most λ
from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a
same-level extension of X_i in which this joint type has a nonfree extension ... The new base is
the extension just chosen."

REPAIR OF STUB DECOMPOSITION (Dec 8): the earlier form required a nonfree extension at the
successor for *every* nonisolated list at once; the paper applies Proposition 7.3 to *some* such
list ("if some list d ... apply Proposition 7.3"), so the successor carries a nonfree extension for
one chosen nonisolated list. -/
def Dich (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  (∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
      (∀ a, d a ∈ M.Sb i) ∧ ¬ IsRelativelyIsolated (M.joint i d) (Equiv.refl _)) →
    ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
      (∀ a, d a ∈ M.Sb i) ∧ ¬ IsRelativelyIsolated (M.joint i d) (Equiv.refl _) ∧
      ∃ k, ∃ hk : i ⋖ k, ¬ General.IsTiedFree (M.stX i k hk.le)
        ((asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d)).restrict
          (M.stX i k hk.le) (M.stX_arrow i k hk.le))
        (asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d))
        (Equiv.refl _)

/-- A stage at which "all the required lists are isolated" (aec.tex 2985): every list of length
at most `λ` from `S_i` is isolated jointly with `b`. -/
def Isolated (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ → (∀ a, d a ∈ M.Sb i) →
    IsRelativelyIsolated (M.joint i d) (Equiv.refl _)

end General.Matrix78

end
end AEC
