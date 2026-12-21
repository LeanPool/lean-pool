/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: Theorem 6.10 for every working scheme: existence and uniqueness of the tied free lift
- excerpt: aec.tex 2710 "Theorem 6.10 (Stationary free extension). Let A → B be an arrow at a
  sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type
  p_B over B, called its free lift, extending p. At every desired query size whose approximation
  and testing costs are bounded at the originating level, it is computed by transporting
  sufficiently long approximations in A. At one level this includes every bounded query size; in a
  mixed-level use the costs must remain below the level of A."
- note: free lift = `General.IsTiedFreeMixed` (answers by transporting approximations, Def 6.8 /
  Lemma 6.9); "extending p" read as agreement of diagrams over queries in A below the level of A
  (2802 "A type over an object at a smaller eligible level is computed in a section of that
  level"); single-model sources `infra_78_tied_free_lift_mixed`, `theorem_6_10`. Interpretation,
  not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 6.10 (arbitrary working scheme, mixed levels).** At the levels of an eligible
subclass of `T5`, every bounded type over a level-`ν` object has a tied free lift along an arrow
into a level-`μ ≥ ν` object, extending it, and any two tied free lifts have one type. -/
theorem general_theorem_6_10_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      (∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A),
        p.ν = ν → #p.idx < ν →
        ∃ (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧
          (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A)), #β < ν →
            W.DiagramEq (X := p.host) (Y := qB.host) (typeJoint (p := p) Z)
              (alignJoint eB.symm (typeJoint (p := qB.restrict f hf) Z))) ∧
          General.IsTiedFreeMixed f p qB eB) ∧
      (∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (_hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A)
        (qB qB' : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx) (eB' : p.idx ≃ qB'.idx),
        p.ν = ν → #p.idx < ν → qB.ν = μ → qB'.ν = μ →
        General.IsTiedFreeMixed f p qB eB → General.IsTiedFreeMixed f p qB' eB' →
        SameGaloisType qB qB' eB.symm eB'.symm) := by
  obtain ⟨T1, h1, H1⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_610s_unique W hW T5 hT5
  exact ⟨T1 ∩ T2, h1.inter h2, fun ν μ hν hμ => H1 ν μ hν.1 hμ.1,
    fun ν μ hν hμ => H2 ν μ hν.2 hμ.2⟩

end
end AEC
