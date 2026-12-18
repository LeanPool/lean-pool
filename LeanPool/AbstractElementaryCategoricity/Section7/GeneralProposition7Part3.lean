/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sExclusive
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sAlt2Exists

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- excerpt: aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed
  working scheme, with the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed
  eligible levels, precisely one of the following alternatives holds for q = tp(u, c/A): 1. q is
  isolated relative to u by a fragment of size at most h(σ); 2. there are an extension A ≤ B at
  the same level and an extension q_B of q such that q_B ≠ q_{B^fr}, q_B ↾ u = tp(u/A)_{B^fr}."
- note: restated (Dec 8) to the paper's statement; it replaces the earlier weak dichotomy of
  GeneralPackage (untied marginal, extension to the tuple's own host), which the paper does not
  state. "Precisely one" is `Xor`; the bound is `h(|q| + ℵ₀)` with `h` and the levels uniform
  (aec.tex 2866 "These choices are uniform in σ"); "sufficiently closed" is an eligible subclass of
  the Convention 5.3 class `T5`; "q_B ≠ q_{B^fr}" is failure of tied freeness and
  "q_B ↾ u = tp(u/A)_{B^fr}" is a tied-free marginal; the extension is at the level of `A`
  (aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level").
  Interpretation, not a repair. Proof: `infra_73s_exclusive` (aec.tex 2880 "Lemma 7.2 excludes the
  second alternative when q is isolated") and `infra_73s_alt2_exists` (the block restriction).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 7.3 (any working scheme).** -/
theorem general_proposition_7_3 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        Xor (∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ IsIsolatingFragment q e Z)
          (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : TupleOver K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  obtain ⟨T1, h1, hex⟩ := infra_73s_exclusive W hW T5 hT5
  obtain ⟨h, T2, h2, hall⟩ := infra_73s_alt2_exists W hW T5 hT5
  refine ⟨h, T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ A q uIdx cIdx e hq hidx
  by_cases ha : ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
      #ι ≤ h (#q.idx + ℵ₀) ∧ IsIsolatingFragment q e Z
  · obtain ⟨ι, Z, hι, hZ⟩ := ha
    exact Or.inl ⟨⟨ι, Z, hι, hZ⟩, hex μ m1 hμ q e hq hidx ⟨ι, Z, hZ⟩⟩
  · exact Or.inr ⟨hall μ m2 hμ q e hq hidx ha, ha⟩

end
end AEC
