/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedIsolated
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
- result: Lemma 7.2 (second assertion, mixed levels)
- source: source/openai-tex/build/sections/07-isolation.tex:64-73
- step: The free lift when the base sits at a smaller eligible level.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3119): "The second assertion also holds when A is at a smaller eligible
level than B, provided (u, c) and the required uniform bounds are below the level of A."
REPAIR OF STUB DECOMPOSITION (missing paper clause, not of the English proof). The single-model
form is `lemma_7_2_mixed`. The any-scheme tied freeness is `infra_72s_tied_of_isolated_mixed`
and the pushed isolating fragment is `infra_72s_mixed_isolated`. -/
theorem general_lemma_7_2_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (σ : Cardinal.{u}) (_hσ : ℵ₀ ≤ σ) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ {ν μ : Cardinal.{u}} (hνT : ν ∈ T) (hμT : μ ∈ T) (_hνμ : ν ≤ μ)
        (A : W.Object ν (Tail.mem hT hνT)) (B : W.Object μ (Tail.mem hT hμT))
        (f : SystemArrow K S (W.asSystem (Tail.mem hT hνT) A)
          (W.asSystem (Tail.mem hT hμT) B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W (Tail.mem hT hνT) A)
        (qB : TupleOver K S W (Tail.mem hT hμT) B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
        {wι : Type u} (Z : wι → Occurrence K S (W.asSystem (Tail.mem hT hνT) A)),
        #q.idx ≤ σ → #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsIsolatingFragment q e Z →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
          (Equiv.refl uIdx) →
        General.IsTiedFreeMixed f q qB eB ∧
          IsIsolatingFragment qB (eB.symm.trans e) (General.pushParams f Z) := by
  obtain ⟨T1, hT1, htied⟩ := infra_72s_tied_of_isolated_mixed W hW T5 hT5
  have hE1 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hT5
  obtain ⟨T2, hT2, hiso⟩ := infra_72s_mixed_isolated W hW T1 hE1
  refine ⟨T2, ⟨fun ρ hρ => hE1.1 (hT2.1 hρ), hT2.2.1⟩,
    fun ρ hρ => hT1.1 (hT2.1 hρ), ?_⟩
  intro ν μ hνT hμT hνμ A B f hf q qB eB uIdx cIdx e wι Z _hidx hidxν hq hqb hZ hExt hMarg
  have hν1 : ν ∈ T1 := hT2.1 hνT
  have hμ1 : μ ∈ T1 := hT2.1 hμT
  refine ⟨?_, ?_⟩
  · exact htied A B f hf q qB eB e hνμ hν1 hμ1 hidxν hq hqb
      (IsRelativelyIsolated.of_fragment hZ) hExt hMarg
  · exact hiso A B f hf q qB eB e Z hνμ hνT hμT hidxν hq hqb hZ hExt hMarg

end
end AEC
