/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedExt
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedMarg
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedMove
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedAnswer

/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:55-62
- step: "The second assertion also holds when A is at a smaller eligible level than B, provided
  (u, c) and the required uniform bounds are below the level of A."
- excerpt: "Suppose A ≤ B, q = tp(u, c/A) is isolated relative to u, and an actual coupling over B
  satisfies tp(u/B) = tp(u/A)_{B^fr}. Then tp(u, c/B) = q_{B^fr}."
- note: same-level any-scheme form is `infra_72_tied_of_isolated_scheme` (proved); single-model
  mixed form is `infra_72_tied_of_isolated_mixed` (proved). Needed by Lemma 8.2 (aec.tex 3329
  "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2").
- proof (aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test
  bound below the source level. Mixed realization supplies the required sections, and the same
  argument applies to those diagrams."): per query `Z` of `B`, a level-`ν` section `B₀` of `B`
  containing `f(A)` and `Z`, and a level-`ν` section `C` of the host of `qB` containing `B₀` and
  the tuple (`infra_79s_tuple_section`, the downward Löwenheim–Skolem clause of the working
  package); the hypotheses read in the sections (`infra_72s_mixed_ext`, `infra_72s_mixed_marg`,
  `infra_72s_mixed_move`); the same-level `infra_72_tied_of_isolated_scheme` at `ν`; the answer
  carried back along `C → host(qB)` (`infra_72s_mixed_answer`). Port of the single-model
  `infra_72_tied_of_isolated_mixed` (`infra_72_level_hull`, `infra_78_same_level_realization`).
  Interpretation of the proof route ("the required sections" read as level-`ν` sections of `B`
  and of the host of `qB`), not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.2(2), mixed-level form, any working scheme** (aec.tex 2830). Same shape as
`infra_72_tied_of_isolated_scheme` with `ν ≤ μ` in place of `ν = μ`; both levels sufficiently
closed, the tuple below the smaller level ("provided (u, c) and the required uniform bounds are
below the level of A"). -/
theorem infra_72s_tied_of_isolated_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        ν ≤ μ → ν ∈ T → μ ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  obtain ⟨T, hT, hsame⟩ := infra_72_tied_of_isolated_scheme W hW R hR
  refine ⟨T, hT, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hνμ hνT hμT hidx hq hB hIso hExt hMarg seq ι Z Z0
    hlong hιτ hιν hmove
  have hqBidx : #qB.idx < ν := by rw [← Cardinal.mk_congr eB]; exact hidx
  have huν : #uIdx < ν := by
    refine lt_of_le_of_lt ?_ hidx
    exact Cardinal.mk_le_of_injective (f := fun i : uIdx => e.symm (Sum.inl i))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  have hBν : ν ≤ qB.ν := by rw [hB]; exact hνμ
  obtain ⟨B₀, j, f₀, Z₁, hj, hf₀, hcomp, hZ⟩ :=
    infra_79s_tuple_section hW B f hf Z hνμ hιν.le
  obtain ⟨C, jC, inc', val', hjC, hinc', hsq, hval⟩ :=
    infra_79s_tuple_section hW qB.host (j.comp qB.incl) (W.comp j qB.incl hj qB.incl_arrow)
      qB.val hBν hqBidx.le
  let r' : TupleOver K S W hν B₀ := ⟨ν, hν, C, inc', hinc', qB.idx, val'⟩
  have hExt' := infra_72s_mixed_ext f hf f₀ hf₀ j hcomp q qB eB jC hjC inc' hinc' hsq val'
    hval hExt
  have hMarg' := infra_72s_mixed_marg hνμ f f₀ j hj hcomp q qB eB e huν hBν jC hjC inc'
    hinc' hsq val' hval hMarg
  have hT0 := hsame (A := A) (B := B₀) f₀ hf₀ q r' eB e rfl hνT hidx hq rfl hIso hExt' hMarg'
  have hmv0 := infra_72s_mixed_move hνμ f f₀ j hj hcomp hidx seq hιν Z Z₁ hZ Z0 hmove
  have ans := hT0 seq Z₁ Z0 hlong hιτ hιν hmv0
  exact infra_72s_mixed_answer j q qB eB hidx hBν jC hjC inc' hsq val' hval hιν Z Z₁ hZ Z0 ans

end
end AEC
