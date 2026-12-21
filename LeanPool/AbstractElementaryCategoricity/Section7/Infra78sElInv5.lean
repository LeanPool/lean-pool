/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sElInv5Fin
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sElInv5Tied

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: invariant (5) at a limit stage — the mark stays the tied free lift over X in the union pair
- excerpt: aec.tex 2973 "At limits use the working scheme's unions; Definition 7.7 preserves the
  marginal invariant."
- note: piece of `infra_78s_eb_limit`; general-scheme counterpart of the single-model
  `infra_78_limit_invariant5` / `infra_78_matrix_limit_step_def77` (LimitStep.lean,
  Prop78General.lean). Pre-decomposed (Dec 8) by the two cases of the hypothesis on the mark:
  `infra_78s_el_inv5_fin` (finite mark) and `infra_78s_el_inv5_tied` (bounded mark with Definition
  7.7); assembled sorry-free. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Invariant (5) at a union.** -/
theorem infra_78s_el_inv5 (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) (Xu Yu : W.Object κ hκ)
          (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
          (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (_hlX : ∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a))
          (_hlY : ∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) →
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) →
          (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) →
          (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) →
          ∀ a0, General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p
            (asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)) (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_78s_el_inv5_fin W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_78s_el_inv5_tied W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp
  rcases hp with hp | hp
  · exact H1 μ κ ρ hμT.1 hκT.1 hμ hκ hμρ hρκ X p θ hθ hθμ hp
  · exact H2 μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρκ X p θ hθ hθμ hp

end
end AEC
