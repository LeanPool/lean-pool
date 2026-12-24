/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sShBuild
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sShMajority

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: shrink — level-λ pair A ≤ U inside X_i ≤ Y_i containing I_p and b, with freeness and
  isolation transferred to A
- excerpt: aec.tex 2985-2999 "We next shrink, and this step must preserve freeness for the tuples
  on which isolation will be transferred. Construct increasing pairs ... A = ⋃_{α<θ^+} A_α,
  U = ⋃_{α<θ^+} U_α. Because λ is strong limit and θ < λ, we have θ^+ < λ. Both unions are
  level-λ objects, and the common upper bound clause gives A ≤ U. Let c have length at most θ in
  U. ... The majority characterization of free extension now says that
  tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. ... The large type is isolated by the choice of i. Its
  uniform fragment has size at most h(|b,c| + ℵ_0) < λ, so Lemma 7.6 gives isolation over A."
- note: piece of `infra_78s_pair`; general-scheme counterpart of `infra_78_isolation_over_A`
  (ThetaShrink.lean, IsolationTransfer.lean). Assembled (Dec 8) from `infra_78s_sh_build` (the
  θ⁺-chain
  of pairs and its union, with bounded copies inside A) and `infra_78s_sh_majority` (the majority
  characterization). The isolation over X_i is the choice of the stage (2999 "The large type is
  isolated by the choice of i"); the transfer to A by Lemma 7.6 is done downstream
  (`general_proposition_7_8_scheme`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Shrink.** -/
theorem infra_78s_shrink {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ) i,
          μ < General.stageCof78 i → M.Req1 i → M.Req2 i → M.Isolated i →
          ∃ (A U : W.Object μ hμ)
            (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
            (hincl : W.permitted (X := A) (Y := U) incl)
            (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
            (hfa : W.permitted (X := A) (Y := M.Xs i) fa)
            (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
            (_hfu : W.permitted (X := U) (Y := M.Ys i) fu)
            (b : p.idx → Occurrence K S (W.asSystem hμ U)),
            SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) ∧
            (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
            (∀ a, fu.mapOcc (b a) = M.b i a) ∧
            ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
              SameGaloisType (asTuple incl hincl (seqJoint b c))
                ((asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)).restrict fa hfa)
                (Equiv.refl _) (Equiv.refl _) ∧
              General.IsTiedFreeMixed fa (asTuple incl hincl (seqJoint b c))
                (asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) ∧
              IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
                (asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) := by
  obtain ⟨Tb, hb, Hb⟩ := infra_78s_sh_build W hW T5 hT5
  refine ⟨Tb, hb, ?_⟩
  intro μ hμT κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hpθ seq M i hi h1 h2 hiso
  obtain ⟨A, U, incl, hincl, fa, hfa, fu, hfu, b, hsq, hanch, hbm, hrange, hcop⟩ :=
    Hb μ hμT κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hpθ seq M i hi h1 h2
  have hμκ : μ ≤ κ := hμρ.le.trans ((Order.le_succ ρ).trans hρκ.le)
  refine ⟨A, U, incl, hincl, fa, hfa, fu, hfu, b, hsq, hanch, hbm, fun {J} c hJ => ⟨?_, ?_, ?_⟩⟩
  · -- the type over A is the restriction of the type over X_i (A ≤ U inside X_i ≤ Y_i)
    refine ⟨κ, hκ, M.Ys i, fu, SystemArrow.refl _, hfu,
      W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun t => rfl⟩
    exact congrArg (fun e => e.onVertex v) hsq
  · -- "tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}"
    have hN : #(p.idx ⊕ J) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact (Cardinal.add_le_of_le hθ hpθ hJ).trans_lt hθμ
    exact infra_78s_sh_majority hW hμκ incl hincl fa hfa fu hfu (M.j i) (M.j_arrow i) hsq
      (seqJoint b c) hN (hcop c hJ)
  · -- "The large type is isolated by the choice of i."
    have hd := hiso (fu.mapOcc ∘ c) (hJ.trans hθμ.le) (fun a => hrange ⟨_, rfl⟩)
    have heq : seqJoint (M.b i) (fu.mapOcc ∘ c) = fu.mapOcc ∘ seqJoint b c := by
      funext t
      rcases t with a | t
      · exact (hbm a).symm
      · rfl
    simp only [General.Matrix78.joint] at hd
    rw [heq] at hd
    exact hd

end
end AEC
