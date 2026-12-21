/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: testing theorem for tied freeness: agreement with the tied free lifts on bounded tests
  gives tied freeness
- excerpt: aec.tex 2904 "The testing theorem identifies tp(x/Y) with the free lift of tp(x/X)."
- note: filled from `infra_610s_exist` (Theorem 6.10), `infra_79s_testing_level` (Theorem 6.6) and
  `infra_79s_tiedFreeMixed_right_congr`; piece of `general_proposition_7_5_scheme_product_free`;
  general form of `infra_75_tiedFree_of_tests` (Theorem 6.6 testing, aec.tex 2643, and the
  existence of the tied free lift, Theorem 6.10, aec.tex 2710). Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Testing theorem for tied freeness (any scheme).** At the levels of an eligible subclass,
for each bounded arity `σ < μ` there is a bounded test size `τ0 < μ`: a tuple `q` over `B` that
answers every bounded test of size `≤ τ0` as every tied free lift of `q ↾ A` does is tied free
from `A`. -/
theorem infra_75s_pf_tests {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (σ : Cardinal.{u}), σ < μ → ∃ τ0, τ0 < μ ∧
      ∀ {A B : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (q : TupleOver K S W hμ B),
        q.ν = μ → #q.idx ≤ σ →
        (∀ (qB : TupleOver K S W hμ B) (eB : (q.restrict f hf).idx ≃ qB.idx), qB.ν = μ →
          General.IsTiedFreeMixed f (q.restrict f hf) qB eB →
          ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ B)), #β ≤ τ0 →
            W.DiagramEq (X := qB.host) (Y := q.host)
              (General.infra612Anchored eB qB.incl qB.val Z)
              (General.infra612Anchored (Equiv.refl q.idx) q.incl q.val Z)) →
        General.IsTiedFreeMixed f (q.restrict f hf) q (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T6, h6, H6⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨tail.T ∩ T6, tail.subclass.inter h6, ?_⟩
  rintro μ ⟨hμT, hμ6⟩ hμ σ hσ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hρμ : max σ ℵ₀ < μ := max_lt hσ hμ0
  refine ⟨tail.g (max σ ℵ₀), (tail.mem hμT).2.2 _ (le_max_right _ _) hρμ, ?_⟩
  intro A B f hf q hq hqσ htest
  -- the tied free lift of `q ↾ A` (Theorem 6.10)
  obtain ⟨qB, eB, hqB, -, hT⟩ := H6 μ μ hμ6 hμ6 hμ hμ le_rfl f hf (q.restrict f hf) hq
    (hqσ.trans_lt hσ)
  have hBσ : #qB.idx ≤ max σ ℵ₀ := ((mk_congr eB).symm.le.trans hqσ).trans (le_max_left _ _)
  -- the testing theorem (Theorem 6.6) identifies `q` with the free lift
  obtain ⟨top, f1, f2, hf1, hf2, hc, hd⟩ :=
    infra_79s_testing_level hW tail hμT qB q eB.symm hqB hq (le_max_right _ _) hρμ hBσ
      (fun {β} Z hβ => by
        have d := htest qB eB hqB hT Z hβ
        have e1 : General.infra612Anchored eB qB.incl qB.val Z =
            alignJoint eB.symm (typeJoint (p := qB) Z) := by
          funext t
          rcases t with i | j
          · change qB.val (eB i) = qB.val (eB.symm.symm i)
            rfl
          · rfl
        have e2 : General.infra612Anchored (Equiv.refl q.idx) q.incl q.val Z =
            typeJoint (p := q) Z := by
          funext t
          rcases t with i | j <;> rfl
        rw [e1] at d
        exact e2 ▸ d)
  have hS : SameGaloisType qB q eB.symm (Equiv.refl _) :=
    ⟨μ, hμ, top, f1, f2, hf1, hf2, hc, fun i => hd i⟩
  have H := infra_79s_tiedFreeMixed_right_congr f (q := q.restrict f hf) eB eB.symm hT hS
    (hqσ.trans_lt hσ) (le_of_eq hqB.symm) (le_of_eq hq.symm)
  have he : eB.trans eB.symm = Equiv.refl _ := Equiv.self_trans_symm eB
  exact he ▸ H

end
end AEC
