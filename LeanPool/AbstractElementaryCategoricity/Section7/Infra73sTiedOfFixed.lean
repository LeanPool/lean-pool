/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an arrow A → A fixing a long approximation list of p pointwise makes p tied free along it
- excerpt: aec.tex 2876 "The approximation lists for q^0 and p lie in A_*. Their majority
  evaluations show
  that q^0 and p over A are free from A_*."
- note: piece of `infra_73s_alt2_of_block`; port of `infra_73_tied_of_fixed` (AltTwoTied.lean): the
  free
  lift of Theorem 6.10 (`infra_610s_exist`) is identified with p by the differing test, using a
  common move
  (`infra_613s_common_move`) and the majority of the fixed list. "free" is tied freeness
  (`General.IsTiedFreeMixed`, aec.tex 2802 "We write p_{B^fr} for the free lift p^B of Theorem
  6.10";
  interpretation already recorded for Section 7). Not a repair.
  REPAIR OF STUB DECOMPOSITION (Dec 8): the bound `c` is also exported as monotone (it is the
  monotone
  testing bound of Proposition 6.3, aec.tex 2606 "there is a monotone cardinal function g(σ)"), so
  that
  `infra_73s_alt2_of_block` can apply this step to the marginal p, whose arity is at most that of q.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, a fixing arrow makes the type tied free (any scheme).** -/
theorem infra_73s_tied_of_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, Monotone c ∧ ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (_hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          General.IsTiedFreeMixed g q q (Equiv.refl q.idx) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T6, h6, H6⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨μ0, -, hμ0⟩ := W.eligible_unbounded 0
  refine ⟨tail.g, (tail.bound hμ0).1, tail.T ∩ T6, tail.subclass.inter h6, ?_⟩
  rintro μ ⟨mt, m6⟩ hμ A q hq hidx seq hc hτμ hlong g hg hfix
  -- the free lift of Theorem 6.10 along `g`
  obtain ⟨qT, eT, hTν, -, hTt⟩ := H6 μ μ m6 m6 hμ hμ le_rfl g hg q hq hidx
  -- it is `q` itself: a separating query of testing size is moved onto itself by the fixed list
  have hS : SameGaloisType qT q eT.symm (Equiv.refl q.idx) := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail mt qT q eT.symm
      (Equiv.refl _) hTν hq hidx hneq
    apply hnot
    have hmax : max #q.idx ℵ₀ = #q.idx + ℵ₀ := (Cardinal.add_eq_max' le_rfl).symm
    have hβτ : #β ≤ seq.τ := hβ.trans (hmax ▸ hc)
    have hβμ : #β < μ := hβτ.trans_lt hτμ
    have hmove : General.infra78IsMoveMixed g seq Y Y := by
      intro i
      have e : (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hμ A))) = seq.family i :=
        funext (hfix i)
      rw [e]
      exact W.diagram_refl _ _
    have d := hTt seq Y Y hlong hβτ hβμ hmove
    have eL : alignJoint eT.symm (typeJoint (p := qT) Y) =
        General.infra612Anchored eT qT.incl qT.val Y :=
      funext (by rintro (i | j) <;> rfl)
    have eR : alignJoint (Equiv.refl q.idx) (typeJoint (p := q) Y) = typeJoint (p := q) Y :=
      funext (by rintro (i | j) <;> rfl)
    rw [eL, eR]
    exact W.diagram_symm _ _ _ _ d
  have H := infra_79s_tiedFreeMixed_right_congr g eT eT.symm hTt hS hidx
    (le_of_eq hTν.symm) (le_of_eq hq.symm)
  rwa [Equiv.self_trans_symm] at H

end
end AEC
