/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTiedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTypeIsoGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test), reflection step, mark marginal
- source: source/openai-tex/build/sections/08-marked-increments.tex:24-26
- step: "Moreover, comparisons of bounded pair tuples are preserved and reflected when two pairs at
  one common small level are mapped to two pairs at a common larger eligible level." (3323)
- excerpt: Definition 8.1 (3303) "for every arrow X → X', including an arrow between eligible
  levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow";
  Theorem 6.10 (2710) "There is a specified actual type p_B over B, called its free lift,
  extending p."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The mark map of a marked arrow is positional up to type (any scheme, `M.μ ≤ N.μ`).**
General-`W` port of `infra_82_mark_positional_mixed`. The image of the source mark read through
`f.markMap` and the target mark read through the positional matching
`M.realEq ∘ arity_M ∘ arity_N⁻¹ ∘ N.realEq⁻¹` have one type over `N.X`: both are tied free lifts of
`tp(b/M.X)` along `f.onX` (the first by `infra_82_mark_tied_general`, the second by Definition 8.1
"p_{X'} is the free extension of p_X", 3303, `TiedAlongGeneral`), and the free lift is "a specified
actual type" (Theorem 6.10, 2710), `infra_610s_unique`.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the levels are those of an eligible
subclass `T` of `R` on which `infra_610s_unique` holds ("at a sufficiently closed level", 2710). -/
theorem infra_82_mark_positional_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → N.μ ∈ T → M.μ ≤ N.μ →
        SameGaloisType (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (asTuple N.incl N.incl_arrow N.b) (Equiv.refl M.bIdx)
          ((M.realEq.trans ((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm)).trans
            N.realEq.symm).symm := by
  classical
  obtain ⟨T, hT, U⟩ := infra_610s_unique W hpack R hR
  refine ⟨T, hT, fun M N f hMT hNT hle => ?_⟩
  have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hfinB : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hfinA : Finite (P.assign M.hμ M.X).idx := Finite.of_equiv _ (P.arity M.hμ M.X).symm
  have hidxB : #M.bIdx < M.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  have hidxA : #(P.assign M.hμ M.X).idx < M.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- the carried mark is a tied free lift of `tp(b/M.X)` (`infra_82_mark_tied_general`)
  have L1 := infra_82_mark_tied_general P hTA hle M.incl M.incl_arrow N.incl N.incl_arrow f.onX
    f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq M.realizes N.realEq N.realizes
    f.preserves_mark
  -- Definition 8.1: `p_{N.X}` is the tied free lift of `p_{M.X}`, moved to the two marks
  obtain ⟨-, hT2⟩ := hTA M.X N.X f.onX f.onX_arrow
  have hS := infra_82_sgt_uncommon_iso_general (SameGaloisType.symm N.realizes)
  have hR' := infra_79s_tiedFreeMixed_right_congr f.onX
    (qB' := asTuple N.incl N.incl_arrow N.b) _ _ hT2 hS hidxA
    (by rw [P.assign_level]; exact hle) (by exact hle)
  have hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem M.hμ M.X)), #β < M.μ →
      W.DiagramEq (X := (asTuple M.incl M.incl_arrow M.b).host) (Y := (P.assign M.hμ M.X).host)
        (typeJoint (p := asTuple M.incl M.incl_arrow M.b) Z)
        (fun s => typeJoint (p := P.assign M.hμ M.X) Z (Sum.map M.realEq id s)) := by
    intro β Z hβ
    have hs : #((P.assign M.hμ M.X).idx ⊕ β) < M.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hidxA hβ
    have D := infra_79s_diagramEq_of_sameGalois M.realizes Z hs
      (by rw [P.assign_level]; exact hs)
    refine infra_79s_dEq_transport D (Equiv.sumCongr M.realEq (Equiv.refl β)) ?_ ?_
    · rintro (k | x)
      · exact congrArg (fun x => typeJoint (p := asTuple M.incl M.incl_arrow M.b) Z (Sum.inl x))
          (M.realEq.symm_apply_apply k).symm
      · rfl
    · rintro (k | x) <;> rfl
  have L2 := infra_79s_tiedFreeMixed_left_congr f.onX
    (q' := asTuple M.incl M.incl_arrow M.b) (qB :=
      asTuple N.incl N.incl_arrow N.b) _ M.realEq hR' hD
  have H := U M.μ N.μ hMT hNT M.hμ N.hμ hle f.onX f.onX_arrow
    (asTuple M.incl M.incl_arrow M.b) _ _ _ _ rfl hidxB rfl rfl L1 L2
  exact H

end
end AEC
