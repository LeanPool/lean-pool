/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84AlignCommon
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Equal joint types give equal diagrams, including overlap.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3411, 3413): the joint bounded diagrams are the diagrams of layout (8),
and "an additional actual overlap is not ignored." Equal Galois types of the concatenated
lists give equal diagrams of those lists. The concatenation is one list, so an equality
between the `U`-part and the `A_{H'}`-part is part of the diagram. Sections 4 and 6 have no
`theorem` converting `SameGaloisType` to `DiagramEq`; the any-scheme tool is
`infra_79s_diagramEq_of_sameGalois` (Section 7). -/
theorem infra_84_joint_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι β : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hz : #β < F.ν)
    (hT : SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _))
    (hT' : SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _)) :
    W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
      W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val := by
  obtain ⟨hTfun, hUHfun, hT'fun⟩ := infra_84_align_common B u z
  let e := infra84AlignE ι F.M.bIdx β
  have hinf : ℵ₀ ≤ F.ν := W.eligible_infinite _ F.hν
  have hb : #F.M.bIdx < ℵ₀ := by
    have : Finite F.M.bIdx :=
      Finite.of_equiv _ (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hσ : #((ι ⊕ F.M.bIdx) ⊕ β) < F.ν := by
    have hιb : #(ι ⊕ F.M.bIdx) < F.ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hinf hu (hb.trans_le hinf)
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hinf hιb hz
  have hempty : #(((ι ⊕ F.M.bIdx) ⊕ β) ⊕ PEmpty.{u + 1}) = #((ι ⊕ F.M.bIdx) ⊕ β) :=
    Cardinal.mk_congr (Equiv.sumEmpty ((ι ⊕ F.M.bIdx) ⊕ β) PEmpty.{u + 1})
  have hboundν : #(((ι ⊕ F.M.bIdx) ⊕ β) ⊕ PEmpty.{u + 1}) < F.ν := hempty ▸ hσ
  have hboundμ : #(((ι ⊕ F.M.bIdx) ⊕ β) ⊕ PEmpty.{u + 1}) < F.μ := hboundν.trans F.hνμ
  let Z : PEmpty.{u + 1} → Occurrence K S (W.asSystem B.base.hμ B.AH) := fun p => p.elim
  have hidxT : (B.jointT u z).idx = ((ι ⊕ F.M.bIdx) ⊕ β) := rfl
  have hidxT' : (B.jointT' u z).idx = ((ι ⊕ F.M.bIdx) ⊕ β) := rfl
  have d := infra_79s_diagramEq_of_sameGalois hT Z
    (by rw [hidxT, show (B.jointT u z).ν = F.μ from rfl]; exact hboundμ)
    (by rw [hidxT, show (B.jointUH u z).ν = F.M.μ from rfl, F.hM]; exact hboundν)
  have d' := infra_79s_diagramEq_of_sameGalois hT' Z
    (by rw [hidxT', show (B.jointT' u z).ν = F.μ from rfl]; exact hboundμ)
    (by rw [hidxT', show (B.jointUH u z).ν = F.M.μ from rfl, F.hM]; exact hboundν)
  exact ⟨
    infra_79s_dEq_transport d e (fun b => (congrFun hTfun b).symm) (fun b =>
      (congrFun hUHfun b).symm),
    infra_79s_dEq_transport d' e (fun b => (congrFun hT'fun b).symm)
      (fun b => (congrFun hUHfun b).symm)⟩

end
end AEC
