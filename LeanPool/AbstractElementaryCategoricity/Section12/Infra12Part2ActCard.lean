/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso
public import LeanPool.AbstractElementaryCategoricity.Section10.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:495-496
- step: the top of a pointed system uniform at a sufficiently closed level µ has cardinality µ.
- excerpt: aec.tex 4258 "At an eligible uniform level µ, all vertices have size µ."; 4786 "Since
  cf(µ) = ℵ0, choose countable bounded exhaustions of both tops"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis
  lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the
  empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward
  step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map
  `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no
  hypothesis beyond `infra_12_2_succ_active`'s own. INTERPRETATION: `GeometricSystem.UniformAt`
  records the level and the piece ranks; the vertex size µ of 4258 is derived here at the refined
  levels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_act_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (X : GeometricSystem K (n + 1) L), X.IsPointed D → X.UniformAt μ →
        #(X.vertex Finset.univ).carrier = μ := by
  classical
  obtain ⟨lam, hlam, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  have hU : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨_, hU.tail (Order.succ lam ⊔ aleph0), fun μ hμ X PX hXu => ?_⟩
  have hμlam : lam < μ := (Order.lt_succ lam).trans_le (le_sup_left.trans hμ.2)
  have hμ0 : aleph0 ≤ μ := le_sup_right.trans hμ.2
  let M : PointedModel K D := ⟨X.vertex Finset.univ, PX.copy Finset.univ,
    PX.copy_strong _, PX.copy_delta _⟩
  let Q : Set (X.vertex Finset.univ).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ X.piece s hs ∧ X.le (Finset.subset_univ s) z = y}
  have hQind : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F :=
    fun F hF hFQ => PX.piece_indep F hF hFQ
  have hQcl : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q := by
    have hind : X.indep Finset.univ = pointIndep D (X.vertex Finset.univ) (PX.copy Finset.univ) :=
      funext fun S => propext (PX.indep_eq Finset.univ S)
    have hQ' : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ Finset.univ, ∃ z, z ∈ X.piece s hs ∧
        X.le hst z = y} = Q := by
      ext y
      constructor
      · rintro ⟨s, hs, hst, z, hz, rfl⟩; exact ⟨s, hs, z, hz, rfl⟩
      · rintro ⟨s, hs, z, hz, rfl⟩; exact ⟨s, hs, Finset.subset_univ s, z, hz, rfl⟩
    change {x | InPointSet D (X.vertex Finset.univ) (PX.copy Finset.univ) x} = _
    rw [← PX.inP_eq Finset.univ, X.span Finset.univ, hQ', hind]
  -- the top has at least µ elements: the root piece embeds
  have h0 : (∅ : Finset (Fin (n + 1))) ∈ L := hL.empty_mem
  have hge : μ ≤ #(X.vertex Finset.univ).carrier := by
    rw [← hXu.2 ∅ h0, ← X.piece_card ∅ h0]
    exact Cardinal.mk_le_of_injective
      (f := fun z : X.piece ∅ h0 => X.le (Finset.subset_univ ∅) z.val)
      fun z w hzw => Subtype.ext ((X.le (Finset.subset_univ ∅)).injective hzw)
  have hcardQ := hrank M (X.inK _) (hμlam.trans_le hge) Q hQind hQcl
  -- the union of the finitely many pieces has at most µ elements
  have hQle : #Q ≤ μ := by
    let P := Σ s : ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L}, X.piece s.down.val s.down.property
    have hsurj : Function.Surjective (fun p : P => (⟨X.le (Finset.subset_univ p.1.down.val) p.2.val,
        ⟨p.1.down.val, p.1.down.property, p.2.val, p.2.property, rfl⟩⟩ : Q)) := by
      rintro ⟨y, s, hs, z, hz, rfl⟩
      exact ⟨⟨⟨⟨s, hs⟩⟩, ⟨z, hz⟩⟩, rfl⟩
    refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
    have hfin : #(ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L}) ≤ μ :=
      (Cardinal.mk_lt_aleph0 (α := ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L})).le.trans hμ0
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun s : ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L} =>
          #(X.piece s.down.val s.down.property))
        = Cardinal.sum (fun _ : ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L} => μ) := by
          congr 1; funext s; rw [X.piece_card, hXu.2]
      _ = #(ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L}) * μ := Cardinal.sum_const' _ _
      _ ≤ μ * μ := mul_le_mul' hfin le_rfl
      _ = μ := Cardinal.mul_eq_self hμ0
  have hc : #(X.vertex Finset.univ).carrier = #Q := hcardQ.symm
  exact le_antisymm (hc ▸ hQle) hge

end
end AEC
