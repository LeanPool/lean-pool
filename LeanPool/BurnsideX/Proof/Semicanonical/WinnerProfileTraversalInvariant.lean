/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCoupledCoreCuts
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileTraversal
public import LeanPool.BurnsideX.Proof.Turns.RelatorPrefixClassInjectivity
public import LeanPool.BurnsideX.ART.Word.PeriodicPrefixSplice

/-! # The exact signed traversal is independent of the other-label mask -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight :
      Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hFamily hSigned

/-- Fold the proved common left action through arbitrary other-label masks.
Both protected-core prefix cuts retain the same relative old quotient class. -/
theorem rank_certification_coupled_core_cut_relative_class_eq
    (hCore : RankCoreHypotheses m n (r - 1) triangles) (hn : 16 ≤ n) (hr : 0 < r)
    (j : Fin N) (T U : Finset (Fin N))
    (hT : T ⊆ Finset.univ.erase j) (hU : U ⊆ Finset.univ.erase j) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
    (f (FreeGroup.mk ((signedOcc T j).1 ++ signedLeft T j)))⁻¹ *
      f (FreeGroup.mk ((signedOcc (insert j T) j).1 ++ signedLeft (insert j T) j)) =
    (f (FreeGroup.mk ((signedOcc U j).1 ++ signedLeft U j)))⁻¹ *
      f (FreeGroup.mk ((signedOcc (insert j U) j).1 ++ signedLeft (insert j U) j)) := by
  classical
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
  let value := fun W : Finset (Fin N) =>
    (f (FreeGroup.mk ((signedOcc W j).1 ++ signedLeft W j)))⁻¹ *
      f (FreeGroup.mk ((signedOcc (insert j W) j).1 ++ signedLeft (insert j W) j))
  have hconstant (W : Finset (Fin N)) : W ⊆ Finset.univ.erase j → value W = value ∅ := by
    induction W using Finset.induction_on with
    | empty => intro _; rfl
    | @insert i W hin ih =>
      intro hW
      have hWsub : W ⊆ Finset.univ.erase j := fun k hk => hW (Finset.mem_insert_of_mem hk)
      have hi : i ∈ Finset.univ.erase j \ W :=
        Finset.mem_sdiff.mpr ⟨hW (Finset.mem_insert_self i W), hin⟩
      have hface := rank_certification_coupled_core_cut_relative_class_face hCore hFamily hSigned
        hn hr j W hWsub i hi
      exact hface.trans (ih hWsub)
  exact (hconstant T hT).trans (hconstant U hU).symm

/-- Two actual complement diagrams at arbitrary other-label masks have the
same signed traversal between the fixed opposite protected cores. The
balanced natural equality retains negative offsets without any sign or range
assumption; both periodic walks are padded to one common power before the
constructed canonical-prefix injectivity theorem is applied. -/
theorem rank_winner_profile_coupled_signed_traversal_eq
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 2 ≤ r)
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (j : Fin N) (T U : Finset (Fin N))
    (hT : T ⊆ Finset.univ.erase j) (hU : U ⊆ Finset.univ.erase j)
    (removedT capT capRightT middleT : List (Fin m × Bool))
    (pT d₁T d₂T d₃T eT : FreeGroup (Fin m)) (tailT : List (Fin m × Bool))
    (hDiagT : RankComplementDiagramHypotheses m n r (familyOcc T j).1
      ((familyRoots T j ^ n)⁻¹ * FreeGroup.mk (familyOcc T j).2.1).toWord
      (words (insert j T)) pT d₁T d₂T d₃T eT (signedRoots (insert j T) j)
      middleT tailT (signedOcc (insert j T) j) (lengths j))
    (hremovedT : removedT = d₂T.toWord)
    (hcapT : (signedOcc (insert j T) j).1 ++ capT = pT.toWord ++ d₃T.toWord)
    (hbodyT : (signedOcc (insert j T) j).2.1 = capT ++ middleT ++ capRightT)
    (hlongT : 16 * lengths j ≤ middleT.length)
    (removedU capU capRightU middleU : List (Fin m × Bool))
    (pU d₁U d₂U d₃U eU : FreeGroup (Fin m)) (tailU : List (Fin m × Bool))
    (hDiagU : RankComplementDiagramHypotheses m n r (familyOcc U j).1
      ((familyRoots U j ^ n)⁻¹ * FreeGroup.mk (familyOcc U j).2.1).toWord
      (words (insert j U)) pU d₁U d₂U d₃U eU (signedRoots (insert j U) j)
      middleU tailU (signedOcc (insert j U) j) (lengths j))
    (hremovedU : removedU = d₂U.toWord)
    (hcapU : (signedOcc (insert j U) j).1 ++ capU = pU.toWord ++ d₃U.toWord)
    (hbodyU : (signedOcc (insert j U) j).2.1 = capU ++ middleU ++ capRightU)
    (hlongU : 16 * lengths j ≤ middleU.length) :
    (signedLeft T j).length + (signedLeft (insert j T) j).length + removedT.length + capU.length =
      (signedLeft U j).length + (signedLeft (insert j U) j).length + removedU.length +
          capT.length := by
  classical
  have hjT : j ∉ T := fun hj => Finset.notMem_erase j Finset.univ (hT hj)
  have hjU : j ∉ U := fun hj => Finset.notMem_erase j Finset.univ (hU hj)
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
  let a := (sideCoreRoots j false)⁻¹
  let XT := FreeGroup.invRev (signedLeft T j) ++ removedT
  let XU := FreeGroup.invRev (signedLeft U j) ++ removedU
  have ha : a ^ n ∈ relators n r := by
    simpa only [a, inv_pow] using relators_inv_of_core n r (by omega) (by omega)
      hprev (sideCoreRoots j false ^ n) (hSigned.core_relator j false)
  have hapos : a.toWord ≠ [] := fun hz =>
    (root_properties_of_pow_mem_relators n r (by omega) (by omega) a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hinjective (v w : List (Fin m × Bool)) (K J : ℕ)
      (hv : v <+: (List.replicate K a.toWord).flatten)
      (hw : w <+: (List.replicate J a.toWord).flatten)
      (hclass : f (FreeGroup.mk v) = f (FreeGroup.mk w)) : v = w :=
    rank_new_relator_periodic_prefix_eq_of_coset_eq m n hm hn hbound r hr
      (hprev (r - 1) le_rfl) a ha v w K J hv hw hclass
  obtain ⟨KT, JT, HT, hXT, hcapPeriodT, hbetaT, hlenT, hmiddleT⟩ :=
    exists_rank_winner_profile_coupled_periodic_traversal hm hn hbound (by omega) hprev
      hFamily hSigned T j hjT removedT eT.toWord capT capRightT middleT
      (by simpa only [hremovedT] using hDiagT.raw) hbodyT hlongT
  obtain ⟨KU, JU, HU, hXU, hcapPeriodU, hbetaU, hlenU, hmiddleU⟩ :=
    exists_rank_winner_profile_coupled_periodic_traversal hm hn hbound (by omega) hprev
      hFamily hSigned U j hjU removedU eU.toWord capU capRightU middleU
      (by simpa only [hremovedU] using hDiagU.raw) hbodyU hlongU
  have hformulaT := rank_complement_diagram_relative_core_cut_coset hDiagT
    removedT capT (signedLeft T j) (signedLeft (insert j T) j) hremovedT hcapT
  have hformulaU := rank_complement_diagram_relative_core_cut_coset hDiagU
    removedU capU (signedLeft U j) (signedLeft (insert j U) j) hremovedU hcapU
  have hrelative := rank_certification_coupled_core_cut_relative_class_eq hFamily hSigned
    (hprev (r - 1) le_rfl) (by omega) (by omega) j T U hT hU
  rw [((hSigned.side T j).unprocessed hjT).1,
    ((hSigned.side U j).unprocessed hjU).1] at hrelative
  have hclass :
      f (FreeGroup.mk XT * (FreeGroup.mk capT)⁻¹ * FreeGroup.mk (signedLeft (insert j T) j)) =
      f (FreeGroup.mk XU * (FreeGroup.mk capU)⁻¹ * FreeGroup.mk (signedLeft (insert j U) j)) := by
    have h := hformulaT.symm.trans (hrelative.trans hformulaU)
    simpa only [XT, XU, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv,
      mul_assoc] using h
  have hlength := periodic_splice_signed_length_eq_of_prefix_classes f a.toWord hapos hinjective
    (signedRoots (insert j T) j).toWord XT capT (signedLeft (insert j T) j) middleT
    (signedRoots (insert j U) j).toWord XU capU (signedLeft (insert j U) j) middleU
    KT JT HT KU JU HU hlenT hlenU hXT hcapPeriodT hbetaT hmiddleT
      hXU hcapPeriodU hbetaU hmiddleU hclass
  simp only [XT, XU, List.length_append, FreeGroup.invRev_length] at hlength
  omega

end

end BurnsideX.Proof
