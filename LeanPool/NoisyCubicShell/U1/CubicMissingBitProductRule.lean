/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMissingBitParity
public import LeanPool.NoisyCubicShell.U1.CubicMissingBitProductTail
public import LeanPool.NoisyCubicShell.U1.CubicSelectedFaceDecoder

/-! # Cubic Missing Bit Product Rule -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

noncomputable section

/-- The actual observed bits on the literal leaves of the two-level repair. -/
def missingBitActualRead {J K : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site)
    (heat : MissingBitLeaf J K → Bit) (noise : MissingBitLeaf J K → Bool)
    (leaf : MissingBitLeaf J K) : Bit :=
  C (siteM (missingBitLeafSite n p leaf)) + (heat leaf + detectorBit (noise leaf))

/-- The missing-bit decision, with the same deterministic tie rule at each majority. -/
def missingBitDecode {J K : ℕ} (read : MissingBitLeaf J K → Bit) : Bit :=
  missingBitMajority (missingBitTopVote missingBitMajority read)

/-- Single-branch target character at the literal shifted anchor. -/
private def branchBit {J : ℕ} (K : ℕ) (C : RF →+ Bit) (n : ℕ) (p : Site) (j : Fin J)
    (arm : Bool) : Bit :=
  C (siteM (p + missingBitRepairShift (2 ^ (n + (K + 2 + j.val))) arm))

private abbrev LeafState :=
  Bit × Bool
private abbrev PairState :=
  LeafState × LeafState
private abbrev ArmState (K : ℕ) :=
  Fin K → PairState
private abbrev TopState (K : ℕ) :=
  ArmState K × ArmState K

/-- The local noise bit combines the hidden heat with the original detector flip. -/
private def leafFlip (q : LeafState) : Bit :=
  q.1 + detectorBit q.2

private def leafMass (μ : Bit → ℝ) (δ : ℝ) (q : LeafState) : ℝ :=
  spinDataProduct μ (bsc δ) q

private theorem leafMass_nonneg (μ : Bit → ℝ) (hμ : ∀ b, 0 ≤ μ b) (δ : ℝ) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (q : LeafState) : 0 ≤ leafMass μ δ q :=
  spinDataProduct_nonneg μ (bsc δ) hμ (physicalNoiseAtom_nonneg δ hδ₀ hδ₁) q

private theorem leafMass_total (μ : Bit → ℝ) (hμ : ∑ b, μ b = 1) (δ : ℝ) :
    ∑ q, leafMass μ δ q = 1 :=
  spinDataProduct_total μ (bsc δ) hμ (detector_sum δ)

private theorem leafMass_mean (μ : Bit → ℝ) (δ : ℝ) :
    (∑ q, leafMass μ δ q * bitSign (leafFlip q)) = (∑ b, μ b * bitSign b) * δ :=
  by
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro b _
  calc
    _ = ∑ d, (μ b * bitSign b) * (bsc δ d * sign d) :=
      by
      apply sum_congr rfl
      intro d _
      simp only [leafMass, spinDataProduct, leafFlip, bitSign_add, bitSign_detectorBit]
      ring
    _ = _ := by rw [← mul_sum, detector_first]

private def pairMass {J K : ℕ} (μ : MissingBitLeaf J K → Bit → ℝ) (δ : ℝ) (j : Fin J)
    (arm : Bool) (i : Fin K) : PairState → ℝ :=
  spinDataProduct (leafMass (μ (j, arm, i, false)) δ) (leafMass (μ (j, arm, i, true)) δ)

private def armMass {J K : ℕ} (μ : MissingBitLeaf J K → Bit → ℝ) (δ : ℝ) (j : Fin J)
    (arm : Bool) : ArmState K → ℝ :=
  missingBitProductMass (pairMass μ δ j arm)

private def topMass {J K : ℕ} (μ : MissingBitLeaf J K → Bit → ℝ) (δ : ℝ) (j : Fin J) :
    TopState K → ℝ :=
  spinDataProduct (armMass μ δ j false) (armMass μ δ j true)

/-- All the leaves in one top group are precisely the two disjoint families of pairs. -/
private def regroup {J K : ℕ} :
    (((MissingBitLeaf J K → Bit) × (MissingBitLeaf J K → Bool))) ≃ (Fin J → TopState K)
    where
  toFun x
    j :=
    (fun i =>
      ((x.1 (j, false, i, false), x.2 (j, false, i, false)),
        (x.1 (j, false, i, true), x.2 (j, false, i, true))),
      fun i =>
      ((x.1 (j, true, i, false), x.2 (j, true, i, false)),
        (x.1 (j, true, i, true), x.2 (j, true, i, true))))
  invFun
    x :=
    let val (l : MissingBitLeaf J K) : LeafState :=
      let arm := if l.2.1 then (x l.1).2 else (x l.1).1
      if l.2.2.2 then (arm l.2.2.1).2 else (arm l.2.2.1).1
    (fun l => (val l).1, fun l => (val l).2)
  left_inv
    x := by
    apply Prod.ext
    all_goals
      funext ⟨j, arm, i, pair⟩
      cases arm <;> cases pair <;> rfl
  right_inv
    x := by
    funext j
    apply Prod.ext <;> funext i <;> rfl

private theorem regroup_mass {J K : ℕ} (μ : MissingBitLeaf J K → Bit → ℝ) (δ : ℝ)
    (x : (MissingBitLeaf J K → Bit) × (MissingBitLeaf J K → Bool)) :
    spinDataProduct (missingBitProductMass μ) (physicalDetectorMass δ) x =
      missingBitProductMass (topMass μ δ) (regroup x) :=
  by
  unfold spinDataProduct physicalDetectorMass missingBitProductMass
  rw [← prod_mul_distrib]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, topMass, armMass, pairMass, leafMass,
    missingBitProductMass, spinDataProduct, regroup, Equiv.coe_fn_mk]
  apply prod_congr rfl
  intro j _
  rw [mul_comm]
  congr 1 <;> exact prod_congr rfl fun i _ => by ac_rfl

private def pairVote {J K : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site) (j : Fin J) (arm : Bool)
    (i : Fin K) (q : PairState) : Bit :=
  (C (siteM (missingBitLeafSite n p (j, arm, i, false))) + leafFlip q.1) +
    (C (siteM (missingBitLeafSite n p (j, arm, i, true))) + leafFlip q.2)

private theorem pairVote_aligned {J K : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site) (j : Fin J)
    (arm : Bool) (i : Fin K) (q : PairState) :
    bitSign (pairVote C n p j arm i q + branchBit K C n p j arm) =
      bitSign (leafFlip q.1) * bitSign (leafFlip q.2) :=
  by
  have hclean :
    C (siteM (missingBitLeafSite n p (j, arm, i, false))) +
        C (siteM (missingBitLeafSite n p (j, arm, i, true))) =
      branchBit K C n p j arm :=
    missingBitInnerVote_clean C n p j arm i
  have hself (b : Bit) : b + b = 0 := (show ∀ a : Bit, a + a = 0 by decide) b
  rw [pairVote,
    show
      C (siteM (missingBitLeafSite n p (j, arm, i, false))) + leafFlip q.1 +
            (C (siteM (missingBitLeafSite n p (j, arm, i, true))) + leafFlip q.2) +
          branchBit K C n p j arm =
        (C (siteM (missingBitLeafSite n p (j, arm, i, false))) +
              C (siteM (missingBitLeafSite n p (j, arm, i, true))) +
            branchBit K C n p j arm) +
          (leafFlip q.1 + leafFlip q.2)
      by ac_rfl,
    hclean, hself, zero_add, bitSign_add]

private theorem pairMean {J K : ℕ} (μ : MissingBitLeaf J K → Bit → ℝ) (δ : ℝ) (C : RF →+ Bit)
    (n : ℕ) (p : Site) (j : Fin J) (arm : Bool) (i : Fin K) :
    (∑ q,
        pairMass μ δ j arm i q *
          bitSign (pairVote C n p j arm i q + branchBit K C n p j arm)) =
      ((∑ b, μ (j, arm, i, false) b * bitSign b) * δ) *
        ((∑ b, μ (j, arm, i, true) b * bitSign b) * δ) :=
  by
  simp_rw [pairVote_aligned]
  rw [← leafMass_mean, ← leafMass_mean, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro q0 _
  rw [mul_sum]
  apply sum_congr rfl
  intro q1 _
  simp only [pairMass, spinDataProduct]
  ring

private def branchVote {J K : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site) (j : Fin J) (arm : Bool)
    (x : ArmState K) : Bit :=
  missingBitMajority (fun i => pairVote C n p j arm i (x i))

private def topVote {J K : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site) (j : Fin J)
    (x : TopState K) : Bit :=
  branchVote C n p j false x.1 + branchVote C n p j true x.2

private theorem regroup_vote {J K : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site)
    (x : (MissingBitLeaf J K → Bit) × (MissingBitLeaf J K → Bool)) :
    missingBitDecode (missingBitActualRead C n p x.1 x.2) =
      missingBitMajority (fun j => topVote C n p j (regroup x j)) :=
  rfl

private theorem topVote_error {A : Type*} [Fintype A] (μ ν : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hν : ∀ y, 0 ≤ ν y) (hμTot : ∑ x, μ x = 1) (hνTot : ∑ y, ν y = 1) (a b : A → Bit)
    (r s : Bit) (ε : ℝ) (h₀ : finiteEventMass μ (fun x => a x ≠ r) ≤ ε)
    (h₁ : finiteEventMass ν (fun y => b y ≠ s) ≤ ε) :
    finiteEventMass (spinDataProduct μ ν) (fun x => a x.1 + b x.2 ≠ r + s) ≤ 2 * ε := by
  classical
  let E : Bool → A × A → Prop
    | false, x => a x.1 ≠ r
    | true, x => b x.2 ≠ s
  have hc (x : A × A) (h : a x.1 + b x.2 ≠ r + s) : ∃ arm ∈ (univ : Finset Bool), E arm x :=
    by
    by_cases ha : a x.1 = r
    · have hb : b x.2 ≠ s := fun hb => h (by rw [ha, hb])
      exact ⟨true, mem_univ _, hb⟩
    · exact ⟨false, mem_univ _, ha⟩
  have hleft : finiteEventMass (spinDataProduct μ ν) (E false) ≤ ε :=
    by
    change finiteEventMass (spinDataProduct μ ν) (fun x => a x.1 ≠ r) ≤ ε
    rw [spinDataProduct_event μ ν (fun x _ => a x ≠ r), ← sum_mul, hνTot, one_mul]
    exact h₀
  have hright : finiteEventMass (spinDataProduct μ ν) (E true) ≤ ε :=
    by
    change finiteEventMass (spinDataProduct μ ν) (fun x => b x.2 ≠ s) ≤ ε
    rw [spinDataProduct_event μ ν (fun _ y => b y ≠ s)]
    have he (y : A) : finiteEventMass μ (fun _ => b y ≠ s) = if b y ≠ s then 1 else 0 := by
      by_cases h : b y ≠ s <;> simp [finiteEventMass, h, hμTot]
    simp_rw [he]
    refine le_trans ?_ h₁
    unfold finiteEventMass
    apply le_of_eq
    exact sum_congr rfl fun y _ => by by_cases h : b y ≠ s <;> simp [h]
  calc
    _ ≤ ∑ arm : Bool, finiteEventMass (spinDataProduct μ ν) (E arm) :=
      finiteEventMass_cover_sum _ (spinDataProduct_nonneg μ ν hμ hν) _ _ E hc
    _ =
        finiteEventMass (spinDataProduct μ ν) (E false) +
          finiteEventMass (spinDataProduct μ ν) (E true) :=
      by rw [Fintype.sum_bool, add_comm]
    _ ≤ _ := by linarith only [hleft, hright]

/-- On the product of the per-leaf heat marginals and the original independent detector
law, the actual two-level decision repairs the clean character with exponentially small error.
-/
theorem missingBitDecode_product_error {J K : ℕ} (hK : 0 < K) (C : RF →+ Bit) (n : ℕ)
    (p : Site) (μ : MissingBitLeaf J K → Bit → ℝ) (hμ : ∀ i b, 0 ≤ μ i b)
    (hTot : ∀ i, ∑ b, μ i b = 1) (δ m : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hm : 0 ≤ m)
    (hmean : ∀ i, m ≤ ∑ b, μ i b * bitSign b) :
    bitRisk (spinDataProduct (missingBitProductMass μ) (physicalDetectorMass δ))
        (fun x => missingBitDecode (missingBitActualRead C n p x.1 x.2))
        (fun _ => C (siteM p)) ≤
      2 ^ J * (2 * Real.exp (-((m * δ) ^ 2) ^ 2 * (K : ℝ) / 8)) ^ ((J + 1) / 2) :=
  by
  classical
  let θ := (m * δ) ^ 2
  let η := Real.exp (-θ ^ 2 * (K : ℝ) / 8)
  have hp (j : Fin J) (arm : Bool) (i : Fin K) (q : PairState) : 0 ≤ pairMass μ δ j arm i q :=
    spinDataProduct_nonneg _ _ (leafMass_nonneg _ (hμ _) δ hδ₀ hδ₁)
      (leafMass_nonneg _ (hμ _) δ hδ₀ hδ₁) q
  have hpTot (j : Fin J) (arm : Bool) (i : Fin K) : ∑ q, pairMass μ δ j arm i q = 1 :=
    spinDataProduct_total _ _ (leafMass_total _ (hTot _) δ) (leafMass_total _ (hTot _) δ)
  have ha (j : Fin J) (arm : Bool) :=
    missingBitProductMass_nonneg (pairMass μ δ j arm) (hp j arm)
  have haTot (j : Fin J) (arm : Bool) :=
    missingBitProductMass_total (pairMass μ δ j arm) (hpTot j arm)
  have hav (j : Fin J) (arm : Bool) :
    finiteEventMass (armMass μ δ j arm)
        (fun x => branchVote C n p j arm x ≠ branchBit K C n p j arm) ≤
      η :=
    by
    apply
      missingBitProductMajority_hoeffding hK _ (hp j arm) (hpTot j arm) _ _ θ (sq_nonneg _)
    intro i
    rw [pairMean]
    have h0 := mul_le_mul_of_nonneg_right (hmean (j, arm, i, false)) hδ₀
    have h1 := mul_le_mul_of_nonneg_right (hmean (j, arm, i, true)) hδ₀
    rw [show θ = (m * δ) * (m * δ) by exact pow_two _]
    exact mul_le_mul h0 h1 (mul_nonneg hm hδ₀) ((mul_nonneg hm hδ₀).trans h0)
  have ht (j : Fin J) :
    finiteEventMass (topMass μ δ j) (fun x => topVote C n p j x ≠ C (siteM p)) ≤ 2 * η :=
    by
    have he : branchBit K C n p j false + branchBit K C n p j true = C (siteM p) :=
      missingBit_dyadicRepair C p _
    rw [← he]
    exact
      topVote_error _ _ (ha j false) (ha j true) (haTot j false) (haTot j true) _ _ _ _ η
        (hav j false) (hav j true)
  have hAll :=
    missingBitProductMajority_error (topMass μ δ)
      (fun j => spinDataProduct_nonneg _ _ (ha j false) (ha j true))
      (fun j => spinDataProduct_total _ _ (haTot j false) (haTot j true)) (topVote C n p)
      (C (siteM p)) (2 * η) (by positivity) ht
  refine le_trans ?_ hAll
  apply le_of_eq
  unfold bitRisk finiteEventMass
  refine Fintype.sum_equiv regroup _ _ ?_
  intro x
  dsimp only
  simp only [regroup_vote, regroup_mass]
  by_cases he : missingBitMajority (fun j => topVote C n p j (regroup x j)) ≠ C (siteM p) <;>
    simp [he]

end
end U1.Chi
