/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ColumnWalkExcessAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkExcessAuxBasic

/-! # Telescoping the corrected costs of a primary block -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.BlockWalkExcessAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem excess_congr (h : Plane →L[ℝ] ℝ) (ω ω' : Config) (w : AnyWalk)
    (hw : ∀ d ∈ w.2.2.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) :
    AnyWalk.excess h n ω w = AnyWalk.excess h n ω' w := by
  have hc : walkCost ω w.2.2 = walkCost ω' w.2.2 := by
    unfold walkCost
    congr 1
    exact List.map_congr_left hw
  simp only [AnyWalk.excess, walkExcess, hc]

/-- Gauge at the primary node on wall `j` in the primary completion. -/
noncomputable def label (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel) (j : ℤ) : ℝ
  :=
  gaugeAt π (wall g n φ j) (completionWorld π L .primary x)
    (((primaryNode π L φ j x).getD (0, 0)).2 : ℝ)

theorem label_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel)
    {j gj wj : ℤ} (hj : primaryNode π L φ j x = some (gj, wj)) :
    label π L φ x j = gaugeAt π (wall g n φ j) (completionWorld π L .primary x) (wj : ℝ) := by
  simp only [label, hj, Option.getD_some]

theorem column_nodes (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel)
    {j : ℤ} {w : AnyWalk} (hw : columnWalk π L φ j x = some w) :
    (∃ gj wj, primaryNode π L φ j x = some (gj, wj)) ∧
    (∃ gj wj, primaryNode π L φ (j + 1) x = some (gj, wj)) := by
  cases h0 : primaryNode π L φ j x with
  | none => simp [columnWalk, longPortionWalk, rowWalk, h0] at hw
  | some v =>
    cases h1 : primaryNode π L φ (j + 1) x with
    | none => simp [columnWalk, longPortionWalk, rowWalk, h0, h1] at hw
    | some v' => exact ⟨⟨v.1, v.2, rfl⟩, ⟨v'.1, v'.2, rfl⟩⟩

theorem chain_excess (h : Plane →L[ℝ] ℝ) (ω : Config) (fw : ℤ → Option AnyWalk)
    (C ψ : ℤ → ℝ) (hc : ∀ j w, fw j = some w →
      AnyWalk.excess h n ω w = C j + ψ (j + 1) - ψ j) (t : ℤ) :
    ∀ k w, chainWalk fw t k = some w →
      AnyWalk.excess h n ω w = (∑ i ∈ Finset.range k, C (t + (i : ℤ))) + ψ (t + k) - ψ t := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro w hw; simp only [chainWalk] at hw; contradiction
  | one =>
    intro w hw
    simpa only [chainWalk, Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, add_zero] using hc t
      w hw
  | more k _ ih =>
    intro w hw
    change ((chainWalk fw t (k + 1)).bind fun u =>
      (fw (t + ((k + 1 : ℕ) : ℤ))).bind fun v => u.append? v) = some w at hw
    obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨v, hv, huv⟩ := Option.bind_eq_some_iff.mp hw
    rw [ColumnWalkExcessAux.append_excess h ω huv, ih u hu, hc _ v hv]
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc]
    ring_nf

theorem primary_excess (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel)
    (hβ : π.value ≠ 0)
    (hc : ∀ (j : ℤ) (w : AnyWalk) (gj wj gj' wj' : ℤ),
      columnWalk π L φ j x = some w →
      primaryNode π L φ j x = some (gj, wj) →
      primaryNode π L φ (j + 1) x = some (gj', wj') →
      crossingPrice π L φ j x =
        ((AnyWalk.excess f.h n (completionWorld π L .primary x).1 w +
          gaugeAt π (wall g n φ j) (completionWorld π L .primary x) (wj : ℝ) -
          gaugeAt π (wall g n φ (j + 1)) (completionWorld π L .primary x) (wj' : ℝ) : ℝ) : EReal))
    (m : ℤ) (w : AnyWalk) (hw : primaryBlockWalk π L φ m x = some w) :
    AnyWalk.excess f.h n (completionWorld π L .primary x).1 w =
      π.value * (∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
        crossingCost π L φ i x) +
      label π L φ x (selectedEnd π L φ (m + 1) x) - label π L φ x (selectedEnd π L φ m x) := by
  have hcol : ∀ j v, columnWalk π L φ j x = some v →
      AnyWalk.excess f.h n (completionWorld π L .primary x).1 v =
        π.value * crossingCost π L φ j x + label π L φ x (j + 1) - label π L φ x j := by
    intro j v hv
    obtain ⟨⟨gj, wj, hj⟩, ⟨gj', wj', hj'⟩⟩ := column_nodes π L φ x hv
    rw [label_eq π L φ x hj, label_eq π L φ x hj']
    unfold crossingCost
    rw [hc j v gj wj gj' wj' hv hj hj', EReal.toReal_coe, mul_div_cancel₀ _ hβ]
    ring
  have ht : selectedEnd π L φ m x ≤ selectedEnd π L φ (m + 1) x := by
    by_contra h
    have hz : (selectedEnd π L φ (m + 1) x - selectedEnd π L φ m x).toNat = 0 := by omega
    simp only [primaryBlockWalk, hz, chainWalk] at hw
    contradiction
  have he := chain_excess f.h (completionWorld π L .primary x).1
    (fun j => columnWalk π L φ j x) (fun j => π.value * crossingCost π L φ j x)
    (label π L φ x) hcol _ _ w hw
  rw [← Finset.mul_sum] at he
  rw [← OfferBlockWalkExcessAux.sum_Ico_int
    (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x)
    (fun j => crossingCost π L φ j x)] at he
  have hend : selectedEnd π L φ m x +
      ((selectedEnd π L φ (m + 1) x - selectedEnd π L φ m x).toNat : ℤ) =
      selectedEnd π L φ (m + 1) x := by omega
  rw [hend] at he
  exact he

end AhlbergHoffman.Strict.Improvement.BlockWalkExcessAux
