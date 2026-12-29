/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecompositionAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonVertexOfPointAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAux

/-!
# Helpers for `crossingCost_abs_mean`: pathwise facts

Source: Part V, Section 9.1. Three kinds of elementary facts used by the assembly.

* The canonical crossing vertex is a common vertex of the two walks, with clocks within `6r` of the
crossing
  parameters (`nodeFacts_of_gNode`): the same facts as `NodeFacts`, but pathwise, with no almost
  sure statement.
* The price `B_j` of the forward portion of `G` is a sum of one corrected cost of `G` and two gauge
differences at
  common vertices (`gLong_decomp`), each bounded by the majorant of `costBounds`.
* Elementary bounds in `ℝ`, `EReal` and `ℝ≥0∞`: the absolute value of the real part of a minimum of
three prices is at
  most the absolute value of the first plus the negative parts of the other two
  (`abs_toReal_min_le`), and the
  negative part of a real part divided by `β` is at most `β⁻¹` times the `ℝ≥0∞` negative part
  (`ofReal_neg_toReal_div_le`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The canonical vertex is a common vertex -/

/-- The occurrences chosen by `crossingIdx` visit the same vertex. -/
theorem crossingIdx_vertex_eq {pA pB : ParametrizedWalk} {tA tB r : ℝ} {a b : ℤ}
    (h : CrossingTripLocal.crossingIdx pA pB tA tB r = some (a, b)) : pB.val.1 b = pA.val.1 a := by
  classical
  unfold CrossingTripLocal.crossingIdx at h
  split_ifs at h with hex
  · let A : Set ℤ := {k | CrossingTripLocal.okA pA pB tA tB r k}
    have hA : A.Finite :=
      (CrossingVertexSpecAux.finite_window pA tA (6 * r)).subset fun _ hk => hk.1
    have ha : CrossingTripLocal.okA pA pB tA tB r (sInf A) :=
      Int.csInf_mem (s := A) hex hA.bddBelow
    let B : Set ℤ := {k | CrossingTripLocal.okB pA pB tB r (sInf A) k}
    have hB : B.Finite :=
      (CrossingVertexSpecAux.finite_window pB tB (6 * r)).subset fun _ hk => hk.2
    have hb : CrossingTripLocal.okB pA pB tB r (sInf A) (sInf B) :=
      Int.csInf_mem (s := B) ha.2 hB.bddBelow
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
    rw [← h1, ← h2]
    exact hb.1

/-- The node of the column `j` found in a grid world has the facts `NodeFacts`, pathwise. -/
theorem nodeFacts_of_gNode {π : RoadPair P g n} {φ : ℝ} {j : ℤ} {w : World π.U (Bool × ℤ)} {kA kB :
  ℤ}
    (hex : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z)
    (h : CrossingCostLocalAux.gNode π φ j w = some (kA, kB)) :
    OfferDecompositionAux.NodeFacts π φ j w kA kB := by
  have h' : crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) w = some (kA,
    kB) := h
  obtain ⟨h1, h2⟩ := CrossingTripLocal.crossingIdx_spec (r := (g.s : ℝ) / 1000) h'
  have hv := crossingIdx_vertex_eq h'
  rw [PrimaryNodeSpecAux.longRoad_param] at h1
  rw [OfferDecompositionAux.wall_param φ j hex] at h2
  refine ⟨h', hv, h1, ?_⟩
  simpa [sub_neg_eq_add] using h2

/-- The occurrences of the two nodes of consecutive columns are ordered on `G`. -/
theorem gNode_order {π : RoadPair P g n} {φ : ℝ} {j : ℤ} {w : World π.U (Bool × ℤ)} {gj wj gj' wj'
  : ℤ}
    (hex0 : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z)
    (hex1 : ∀ i : Fin 2, ∃ z : ℤ,
      ((n : ℝ) • (((j + 1 : ℤ) : ℝ) • directionA g + φ • directionB g)) i = z)
    (h0 : CrossingCostLocalAux.gNode π φ j w = some (gj, wj))
    (h1 : CrossingCostLocalAux.gNode π φ (j + 1) w = some (gj', wj')) : gj < gj' := by
  have f0 := nodeFacts_of_gNode hex0 h0
  have f1 := nodeFacts_of_gNode hex1 h1
  have G0 : PrimaryNodeSpecAux.Good π φ j w := ⟨gj, wj, f0.1, f0.2.2.1⟩
  have G1 : PrimaryNodeSpecAux.Good π φ (j + 1) w := ⟨gj', wj', f1.1, f1.2.2.1⟩
  obtain ⟨a, b, a', b', e0, e1, hlt⟩ := PrimaryNodeSpecAux.order_of_good π φ j w G0 G1
  have e0' : (some (a, b) : Option (ℤ × ℤ)) = some (gj, wj) := e0.symm.trans f0.1
  have e1' : (some (a', b') : Option (ℤ × ℤ)) = some (gj', wj') := e1.symm.trans f1.1
  have := (Prod.mk.inj (Option.some.inj e0')).1
  have := (Prod.mk.inj (Option.some.inj e1')).1
  omega

/-! ### Elementary bounds -/

/-- `ℝ≥0∞` bound for the absolute value of a difference of two reals. -/
theorem ofReal_abs_sub_le (a b : ℝ) :
    ENNReal.ofReal |a - b| ≤ ENNReal.ofReal |a| + ENNReal.ofReal |b| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

/-- The real part of a minimum of three prices, the first of which is finite, is at most `|B|` plus
the negative parts
of the real parts of the other two. -/
theorem abs_toReal_min_le (B : ℝ) (r₀ r₁ : EReal) :
    |(min (B : EReal) (min r₀ r₁)).toReal| ≤ |B| + max (-r₀.toReal) 0 + max (-r₁.toReal) 0 := by
  have h0 : 0 ≤ |B| := abs_nonneg _
  have h1 : 0 ≤ max (-r₀.toReal) 0 := le_max_right _ _
  have h2 : 0 ≤ max (-r₁.toReal) 0 := le_max_right _ _
  obtain ⟨m, hm⟩ : ∃ m : EReal, m = min (B : EReal) (min r₀ r₁) := ⟨_, rfl⟩
  rw [← hm]
  have hmB : m ≤ (B : EReal) := hm ▸ min_le_left _ _
  have hcases : m = (B : EReal) ∨ m = r₀ ∨ m = r₁ := by
    rcases min_choice (B : EReal) (min r₀ r₁) with h | h
    · exact Or.inl (hm.trans h)
    · rcases min_choice r₀ r₁ with h' | h'
      · exact Or.inr (Or.inl (hm.trans (h.trans h')))
      · exact Or.inr (Or.inr (hm.trans (h.trans h')))
  by_cases hbot : m = ⊥
  · rw [hbot, EReal.toReal_bot, abs_zero]; positivity
  have htop : m ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top B) hmB
  have hmc : m = ((m.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  rcases le_or_gt 0 m.toReal with hnn | hneg
  · rw [abs_of_nonneg hnn]
    have : m.toReal ≤ B := by
      have := hmB
      rw [hmc] at this
      exact_mod_cast this
    have := le_abs_self B
    linarith
  · rw [abs_of_neg hneg]
    rcases hcases with h | h | h
    · rw [h, EReal.toReal_coe]
      have := neg_le_abs B
      linarith
    · rw [h] at hneg ⊢
      have := le_max_left (-r₀.toReal) 0
      linarith
    · rw [h] at hneg ⊢
      have := le_max_left (-r₁.toReal) 0
      linarith

/-- The negative part of the real part of an `EReal` divided by `β > 0`, in `ℝ≥0∞`, is at most `β⁻¹`
times the
`ℝ≥0∞` negative part. -/
theorem ofReal_neg_toReal_div_le (e : EReal) {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (-(e.toReal / β)) ≤ ENNReal.ofReal β⁻¹ * (-e).toENNReal := by
  induction e using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    rw [EReal.toReal_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    rcases le_total 0 x with hx | hx
    · have : -(x / β) ≤ 0 := by
        have : 0 ≤ x / β := div_nonneg hx hβ.le
        linarith
      rw [ENNReal.ofReal_of_nonpos this]
      exact bot_le
    · rw [← ENNReal.ofReal_mul (inv_nonneg.2 hβ.le)]
      apply le_of_eq
      congr 1
      field_simp

/-- `ofReal (max (-x) 0 / β) = ofReal (-(x / β))` for `β > 0`. -/
theorem ofReal_max_neg_div (x : ℝ) {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (max (-x) 0 / β) = ENNReal.ofReal (-(x / β)) := by
  rcases le_total 0 x with hx | hx
  · have h1 : max (-x) 0 = 0 := max_eq_right (by linarith)
    have h2 : -(x / β) ≤ 0 := by
      have : 0 ≤ x / β := div_nonneg hx hβ.le
      linarith
    rw [h1, zero_div, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h2]
  · rw [max_eq_left (by linarith)]
    congr 1
    ring

/-! ### The price of the forward portion of `G` -/

/-- The real part of the price `B_j`. -/
noncomputable def longReal (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) (gj wj
gj' wj' : ℤ) : ℝ :=
  forwardExcess f.h n w.1 (copyWalk π (longRoad g n) w) gj gj' +
    gaugeAt π (wall g n φ j) w wj - gaugeAt π (wall g n φ (j + 1)) w wj'

/-- With two ordered nodes the price `B_j` is the corrected cost of `G` between them plus two gauge
differences at
common vertices. -/
theorem longReal_eq (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) {gj wj gj' wj' :
ℤ}
    (hlt : gj < gj') :
    longReal π φ j w gj wj gj' wj' =
      correctedCost π (longRoad g n) w (gj : ℝ) (gj' : ℝ) +
        (gaugeAt π (longRoad g n) w (gj' : ℝ) - gaugeAt π (wall g n φ (j + 1)) w (wj' : ℝ)) -
        (gaugeAt π (longRoad g n) w (gj : ℝ) - gaugeAt π (wall g n φ j) w (wj : ℝ)) := by
  have hle : (gj : ℝ) ≤ (gj' : ℝ) := by exact_mod_cast hlt.le
  unfold longReal correctedCost signedExcess
  simp only [hle, ↓reduceIte]
  ring

/-- The absolute value of the price `B_j`, in `ℝ≥0∞`, at most three majorants. -/
theorem ofReal_abs_longReal_le (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ))
    {gj wj gj' wj' : ℤ} (hlt : gj < gj') {K : ℝ} {U : ℝ≥0∞}
    (hM : OfferDecompositionAux.Majorant π w (OfferDecompositionAux.winSet g n φ j (j + 1))
      (OfferDecompositionAux.winLo j K) (OfferDecompositionAux.winHi (j + 1) K) U)
    (f0 : OfferDecompositionAux.NodeFacts π φ j w gj wj)
    (f1 : OfferDecompositionAux.NodeFacts π φ (j + 1) w gj' wj')
    (hK : 6 * ((g.s : ℝ) / 1000) + 1 ≤ K) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ENNReal.ofReal |longReal π φ j w gj wj gj' wj'| ≤ 3 * U := by
  have hs0 : 0 < (g.s : ℝ) := CommonPointExistsAux.s_pos' g
  have hs1 : (g.s : ℝ) < 1 / 4 := CommonPointExistsAux.s_lt' g
  obtain ⟨-, hv0, hA0, hB0⟩ := f0
  obtain ⟨-, hv1, hA1, hB1⟩ := f1
  have hA0' := abs_le.1 hA0
  have hA1' := abs_le.1 hA1
  have hB0' := abs_le.1 hB0
  have hB1' := abs_le.1 hB1
  push_cast at hA1' hA1
  have hmem0 : j ∈ Finset.Icc j (j + 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hmem1 : j + 1 ∈ Finset.Icc j (j + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hC : ENNReal.ofReal |correctedCost π (longRoad g n) w (gj : ℝ) (gj' : ℝ)| ≤ U := by
    refine hM.cc_long (a := (gj : ℝ)) (b := (gj' : ℝ)) ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  have hD0 : ENNReal.ofReal |gaugeAt π (longRoad g n) w (gj : ℝ) - gaugeAt π (wall g n φ j) w (wj :
  ℝ)| ≤ U := by
    refine hM.gauge_long_wall hmem0 (a := (gj : ℝ)) (b := (wj : ℝ)) ?_ ?_ ?_ ?_ ?_
    · linarith
    · push_cast; linarith
    · linarith
    · linarith
    · rw [walkPoint_intCast, walkPoint_intCast, hv0]
  have hD1 : ENNReal.ofReal
      |gaugeAt π (longRoad g n) w (gj' : ℝ) - gaugeAt π (wall g n φ (j + 1)) w (wj' : ℝ)| ≤ U := by
    refine hM.gauge_long_wall hmem1 (a := (gj' : ℝ)) (b := (wj' : ℝ)) ?_ ?_ ?_ ?_ ?_
    · linarith
    · push_cast; linarith
    · linarith
    · linarith
    · rw [walkPoint_intCast, walkPoint_intCast, hv1]
  rw [longReal_eq π φ j w hlt]
  calc _ ≤ ENNReal.ofReal |correctedCost π (longRoad g n) w (gj : ℝ) (gj' : ℝ) +
          (gaugeAt π (longRoad g n) w (gj' : ℝ) - gaugeAt π (wall g n φ (j + 1)) w (wj' : ℝ))| +
        ENNReal.ofReal |gaugeAt π (longRoad g n) w (gj : ℝ) - gaugeAt π (wall g n φ j) w (wj : ℝ)|
        :=
        ofReal_abs_sub_le _ _
    _ ≤ (ENNReal.ofReal |correctedCost π (longRoad g n) w (gj : ℝ) (gj' : ℝ)| +
          ENNReal.ofReal |gaugeAt π (longRoad g n) w (gj' : ℝ) -
            gaugeAt π (wall g n φ (j + 1)) w (wj' : ℝ)|) +
        ENNReal.ofReal |gaugeAt π (longRoad g n) w (gj : ℝ) - gaugeAt π (wall g n φ j) w (wj : ℝ)|
        := by
        gcongr
        exact OfferDecompositionAux.ofReal_abs_add_le _ _
    _ ≤ (U + U) + U := by gcongr
    _ = 3 * U := by ring

end AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux
