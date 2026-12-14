/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjoint
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndTailAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndTailAuxTail

/-!
# Helpers for `endTail`: the end sums `K_{h₀}`

Source: Part V, Section 9.2. Fix the data `(π, L, φ, m)` with `L ≥ 10`, and suppose that

* every column cost `Z_i` is measurable with `E |Z_i| ≤ C₀` (`crossingCost_abs_mean`), and
* every `Z_i` is almost surely invariant under the merge along its strip `|ξ₁ - i| ≤ L`
(`crossingCost_local`).

Then `K_{h₀} = ∑_{|i - h₀| ≤ R} Z_i⁺` is measurable with `E K_{h₀} ≤ (2R + 1) C₀ = C_R`
(`lintegral_endSum_le`), and it is
almost surely invariant under the merge along the strip `|ξ₁ - h₀| ≤ R + L = 5 L` (`endSum_local`,
from the locality of
the summands by `local_mono`). The strips of `K_{m b}` and `K_{m b + a₁}` are disjoint (`a₁ = 12 L >
2 · 5 L`), so the two
sums are independent (`worldLaw_indep_disjoint`), and the two tail bounds follow from the tail
lemmas
(`tail_main`) applied to the minimum `K_{t_m} = min (K_{m b}) (K_{m b + a₁})`
(`endSum_selectedEnd`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.EndTailAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The longitudinal strip `|ξ₁(z / n) - c| ≤ r`. -/
def endStrip (g : RoadGeometry f) (n : ℕ+) (c r : ℝ) : Set Plane :=
  {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - c| ≤ r}

/-- The strip of the column `i` is contained in the strip of radius `R + L` about any `h₀` with `|i
- h₀| ≤ R`.
-/
theorem endStrip_subset {c c' r r' : ℝ} (h : |c - c'| + r ≤ r') :
    endStrip g n c r ⊆ endStrip g n c' r' := by
  intro z hz
  simp only [endStrip, Set.mem_ofPred_eq] at hz ⊢
  calc |abCoord g ((1 / (n : ℝ)) • z) 0 - c'|
      = |(abCoord g ((1 / (n : ℝ)) • z) 0 - c) + (c - c')| := by ring_nf
    _ ≤ |abCoord g ((1 / (n : ℝ)) • z) 0 - c| + |c - c'| := abs_add_le _ _
    _ ≤ r' := by linarith

/-- Two strips of the same radius `r` about centers `c` and `c + d` with `2 r < d` are disjoint. -/
theorem disjoint_endStrip {c d r : ℝ} (h : 2 * r < d) :
    Disjoint (endStrip g n c r) (endStrip g n (c + d) r) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  simp only [endStrip, Set.mem_ofPred_eq] at h1 h2
  rw [abs_le] at h1 h2
  linarith [h1.2, h2.1]

/-- `K_{t_m}` is the minimum of the two candidate sums. -/
theorem endSum_selectedEnd (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel) :
    endSum π L φ (selectedEnd π L φ m x) x =
      if endSum π L φ (m * blockLength L) x ≤ endSum π L φ (m * blockLength L + blockShift L) x then
        endSum π L φ (m * blockLength L) x else endSum π L φ (m * blockLength L + blockShift L) x
          := by
  unfold selectedEnd
  split_ifs <;> rfl

/-- The end sums are nonnegative. -/
theorem endSum_nonneg (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ) (x : World π.U BlockLabel) :
    0 ≤ endSum π L φ h₀ x :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- The end sums are measurable if the column costs are. -/
theorem measurable_endSum (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ)
    (hZ : letI := worldMeasurableSpace π.U BlockLabel; ∀ i, Measurable (crossingCost π L φ i)) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (endSum π L φ h₀) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  change Measurable fun x => ∑ i ∈ Finset.Icc (h₀ - blockR L) (h₀ + blockR L), max (crossingCost π L
    φ i x) 0
  exact Finset.measurable_sum _ fun i _ => (hZ i).max measurable_const

/-- The mean of a sum of positive parts of `|Z_i| ≤ C₀`-integrable variables over a finite set. -/
theorem lintegral_sum_pos_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (s : Finset ℤ)
    {Z : ℤ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) {C₀ : ℝ}
    (hint : ∀ i, ∫⁻ x, ENNReal.ofReal |Z i x| ∂ν ≤ ENNReal.ofReal C₀) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, max (Z i x) 0) ∂ν ≤ (s.card : ℝ≥0∞) * ENNReal.ofReal C₀ := by
  have h1 : ∀ x, ENNReal.ofReal (∑ i ∈ s, max (Z i x) 0) = ∑ i ∈ s, ENNReal.ofReal (max (Z i x) 0)
    :=
    fun x => ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _
  simp_rw [h1]
  rw [lintegral_finsetSum _ fun i _ => ((hZ i).max measurable_const).ennreal_ofReal]
  calc ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (max (Z i x) 0) ∂ν ≤ ∑ _ ∈ s, ENNReal.ofReal C₀ := by
        refine Finset.sum_le_sum fun i _ => (lintegral_mono fun x => ?_).trans (hint i)
        exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal C₀ := by simp

/-- The number of indices `|i - h₀| ≤ R` is `2 R + 1`. -/
theorem card_Icc_blockR (L : ℕ) (h₀ : ℤ) :
    ((Finset.Icc (h₀ - blockR L) (h₀ + blockR L)).card : ℝ) = 2 * (blockR L : ℝ) + 1 := by
  have hR : 0 ≤ blockR L := by unfold blockR; positivity
  rw [Int.card_Icc]
  have h : (((h₀ + blockR L + 1 - (h₀ - blockR L)).toNat : ℕ) : ℤ) = 2 * blockR L + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have h' : (((h₀ + blockR L + 1 - (h₀ - blockR L)).toNat : ℕ) : ℝ) = ((2 * blockR L + 1 : ℤ) : ℝ)
    := by
    rw [← h, Int.cast_natCast]
  rw [h']
  push_cast
  ring

/-- `E K_{h₀} ≤ (2 R + 1) C₀`. -/
theorem lintegral_endSum_le (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ) {C₀ : ℝ}
    (hZ : letI := worldMeasurableSpace π.U BlockLabel; ∀ i, Measurable (crossingCost π L φ i))
    (hint : letI := worldMeasurableSpace π.U BlockLabel; ∀ i,
      ∫⁻ x, ENNReal.ofReal |crossingCost π L φ i x| ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal
        C₀) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∫⁻ x, ENNReal.ofReal (endSum π L φ h₀ x) ∂(worldLaw P π.U BlockLabel) ≤
      ENNReal.ofReal ((2 * (blockR L : ℝ) + 1) * C₀) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have h := lintegral_sum_pos_le (ν := worldLaw P π.U BlockLabel)
    (Finset.Icc (h₀ - blockR L) (h₀ + blockR L)) hZ hint
  refine h.trans (le_of_eq ?_)
  have hc := card_Icc_blockR L h₀
  have hR : 0 ≤ 2 * (blockR L : ℝ) + 1 := by rw [← hc]; positivity
  rw [← hc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- `K_{h₀}` is almost surely invariant under the merge along the strip `|ξ₁ - h₀| ≤ R + L`. -/
theorem endSum_local (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ)
    (hZ : letI := worldMeasurableSpace π.U BlockLabel; ∀ i, Measurable (crossingCost π L φ i))
    (hloc : letI := worldMeasurableSpace π.U BlockLabel; ∀ i : ℤ,
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
        crossingCost π L φ i (mergeWorld (endStrip g n (i : ℝ) (L : ℝ)) x y) = crossingCost π L φ i
          x) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      endSum π L φ h₀ (mergeWorld (endStrip g n (h₀ : ℝ) ((blockR L : ℝ) + L)) x y) = endSum π L φ
        h₀ x := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have h1 : ∀ i ∈ Finset.Icc (h₀ - blockR L) (h₀ + blockR L),
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
        crossingCost π L φ i (mergeWorld (endStrip g n (h₀ : ℝ) ((blockR L : ℝ) + L)) x y) =
          crossingCost π L φ i x := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi1 : (h₀ : ℝ) - (blockR L : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    have hi2 : (i : ℝ) ≤ (h₀ : ℝ) + (blockR L : ℝ) := by exact_mod_cast hi.2
    have hab : |(i : ℝ) - (h₀ : ℝ)| ≤ (blockR L : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
    exact local_mono P F hPF π.U (endStrip_subset (by linarith)) (hZ i) (hloc i)
  have h2 := (Filter.eventually_all_finset (Finset.Icc (h₀ - blockR L) (h₀ + blockR L))
    (l := MeasureTheory.ae (worldLaw P π.U BlockLabel))).2
    (fun i hi => (h1 i hi))
  filter_upwards [h2] with x hx
  have h3 := (Filter.eventually_all_finset (Finset.Icc (h₀ - blockR L) (h₀ + blockR L))
    (l := MeasureTheory.ae (worldLaw P π.U BlockLabel))).2 hx
  filter_upwards [h3] with y hy
  exact Finset.sum_congr rfl fun i hi => by rw [hy i hi]

/-- The strips of `K_{m b}` and `K_{m b + a₁}` are disjoint (`a₁ = 12 L > 2 (R + L) = 10 L`). -/
theorem disjoint_endStrip_blocks (g : RoadGeometry f) (n : ℕ+) {L : ℕ} (hL : 0 < L) (m : ℤ) :
    Disjoint (endStrip g n ((m * blockLength L : ℤ) : ℝ) ((blockR L : ℝ) + L))
      (endStrip g n ((m * blockLength L + blockShift L : ℤ) : ℝ) ((blockR L : ℝ) + L)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 : ((m * blockLength L + blockShift L : ℤ) : ℝ) = ((m * blockLength L : ℤ) : ℝ) + 12 * (L
    : ℝ) := by
    simp [blockShift]
  have e2 : (blockR L : ℝ) = 4 * (L : ℝ) := by simp [blockR]
  rw [e1, e2]
  exact disjoint_endStrip (by linarith)

/-- The assembly of `endTail` at fixed data: measurability and independence of the two candidate
sums, and the two tail
bounds for the selected sum. -/
theorem endTail_main (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) {L : ℕ} (hL : 0 < L) (φ : ℝ) (m : ℤ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hZ : letI := worldMeasurableSpace π.U BlockLabel; ∀ i, Measurable (crossingCost π L φ i))
    (hint : letI := worldMeasurableSpace π.U BlockLabel; ∀ i,
      ∫⁻ x, ENNReal.ofReal |crossingCost π L φ i x| ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal
      C₀)
    (hloc : letI := worldMeasurableSpace π.U BlockLabel; ∀ i : ℤ,
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
        crossingCost π L φ i (mergeWorld (endStrip g n (i : ℝ) (L : ℝ)) x y) = crossingCost π L φ i
        x) :
    letI := worldMeasurableSpace π.U BlockLabel
    (Measurable (endSum π L φ (m * blockLength L)) ∧
      Measurable (endSum π L φ (m * blockLength L + blockShift L)) ∧
      IndepFun (endSum π L φ (m * blockLength L)) (endSum π L φ (m * blockLength L + blockShift L))
        (worldLaw P π.U BlockLabel)) ∧
    (∀ x : ℝ, 0 < x →
      worldLaw P π.U BlockLabel {y | x < endSum π L φ (selectedEnd π L φ m y) y} ≤
        ENNReal.ofReal (min 1 (((2 * (blockR L : ℝ) + 1) * C₀) ^ 2 / x ^ 2))) ∧
    (∀ M : ℝ, 0 < M →
      ∫⁻ y, ENNReal.ofReal
          (if M < endSum π L φ (selectedEnd π L φ m y) y then endSum π L φ (selectedEnd π L φ m y) y
            else 0) ∂(worldLaw P π.U BlockLabel) ≤
        ENNReal.ofReal (2 * ((2 * (blockR L : ℝ) + 1) * C₀) ^ 2 / M)) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have hprob := isProbabilityMeasure_worldLaw P π.U BlockLabel
  have hm₀ := measurable_endSum π L φ (m * blockLength L) hZ
  have hm₁ := measurable_endSum π L φ (m * blockLength L + blockShift L) hZ
  have hl₀ := endSum_local F hPF π L φ (m * blockLength L) hZ hloc
  have hl₁ := endSum_local F hPF π L φ (m * blockLength L + blockShift L) hZ hloc
  have hind : IndepFun (endSum π L φ (m * blockLength L)) (endSum π L φ (m * blockLength L +
  blockShift L))
      (worldLaw P π.U BlockLabel) := by
    let I : Bool → Set Plane := fun k =>
      cond k (endStrip g n ((m * blockLength L + blockShift L : ℤ) : ℝ) ((blockR L : ℝ) + L))
        (endStrip g n ((m * blockLength L : ℤ) : ℝ) ((blockR L : ℝ) + L))
    have hI : Pairwise fun k k' => Disjoint (I k) (I k') := by
      have hd := disjoint_endStrip_blocks g n hL m
      intro k k' hkk'
      cases k <;> cases k'
      · exact absurd rfl hkk'
      · exact hd
      · exact hd.symm
      · exact absurd rfl hkk'
    let G : (k : Bool) → World π.U BlockLabel → ℝ := fun k =>
      cond k (endSum π L φ (m * blockLength L + blockShift L)) (endSum π L φ (m * blockLength L))
    have hind := worldLaw_indep_disjoint P F hPF π.U (Λ := BlockLabel) I hI (β := fun _ => ℝ) G
      (fun k => by cases k <;> assumption) (fun k => by cases k <;> assumption)
    exact hind.indepFun (show (false : Bool) ≠ true by decide)
  have hC : 0 ≤ (2 * (blockR L : ℝ) + 1) * C₀ := by
    have : 0 ≤ 2 * (blockR L : ℝ) + 1 := by unfold blockR; positivity
    positivity
  have hb₀ := lintegral_endSum_le π L φ (m * blockLength L) hZ hint
  have hb₁ := lintegral_endSum_le π L φ (m * blockLength L + blockShift L) hZ hint
  have htail := tail_main (μ := worldLaw P π.U BlockLabel) hm₀ hm₁
    (endSum_nonneg π L φ _) (endSum_nonneg π L φ _) hind hC hb₀ hb₁
  simp only [endSum_selectedEnd]
  exact ⟨⟨hm₀, hm₁, hind⟩, htail⟩

end AhlbergHoffman.Strict.Improvement.EndTailAux
