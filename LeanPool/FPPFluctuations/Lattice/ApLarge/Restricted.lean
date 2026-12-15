/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Localized passage times for the chord tests in aperture.tex, line 449. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

/-- Edges with both endpoints in the Euclidean ball around the initial vertex. -/
@[expose] def apertureBallEdges (x : Vertex 1) (R : ℝ) : Set (Edge 1) :=
  corInternalEdges {z | ‖point z - point x‖ ≤ R}

/-- The passage time using only edges in the chord ball. -/
@[expose] noncomputable def apertureBallTime (x : Vertex 1) (R : ℝ)
    (ω : Config 1) (y : Vertex 1) : ℝ≥0∞ :=
  corTimeIn (apertureBallEdges x R) ω x y

private theorem apertureBall_walkIn {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    {R : ℝ} (hR : (γ.length : ℝ) ≤ R) : corWalkIn (apertureBallEdges x R) γ := by
  intro d hd z hz
  change z ∈ s(d.fst, d.snd) at hz
  change ‖point z - point x‖ ≤ R
  apply (norm_point_sub_le_length_of_mem γ ?_).trans hR
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact γ.dart_fst_mem_support_of_mem_darts hd
  · exact γ.dart_snd_mem_support_of_mem_darts hd

theorem apertureBallTime_lt_top {x y : Vertex 1} {R : ℝ}
    (hR : (l1Dist x y : ℝ) ≤ R) (ω : Config 1) :
    apertureBallTime x R ω y < ⊤ := by
  obtain ⟨η, _, hη⟩ := exists_isPath_length_eq_l1Dist x y
  exact (corTimeIn_le_walkCost ω (apertureBall_walkIn η (hη ▸ hR))).trans_lt
    ENNReal.coe_lt_top

theorem passageTime_le_apertureBallTime (x y : Vertex 1) (R : ℝ) (ω : Config 1) :
    (passageTime ω x y : ℝ≥0∞) ≤ apertureBallTime x R ω y :=
  le_iInf₂ fun γ _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)

/-- Restricting to a fixed multiple of the chord scale fails with exponentially small probability.
-/
theorem exists_measure_apertureBallTime_ne_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ B C c : ℝ, 6 ≤ B ∧ 0 < C ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ (x y : Vertex 1) (L : ℝ), 0 ≤ L → (l1Dist x y : ℝ) ≤ 6 * L →
          P {ω | apertureBallTime x (B * L) ω y ≠ (passageTime ω x y : ℝ≥0∞)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * L))) := by
  obtain ⟨a, k, K, ha, hk, hK, hcheap⟩ := measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨A, b, hA, hb, hcost⟩ := measure_walkCost_gt_le F hW.1
  let B := max 6 ((6 * A + 1) / a)
  have hB : 6 ≤ B := le_max_left _ _
  have hab : 6 * A + 1 ≤ a * B := by
    rw [mul_comm a B, ← div_le_iff₀ ha]
    exact le_max_right _ _
  refine ⟨B, A + K, min b k, hB, add_pos hA hK, lt_min hb hk, ?_⟩
  intro P _ hP x y L hL hdist
  obtain ⟨η, hη, hηlen⟩ := exists_isPath_length_eq_l1Dist x y
  let E : Set (Config 1) := {ω | A * η.length + L < (walkCost ω η : ℝ)}
  let D : Set (Config 1) := {ω | ∃ (z : Vertex 1) (γ : (latticeGraph 1).Walk x z),
    γ.IsPath ∧ ⌈L⌉₊ ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  have hsub : {ω | apertureBallTime x (B * L) ω y ≠ (passageTime ω x y : ℝ≥0∞)}
      ≤ᵐ[P] E ∪ D := by
    filter_upwards [CurvatureVariance.ae_exists_isPath_walkCost_eq_passageTime
      (m := 1) le_rfl F hW.2 P hP] with ω hω hne
    obtain ⟨γ, hγ, hcostγ⟩ := hω x y
    by_cases hE : ω ∈ E
    · exact Or.inl hE
    have hlong : B * L < (γ.length : ℝ) := by
      by_contra! hlen
      apply hne
      refine le_antisymm ?_ (passageTime_le_apertureBallTime x y _ ω)
      exact hcostγ ▸ corTimeIn_le_walkCost ω (apertureBall_walkIn γ hlen)
    have hlen : L ≤ (γ.length : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hB hL
      linarith only [hh, hL, hlong]
    have hηD : (walkCost ω η : ℝ) ≤ A * η.length + L := le_of_not_gt hE
    have hγD : (walkCost ω γ : ℝ) ≤ (walkCost ω η : ℝ) :=
      NNReal.coe_le_coe.mpr (hcostγ ▸ passageTime_le_walkCost ω η)
    have hmax : A * η.length + L ≤ a * γ.length := by
      calc
        _ ≤ A * (6 * L) + L := by
          rw [hηlen]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hdist hA.le) _
        _ = (6 * A + 1) * L := by ring
        _ ≤ (a * B) * L := mul_le_mul_of_nonneg_right hab hL
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlong.le ha.le
    exact Or.inr ⟨y, γ, hγ, Nat.ceil_le.mpr hlen, hγD.trans (hηD.trans hmax)⟩
  have hE := hcost P hP η hη.isTrail L hL
  have hD := hcheap P hP x ⌈L⌉₊
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hE hD).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  apply ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      ((mul_le_mul_of_nonneg_right (min_le_left b k) hL).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hb.le)))) hA.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      ((mul_le_mul_of_nonneg_right (min_le_right b k) hL).trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil L) hk.le)))) hK.le

private theorem apertureBallEdges_subset_stripEdgeSet {x : Vertex 1} {R : ℝ} {a b : ℤ}
    (ha : (a : ℝ) < (x.1 : ℝ) - R) (hb : (x.1 : ℝ) + R < (b : ℝ)) :
    apertureBallEdges x R ⊆ stripEdgeSet a b := by
  intro e he
  have hinterior (z : Vertex 1) (hz : z ∈ (e : Sym2 (Vertex 1))) : a < z.1 ∧ z.1 < b := by
    have h : ‖point z - point x‖ ≤ R := he z hz
    have hp : |(z.1 : ℝ) - x.1| ≤ ‖point z - point x‖ := by
      change ‖WithLp.fst (point z - point x)‖ ≤ _
      exact WithLp.norm_fst_le (x := point z - point x)
    obtain ⟨hl, hr⟩ := abs_le.mp (hp.trans h)
    exact ⟨by exact_mod_cast (show (a : ℝ) < z.1 by linarith only [ha, hl]),
      by exact_mod_cast (show (z.1 : ℝ) < b by linarith only [hb, hr])⟩
  refine ⟨fun z hz => ⟨(hinterior z hz).1.le, (hinterior z hz).2.le⟩, ?_⟩
  rintro ⟨c, hc, hface⟩
  have hmem : ∃ z, z ∈ (e : Sym2 (Vertex 1)) :=
    Sym2.inductionOn (e : Sym2 (Vertex 1)) fun z w => ⟨z, Sym2.mem_mk_left z w⟩
  obtain ⟨z, hz⟩ := hmem
  have hh := hinterior z hz
  have heq := hface z hz
  rcases hc with hc | hc
  · exact hh.1.ne ((Set.mem_singleton_iff.mp hc).symm.trans heq.symm)
  · exact hh.2.ne (heq.trans (Set.mem_singleton_iff.mp hc))

/-- The restricted chord times are independent when their enclosing strips have disjoint interiors.
-/
theorem iIndepFun_apertureBallTime (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {ι : Type*}
    (x y : ι → Vertex 1) (R : ℝ) (a b : ι → ℤ)
    (ha : ∀ i, (a i : ℝ) < ((x i).1 : ℝ) - R)
    (hb : ∀ i, ((x i).1 : ℝ) + R < (b i : ℝ))
    (hdisj : Pairwise fun i j => b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i ω => apertureBallTime (x i) R ω (y i)) P := by
  classical
  let extend (i : ι) (w : stripEdgeSet (a i) (b i) → ℝ≥0) : Config 1 :=
    fun e => if he : e ∈ stripEdgeSet (a i) (b i) then w ⟨e, he⟩ else 0
  have hmeas (i : ι) : Measurable (extend i) := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases he : e ∈ stripEdgeSet (a i) (b i)
    · simpa only [extend, dite_eq_left he] using measurable_pi_apply (⟨e, he⟩ : stripEdgeSet (a i)
      (b i))
    · simpa only [extend, dite_eq_right he] using measurable_const (a := (0 : ℝ≥0))
  let f i w := apertureBallTime (x i) R (extend i w) (y i)
  have heq : (fun i ω => apertureBallTime (x i) R ω (y i)) =
      fun i ω => f i (stripRestrict (a i) (b i) ω) := by
    funext i ω
    apply corTimeIn_congr
    intro e he
    have h := apertureBallEdges_subset_stripEdgeSet (ha i) (hb i) he
    simp only [extend, dite_eq_left h, stripRestrict]
  rw [heq]
  exact (iIndepFun_stripRestrict F P hP a b hdisj).comp f
    (fun i => (measurable_corTimeIn _ _ _).comp (hmeas i))

end FPPLattice
