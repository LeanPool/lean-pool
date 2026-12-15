/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Values
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Tails
import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Laws
import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Measurable
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Tactic.NormNum

/-!
Joint soft-minimum convergence in the proof of the zero-projection lemma
(`intrinsic.tex`, lines 431–438), conditional on the free-cell estimate.

The extended-value topology lets the proof use compactness of bounded sublevels
even when the limiting epigraph has no finite triple.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

/-- The signed soft samples converge jointly by controlling escape of bounded-cost
points with the uniform deficit estimate. -/
theorem int_zero_soft_samples_converge_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_cell_deficit : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
        ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
        scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
          let p := symmSecant μ t (w / n)
          P {ω | ∃ x y : Vertex 1,
            x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
            intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
            intFreeCost μ t p q hq ω x y <
              c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
            ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L))
    (γ : ℝ) (hγ : |γ| ≤ 1)
    (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (M ξ : ℝ) (hM : 10 ≤ M) (hξ : 0 < ξ) (_hξ' : ξ ≤ 1 / 6)
    (hnpos : ∀ j, 0 < n j)
    (hcutoff : Tendsto (fun j =>
      (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
      atTop atTop)
    (I J Y : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J) (hY : IsCompact Y)
    (hneI : I.Nonempty) (hneJ : J.Nonempty) (hneY : Y.Nonempty) :
    ∃ (V : ProbabilityMeasure (EReal × EReal)) (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal)),
      (V : Measure (EReal × EReal)) = (L : Measure intEpiSpace).map
        (fun E => (intZeroSoftValue E I Y hneI hneY γ M, intZeroSoftValue E J Y hneJ hneY γ M)) ∧
      (∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (fun ω =>
        (intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M true I Y hneI hneY (hq j) ω,
         intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M false J Y hneJ hneY (hq j) ω))) ∧
      Tendsto Vdisc atTop (𝓝 V) := by
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let m (j : ℕ) : ℕ+ := ⟨n j, hnpos j⟩
  let E (j : ℕ) := intNaturalEpi μ (n j) (t j) (hq j) (n j)
  have hE (j : ℕ) : Measurable (E j) :=
    int_measurable_gridEpi μ (t j) _ _ _ (hq j) (sq_pos_of_pos (hq j)) 0 (n j)
  let R (j : ℕ) := (intNomeetCutoff (m j) ξ : ℝ) / q j ^ 2
  let e (j : ℕ) (x : ℝ) := intNomeetPerturbation (m j) * q j * x
  let f (j : ℕ) (x : ℝ) := (-intNomeetPerturbation (m j)) * q j * x
  let U (j : ℕ) (ω : Config 1) :=
    (intZeroSoftSample μ (m j) (t j) γ ξ M true I Y hneI hneY (hq j) ω,
     intZeroSoftSample μ (m j) (t j) γ ξ M false J Y hneJ hneY (hq j) ω)
  have hU (j : ℕ) : Measurable (U j) :=
    (int_zero_softSample_measurable μ (m j) (t j) γ ξ M true I Y hneI hneY (hq j)).prodMk
      (int_zero_softSample_measurable μ (m j) (t j) γ ξ M false J Y hneJ hneY (hq j))
  refine int_zero_soft_joint_of_coercive P E hE L Ldisc hmap hlim I J Y hneI hneJ hneY γ M
    R hcutoff e f
    (int_zero_soft_perturb_small μ n t hn ht hnpos hq K hK hcmp ξ hξ true)
    (int_zero_soft_perturb_small μ n t hn ht hnpos hq K hK hcmp ξ hξ false) U hU ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 2] with j hj ω
    exact Prod.ext (int_zero_softSample_eq_restricted μ (m j) (t j) γ ξ M true I Y hneI hneY
      (hq j) hj ω) (int_zero_softSample_eq_restricted μ (m j) (t j) γ ξ M false J Y hneJ hneY
        (hq j) hj ω)
  · obtain ⟨c, A, b, θ, hc, hA, hb, hθ, n₀, hn₀, hcell⟩ :=
      h_int_cell_deficit F hexp hatom P hP μ hμ K 1 hK one_pos
    have htails := int_zero_soft_height_tail P μ n t hq c A b θ hc hA hb hθ ?_
    · intro η hη
      obtain ⟨B, hB₀, hB⟩ := htails η hη
      obtain ⟨i, hi⟩ := hneI
      obtain ⟨k, hk⟩ := hneJ
      obtain ⟨y, hy⟩ := hneY
      refine ⟨2 * (B + 1) + M * (Metric.diam I + |i| + (Metric.diam Y + |y|)),
        2 * (B + 1) + M * (Metric.diam J + |k| + (Metric.diam Y + |y|)), ?_⟩
      filter_upwards [hB] with j hj
      refine (measure_mono ?_).trans hj
      intro ω hω
      by_contra hheight
      have hlow (p : ℝ × ℝ × ℝ) (hp : intEpiReach (E j ω) p.1 p.2.1 p.2.2) :
          -B - 1 - |p.1| ≤ p.2.2 :=
        le_of_not_gt fun hlt => hheight ⟨p, hp, hlt⟩
      exact hω ⟨int_zero_soft_coercive_of_lower (E j ω) I Y hI hY hi hy γ M B hγ hM hB₀ hlow,
        int_zero_soft_coercive_of_lower (E j ω) J Y hJ hY hk hy γ M B hγ hM hB₀ hlow⟩
    · filter_upwards [hn.eventually_ge_atTop n₀, hcmp] with j hj hcomp i v hv
      let w := q j ^ 2
      have hn₁ : (1 : ℝ) ≤ n j := by exact_mod_cast hn₀.trans hj
      have hqn : q j ≤ envelopeB μ (1 / 10) 1 (n j) (t j) := by
        simpa only [q, scaleRA_one] using
          scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) one_pos hn₁ (t j)
      have hqK := hqn.trans (le_mul_of_one_le_left
        ((hq j).le.trans hqn) hK)
      have hroot := (scaleR_spec μ (zero_lt_one.trans_le hn₁) (t j)).2
      refine (measure_mono ?_).trans (hcell (t j) (ht j) (n j) hj (q j) w (hq j)
        (sq_pos_of_pos (hq j)) le_rfl hqK hcomp hroot 0 i v hv)
      rintro ω ⟨u, k, hu, hcost⟩
      exact ⟨vtx 0 u, vtx (n j) k, rfl, by simp only [vtx, sub_zero, Int.natCast_nonneg],
        by simp only [vtx, Int.cast_zero, sub_zero, one_mul, Int.cast_natCast, le_refl], hu, hcost⟩

end FPPLattice
