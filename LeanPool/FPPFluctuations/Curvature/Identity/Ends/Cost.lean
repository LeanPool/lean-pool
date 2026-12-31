/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Upper cost tails for one connection inside a layer (pl:3744). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem ends_l1Norm_sub (x y : Vertex 1) :
    (l1Norm (y - x) : ℝ) = |(y.1 : ℝ) - x.1| + |(y.2 0 : ℝ) - x.2 0| := by
  have hh : (l1Norm (y - x) : ℤ) = |y.1 - x.1| + |y.2 0 - x.2 0| := by
    simp only [l1Norm, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Nat.cast_add,
      Int.natCast_natAbs, Fin.sum_univ_one]
  exact_mod_cast hh

private theorem ends_short_walk {L : ℕ} (hL : 2 ≤ L) (i : ℤ) {x y : Vertex 1}
    (hx : i * (L : ℤ) ≤ x.1) (hy : y.1 ≤ (i + 1) * (L : ℤ))
    (hxy : y.1 = x.1 + 1) :
    ∃ π : (latticeGraph 1).Walk x y, IsLayeredWalk L i (i + 1) π ∧ π.IsPath ∧
      π.length ≤ l1Norm (y - x) + 2 := by
  let a := min x.1 ((i + 1) * L - 2)
  have heq : (i + 1) * (L : ℤ) = i * L + L := by ring
  have ha : i * (L : ℤ) ≤ a := by
    dsimp [a]
    exact le_min hx (by omega)
  have hb : a + 2 ≤ (i + 1) * (L : ℤ) := by
    have := min_le_right x.1 ((i + 1) * (L : ℤ) - 2)
    dsimp [a]
    omega
  have hax : a ≤ x.1 := min_le_left _ _
  have hyb : y.1 ≤ a + 2 := by
    dsimp [a]
    rcases le_total x.1 ((i + 1) * (L : ℤ) - 2) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  obtain ⟨p, hp, hpath, hlen⟩ :=
    exists_isStripWalk_isPath_length_le (a := a) (b := a + 2) le_rfl
      (u := x) (v := y) ⟨hax, by omega⟩ ⟨by omega, hyb⟩
  exact ⟨p, (isLayeredWalk_iff_isStripWalk (by omega) i p).mpr
    (fun d hd => stripEdgeSet_mono ha hb (hp d hd)), hpath, hlen⟩

private theorem ends_strip_approx {x y : Vertex 1} (hxy : x.1 + 2 ≤ y.1) (ω : Config 1)
    {d : ℝ} (hd : 0 < d) :
    ∃ π : (latticeGraph 1).Walk x y, IsStripWalk x.1 y.1 π ∧
      (walkCost ω π : ℝ) < (stripTime x.1 y.1 ω x y).toReal + d := by
  have hfin := stripTime_lt_top hxy ω (u := x) (v := y) ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
  have hv : stripTime x.1 y.1 ω x y <
      ENNReal.ofReal ((stripTime x.1 y.1 ω x y).toReal + d) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨lt_add_of_pos_right _ hd, by positivity⟩
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hv
  obtain ⟨hp', hcost⟩ := iInf_lt_iff.mp hp
  refine ⟨p, hp', ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hcost
  exact hcost.1

/-- A uniform two-part tail bound for a one-layer connection with rounded endpoints. -/
theorem ends_measure_no_connection_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {r C c θ : ℝ} (hr : 0 < r)
    (hlower : ∀ s t : ℝ, 0 < s → r ≤ scaleR μ s t)
    (hcompact : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ r⁻¹ ^ 2 * scaleW μ s t ∧
          |lineOffset t h y| ≤ r⁻¹ ^ 2 * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) :
    ∃ M D d : ℝ, 0 < M ∧ 0 < D ∧ 0 < d ∧
      ∀ (L : ℕ), 2 ≤ L → ∀ (i : ℤ) (t h : ℝ), |t| ≤ 5 / 4 → ∀ (x y : Vertex 1),
      i * (L : ℤ) ≤ x.1 → x.1 ≤ y.1 → y.1 ≤ (i + 1) * (L : ℤ) →
      (x.1 = y.1 → x = y) → |lineOffset t h x| ≤ 1 / 2 → |lineOffset t h y| ≤ 1 / 2 →
      ∀ V : ℝ, 1 ≤ V →
        P {ω | ∃ π : (latticeGraph 1).Walk x y, IsLayeredWalk L i (i + 1) π ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ M * V * scaleR μ L t}ᶜ ≤
          ENNReal.ofReal (C * Real.exp (-(c * V ^ θ))) + ENNReal.ofReal (D * Real.exp (-(d * V)))
            := by
  obtain ⟨D, d, hD, hd, hpath⟩ := measure_walkCost_gt_le F hU.exp_moment
  let N := μ.val (pt2 0 1)
  have hN : 0 ≤ N := apply_nonneg _ _
  have hg : 0 ≤ slopeCost μ 0 := apply_nonneg _ _
  let M := 2 + (6 * D + slopeCost μ 0 + 3 * N + 1) / r
  have hM : 2 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M, D, d, by linarith, hD, hd, ?_⟩
  intro L hL i t h ht x y hx hxy hy heq hfx hfy V hV
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hrL := hlower L t hL₀
  have Rpos : 0 < scaleR μ L t := hr.trans_le hrL
  by_cases he : x.1 = y.1
  · have hEq := heq he
    subst y
    have hempty : IsLayeredWalk L i (i + 1) (Walk.nil : (latticeGraph 1).Walk x x) := by
      simp [IsLayeredWalk]
    have hall : {ω | ∃ π : (latticeGraph 1).Walk x x, IsLayeredWalk L i (i + 1) π ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ M * V * scaleR μ L t}ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨.nil, hempty, ?_⟩
      simpa [reducedCost, tangentLine, walkCost] using
        (mul_nonneg (mul_nonneg (by linarith : 0 ≤ M) (zero_le_one.trans hV)) Rpos.le)
    rw [hall, measure_empty]
    positivity
  by_cases hshort : y.1 = x.1 + 1
  · obtain ⟨p, hp, hpPath, hpLen⟩ := ends_short_walk hL i hx hy hshort
    have htime : (y.1 : ℝ) - x.1 = 1 := by exact_mod_cast (show y.1 - x.1 = 1 by omega)
    have hoff : |lineOffset t 0 (y - x)| ≤ 1 := by
      rw [← lineOffset_sub t h]
      linarith only [abs_sub (lineOffset t h y) (lineOffset t h x), hfx, hfy]
    have hheight : |(y.2 0 : ℝ) - x.2 0| ≤ 1 + |t| := by
      have hb : lineOffset t 0 (y - x) = (y.2 0 : ℝ) - x.2 0 - t := by
        simp only [lineOffset, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Int.cast_sub, htime,
          mul_one, sub_zero]
      rw [hb] at hoff
      calc
        _ = |((y.2 0 : ℝ) - x.2 0 - t) + t| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le ..).trans (add_le_add_left hoff _)
    have hlen : (p.length : ℝ) ≤ 6 := by
      have hh : (p.length : ℝ) ≤ (l1Norm (y - x) : ℝ) + 2 := by exact_mod_cast hpLen
      rw [ends_l1Norm_sub, htime, abs_one] at hh
      linarith only [hh, hheight, ht]
    have htangent : -tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤ slopeCost μ 0 + 3 * N := by
      have hg₀ : 0 ≤ slopeCost μ t := apply_nonneg _ _
      have hh := mul_le_mul (powTree_abs_deriv_le μ t) hoff (abs_nonneg _) hN
      rw [mul_one] at hh
      change _ ≤ N at hh
      simp only [lineOffset, sub_zero, Prod.fst_sub, Int.cast_sub, htime, mul_one] at hh
      have hterm := neg_abs_le (deriv (slopeCost μ) t * lineOffset t 0 (y - x))
      rw [abs_mul] at hterm
      simp only [tangentLine, Prod.fst_sub, Int.cast_sub, htime, mul_one]
      simp only [lineOffset, sub_zero, Prod.fst_sub, Int.cast_sub, htime, mul_one] at hterm
      linarith only [hterm, hh, hg₀, hg, hN]
    have hbound : D * p.length + V + (slopeCost μ 0 + 3 * N) ≤ M * V * scaleR μ L t := by
      have hbase : 6 * D + slopeCost μ 0 + 3 * N + 1 ≤ M * scaleR μ L t := by
        have hh := mul_le_mul_of_nonneg_left hrL (show 0 ≤ M by linarith)
        have he' : M * r = 2 * r + (6 * D + slopeCost μ 0 + 3 * N + 1) := by
          dsimp [M]
          rw [add_mul, div_mul_cancel₀ _ hr.ne']
        linarith only [hh, he', hr]
      nlinarith only [mul_le_mul_of_nonneg_left hlen hD.le,
        mul_le_mul_of_nonneg_right hbase (show 0 ≤ V by linarith),
        mul_nonneg (show 0 ≤ 6 * D + slopeCost μ 0 + 3 * N by positivity) (sub_nonneg.mpr hV)]
    apply le_trans (measure_mono (t := {ω | D * p.length + V < (walkCost ω p : ℝ)}) ?_)
    · exact (hpath P hP p hpPath.isTrail V (by linarith)).trans
        ((ENNReal.ofReal_le_ofReal (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) p.length])).trans
          (le_add_of_nonneg_left bot_le))
    · intro ω hω
      by_contra hbad
      have hgood : (walkCost ω p : ℝ) ≤ D * p.length + V := le_of_not_gt hbad
      exact hω ⟨p, hp, by unfold reducedCost; linarith only [hbound, htangent, hgood]⟩
  · let s := (y.1 - x.1).toNat
    have hsZ : (s : ℤ) = y.1 - x.1 := Int.toNat_of_nonneg (by omega)
    have hs : 2 ≤ s := by omega
    have hs₀ : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hsL : (s : ℝ) ≤ L := by
      have hh : (s : ℤ) ≤ L := by
        rw [hsZ]
        rw [add_mul, one_mul] at hy
        omega
      exact_mod_cast hh
    have hW : 1 ≤ r⁻¹ ^ 2 * scaleW μ s t := by
      unfold scaleW
      rw [← mul_pow]
      have hh : 1 ≤ r⁻¹ * scaleR μ s t := by
        rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hr, one_mul]
        exact hlower s t hs₀
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hh 2
    have htail := hcompact t ht s hs x.1 h V hV
    refine (measure_mono ?_).trans (htail.trans (le_add_of_nonneg_right bot_le))
    intro ω hω
    by_contra hbad
    have hsum :
        |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
          |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|
          ≤ V * scaleR μ s t :=
      le_of_not_gt fun hh => hbad ⟨x, y, rfl, by omega, by linarith, by linarith, hh⟩
    have hdiff : (stripTime x.1 y.1 ω x y).toReal -
        tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤ V * scaleR μ s t := by
      exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hsum)
    obtain ⟨p, hp, hpCost⟩ := ends_strip_approx (show x.1 + 2 ≤ y.1 by omega) ω
      (show 0 < scaleR μ s t from (Provider.scaleR_spec μ hs₀ t).1)
    refine hω ⟨p, (isLayeredWalk_iff_isStripWalk (by omega) i p).mpr
      (fun a ha => stripEdgeSet_mono hx hy (hp a ha)), ?_⟩
    have hscale := scaleR_mono μ hs₀ hsL t
    have hbudget : (V + 1) * scaleR μ s t ≤ M * V * scaleR μ L t := by
      have hprod := mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ V by linarith)
      exact (mul_le_mul_of_nonneg_left hscale (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith only [hV, hprod]) Rpos.le)
    unfold reducedCost
    linarith only [hpCost, hdiff, hbudget]

end FPPCurvature
