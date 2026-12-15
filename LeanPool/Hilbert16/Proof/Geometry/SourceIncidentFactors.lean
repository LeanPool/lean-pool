/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Distinct active factors on consecutive source edges

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 185–193.
DAG node: `G11_SourceIncidentFactors`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set
open scoped Topology

/-- Consecutive positively oriented edges use different factors at their common corner.

Source: §2.1, Lemma `lem:geom` (3)–(4), lines 185–193. If the factors agreed,
the other vanishing factor of the transverse corner chart would have a nonzero
directional derivative along their common positive tangent. Its value is negative
on both edge interiors and zero at the corner. The incoming derivative is therefore
nonnegative and the outgoing derivative nonpositive. Positive tangent speeds force
the common directional derivative to be zero, contradicting transversality.
This argument uses only the supplied geometry, with no labeling or dynamical input.
-/
theorem Geometry.incident_active_ne {s : ℕ} (g : Geometry s)
    (e k : Fin (size s)) (hek : next e = k) : g.active e ≠ g.active k := by
  intro heq
  let p := g.vertex k
  let i := g.active k
  have he : g.edge e 1 = p := by rw [g.edge_finish, hek]
  have hk : g.edge k 0 = p := g.edge_start k
  have hi : factor s i p = 0 := by
    simpa only [g.edge_start] using g.edge_factor_zero k 0 (by constructor <;> norm_num)
  obtain ⟨c⟩ := g.corner_chart k
  have hic : i = c.first ∨ i = c.second := by
    by_contra! h
    exact (ne_of_lt (c.other_negative i h.1 h.2)) hi
  obtain ⟨j, hji, hj, htrans⟩ : ∃ j : Fin 3, j ≠ i ∧ factor s j p = 0 ∧
      (gradient s i p).1 * (gradient s j p).2 -
        (gradient s i p).2 * (gradient s j p).1 ≠ 0 := by
    rcases hic with h | h
    · refine ⟨c.second, ?_, c.second_zero, ?_⟩
      · simpa only [h] using c.distinct.symm
      · simpa only [h] using c.transverse
    · refine ⟨c.first, ?_, c.first_zero, ?_⟩
      · simpa only [h] using c.distinct
      · rw [h]
        intro hz
        apply c.transverse
        nlinarith
  have hdiff : Differentiable ℝ (factor s j) := by
    have hd := ChebyshevData.factor_derivatives s
    fin_cases j
    · exact hd.1.differentiable (by simp)
    · exact hd.2.1.differentiable (by simp)
    · exact hd.2.2.1.differentiable (by simp)
  have hin : 0 ≤ fderiv ℝ (factor s j) p (deriv (g.edge e) 1) := by
    have hd := hdiff.differentiableAt.hasFDerivAt.comp_hasDerivAt
      1 ((g.edge_smooth e 1 (by constructor <;> norm_num)).differentiableAt
        (by simp)).hasDerivAt
    have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    rw [he] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [slope_def_field]
    apply div_nonneg_of_nonpos
    · have hneg := g.edge_other_negative e t ht j (by simpa only [heq] using hji)
      change factor s j (g.edge e t) - factor s j (g.edge e 1) ≤ 0
      simp only [he, hj, sub_zero]
      exact hneg.le
    · linarith [ht.2]
  have hout : fderiv ℝ (factor s j) p (deriv (g.edge k) 0) ≤ 0 := by
    have hd := hdiff.differentiableAt.hasFDerivAt.comp_hasDerivAt
      0 ((g.edge_smooth k 0 (by constructor <;> norm_num)).differentiableAt
        (by simp)).hasDerivAt
    have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    rw [hk] at hlim
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [slope_def_field]
    apply div_nonpos_of_nonpos_of_nonneg
    · have hneg := g.edge_other_negative k t ht j hji
      change factor s j (g.edge k t) - factor s j (g.edge k 0) ≤ 0
      simp only [hk, hj, sub_zero]
      exact hneg.le
    · linarith [ht.1]
  obtain ⟨a, ha, hta⟩ := g.edge_oriented e 1 (by constructor <;> norm_num)
  obtain ⟨b, hb, htb⟩ := g.edge_oriented k 0 (by constructor <;> norm_num)
  have hcoord (L : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
      L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    rw [hxy, map_add, map_smul, map_smul]
    rfl
  rw [hta, he, heq, map_smul, ChebyshevData.J, hcoord] at hin
  rw [htb, hk, map_smul, ChebyshevData.J, hcoord] at hout
  change 0 ≤ a * (-(gradient s i p).2 * (gradient s j p).1 +
    (gradient s i p).1 * (gradient s j p).2) at hin
  change b * (-(gradient s i p).2 * (gradient s j p).1 +
    (gradient s i p).1 * (gradient s j p).2) ≤ 0 at hout
  apply htrans
  have hnonneg := (mul_nonneg_iff_of_pos_left ha).mp hin
  have hnonpos : -(gradient s i p).2 * (gradient s j p).1 +
      (gradient s i p).1 * (gradient s j p).2 ≤ 0 := by nlinarith
  linarith

end Hilbert16.ChebyshevGeometry
