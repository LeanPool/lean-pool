/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.LatticeCocycleShellShape
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Analysis.PrefixMaximum
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Combinatorics.TriangleShellMaximum

/-! Recovering cocycle shape for a lattice action. -/
@[expose] public section
open MeasureTheory Filter LPPDifferentiability
open scoped BigOperators ENNReal NNReal Topology
namespace LPP.Busemann

/-- A nonnegative endpoint of length `n` belongs to its lattice triangle. -/
theorem natural_point_mem_lattice_triangle {d : ℕ × ℕ} {n : ℕ} (hlen : d.1 + d.2 = n) :
    ((d.1 : ℤ), (d.2 : ℤ)) ∈ (insert 0
      (((Finset.Icc (0 : ℤ) (n : ℤ)).product
        (Finset.Icc (0 : ℤ) (n : ℤ))).filter (fun v => v.1 + v.2 ≤ (n : ℤ)))) := by
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · change (d.1 : ℤ) + (d.2 : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlen.le

/-- A uniform centered estimate on finite sets gives the normalized limit along any contained
sequence with the specified linear drift. -/
theorem tendsto_normalized_along_finite_sets
    (Δ : ℕ → Finset Lattice) (e : ℕ → Lattice) (he : ∀ n, e n ∈ Δ n)
    (F center : Lattice → ℝ) (drift : ℝ)
    (hcenter : ∀ n, center (e n) = drift * (n : ℝ))
    (h : Tendsto (fun n => (Δ n).sup' ⟨e n, he n⟩ (fun z => |F z - center z|) / (n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => F (e n) / (n : ℝ)) atTop (𝓝 drift) := by
  have hResidual : Tendsto (fun n : ℕ => F (e n) / (n : ℝ) - drift) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
    refine ⟨max 1 N, ?_⟩
    intro n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpoint := Finset.le_sup' (fun z => |F z - center z|) (he n)
    rw [hcenter] at hpoint
    have hdiv : F (e n) / (n : ℝ) - drift =
        (F (e n) - drift * (n : ℝ)) / (n : ℝ) := by
      field_simp [hnR.ne']
    rw [Real.dist_eq, sub_zero, hdiv, abs_div, abs_of_pos hnR]
    exact (div_le_div_of_nonneg_right hpoint hnR.le).trans_lt
      (hN n ((le_max_right 1 N).trans hn))
  simpa only [sub_add_cancel, zero_add] using hResidual.add (tendsto_const_nhds (x := drift))

/-- The shell estimate gives sublinear centered fluctuations uniformly on the origin triangle. This
is the extension of JR arXiv:1810.03580v3, Appendix B, Theorem B.3. -/
theorem ae_uniform_recovering_cocycle_triangle_shape_of_action
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : ∃ p : ℝ, 2 < p ∧ (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω) (weights : Ω → Environment) (hWeightsMeas : Measurable weights)
    (hMarginal : P.map weights = environmentLaw μ)
    (hzero : ∀ ω, T 0 ω = ω) (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hShift : ∀ z, MeasurePreserving (T z) P P)
    (B : Lattice → Lattice → Ω → ℝ) (hB : isShiftCovariantCocycle P T B)
    (hInt : ∀ x y, Integrable (B x y) P) (hRec : recoversWeightMapAE P weights B) :
    let mΩ0 : MeasurableSpace Ω := inferInstance
    let I : MeasurableSpace Ω := @latticeInvariantSigma Ω mΩ0 T
    letI : MeasurableSpace Ω := mΩ0
    let u : Fin 2 → Ω → ℝ := fun i => P[B 0 (finiteEdgeStep i) | I]
    let Δ : ℕ → Finset Lattice := fun n => insert 0
      (((Finset.Icc (0 : ℤ) (n : ℤ)).product (Finset.Icc (0 : ℤ) (n : ℤ))).filter
        (fun x => x.1 + x.2 ≤ (n : ℤ)))
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Δ n).sup' (by dsimp [Δ]; exact Finset.insert_nonempty _ _)
        (fun x => |B 0 x ω - (u 0 ω * (x.1 : ℝ) + u 1 ω * (x.2 : ℝ))|) / (n : ℝ))
      atTop (𝓝 0) := by
  classical
  let mΩ0 : MeasurableSpace Ω := inferInstance
  let I : MeasurableSpace Ω := @latticeInvariantSigma Ω mΩ0 T
  let : MeasurableSpace Ω := mΩ0
  let u : Fin 2 → Ω → ℝ := fun i => P[B 0 (finiteEdgeStep i) | I]
  let Δ : ℕ → Finset Lattice := fun n => insert 0
    (((Finset.Icc (0 : ℤ) (n : ℤ)).product
      (Finset.Icc (0 : ℤ) (n : ℤ))).filter
        (fun x => x.1 + x.2 ≤ (n : ℤ)))
  let S : ℕ → Finset Lattice := fun n => insert ((n : ℤ), 0)
    (((Finset.Icc (0 : ℤ) (n : ℤ)).product
      (Finset.Icc (0 : ℤ) (n : ℤ))).filter
        (fun x => x.1 + x.2 = (n : ℤ)))
  let f : Ω → Lattice → ℝ := fun s x =>
    |B 0 x s - (u 0 s * (x.1 : ℝ) + u 1 s * (x.2 : ℝ))|
  change ∀ᵐ s ∂P, Tendsto (fun n : ℕ =>
    (Δ n).sup' (by dsimp [Δ]; exact Finset.insert_nonempty _ _) (f s) /
      (n : ℝ)) atTop (𝓝 0)
  filter_upwards
    [ae_uniform_recovering_cocycle_shell_shape_of_action μ hmoment P T weights hWeightsMeas
      hMarginal hzero hadd hShift B hB hInt hRec]
    with s hs
  change Tendsto (fun n : ℕ =>
    (S n).sup' (by dsimp [S]; exact Finset.insert_nonempty _ _) (f s) /
      (n : ℝ)) atTop (𝓝 0) at hs
  have hPrefix := ProbabilityBasics.tendsto_prefix_max_div_atTop_zero
    (fun n : ℕ => (S n).sup' (by dsimp [S]; exact Finset.insert_nonempty _ _) (f s)) hs
  have hTriangle (n : ℕ) :
      (Δ n).sup' (by dsimp [Δ]; exact Finset.insert_nonempty _ _) (f s) =
        (Finset.range (n + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
          (fun r => (S r).sup' (by dsimp [S]; exact Finset.insert_nonempty _ _) (f s)) := by
    exact ProbabilityBasics.sup_triangle_eq_sup_shell_prefix (f s) n
  refine hPrefix.congr' (Filter.Eventually.of_forall fun n => ?_)
  rw [← hTriangle n]

end LPP.Busemann
