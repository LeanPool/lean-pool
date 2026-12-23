/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Order.Filter.AtTopBot.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Continuity of truncation in the Sobolev graph

For `k > 0`, the truncation `w ↦ T_k w`, with `T_k w` the graph element chosen from
`exists_truncation`, is continuous on `W^{1,r}(Ω)` in the full graph norm, also for `r = 1`
`continuous_truncW`.

The proof is sequential. Given `w_j → w`, every subsequence has a further subsequence along which
values and gradients converge a.e. under common `Lʳ` majorants `H₁`, `H₂`
(`exists_dominated_subsubsequence`, applied twice). Along it:

* the values `T_k(w_j)` converge a.e. to `T_k(w)` (continuity of `T_k`) and are bounded by `H₁`
  (`|T_k t| ≤ |t|`);
* the gradients `1_{|w_j| < k} ∇w_j` converge a.e. to `1_{|w| < k} ∇w` (`T5_tendsto_ite`): off
  the level set `{|w| = k}` the indicators are eventually constant, and on it `∇w = 0` a.e.
  (`grad_zero_on_null_preimage` with `Z = {-k, k}`), so both sides tend to `0`; they are bounded
  by `H₂`.

Dominated convergence in `Lʳ` (`tendsto_Lp_of_dominated`) gives convergence of both components,
hence in the graph (`tendsto_of_sobolev_components`), and the subsequence criterion
`Filter.tendsto_of_subseq_tendsto` concludes.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section T5Helpers

variable {n : ℕ}

/-- Pointwise convergence of `1_{|a_m| < k} g_m`, provided `g = 0` when `|a| = k`. -/
theorem T5_tendsto_ite {E : Type*} [NormedAddCommGroup E] (k : ℝ) {a : ℕ → ℝ} {a₀ : ℝ}
    {g : ℕ → E} {g₀ : E} (ha : Tendsto a atTop (𝓝 a₀)) (hg : Tendsto g atTop (𝓝 g₀))
    (h0 : |a₀| = k → g₀ = 0) :
    Tendsto (fun m => if |a m| < k then g m else 0) atTop
      (𝓝 (if |a₀| < k then g₀ else 0)) := by
  have habs : Tendsto (fun m => |a m|) atTop (𝓝 |a₀|) := (continuous_abs.tendsto a₀).comp ha
  rcases lt_trichotomy |a₀| k with h | h | h
  · simp only [h, ↓reduceIte]
    refine hg.congr' ?_
    filter_upwards [habs.eventually (gt_mem_nhds h)] with m hm
    simp only [hm, ↓reduceIte]
  · have hg₀ := h0 h
    subst hg₀
    rw [ite_self]
    refine squeeze_zero_norm (a := fun m => ‖g m‖) (fun m => ?_) ?_
    · split_ifs <;> simp
    · have h' := (continuous_norm.tendsto (0 : E)).comp hg
      rw [norm_zero] at h'
      exact h'
  · simp only [not_lt.2 h.le, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [habs.eventually (lt_mem_nhds h)] with m hm
    simp only [not_lt.2 hm.le, ↓reduceIte]

/-- Sequential continuity of any choice of the truncation `T_k`: every subsequence has a further
subsequence along which values and gradients converge a.e. under `Lʳ` majorants. -/
theorem T5_tendsto_trunc {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (k : ℝ) (hk : 0 < k) {T : SobolevSpace Ω r → SobolevSpace Ω r}
    (hT : ∀ w, IsTruncationOf k hk w (T w)) {w : ℕ → SobolevSpace Ω r} {w₀ : SobolevSpace Ω r}
    (hw : Tendsto w atTop (𝓝 w₀)) : Tendsto (fun j => T (w j)) atTop (𝓝 (T w₀)) := by
  have hr : 1 ≤ r := Fact.out
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  have hw' : Tendsto (fun j => w (ns j)) atTop (𝓝 w₀) := hw.comp hns
  obtain ⟨τ₁, H₁, hτ₁, hae₁, -⟩ := exists_dominated_subsubsequence
    (fun j => (w (ns j)).value) w₀.value ((continuous_sobolev_value.tendsto w₀).comp hw') id
    strictMono_id
  obtain ⟨τ₂, H₂, hτ₂, hae₂, -⟩ := exists_dominated_subsubsequence
    (fun j => (w (ns j)).grad) w₀.grad ((continuous_sobolev_grad.tendsto w₀).comp hw') τ₁ hτ₁
  have hZ : volume ({-k, k} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hnull := grad_zero_on_null_preimage hr (memSobolevLoc_of_sobolevSpace hr w₀) hZ
  have hTm : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ m,
      (T (w (ns (τ₁ (τ₂ m))))).value x = trunc k hk ((w (ns (τ₁ (τ₂ m)))).value x) ∧
      (T (w (ns (τ₁ (τ₂ m))))).grad x =
        if |(w (ns (τ₁ (τ₂ m)))).value x| < k then (w (ns (τ₁ (τ₂ m)))).grad x else 0 :=
    ae_all_iff.2 fun m => (hT _).1.and (hT _).2
  refine ⟨fun m => τ₁ (τ₂ m), tendsto_of_sobolev_components ?_ ?_⟩
  · refine tendsto_Lp_of_dominated _ _ H₁ ?_ ?_
    · filter_upwards [hae₁, (hT w₀).1, hTm] with x h₁ h₀ hm
      refine ⟨fun m => ?_, ?_⟩
      · rw [(hm m).1, Real.norm_eq_abs]
        exact (abs_trunc_le k hk _).trans (by simpa [Real.norm_eq_abs] using h₁.2.2.1 (τ₂ m))
      · rw [h₀, Real.norm_eq_abs]
        exact (abs_trunc_le k hk _).trans (by simpa [Real.norm_eq_abs] using h₁.2.1)
    · filter_upwards [hae₁, (hT w₀).1, hTm] with x h₁ h₀ hm
      rw [h₀]
      exact (((continuous_trunc k hk).tendsto _).comp
        (h₁.2.2.2.comp hτ₂.tendsto_atTop)).congr fun m => ((hm m).1).symm
  · refine tendsto_Lp_of_dominated _ _ H₂ ?_ ?_
    · filter_upwards [hae₂, (hT w₀).2, hTm] with x h₂ h₀ hm
      refine ⟨fun m => ?_, ?_⟩
      · rw [(hm m).2]
        split_ifs
        · exact h₂.2.2.1 m
        · simpa using h₂.1
      · rw [h₀]
        split_ifs
        · exact h₂.2.1
        · simpa using h₂.1
    · filter_upwards [hae₁, hae₂, hnull, (hT w₀).2, hTm] with x h₁ h₂ hz h₀ hm
      rw [h₀]
      refine (T5_tendsto_ite k (h₁.2.2.2.comp hτ₂.tendsto_atTop) h₂.2.2.2 fun habs => ?_).congr
        fun m => ((hm m).2).symm
      have hmem : w₀.value x ∈ ({-k, k} : Set ℝ) := by
        rcases (abs_eq hk.le).1 habs with h | h
        · exact Or.inr h
        · exact Or.inl h
      have h' := hz hmem
      ext i
      simpa using congrFun h' i

end T5Helpers

/-- For each fixed height `k > 0`, truncation `w ↦ T_k w` is continuous in the full graph norm of
`W^{1,r}(Ω)`, including `r = 1`. -/
theorem continuous_truncW {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (k : ℝ) (hk : 0 < k) :
    ∃ T : SobolevSpace Ω r → SobolevSpace Ω r,
      Continuous T ∧ ∀ w, IsTruncationOf k hk w (T w) := by
  refine ⟨fun w => Classical.choose (exists_truncation k hk w).exists, ?_,
    fun w => Classical.choose_spec (exists_truncation k hk w).exists⟩
  rw [continuous_iff_seqContinuous]
  intro w w₀ hw
  exact T5_tendsto_trunc k hk (fun w => Classical.choose_spec (exists_truncation k hk w).exists) hw

end PLaplace

end
