/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspaceIsClosed
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Products of bounded zero-trace and bounded Sobolev functions

On an arbitrary open `Ω` and for `1 ≤ r < ∞`: if `u ∈ W^{1,r}_0(Ω)` and `v ∈ W^{1,r}(Ω)` are both
essentially bounded, then the graph element `(u v, u Dv + v Du)` lies in `W^{1,r}_0(Ω)`
`mul_memW10_of_bounded`.

* Approximants. `u` is a limit of elements `φ_j` of the span of the test classes. The value of
  each span element vanishes a.e. off a compact subset of `Ω` (`P6_span_vanish`, by induction on
  the span from the `tsupport` of each test).
* Truncation. Fix `k > ‖u‖_∞` and a continuous truncation `T` (`continuous_truncW`). Then
  `T u = u` (uniqueness in `exists_truncation`), so `w_j = T φ_j → u` in the graph, and
  `|w_j| ≤ k` a.e. `abs_trunc_le_height`; `T_k 0 = 0`, so `w_j` still vanishes off the compact set.
* Products. `bounded_mul_jet` gives the global jets of `w_j v` and `u v`; they are bundled as graph
  elements (`P6_exists_mulOf`). The products `w_j v` vanish off compact subsets of `Ω`, hence lie
  in `W^{1,r}_0(Ω)` (`mem_zeroTraceSubspace_of_isCompact`).
* Limit. Along a sub-subsequence (`exists_dominated_subsubsequence`, applied to values and
  gradients) the values and gradients of `w_j` converge a.e. under `Lʳ` majorants `H₁`, `H₂`.
  The product values are dominated by `‖v‖_∞ H₁` and the product gradients
  `w_j Dv + v Dw_j` by `k |Dv| + ‖v‖_∞ H₂`, so dominated convergence in `Lʳ`
  (`tendsto_Lp_of_dominated`) gives convergence in the graph; `W^{1,r}_0(Ω)` is closed.
-/

public section

open MeasureTheory

namespace PLaplace

section P6Helpers

open Filter Topology

variable {n : ℕ}

/-- `T_k 0 = 0`. -/
theorem P6_trunc_zero (k : ℝ) (hk : 0 < k) : trunc k hk 0 = 0 := by
  unfold trunc
  rw [min_eq_left hk.le, max_eq_right (by linarith)]

/-- `T_k t = t` when `|t| < k`. -/
theorem P6_trunc_of_abs_lt (k : ℝ) (hk : 0 < k) {t : ℝ} (ht : |t| < k) : trunc k hk t = t := by
  unfold trunc
  rw [abs_lt] at ht
  rw [min_eq_left ht.2.le, max_eq_right ht.1.le]

/-- A graph element is a global Sobolev jet. -/
theorem P6_memSobolev {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (hr : 1 ≤ r) (w : SobolevSpace Ω r) :
    MemSobolev Ω r hr (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) :=
  ⟨Lp.memLp _, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp w.grad, w.2⟩

/-- Two bounded graph elements `a`, `b` have a product graph element `a b` with gradient
`a Db + b Da`. -/
theorem P6_exists_mulOf {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (a b : SobolevSpace Ω r)
    (ha : MemLp (⇑a.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hb : MemLp (⇑b.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ z : SobolevSpace Ω r, IsMulOf (⇑a.value) (fun x => WithLp.ofLp (a.grad x)) b z := by
  have hr : 1 ≤ r := Fact.out
  obtain ⟨hj, -⟩ := bounded_mul_jet hr (P6_memSobolev hr a) (P6_memSobolev hr b) ha hb
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev hr hj
  exact ⟨z, hzv, hzg⟩

/-- The gradient of a product graph element, as an identity in `EuclideanSpace`. -/
theorem P6_grad_eq {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {a b z : SobolevSpace Ω r}
    (h : IsMulOf (⇑a.value) (fun x => WithLp.ofLp (a.grad x)) b z) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      z.grad x = a.value x • b.grad x + b.value x • a.grad x := by
  filter_upwards [h.2] with x hx
  apply WithLp.ofLp_injective
  rw [hx]
  rfl

/-- Every element of the span of a set of graph elements whose values vanish a.e. off compact
subsets of `Ω` has the same property. -/
theorem P6_span_vanish {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {S : Set (SobolevSpace Ω r)}
    (hS : ∀ w ∈ S, ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Ω : Set (Fin n → ℝ)) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ K → w.value x = 0)
    {w : SobolevSpace Ω r} (hw : w ∈ Submodule.span ℝ S) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Ω : Set (Fin n → ℝ)) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ K → w.value x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => exact hS w hw
  | zero =>
    refine ⟨∅, isCompact_empty, Set.empty_subset _, ?_⟩
    have h0 : (0 : SobolevSpace Ω r).value = 0 := rfl
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))]
      with x hx _
    rw [h0, hx]
    rfl
  | add w w' _ _ h h' =>
    obtain ⟨K, hK, hKΩ, hKw⟩ := h
    obtain ⟨K', hK', hKΩ', hKw'⟩ := h'
    refine ⟨K ∪ K', hK.union hK', Set.union_subset hKΩ hKΩ', ?_⟩
    have hadd : (w + w').value = w.value + w'.value := rfl
    filter_upwards [Lp.coeFn_add w.value w'.value, hKw, hKw'] with x hx h1 h2 hxK
    rw [hadd, hx, Pi.add_apply, h1 (fun hx' => hxK (Or.inl hx')),
      h2 (fun hx' => hxK (Or.inr hx')), add_zero]
  | smul c w _ h =>
    obtain ⟨K, hK, hKΩ, hKw⟩ := h
    refine ⟨K, hK, hKΩ, ?_⟩
    have hsmul : (c • w).value = c • w.value := rfl
    filter_upwards [Lp.coeFn_smul c w.value, hKw] with x hx h1 hxK
    rw [hsmul, hx, Pi.smul_apply, h1 hxK, smul_zero]

end P6Helpers

/-- Bounded zero-trace products: if `u ∈ W^{1,r}_0(Ω)` and `v ∈ W^{1,r}(Ω)` are both essentially
bounded, their product lies in `W^{1,r}_0(Ω)` with gradient `u Dv + v Du`, on an arbitrary open
`Ω`. -/
theorem mul_memW10_of_bounded {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (u : zeroTraceSubspace Ω r) (v : SobolevSpace Ω r)
    (hu : MemLp (⇑(u : SobolevSpace Ω r).value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hv : MemLp (⇑v.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ z : zeroTraceSubspace Ω r,
      IsMulOf (⇑(u : SobolevSpace Ω r).value)
        (fun x => WithLp.ofLp ((u : SobolevSpace Ω r).grad x)) v z := by
  -- bounds
  have hCu := ae_le_lpNorm_exponent_top hu
  have hCv := ae_le_lpNorm_exponent_top hv
  have hCv0 : 0 ≤ lpNorm (⇑v.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := lpNorm_nonneg
  set Cv := lpNorm (⇑v.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))
  set k := lpNorm (⇑(u : SobolevSpace Ω r).value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) + 1
  have hk : 0 < k := by
    have : 0 ≤ lpNorm (⇑(u : SobolevSpace Ω r).value) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ))) := lpNorm_nonneg
    linarith
  have hCuk : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      |(u : SobolevSpace Ω r).value x| < k := by
    filter_upwards [hCu] with x hx
    rw [← Real.norm_eq_abs]
    linarith
  -- truncation
  obtain ⟨T, hTc, hT⟩ := continuous_truncW (Ω := Ω) (r := r) k hk
  have hTu : T (u : SobolevSpace Ω r) = u := by
    have hself : IsTruncationOf k hk (u : SobolevSpace Ω r) u := by
      refine ⟨?_, ?_⟩
      · filter_upwards [hCuk] with x hx
        rw [P6_trunc_of_abs_lt k hk hx]
      · filter_upwards [hCuk] with x hx
        simp only [hx, ↓reduceIte]
    exact (exists_truncation k hk (u : SobolevSpace Ω r)).unique (hT _) hself
  -- approximants
  have hu' := u.2
  unfold zeroTraceSubspace at hu'
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu'
  obtain ⟨φ, hφS, hφ⟩ := mem_closure_iff_seq_limit.1 hu'
  have hK := fun j => P6_span_vanish (by
    rintro w ⟨ψ, -, hc, hs, hv, -⟩
    refine ⟨tsupport ψ, hc, hs, ?_⟩
    filter_upwards [hv] with x hx hxK
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport hxK) (hφS j)
  have hw : Filter.Tendsto (fun j => T (φ j)) Filter.atTop (nhds (u : SobolevSpace Ω r)) := by
    have := (hTc.tendsto (u : SobolevSpace Ω r)).comp hφ
    rwa [hTu] at this
  -- bounds on the truncated approximants
  have hTb : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(T (φ j)).value x| ≤ k := by
    intro j
    filter_upwards [(hT (φ j)).1] with x hx
    rw [hx]
    exact abs_trunc_le_height k hk _
  have hTtop : ∀ j, MemLp (⇑(T (φ j)).value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun j => memLp_top_of_bound (Lp.aestronglyMeasurable _) k (by
      filter_upwards [hTb j] with x hx
      rwa [Real.norm_eq_abs])
  -- products of approximants
  have hzs : ∀ j, ∃ z : SobolevSpace Ω r, z ∈ zeroTraceSubspace Ω r ∧
      IsMulOf (⇑(T (φ j)).value) (fun x => WithLp.ofLp ((T (φ j)).grad x)) v z := by
    intro j
    obtain ⟨z, hz⟩ := P6_exists_mulOf (T (φ j)) v (hTtop j) hv
    obtain ⟨K, hKc, hKΩ, hKv⟩ := hK j
    refine ⟨z, mem_zeroTraceSubspace_of_isCompact z hKc hKΩ ?_, hz⟩
    filter_upwards [hz.1, (hT (φ j)).1, hKv] with x h1 h2 h3 hxK
    rw [h1, h2, h3 hxK, P6_trunc_zero, zero_mul]
  choose zs hzs0 hzsM using hzs
  -- the limit product
  obtain ⟨z, hzM⟩ := P6_exists_mulOf (u : SobolevSpace Ω r) v hu hv
  -- a dominated sub-subsequence
  obtain ⟨τ₁, H₁, hτ₁, hae₁, -⟩ := exists_dominated_subsubsequence
    (fun j => (T (φ j)).value) (u : SobolevSpace Ω r).value
    ((continuous_sobolev_value.tendsto _).comp hw) id strictMono_id
  obtain ⟨τ₂, H₂, hτ₂, hae₂, -⟩ := exists_dominated_subsubsequence
    (fun j => (T (φ j)).grad) (u : SobolevSpace Ω r).grad
    ((continuous_sobolev_grad.tendsto _).comp hw) τ₁ hτ₁
  have hlim : Filter.Tendsto (fun m => zs (τ₁ (τ₂ m))) Filter.atTop (nhds z) := by
    refine tendsto_of_sobolev_components ?_ ?_
    · have hM : MemLp (fun x => Cv * H₁ x) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp H₁).const_mul Cv
      refine tendsto_Lp_of_dominated _ _ (hM.toLp _) ?_ ?_
      · filter_upwards [hM.coeFn_toLp, hae₁, hCv, hzM.1, ae_all_iff.2 fun j => (hzsM j).1]
          with x hx h₁ hv' hz0 hzj
        refine ⟨fun m => ?_, ?_⟩
        · rw [hx, hzj, Real.norm_eq_abs, abs_mul, mul_comm Cv]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using h₁.2.2.1 (τ₂ m))
            (by rwa [← Real.norm_eq_abs]) (abs_nonneg _) h₁.1
        · rw [hx, hz0, Real.norm_eq_abs, abs_mul, mul_comm Cv]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using h₁.2.1)
            (by rwa [← Real.norm_eq_abs]) (abs_nonneg _) h₁.1
      · filter_upwards [hae₁, hzM.1, ae_all_iff.2 fun j => (hzsM j).1] with x h₁ hz0 hzj
        rw [hz0]
        exact ((h₁.2.2.2.comp hτ₂.tendsto_atTop).mul_const _).congr fun m => (hzj _).symm
    · have hM : MemLp (fun x => k * ‖v.grad x‖ + Cv * H₂ x) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        ((Lp.memLp v.grad).norm.const_mul k).add ((Lp.memLp H₂).const_mul Cv)
      refine tendsto_Lp_of_dominated _ _ (hM.toLp _) ?_ ?_
      · filter_upwards [hM.coeFn_toLp, hae₂, hCv, hCuk, P6_grad_eq hzM,
          ae_all_iff.2 fun j => P6_grad_eq (hzsM j), ae_all_iff.2 hTb]
          with x hx h₂ hv' hu' hz0 hzj htj
        have hv'' : |v.value x| ≤ Cv := by rwa [← Real.norm_eq_abs]
        refine ⟨fun m => ?_, ?_⟩
        · rw [hx, hzj]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right (htj _) (norm_nonneg _))
            (mul_le_mul hv'' (h₂.2.2.1 m) (norm_nonneg _) hCv0)
        · rw [hx, hz0]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right hu'.le (norm_nonneg _))
            (mul_le_mul hv'' h₂.2.1 (norm_nonneg _) hCv0)
      · filter_upwards [hae₁, hae₂, P6_grad_eq hzM, ae_all_iff.2 fun j => P6_grad_eq (hzsM j)]
          with x h₁ h₂ hz0 hzj
        rw [hz0]
        exact (((h₁.2.2.2.comp hτ₂.tendsto_atTop).smul_const _).add
          (h₂.2.2.2.const_smul _)).congr fun m => (hzj _).symm
  have hzmem : z ∈ zeroTraceSubspace Ω r :=
    (zeroTraceSubspace_isClosed Ω r).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun m => hzs0 _)
  exact ⟨⟨z, hzmem⟩, hzM⟩

end PLaplace

end
