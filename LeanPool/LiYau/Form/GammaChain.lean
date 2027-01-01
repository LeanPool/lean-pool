/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalLipschitz

/-! # The local C¹ chain rule with pointwise derivative bound -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

open Metric
variable {φ φ' : ℝ → ℝ} {S : Set ℝ} {f : X → ℝ}

theorem chain_patch_on {U : Set X} (opU : IsOpen U) (o : IsOpen S) (i : ∀ x ∈ U, f x ∈ S)
    (a : ∀ r ∈ S, HasDerivAt φ (φ' r) r) (b : ContinuousOn φ' S)
    (c : ContinuousOn f U) (hf : D.LocalDomain U f) (x : X) (hx : x ∈ U) {ε : ℝ} (he : 0 < ε) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ D.LocalDomain V (φ ∘ f) ∧ ∀ᵐ y ∂μ.restrict V,
      h.localGamma d (φ ∘ f) y ≤ (|φ' (f y)| + 2*ε)^2 * h.localGamma d f y := by
  have hn := o.mem_nhds (i x hx)
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hn ((b.continuousAt hn).abs.preimage_mem_nhds
      (ball_mem_nhds |φ' (f x)| he)))
  let k : NNReal := ⟨|φ' (f x)| + ε, by positivity⟩
  have e (z : ℝ) (hz : z ∈ ball (f x) r) : abs (|φ' z| - |φ' (f x)|) < ε := by
    simpa [mem_ball,Real.dist_eq] using (t hz).2
  have l : LipschitzOnWith k φ (ball (f x) r) := by
    apply (convex_ball (f x) r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z hz => (a z (t hz).1).hasDerivWithinAt)
    intro z hz
    change |φ' z| ≤ |φ' (f x)| + ε
    linarith [(abs_lt.mp (e z hz)).2]
  obtain ⟨V,w,op,vx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (opU.mem_nhds hx) ((c.continuousAt (opU.mem_nhds hx)).preimage_mem_nhds
      (ball_mem_nhds (f x) hr)))
  have bd (y) (hy : y ∈ V) : |f y| ≤ r + |f x| := by
    have q : dist (f y) (f x) < r := (w hy).2
    simpa [Real.norm_eq_abs] using (norm_le_norm_sub_add (f y) (f x)).trans
      (add_le_add_left (show ‖f y - f x‖ ≤ r by rw [← dist_eq_norm]; exact q.le) _)
  obtain ⟨p,q⟩ := h.localGamma_lipschitz d op (hf.mono (w.trans inter_subset_left)) bd l
    (by change 0 < |φ' (f x)| + ε; positivity) (fun _ hy => (w hy).2)
  refine ⟨V,op,vx,p,?_⟩
  filter_upwards [q,ae_restrict_mem op.measurableSet] with y hy hm
  refine hy.trans (mul_le_mul_of_nonneg_right ?_ (h.localGamma_nonneg d f y))
  apply pow_le_pow_left₀ k.coe_nonneg
  change |φ' (f x)| + ε ≤ |φ' (f y)| + 2*ε
  linarith [(abs_lt.mp (e (f y) (w hm).2)).1]

theorem localGamma_chain_on {U : Set X} (opU : IsOpen U) (o : IsOpen S) (i : ∀ x ∈ U, f x ∈ S)
    (a : ∀ r ∈ S, HasDerivAt φ (φ' r) r) (b : ContinuousOn φ' S)
    (c : ContinuousOn f U) (hf : D.LocalDomain U f) :
    D.LocalDomain U (φ ∘ f) ∧ ∀ᵐ x ∂μ.restrict U,
      h.localGamma d (φ ∘ f) x ≤ (φ' (f x))^2 * h.localGamma d f x := by
  constructor
  · intro x hx
    obtain ⟨V,_,m,p,_⟩ := h.chain_patch_on d opU o i a b c hf x hx zero_lt_one
    exact p x m
  obtain ⟨ε,_,p,l⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have q (n) : ∀ᵐ y ∂μ.restrict U,
      h.localGamma d (φ ∘ f) y ≤ (|φ' (f y)| + 2*ε n)^2 * h.localGamma d f y := by
    apply patch_ae
    intro x hx
    obtain ⟨V,j,m,_,t⟩ := h.chain_patch_on d opU o i a b c hf x hx (p n)
    exact ⟨V,j,m,t⟩
  filter_upwards [ae_all_iff.mpr q] with x hx
  have e := ((((tendsto_nhds_of_tendsto_nhdsWithin l).const_mul 2).const_add
    |φ' (f x)|).pow 2).mul_const (h.localGamma d f x)
  simpa only [mul_zero,add_zero,sq_abs] using ge_of_tendsto e (Eventually.of_forall hx)

theorem chain_patch (o : IsOpen S) (i : ∀ x, f x ∈ S)
    (a : ∀ r ∈ S, HasDerivAt φ (φ' r) r) (b : ContinuousOn φ' S)
    (c : Continuous f) (hf : D.LocalDomain univ f) (x : X) {ε : ℝ} (he : 0 < ε) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ D.LocalDomain V (φ ∘ f) ∧ ∀ᵐ y ∂μ.restrict V,
      h.localGamma d (φ ∘ f) y ≤ (|φ' (f y)| + 2*ε)^2 * h.localGamma d f y :=
  h.chain_patch_on d isOpen_univ o (fun x _ => i x) a b c.continuousOn hf x (mem_univ _) he

theorem localGamma_chain (o : IsOpen S) (i : ∀ x, f x ∈ S)
    (a : ∀ r ∈ S, HasDerivAt φ (φ' r) r) (b : ContinuousOn φ' S)
    (c : Continuous f) (hf : D.LocalDomain univ f) :
    D.LocalDomain univ (φ ∘ f) ∧ ∀ᵐ x ∂μ,
      h.localGamma d (φ ∘ f) x ≤ (φ' (f x))^2 * h.localGamma d f x := by
  simpa only [Measure.restrict_univ] using
    h.localGamma_chain_on d isOpen_univ o (fun x _ => i x) a b c.continuousOn hf

end
end LiYau.FormData.IsDirichlet
