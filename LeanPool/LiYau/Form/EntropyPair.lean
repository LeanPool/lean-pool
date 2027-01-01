/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EntropyEstimate

/-! # Differentiating the entropy pairing in L² -/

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

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

namespace Kernel

/-- Pointwise boundedness in the second variable for each positive-time heat row. -/
def RowBound (p : ℝ → X → X → ℝ) : Prop :=
  ∀ s > 0, ∀ x, ∃ M : ℝ, ∀ z, p s x z ≤ M

omit [CompleteSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] in
include K in
theorem later_bound (B : RowBound p) (x : X) (hs : 0 < s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r > s/2, ∀ z, p r x z ∈ Icc 0 M := by
  have a := half_pos hs
  obtain ⟨M,j⟩ := B _ a x
  have b := (K.pos _ a x x).le.trans (j x)
  refine ⟨M,b,?_⟩
  intro r hr z
  have i := sub_pos.mpr hr
  refine ⟨(K.pos _ (a.trans hr) x z).le,?_⟩
  have e := K.row_inner a i x z
  rw [add_sub_cancel] at e
  obtain ⟨l,u⟩ := integral_pair_L2 (K.row_ae i z) (K.row_ae a x)
  rw [← e,← u]
  apply le_trans (integral_mono l ((K.integrable i z).mul_const M)
    (fun y => mul_le_mul_of_nonneg_left (j y) (K.pos _ i z y).le))
  rw [integral_mul_const]
  exact mul_le_of_le_one_left b (K.mass_le_one i z)

omit [CompleteSpace X] in
include K in
theorem entropy_derivative (B : RowBound p) {ε : ℝ} (he : 0 < ε) (x y : X)
    (hs : 0 < s) (ht : s < t) :
    HasDerivAt (fun r => ∫ z, p (t-r) y z * Fe ε (p r x z) ∂μ)
      (∫ z, (h.localBilin d (p (t-s) y) (fun z => Fe ε (p s x z)) z -
        h.localBilin d (fun z => p (t-s) y z * Fe1 ε (p s x z)) (p s x) z) ∂μ) s := by
  have hp := sub_pos.mpr ht
  obtain ⟨M,m,g⟩ := K.later_bound h B x hs
  obtain ⟨N,n,r⟩ := K.later_bound h B y hp
  have w : ∀ z, |p (t-s) y z| ≤ N := fun z => by
    rw [abs_of_pos (K.pos _ hp y z)]
    exact (r _ (half_lt_self hp) z).2
  have a := g _ (half_lt_self hs)
  have e := K.row_rep h hs x
  have j := K.row_rep h hp y
  obtain ⟨A,i⟩ := h.entropy_lift d e a m he
  obtain ⟨C,c⟩ := h.entropy_gradient_lift d e a j w m he
  obtain ⟨i₁,h₁⟩ := h.localBilin_mass d j i
  obtain ⟨i₂,h₂⟩ := h.localBilin_mass d c e
  rw [integral_sub i₁ i₂,h₁,h₂,h.symm C,K.formRow_equation 0 hp,K.formRow_equation 0 hs]
  have u := K.row_derivative hs x
  have b := (K.row_derivative hp y).scomp s ((hasDerivAt_id' s).const_sub t)
  rw [neg_smul,one_smul] at b
  have f := ((hasDerivAt_const s (D.j A)).inner ℝ b).add ((hasDerivAt_const s (D.j C)).inner ℝ u)
  simp only [inner_zero_left,add_zero,inner_neg_right,Function.comp_apply] at f
  obtain ⟨k,l,_,_,ik,il⟩ := entropy_lipschitz he M
  rw [sub_neg_eq_add]
  refine quadratic_deriv u b f (C := (k:ℝ)+N*l) (by positivity) ?_
  filter_upwards [lt_mem_nhds (half_lt_self hs),gt_mem_nhds ht] with v hv hv'
  have hv0 := (half_pos hs).trans hv
  obtain ⟨_,q⟩ := h.entropy_lift d (K.row_rep h hv0 x) (g v hv) m he
  exact entropy_estimate he ik il a (g v hv) w (K.row_ae hs x) (K.row_ae hv0 x)
    (K.row_ae hp y) (K.row_ae (sub_pos.mpr hv') y) i c q

end Kernel
end
end LiYau.FormData.IsDirichlet
