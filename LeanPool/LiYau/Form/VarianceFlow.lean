/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.VarianceTaylor
public import LeanPool.LiYau.Form.BilinearRules
public import LeanPool.LiYau.Form.HeatWeak

/-! # Variance interpolation from the two heat equations -/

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

variable {v z : ℝ → X → ℝ} {M t s : ℝ} {u b : Lp ℝ 2 μ}

omit [SigmaFinite μ] in
include h in
theorem square_rep {a : F} {f : X → ℝ} (e : ⇑(D.j a) =ᵐ[μ] f) (p : ∀ x, |f x| ≤ M) :
    ∃ c : F, ⇑(D.j c) =ᵐ[μ] fun x => (f x)^2 := by
  have j : ∀ᵐ x ∂μ, |D.j a x| ≤ M := e.mono fun x hx => hx.symm ▸ p x
  obtain ⟨c,k⟩ := h.bounded_product a a j j
  refine ⟨c,?_⟩
  filter_upwards [e,k] with x hx he
  rw [he,hx,sq]

theorem variance_flow (hs : 0 < s) (ht : s < t)
    (j : ∀ r > 0, ⇑(h.heat r u) =ᵐ[μ] v r) (k : ∀ r > 0, ⇑(h.heat r b) =ᵐ[μ] z r)
    (m : 0 ≤ M) (p : ∀ r > 0, ∀ x, |v r x| ≤ M) (q : ∀ r > 0, ∀ x, |z r x| ≤ 1) :
    HasDerivAt (fun r => ∫ x, z r x * (v (t-r) x)^2 ∂μ)
      (∫ x, 2 * h.localBilin d (fun y => z s y * v (t-s) y) (v (t-s)) x -
        h.localBilin d (z s) (fun y => (v (t-s) y)^2) x ∂μ) s := by
  have i := sub_pos.mpr ht
  obtain ⟨g,⟨a,ha,ea⟩,du,_⟩ := h.heat_equation i u
  obtain ⟨f,⟨w,hw,ew⟩,db,_⟩ := h.heat_equation hs b
  have A : ⇑(D.j a) =ᵐ[μ] v (t-s) := by rw [ha]; exact j _ i
  have W : ⇑(D.j w) =ᵐ[μ] z s := by rw [hw]; exact k _ hs
  obtain ⟨c,C⟩ := h.square_rep A (p _ i)
  have ja : ∀ᵐ x ∂μ, |D.j a x| ≤ M := A.mono fun x hx => hx.symm ▸ p _ i x
  have jw : ∀ᵐ x ∂μ, |D.j w x| ≤ 1 := W.mono fun x hx => hx.symm ▸ q _ hs x
  obtain ⟨r,R⟩ := h.bounded_product w a jw ja
  have E : ⇑(D.j r) =ᵐ[μ] fun x => z s x * v (t-s) x := by
    filter_upwards [R,W,A] with x hx hy hz
    rw [hx,hy,hz]
  obtain ⟨ia,ia'⟩ := h.localBilin_mass d E A
  obtain ⟨ib,ib'⟩ := h.localBilin_mass d W C
  have dv := du.scomp s ((hasDerivAt_id' s).const_sub t)
  rw [neg_smul,one_smul,neg_neg] at dv
  have P := variance_pair_L2 (v := fun r => v (t-r)) (z := z) dv db
    (by
      filter_upwards [lt_mem_nhds hs,gt_mem_nhds ht] with r hr ir
      have l := sub_pos.mpr ir
      refine ⟨j _ l,k _ hr,q _ hr,?_⟩
      have a : ⇑(D.j (h.heatLift u (t-r))) =ᵐ[μ] v (t-r) := by
        rw [h.j_heatLift _ l]
        exact j _ l
      obtain ⟨_,e⟩ := h.square_rep a (p _ l)
      exact ⟨_,e⟩) m (p _ i) C (rep_smul E 2)
  apply P.congr_deriv
  rw [integral_sub (ia.const_mul 2) ib,integral_const_mul,ia',ib',h.symm r,ea,ew,
    inner_neg_right,map_smul,real_inner_smul_left,real_inner_comm (D.j c),real_inner_comm (D.j r)]
  ring

end
end LiYau.FormData.IsDirichlet
