/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BorelKernel
public import LeanPool.LiYau.Form.EnergyDecay
public import LeanPool.LiYau.Form.TKernel
public import LeanPool.LiYau.Compact.Sharp

/-! # The finite-energy domain interface for Borel representatives -/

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

open Real Metric
namespace Kernel
variable {A Λ δ ε r R : ℝ} {o : X}

/-- The intrinsic time-regular kernel together with the local diffusion operator. -/
def intrinsicD (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : DKernel X where
  toTKernel := (K.intrinsicT h d m B).borel
  Fd_L2 f a := by
    obtain ⟨⟨u,i⟩,j⟩ := a
    exact ⟨j,(sq_L2 (D.j u) i).1⟩
  Fd_Floc f a := by
    obtain ⟨⟨u,i⟩,j⟩ := a
    exact ⟨LocalDomain.of_global i,.of_measurable j⟩
  Fd_sub f g a b := by
    obtain ⟨⟨u,i⟩,j⟩ := a
    obtain ⟨⟨v,k⟩,l⟩ := b
    refine ⟨⟨u-v,?_⟩,j.sub l⟩
    rw [map_sub]
    filter_upwards [i,k,Lp.coeFn_sub (D.j u) (D.j v)] with x he hj hx
    rw [hx,Pi.sub_apply,he,hj]
  Fd_P t ht f a := by
    obtain ⟨⟨u,i⟩,_⟩ := a
    have j := (K.intrinsicHeat_kernel h d m).heatLift_rep h ht i
    refine ⟨⟨⟨_,j⟩,((K.intrinsicHeat_kernel h d m).pair_continuous ht i).measurable⟩,?_⟩
    exact (h.gamma_integral d j).le.trans ((ENNReal.ofReal_le_ofReal (h.energy_contract ht u)).trans
      (h.gamma_integral d i).ge)
  dense f a := by
    obtain ⟨⟨u,i⟩,_⟩ := a
    obtain ⟨v,l⟩ := h.coreLift_seq u
    refine ⟨fun n => (v n).val,fun n => ⟨⟨⟨_,h.coreLift_ae (v n)⟩,(v n).val.continuous.measurable⟩,
      (v n).val.hasCompactSupport.exists_bound_of_continuous (v n).val.continuous⟩,?_⟩
    have e := ENNReal.tendsto_ofReal ((l.dist (tendsto_const_nhds (x := u))).pow 2)
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero] at e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => bot_le) (fun n => h.gamma_distance d (h.coreLift_ae (v n)) i)

/-- The curvature-dimension kernel associated to the intrinsic form. -/
def intrinsicCD (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : CDKernel X where
  toDKernel := K.intrinsicD h d m B
  Fd_energy _ a := by
    obtain ⟨⟨u,i⟩,_⟩ := a
    exact (h.gamma_integral d i).trans_lt ENNReal.ofReal_lt_top

end Kernel
end
end LiYau.FormData.IsDirichlet
