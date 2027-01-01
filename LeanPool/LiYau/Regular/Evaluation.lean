/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Rows
public import LeanPool.LiYau.Form.GammaConstant

/-! # Representation of the heat semigroup by the limiting rows -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Regularity
open Kernel
include m
variable {v : Lp ℝ 2 μ} {b ε : ℝ} {x : X}


theorem row_unit (H : Oscillation h) (ht : 0 < t) (v : Lp ℝ 2 μ) (hv : ‖v‖ ≤ 1) :
    ⇑(h.heat t v) =ᵐ[μ] fun x => inner ℝ v (row h d m t x) := by
  have E (n : ℕ) : ∀ᵐ x ∂μ, |h.heat t v x - inner ℝ v (row h d m t x)| ≤ (1/2)^n := by
    suffices ∀ᵐ x ∂μ.restrict univ, |h.heat t v x - inner ℝ v (row h d m t x)| ≤ (1/2)^n by simpa
    apply patch_ae
    intro o _
    obtain ⟨r,p,e⟩ := H t ht o ((1/2)^n) (by positivity)
    obtain ⟨B,hB⟩ := e v hv
    refine ⟨ball o r,isOpen_ball,mem_ball_self p,?_⟩
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hB] with x hx hy
    obtain ⟨a,b⟩ := hx hy
    obtain ⟨i,j⟩ := row_mem h d m H ht hB hy
    rw [real_inner_comm,abs_le]
    constructor <;> linarith
  filter_upwards [ae_all_iff.mpr E] with x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hx))

theorem row_rep (H : Oscillation h) (ht : 0 < t) (v : Lp ℝ 2 μ) :
    ⇑(h.heat t v) =ᵐ[μ] fun x => inner ℝ v (row h d m t x) := by
  let a := (1+‖v‖)⁻¹
  have p : 0 < a := by unfold a; positivity
  have b : ‖a • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]
    unfold a
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have e := row_unit h d m H ht _ b
  rw [show h.heat t (a • v) = a • h.heat t v from map_smul (h.heatMap t) _ _] at e
  filter_upwards [e,Lp.coeFn_smul a (h.heat t v)] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul,real_inner_smul_left] at hx
  exact mul_left_cancel₀ p.ne' hx

/-- The evaluation rows supplied by oscillation bounds for the heat evolution. -/
def evaluation (H : Oscillation h) : EvaluationRows h :=
  ⟨row h d m,fun _ ht => row_continuous h d m H ht,fun _ ht => row_rep h d m H ht⟩

end Regularity
end
end LiYau.FormData.IsDirichlet
