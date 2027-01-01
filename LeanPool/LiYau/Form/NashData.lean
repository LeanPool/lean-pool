/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.DaviesKernel
public import LeanPool.LiYau.Form.KernelMass
public import LeanPool.LiYau.Form.HeatL1

/-! # Heat mass and energy estimates for local Nash iteration -/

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
namespace Kernel
variable (K : h.Kernel p)

omit [LocallyCompactSpace X] [μ.Regular] [SecondCountableTopology X] [BorelSpace X] in
theorem indicator_mass {E : Set X} (i : MeasurableSet E)
    (k : μ E < ⊤) (ht : 0 < t) :
    Integrable (h.heat t (indicatorConstLp 2 i k.ne (1:ℝ))) μ ∧
    (∫ y, |h.heat t (indicatorConstLp 2 i k.ne (1:ℝ)) y| ∂μ) ≤ (μ E).toReal := by
  let w := indicatorConstLp 2 i k.ne (1:ℝ)
  have e : ⇑w =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have a : Integrable w μ := ((integrableOn_const k.ne).integrable_indicator i).congr e.symm
  have b : ∀ᵐ x ∂μ, 0 ≤ w x := e.mono fun x hx => by rw [hx];by_cases h : x ∈ E <;> simp [h]
  obtain ⟨u,v⟩ := h.heat_mass ht.le a b
  refine ⟨u,?_⟩
  have j := h.heat_nonneg ht.le w b
  refine (integral_congr_ae (j.mono fun _ hx => abs_of_nonneg hx)).trans_le ?_
  refine v.trans_eq ?_
  rw [integral_congr_ae e,integral_indicator i]
  simp [Measure.real]

end Kernel

omit [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] [SigmaFinite μ] in
theorem heat_energy_step (v : Lp ℝ 2 μ) (hr : 0 < r) :
    r^2 * D.energy (h.heatLift v (r^2)) (h.heatLift v (r^2)) ≤
      2 * ‖h.heat ((r/2)^2) v‖^2 := by
  let s := (r/2)^2
  have p : 0 < s := by unfold s; positivity
  have l : 0 < r^2-s := by unfold s; nlinarith
  obtain ⟨g,⟨a,e,z⟩,b⟩ := h.heat_operator_estimate l (h.heat s v)
  have f := h.heat_add l.le p.le v
  rw [sub_add_cancel] at f
  have w := (h.j_heatLift v (pow_pos hr 2)).trans (f.trans e.symm)
  rw [h.injective w,z]
  have contraction : ‖D.j a‖ ≤ ‖h.heat s v‖ := by
    rw [e]
    exact h.heat_contract _ _
  have u := (norm_inner_le_norm (𝕜 := ℝ) g (D.j a)).trans
    (mul_le_mul_of_nonneg_left contraction (norm_nonneg _))
  have J : r^2*‖g‖ ≤ 2*‖h.heat s v‖ := by
    have I : r^2 ≤ 2*(r^2-s) := by unfold s; nlinarith
    linarith [mul_le_mul_of_nonneg_right I (norm_nonneg g)]
  change _ ≤ 2*‖h.heat s v‖^2
  rw [Real.norm_eq_abs] at u
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans u) (sq_nonneg _)).trans
    (by linarith [mul_le_mul_of_nonneg_right J (norm_nonneg (h.heat s v))])

end
end LiYau.FormData.IsDirichlet
