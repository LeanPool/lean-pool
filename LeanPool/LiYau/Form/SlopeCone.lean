/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.TimeOperator
public import LeanPool.LiYau.Form.GammaGlobal

/-! # Integrating pointwise slope bounds along a form-valued curve -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real

/-- Pairs consisting of a form vector and a scalar upper bound on its slope. -/
def slopeCone : Set (F × ℝ) :=
  {z | ∀ᵐ x ∂μ, √(h.formGamma d z.1 x) ≤ z.2}

theorem slopeCone_closed : IsClosed (h.slopeCone d) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z y i l
  obtain ⟨k,hk,p⟩ := h.formGamma_subseq d ((continuous_fst.tendsto y).comp l)
  have b (n : ℕ) : ∀ᵐ x ∂μ, √(h.formGamma d (z n).1 x) ≤ (z n).2 := i n
  change ∀ᵐ x ∂μ, √(h.formGamma d y.1 x) ≤ y.2
  filter_upwards [p,ae_all_iff.mpr b] with x hx he
  exact le_of_tendsto_of_tendsto hx.sqrt (((continuous_snd.tendsto y).comp l).comp hk.tendsto_atTop)
    (Eventually.of_forall fun n => he (k n))

theorem slopeCone_smul {z : F × ℝ} (i : z ∈ h.slopeCone d) (p : 0 ≤ t) :
    t • z ∈ h.slopeCone d := by
  change ∀ᵐ x ∂μ, √(h.formGamma d z.1 x) ≤ z.2 at i
  change ∀ᵐ x ∂μ, √(h.formGamma d (t • z.1) x) ≤ t * z.2
  filter_upwards [i,h.formGamma_smul d z.1 t] with x hx he
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq p]
  exact mul_le_mul_of_nonneg_left hx p

theorem slopeCone_convex : Convex ℝ (h.slopeCone d) := by
  intro u i v j a b ha hb _
  have y := h.slopeCone_smul d i ha
  have z := h.slopeCone_smul d j hb
  unfold slopeCone at *
  simp only [mem_ofPred_eq,Prod.fst_add,Prod.snd_add] at y z ⊢
  filter_upwards [y,z,h.formGamma_add d (a • u).1 (b • v).1] with x hx hy hz
  exact hz.trans (add_le_add hx hy)

theorem slope_integral {w : ℝ → F} {φ : ℝ → ℝ} (j : s < t)
    (i : IntervalIntegrable w volume s t) (k : IntervalIntegrable φ volume s t)
    (p : ∀ r ∈ Ioc s t, ∀ᵐ x ∂μ, √(h.formGamma d (w r) x) ≤ φ r) :
    ∀ᵐ x ∂μ, √(h.formGamma d (∫ r in s..t, w r) x) ≤ ∫ r in s..t, φ r := by
  have b := (h.slopeCone_convex d).set_average_mem (h.slopeCone_closed d)
    (μ := volume) (t := Ioc s t) (f := fun r => (w r,φ r))
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr j)).ne')
    (by rw [Real.volume_Ioc]; finiteness)
    ((ae_restrict_mem measurableSet_Ioc).mono p) (i.1.prodMk k.1)
  have q := h.slopeCone_smul d b (sub_pos.mpr j).le
  rw [setAverage_eq,Real.volume_real_Ioc,max_eq_left (sub_pos.mpr j).le,
    smul_inv_smul₀ (sub_pos.mpr j).ne',integral_pair i.1 k.1] at q
  rw [intervalIntegral.integral_of_le j.le,intervalIntegral.integral_of_le j.le]
  exact q

end
end LiYau.FormData.IsDirichlet
