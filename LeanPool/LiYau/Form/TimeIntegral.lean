/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelPair
public import LeanPool.LiYau.L2TimeIntegral

/-! # Kernel versions of the time integral and generator identity -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
namespace Kernel
variable [SecondCountableTopology X] [BorelSpace X]
    {h} {p : ℝ → X → X → ℝ} (K : h.Kernel p)

theorem row_pair_measurable (u : Lp ℝ 2 μ) :
    Measurable (fun z : ℝ × X => inner ℝ u (K.row z.1 z.2)) := by
  classical
  have c : ContinuousOn (fun z : ℝ × X => inner ℝ u (K.row z.1 z.2)) (Ioi 0 ×ˢ univ) := by
    intro z hz
    have q := K.rowD_joint 0 (continuousAt_fst (p := z)) continuousAt_snd hz.1
    simp only [rowD_zero] at q
    exact (continuousAt_const.inner q).continuousWithinAt
  convert c.measurable_piecewise (continuousOn_const (c := (0:ℝ)))
    (measurableSet_Ioi.prod MeasurableSet.univ) using 1
  funext z
  by_cases i : 0 < z.1 <;> simp [piecewise,i,row]

variable [SigmaFinite μ]
include K

theorem time_ae (i : 0 ≤ s) (j : s ≤ t) (e : ⇑u =ᵐ[μ] f) :
    ⇑(∫ r in s..t, h.heat r u) =ᵐ[μ] fun x => ∫ r in s..t, ∫ y, p r x y * f y ∂μ := by
  apply (time_L2_ae (g := fun r x => inner ℝ u (K.row r x)) (h.heat_continuous u)
    (K.row_pair_measurable u) j (fun _ hr => K.heat_version (i.trans_lt hr.1) u)).trans
  filter_upwards with x
  rw [intervalIntegral.integral_of_le j,intervalIntegral.integral_of_le j]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (K.pair_eq (i.trans_lt hr.1) x e).symm

theorem time_ftc (e : ⇑u =ᵐ[μ] f) (j : ⇑v =ᵐ[μ] g) (l : D.HasOperator u (-v))
    (ht : 0 < t) :
    ∀ᵐ x ∂μ, f x = (∫ y, p t x y * f y ∂μ) - ∫ r in (0:ℝ)..t, ∫ y, p r x y * g y ∂μ := by
  have q := K.time_ae le_rfl ht.le j
  have z := h.heat_integral l ht.le
  rw [neg_neg] at z
  rw [z] at q
  filter_upwards [q,Lp.coeFn_sub (h.heat t u) u,e,K.heat_version ht u] with x hx hy he hv
  rw [hy,Pi.sub_apply,hv,he,← K.pair_eq ht x e] at hx
  rw [← hx,sub_sub_cancel]

end Kernel
end
end LiYau.FormData.IsDirichlet
