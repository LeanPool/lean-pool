/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SlopeCone
public import LeanPool.LiYau.Form.LocalIdentity

/-! # Gradient estimate for heat averages -/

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
namespace Kernel
variable {h} {p : ℝ → X → X → ℝ} (K : h.Kernel p) (d : h.EnergyDominant)
include K

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem lift_version (e : ⇑u =ᵐ[μ] f) (ht : 0 < t) :
    ⇑(D.j (h.heatLift u t)) =ᵐ[μ] fun x => ∫ y, p t x y * f y ∂μ := by
  rw [h.j_heatLift _ ht]
  exact (K.heat_version ht u).trans (Eventually.of_forall fun x => (K.pair_eq ht x e).symm)

theorem grad_avg (e : ⇑u =ᵐ[μ] f) (hs : 0 < s) {C : ℝ}
    (b : ∀ r ∈ Icc s (2 * s), ∀ᵐ x ∂μ, h.localGamma d (fun x => ∫ y, p r x y * f y ∂μ) x ≤ C) :
    ∀ᵐ x ∂μ, h.localGamma d (fun x => 1/s * ∫ r in s..2*s, ∫ y, p r x y * f y ∂μ) x ≤ C := by
  have j : s < 2*s := by linarith
  have k (r) (i : r ∈ Ioc s (2*s)) :
      ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift u r) x) ≤ √C := by
    filter_upwards [h.localGamma_global d (K.lift_version e (hs.trans i.1)),
      b r ⟨i.1.le,i.2⟩] with x hx hy
    exact sqrt_le_sqrt (hx.symm.trans_le hy)
  have q := h.slope_integral d (φ := fun _ => √C) j
    (h.lift_window u hs j.le).intervalIntegrable intervalIntegrable_const k
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*s-s=s by ring] at q
  let w := ∫ r in s..2*s, h.heatLift u r
  have r := K.avg_version e hs
  rw [← h.lift_integral u hs j.le,← map_smul] at r
  filter_upwards [q,h.localGamma_global d r,h.formGamma_smul d w s⁻¹,
    b s ⟨le_rfl,j.le⟩] with x hx hy hz hi
  have hc := (h.localGamma_nonneg d _ x).trans hi
  rw [hy,hz]
  have z := pow_le_pow_left₀ (sqrt_nonneg _) hx 2
  rw [sq_sqrt (h.formGamma_nonneg d _ _),mul_pow,sq_sqrt hc] at z
  exact (mul_le_mul_of_nonneg_left z (sq_nonneg s⁻¹)).trans_eq (by field_simp)

end Kernel
end
end LiYau.FormData.IsDirichlet
