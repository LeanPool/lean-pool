/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.WedgeBlocks
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.HitTerm
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.KernelMeas

/-!
# The rescaled kernel: decomposition, Volterra term, measurability

`nqrRbmScaledKernel_eq_terms` writes NQR's rescaled kernel as `−klVolterra + klHitTerm`. The
Volterra term converges to the heat kernel (`tendsto_klVolterra`) and is bounded by
`C e^{−λ|u − u'|}` for every `λ` (`eventually_klVolterra_le`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit
open KPZIdentification.RBM.LimitKernel
open KPZFixedPoint (positiveAtZero)

variable {m : ℕ}

/-- The space origin `−2ε^{−3/2} t + 2ε^{−1} x` of the row of the observation point `x`. -/
@[expose] noncomputable def klOrigin (t : Ioi (0 : ℝ)) (x : ℝ) (ε : TASEP.Positive) : ℝ :=
  -2 * (t.val / klDelta ε ^ 3) + 2 * ε.val⁻¹ * x

/-- The rescaled Volterra term (with the sign removed). -/
@[expose] noncomputable def klVolterra (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (p q : Fin m × ℝ) : ℝ :=
  if nqrWedgeRows h t x ε p.1 < nqrWedgeRows h t x ε q.1 then
    (klDelta ε)⁻¹ * klGamma (nqrWedgeRows h t x ε q.1 - nqrWedgeRows h t x ε p.1)
      (klOrigin t (x p.1) ε + (klDelta ε)⁻¹ * p.2 -
        (klOrigin t (x q.1) ε + (klDelta ε)⁻¹ * q.2)) else 0

private theorem klScaledKernel_eq_delta (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (p q : Fin m × ℝ) :
    nqrRbmScaledKernel h t x ε p q = (klDelta ε)⁻¹ *
      (Real.exp ((klOrigin t (x q.1) ε + (klDelta ε)⁻¹ * q.2) -
          (klOrigin t (x p.1) ε + (klDelta ε)⁻¹ * p.2)) *
        rbmHitKernelAt (nqrWedgeData h ε) (t.val / klDelta ε ^ 3)
          (nqrWedgeRows h t x ε p.1, klOrigin t (x p.1) ε + (klDelta ε)⁻¹ * p.2)
          (nqrWedgeRows h t x ε q.1, klOrigin t (x q.1) ε + (klDelta ε)⁻¹ * q.2)) := by
  rw [klScaledKernel_eq, mul_assoc (-2 : ℝ), kl_rpow_three_half, kl_rpow_half]
  rfl

theorem nqrRbmScaledKernel_eq_terms (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (p q : Fin m × ℝ) :
    nqrRbmScaledKernel h t x ε p q = klHitTerm (klDelta ε) t.val (nqrWedgeData h ε)
        (nqrWedgeRows h t x ε p.1) (nqrWedgeRows h t x ε q.1)
        (2 * ε.val⁻¹ * nqrRightmostSite h) (klOrigin t (x p.1) ε + (klDelta ε)⁻¹ * p.2)
        (klOrigin t (x q.1) ε + (klDelta ε)⁻¹ * q.2) - klVolterra h t x ε p q := by
  rw [klScaledKernel_eq_delta, ← klHitTerm_eq (klDelta_pos ε), rbmHitKernelAt, rbmVolterra,
    klVolterra]
  simp only
  split_ifs
  · rw [← exp_mul_rbmInvDeriv]
    ring
  · ring

private theorem kl_measurable_sections {f : (Fin m × ℝ) × (Fin m × ℝ) → ℝ}
    (hf : ∀ i j, Measurable fun q : ℝ × ℝ => f ((i, q.1), (j, q.2))) : Measurable f := by
  have he : f = fun p => ∑ i : Fin m, ∑ j : Fin m,
      if p.1.1 = i ∧ p.2.1 = j then f ((i, p.1.2), (j, p.2.2)) else 0 := by
    funext p
    rw [Finset.sum_eq_single p.1.1, Finset.sum_eq_single p.2.1, ite_eq_left ⟨rfl, rfl⟩]
    · exact fun j _ hj => ite_eq_right fun h => hj h.2.symm
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun i _ hi => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi h.1.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [he]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite ?_ ((hf i j).comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    measurable_const
  exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton i)).inter
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton j))

/-- The rescaled kernel is jointly measurable. -/
theorem measurable_nqrRbmScaledKernel (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) : Measurable (Function.uncurry (nqrRbmScaledKernel h t x ε)) := by
  refine kl_measurable_sections fun i j => ?_
  simp only [Function.uncurry, klScaledKernel_eq_delta]
  refine Measurable.const_mul (Measurable.mul (by fun_prop) ?_) _
  exact (measurable_rbmHitKernelAt (nqrWedgeData h ε) (t.val / klDelta ε ^ 3)
    (nqrWedgeRows h t x ε i) (nqrWedgeRows h t x ε j)).comp
    (by fun_prop : Measurable fun q : ℝ × ℝ =>
      (klOrigin t (x i) ε + (klDelta ε)⁻¹ * q.1, klOrigin t (x j) ε + (klDelta ε)⁻¹ * q.2))

theorem klVolterra_eq_zero (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) {p q : Fin m × ℝ} (hpq : ¬x q.1 < x p.1) : klVolterra h t x ε p q = 0 :=
  ite_eq_right (not_lt.mpr (klWedgeRows_antitone h t x ε (not_lt.mp hpq)))

/-- The centring of the row differences. -/
private theorem kl_center (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) (t : Ioi (0 : ℝ))
    (x : Fin m → ℝ) {i j : Fin m} (hij : x j < x i) :
    Tendsto (fun ε => klDelta ε * (klOrigin t (x i) ε - klOrigin t (x j) ε -
      ((nqrWedgeRows h t x ε j - nqrWedgeRows h t x ε i : ℕ) : ℝ))) positiveAtZero (𝓝 0) := by
  have h1 := (tendsto_klWedgeRows_origin h hh t x j).sub (tendsto_klWedgeRows_origin h hh t x i)
  rw [sub_zero] at h1
  refine h1.congr' ((tendsto_klWedgeRows_sub h hh t x hij).1.mono fun ε hε => ?_)
  beta_reduce
  rw [Nat.cast_sub hε.le, klOrigin, klOrigin]
  ring

private theorem kl_volterra_coord (ε : TASEP.Positive) (a b u u' : ℝ) (k : ℕ) :
    klDelta ε * (a + (klDelta ε)⁻¹ * u - (b + (klDelta ε)⁻¹ * u') - k) =
      klDelta ε * (a - b - k) + (u - u') := by
  linear_combination (u - u') * mul_inv_cancel₀ (klDelta_pos ε).ne'

theorem tendsto_klVolterra (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) (t : Ioi (0 : ℝ))
    (x : Fin m → ℝ) {p q : Fin m × ℝ} (hpq : x q.1 < x p.1) :
    Tendsto (fun ε => klVolterra h t x ε p q) positiveAtZero
      (𝓝 (heatKernel ⟨x p.1 - x q.1, sub_pos.mpr hpq⟩ p.2 q.2)) := by
  obtain ⟨hlt, hm⟩ := tendsto_klWedgeRows_sub h hh t x hpq
  have hy := (kl_center h hh t x hpq).add_const (p.2 - q.2)
  rw [zero_add] at hy
  refine (tendsto_klGamma tendsto_klDelta hm (sub_pos.mpr hpq)
    (hy.congr fun ε => (kl_volterra_coord ε _ _ p.2 q.2 _).symm)).congr'
    (hlt.mono fun ε hε => ?_)
  exact (ite_eq_left hε).symm

theorem eventually_klVolterra_le (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (i j : Fin m) {lam : ℝ} (hlam : 0 ≤ lam)
    (hij : x j < x i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero, ∀ u u' : ℝ,
      |klVolterra h t x ε (i, u) (j, u')| ≤ C * Real.exp (-lam * |u - u'|) := by
  obtain ⟨hlt, hm⟩ := tendsto_klWedgeRows_sub h hh t x hij
  obtain ⟨C, hC, hev⟩ := eventually_klGamma_le tendsto_klDelta hm (sub_pos.mpr hij) hlam
  refine ⟨C * Real.exp lam, by positivity, ?_⟩
  have hc := (kl_center h hh t x hij).abs
  rw [abs_zero] at hc
  filter_upwards [hev, hlt, hc.eventually_lt_const one_pos] with ε hε hl hr u u'
  have h1 := hε (klOrigin t (x i) ε + (klDelta ε)⁻¹ * u -
    (klOrigin t (x j) ε + (klDelta ε)⁻¹ * u'))
  rw [kl_volterra_coord] at h1
  rw [klVolterra, ite_eq_left hl, abs_of_nonneg (mul_nonneg (inv_pos.mpr (klDelta_pos ε)).le
    (klGamma_nonneg _ _))]
  refine h1.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  set r := klDelta ε * (klOrigin t (x i) ε - klOrigin t (x j) ε -
    ((nqrWedgeRows h t x ε j - nqrWedgeRows h t x ε i : ℕ) : ℝ))
  have h2 : |u - u'| ≤ |r + (u - u')| + 1 := by
    have h3 := abs_sub (r + (u - u')) r
    rw [add_sub_cancel_left] at h3
    linarith
  have := mul_le_mul_of_nonneg_left h2 hlam
  linarith

end KPZIdentification.RBM.KernelLimit

end
