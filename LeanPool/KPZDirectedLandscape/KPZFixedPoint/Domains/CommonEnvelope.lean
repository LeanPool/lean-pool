/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
public import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.HitProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A uniform envelope on the tagged upper half-lines

The vertical contour supplies decay in both observation heights. Increasing
exponential multipliers also give decay for each forward heat entry, by completing
the square in the height difference.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem domain_heat_entry_bound {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (α : Fin m → ℝ) (ε B : ℝ) (i j : Fin m)
    (hα : i < j → 2 * ε ≤ α j - α i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, B ≤ v →
      Real.exp (α i * u - α j * v) * ‖orderedHeat ξ hξ i j u v‖ ≤
        C * Real.exp (-ε * (u + v)) := by
  by_cases hij : i < j
  · let Δ := ξ j - ξ i
    let T := 4 * Δ
    let q := α i + ε
    let D := (α i - α j + 2 * ε) * B + T * q ^ 2 / 4
    have hΔ : 0 < Δ := sub_pos.mpr (hξ hij)
    have hT : 0 < T := by dsimp [T]; positivity
    have hden : 0 < Real.sqrt (4 * Real.pi * Δ) :=
      Real.sqrt_pos.mpr (by positivity)
    refine ⟨Real.exp D / Real.sqrt (4 * Real.pi * Δ), by positivity, fun u v hv => ?_⟩
    rw [orderedHeat, dite_eq_left hij]
    change Real.exp (α i * u - α j * v) *
      ‖Real.exp (-((u - v) ^ 2) / T) / Real.sqrt (4 * Real.pi * Δ)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      ← Real.exp_add, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hden.le
    apply Real.exp_le_exp.mpr
    have hquad : q * (u - v) - (u - v) ^ 2 / T ≤ T * q ^ 2 / 4 := by
      apply le_of_sub_nonneg
      calc
        0 ≤ (u - v - T * q / 2) ^ 2 / T := div_nonneg (sq_nonneg _) hT.le
        _ = _ := by field_simp [hT.ne']; ring
    have hlin := mul_le_mul_of_nonpos_left hv (show α i - α j + 2 * ε ≤ 0 by
      linarith only [hα hij])
    dsimp only [D, q]
    rw [neg_div]
    dsimp only [q] at hquad
    linarith only [hquad, hlin]
  · refine ⟨0, le_rfl, fun u v _ => ?_⟩
    simp only [orderedHeat, dite_eq_right hij, norm_zero, mul_zero, zero_mul, le_refl]

private theorem domain_exp_integrable {m : ℕ} (b : Fin m → ℝ)
    (B ε C : ℝ) (hB : ∀ i, B ≤ b i) (hε : 0 < ε) :
    Integrable (fun u : Fin m × ℝ => (C * Real.exp (-ε * u.2)) * Real.exp (-ε * u.2))
      (fredholmMeasure b) := by
  have ht : IntegrableOn (fun v : ℝ => Real.exp ((-(2 * ε)) * v)) (Ioi B) :=
    integrableOn_exp_mul_Ioi (by linarith only [hε]) B
  have hc : Integrable (fun _ : Fin m => C) Measure.count := integrable_const _
  have hp := hc.mul_prod ht
  change Integrable _ ((Measure.count.prod volume).restrict {u | b u.1 < u.2})
  have hs : {u : Fin m × ℝ | b u.1 < u.2} ⊆ univ ×ˢ Ioi B :=
    fun u hu => ⟨mem_univ _, (hB u.1).trans_lt hu⟩
  rw [← Measure.restrict_univ (μ := (Measure.count : Measure (Fin m))), Measure.prod_restrict] at hp
  refine (hp.mono_measure (Measure.restrict_mono hs le_rfl)).congr (Eventually.of_forall fun u
    => ?_)
  dsimp only
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem domain_heat_bound {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (α : Fin m → ℝ) (ε B : ℝ) (hα : ∀ i j, i < j → 2 * ε ≤ α j - α i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Fin m × ℝ), B ≤ v.2 →
      Real.exp (α u.1 * u.2 - α v.1 * v.2) * ‖orderedHeat ξ hξ u.1 v.1 u.2 v.2‖ ≤
        C * Real.exp (-ε * (u.2 + v.2)) := by
  classical
  choose H hH hHeat using fun (i j : Fin m) => domain_heat_entry_bound ξ hξ α ε B i j (hα i j)
  let C := ∑ p : Fin m × Fin m, H p.1 p.2
  refine ⟨C, Finset.sum_nonneg fun p _ => hH p.1 p.2, fun u v hv => ?_⟩
  have hc : H u.1 v.1 ≤ C :=
    Finset.single_le_sum (f := fun p : Fin m × Fin m => H p.1 p.2)
      (fun p _ => hH p.1 p.2) (Finset.mem_univ (u.1, v.1))
  exact (hHeat u.1 v.1 u.2 v.2 hv).trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)

private theorem domain_adjust_decay {m : ℕ} (α : Fin m → ℝ) (d ε B A : ℝ)
    (hA : 0 ≤ A) (hα₀ : ∀ i, 0 ≤ α i) (hα₁ : ∀ i, α i + ε ≤ d) (hεd : ε ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Fin m × ℝ), B ≤ u.2 → B ≤ v.2 →
      Real.exp (α u.1 * u.2 - α v.1 * v.2) * (A * Real.exp (-d * (u.2 + v.2))) ≤
        C * Real.exp (-ε * (u.2 + v.2)) := by
  classical
  let I (i j : Fin m) := A * Real.exp ((α i - d + ε) * B + (-α j - d + ε) * B)
  have hI₀ (i j : Fin m) : 0 ≤ I i j := by dsimp [I]; positivity
  let C := ∑ p : Fin m × Fin m, I p.1 p.2
  refine ⟨C, Finset.sum_nonneg fun p _ => hI₀ p.1 p.2, fun u v hu hv => ?_⟩
  have hc : I u.1 v.1 ≤ C :=
    Finset.single_le_sum (f := fun p : Fin m × Fin m => I p.1 p.2)
      (fun p _ => hI₀ p.1 p.2) (Finset.mem_univ (u.1, v.1))
  have hlin₁ := mul_le_mul_of_nonpos_left hu (show α u.1 - d + ε ≤ 0 by
    linarith only [hα₁ u.1])
  have hlin₂ := mul_le_mul_of_nonpos_left hv (show -α v.1 - d + ε ≤ 0 by
    linarith only [hα₀ v.1, hεd])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  dsimp only [I]
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hlin₁, hlin₂])) hA

private theorem domain_exp_rates {m : ℕ} {d : ℝ} (hd : 0 < d) :
    ∃ (ε : ℝ) (α : Fin m → ℝ), 0 < ε ∧ ε ≤ d ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, α i + ε ≤ d) ∧ ∀ i j, i < j → 2 * ε ≤ α j - α i := by
  let ε := d / (4 * ((m : ℝ) + 1))
  let α (i : Fin m) := 2 * ((i.val : ℝ) + 1) * ε
  have hε : 0 < ε := div_pos hd (by positivity)
  have heq : 4 * ((m : ℝ) + 1) * ε = d := mul_div_cancel₀ _ (by positivity)
  have hm : 0 ≤ (m : ℝ) * ε := by positivity
  refine ⟨ε, α, hε, by linarith only [hm, heq, hε], fun i => by dsimp [α]; positivity, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) ≤ m := Nat.cast_le.mpr i.isLt.le
    have hh := mul_le_mul_of_nonneg_right hi hε.le
    dsimp only [α]
    linarith only [hh, hm, heq, hε]
  · intro i j hij
    have hj : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hh := mul_le_mul_of_nonneg_right hj hε.le
    dsimp only [α]
    linarith only [hh]

/-- The uniform envelope can be chosen with a measurable scalar multiplier. -/
theorem exists_mqrExtendedKernel_measurable_envelope {m : ℕ} (n : ℕ) (R M : ℝ)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    ∃ (d : Fin m × ℝ → ℝˣ) (a c : Fin m × ℝ → ℝ),
      Measurable (fun u => (d u : ℝ)) ∧
      (∀ u, 0 ≤ a u) ∧ (∀ u, 0 ≤ c u) ∧
      Integrable (fun u => a u * c u) (fredholmMeasure b) ∧
      ∀ h : FiniteWedge, h.sites.card ≤ n →
        (∀ y : h.sites, |y.val| ≤ R ∧ h.height y ≤ M) →
        ∀ u v, b u.1 < u.2 → b v.1 < v.2 →
          ‖Fredholm.conjugate d (mqrExtendedKernel h r ξ hξ) u v‖ ≤ a u * c v := by
  classical
  obtain ⟨d, C, hd, hC, hAnchor, hbound⟩ := exists_mqrHeightIntegrand_envelope n R M r ξ
  obtain ⟨ε, α, hε, hεd, hα₀, hα₁, hgap⟩ := domain_exp_rates (m := m) hd
  let B := -(∑ i, |b i|)
  have hB (i : Fin m) : B ≤ b i := by
    have hh := Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg (b j))
      (Finset.mem_univ i)
    exact (neg_le_neg hh).trans (neg_abs_le (b i))
  obtain ⟨Heat, hHeat₀, hHeat⟩ := domain_heat_bound ξ hξ α ε B hgap
  let A := C * ∫ z : ℝ, Real.exp (-d * |z|)
  have hA : 0 ≤ A := mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le)
  obtain ⟨Airy, hAiry₀, hAiry⟩ := domain_adjust_decay α d ε B A hA hα₀ hα₁ hεd
  let weight (u : Fin m × ℝ) := Units.mk0 (Real.exp (α u.1 * u.2)) (Real.exp_ne_zero _)
  have hαm : Measurable α := Measurable.of_discrete
  have hw : Measurable (fun u => (weight u : ℝ)) := by
    change Measurable (fun u : Fin m × ℝ => Real.exp (α u.1 * u.2))
    fun_prop
  refine ⟨weight, fun u => (Airy + Heat) * Real.exp (-ε * u.2),
    fun v => Real.exp (-ε * v.2), hw, fun _ => by positivity, fun _ => by positivity,
    domain_exp_integrable b B ε _ hB hε, fun h hn hh u v hu hv => ?_⟩
  have huB : B ≤ u.2 := (hB u.1).trans hu.le
  have hvB : B ≤ v.2 := (hB v.1).trans hv.le
  let Z := Real.exp (-ε * (u.2 + v.2))
  let L := Real.exp (α u.1 * u.2 - α v.1 * v.2)
  have hL : 0 ≤ L := (Real.exp_pos _).le
  let K := ∫ z, mqrHeightIntegrand h r ξ u v z
  have hK : ‖K‖ ≤ A * Real.exp (-d * (u.2 + v.2)) := by
    calc
      _ ≤ ∫ z, ‖mqrHeightIntegrand h r ξ u v z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (C * Real.exp (-d * (u.2 + v.2))) * Real.exp (-d * |z|) :=
        integral_mono (integrable_mqr_heightIntegrand h r ξ u v).norm
          (hAnchor.const_mul _) (hbound h hn hh u v)
      _ = _ := by rw [integral_const_mul]; dsimp only [A]; ring
  have hAK : L * ‖K‖ ≤ Airy * Z := by
    exact (mul_le_mul_of_nonneg_left hK hL).trans (hAiry u v huB hvB)
  have hHK : L * ‖orderedHeat ξ hξ u.1 v.1 u.2 v.2‖ ≤ Heat * Z := hHeat u v hvB
  have hconj : Fredholm.conjugate weight (mqrExtendedKernel h r ξ hξ) u v =
      L * (K - orderedHeat ξ hξ u.1 v.1 u.2 v.2) := by
    simp only [Fredholm.conjugate, weight, Units.val_mk0,
      ← Real.exp_neg, mqrExtendedKernel, L, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hconj, norm_mul, Real.norm_of_nonneg hL]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL).trans ?_
  rw [mul_add]
  refine (add_le_add hAK hHK).trans_eq ?_
  dsimp only [Z]
  rw [← add_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem exists_mqrExtendedKernel_common_envelope {m : ℕ} (n : ℕ) (R M : ℝ)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    ∃ (d : Fin m × ℝ → ℝˣ) (a c : Fin m × ℝ → ℝ),
      (∀ u, 0 ≤ a u) ∧ (∀ u, 0 ≤ c u) ∧
      Integrable (fun u => a u * c u) (fredholmMeasure b) ∧
      ∀ h : FiniteWedge, h.sites.card ≤ n →
        (∀ y : h.sites, |y.val| ≤ R ∧ h.height y ≤ M) →
        ∀ u v, b u.1 < u.2 → b v.1 < v.2 →
          ‖Fredholm.conjugate d (mqrExtendedKernel h r ξ hξ) u v‖ ≤ a u * c v := by
  obtain ⟨d, a, c, _, h⟩ := exists_mqrExtendedKernel_measurable_envelope n R M r ξ b hξ
  exact ⟨d, a, c, h⟩

end KPZDirectedLandscape.KPZFixedPoint
