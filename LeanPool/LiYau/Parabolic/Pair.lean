/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Principal
public import LeanPool.LiYau.Parabolic.Family
public import LeanPool.LiYau.SobolevLocal

/-! # Uniform bounds for localized oscillatory integrals -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}
variable {K : Set (ℝ × X)} {A B : (ℝ × (X →L[ℝ] ℝ)) → (ℝ × X) → ℂ}
variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {w : ℝ → X → ℝ} {T : ℝ} {U : Set X}
local notation "Λ" => (Measure.prod (volume : Measure ℝ) ν)

/-- The integral pairing of a solution with the parameterized oscillatory test function. -/
def pair (ν : Measure X) (w : ℝ → X → ℝ) (A : P → D → ℂ) (p : P) (r : ℝ) :=
  ∫ z, wave p r z * A p z * (w.uncurry z : ℂ) ∂(Measure.prod (volume : Measure ℝ) ν)

variable [Fintype ι]

theorem localized (q : ChartEquation ν Y T U w) (k : IsCompact K)
    (j : K ⊆ Ioo 0 T ×ˢ U) :
    Integrable (K.indicator w.uncurry) Λ := by
  have : IsFiniteMeasure ((Λ).restrict K) := ⟨by simpa using k.measure_lt_top (μ := Λ)⟩
  have b := (q.1 K k j).integrable (by norm_num)
  exact (integrable_indicator_iff k.measurableSet).mpr b

theorem Family.integrable (a : Family K A) (q : ChartEquation ν Y T U w)
    (k : IsCompact K) (j : K ⊆ Ioo 0 T ×ˢ U) (p : P) (r : ℝ) :
    Integrable (fun z => wave p r z * A p z * (w.uncurry z : ℂ)) Λ := by
  have c := ((wave_smooth p r).mul (a.slice p)).continuous
  have s : HasCompactSupport (A p) := k.of_isClosed_subset (isClosed_tsupport _) (a.2 p)
  obtain ⟨C,m⟩ := (s.mul_left (f := wave p r)).exists_bound_of_continuous c
  have l := (localized q k j).ofReal.bdd_mul c.aestronglyMeasurable (ae_of_all _ m)
  apply l.congr
  filter_upwards with z
  by_cases b : z ∈ K
  · simp [b]
  have e : A p z = 0 := image_eq_zero_of_notMem_tsupport (mt (@a.2 p z) b)
  simp [e]


theorem Family.bound (a : Family K A) (q : ChartEquation ν Y T U w)
    (k : IsCompact K) (j : K ⊆ Ioo 0 T ×ˢ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ directions X, ∀ r : ℝ, ‖pair ν w A p r‖ ≤ C := by
  obtain ⟨M,h⟩ := ((compact_directions X).prod k).exists_bound_of_continuousOn
    a.1.continuous.continuousOn
  have b := (localized q k j).norm.const_mul |M|
  refine ⟨∫ z, |M| * ‖K.indicator w.uncurry z‖ ∂Λ, integral_nonneg (fun z => by positivity),?_⟩
  intro p i r
  apply norm_integral_le_of_norm_le b
  filter_upwards with z
  rw [norm_mul,norm_mul,wave_norm,one_mul,Complex.norm_real]
  by_cases t : z ∈ K
  · rw [indicator_of_mem t]
    exact mul_le_mul_of_nonneg_right ((h (p,z) ⟨i,t⟩).trans (le_abs_self M)) (norm_nonneg _)
  have e : A p z = 0 := image_eq_zero_of_notMem_tsupport (mt (@a.2 p z) t)
  simp [e,t]

theorem Family.identity (a : Family K A) (q : ChartEquation ν Y T U w)
    (k : IsCompact K) (j : K ⊆ Ioo 0 T ×ˢ U) (p : P) (r : ℝ) :
    pair ν w (fun p => adj Y (A p)) p r +
    r * pair ν w (fun p => first Y p (A p)) p r +
    (r : ℂ)^2 * pair ν w (fun p => principal Y p * A p) p r = 0 := by
  have h : tsupport (wave p r * A p) ⊆ K := by
    refine Subset.trans ?_ (a.2 p)
    exact closure_mono fun _ i => right_ne_zero_of_mul i
  have e := adj_integral q (f := wave p r * A p)
    ((wave_smooth p r).mul (a.slice p)) (k.of_isClosed_subset (isClosed_tsupport _) h) (h.trans j)
  have m := (a.adjoint Y).integrable q k j p r
  have n := ((a.lower Y).integrable q k j p r).const_mul (r : ℂ)
  have b := ((a.mul (principal_smooth Y)).integrable q k j p r).const_mul ((r : ℂ)^2)
  unfold pair
  rw [← integral_const_mul,← integral_const_mul,← integral_add m n,← integral_add (m.fun_add n) b]
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards with z
  simp only [Pi.mul_apply,expansion Y p r (a.slice p)]
  ring

end
end LiYau.VectorForm.Parabolic
