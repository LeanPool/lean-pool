/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SobolevSmooth

/-! # Local Sobolev regularity in linear coordinates -/

@[expose] public section

open Set MeasureTheory TemperedDistribution Filter Topology
open scoped ContDiff SchwartzMap
namespace LiYau.Regularity
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure X} [ν.IsAddHaarMeasure] {U : Set X} {u : X → ℝ}
  {e : E ≃L[ℝ] X}
local notation "μ" => (volume : Measure E)

/-- A Sobolev bound for smooth test functions supported in the specified open set. -/
def LocalOrder (e : E ≃L[ℝ] X) (s : ℝ) (U : Set X) (u : X → ℝ) :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ f : Lp ℂ 2 μ, (fun y => ((φ (e y) * u (e y) : ℝ) : ℂ)) =ᵐ[μ] f ∧
      MemSobolev s 2 (f : 𝓢'(E,ℂ))

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ν.IsAddHaarMeasure] in
theorem cutoff_square (i : ∀ K, IsCompact K → K ⊆ U → MemLp u 2 (ν.restrict K))
    {φ : X → ℝ} (c : Continuous φ) (k : HasCompactSupport φ) (j : tsupport φ ⊆ U) :
    MemLp (fun x => φ x * u x) 2 ν := by
  have a := (memLp_indicator_iff_restrict (isClosed_tsupport φ).measurableSet.nullMeasurableSet).mpr
    (i _ k j)
  have h : (fun x => φ x * u x) = fun x => φ x * (tsupport φ).indicator u x := by
    ext x
    by_cases b : x ∈ tsupport φ
    · rw [indicator_of_mem b]
    · rw [image_eq_zero_of_notMem_tsupport b,zero_mul,zero_mul]
  rw [h]
  exact (c.memLp_top_of_hasCompactSupport k ν).fun_mul a

theorem order_zero (e : E ≃L[ℝ] X)
    (i : ∀ K, IsCompact K → K ⊆ U → MemLp u 2 (ν.restrict K)) :
    LocalOrder e 0 U u := by
  intro φ c k j
  have := e.isAddHaarMeasure_map μ
  have m : MemLp (fun x => φ x * u x) 2 ((μ).map e) := by
    rw [Measure.isAddLeftInvariant_eq_smul ((μ).map e) ν]
    exact (cutoff_square i c.continuous k j).smul_measure_nnreal
  have a : MemLp (fun y => ((φ (e y) * u (e y) : ℝ) : ℂ)) 2 μ :=
    (m.comp_of_map e.continuous.aemeasurable).ofReal
  exact ⟨a.toLp _,a.coeFn_toLp.symm,memSobolev_zero_iff.mpr ⟨_,rfl⟩⟩


omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem LocalOrder.mono {s t : ℝ} (a : LocalOrder e s U u) (b : t ≤ s) :
    LocalOrder e t U u := by
  intro φ c k j
  obtain ⟨f,i,m⟩ := a φ c k j
  exact ⟨f,i,m.mono b⟩

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem bootstrap {δ : ℝ} (p : 0 < δ) (a : LocalOrder e 0 U u)
    (gain : ∀ s ≥ 0, LocalOrder e s U u → LocalOrder e (s + δ) U u) :
    ∀ s, LocalOrder e s U u := by
  have iter (n : ℕ) : LocalOrder e (n * δ) U u := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact gain _ (by positivity) ih
  intro s
  obtain ⟨n,j⟩ := exists_nat_gt (s / δ)
  exact (iter n).mono ((div_lt_iff₀ p).mp j).le

omit [FiniteDimensional ℝ X] in
theorem cutoff_smooth (ν : Measure X) [ν.IsAddHaarMeasure] (a : ∀ s, LocalOrder e s U u)
    {φ : X → ℝ} (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (j : tsupport φ ⊆ U) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ (fun x => φ x * u x) =ᵐ[ν] g := by
  obtain ⟨f,b,_⟩ := a 0 φ c k j
  have m (s : ℝ) : MemSobolev s 2 (f : 𝓢'(E,ℂ)) := by
    obtain ⟨v,l,r⟩ := a s φ c k j
    rwa [show f = v from Lp.ext (b.symm.trans l)]
  obtain ⟨g,d,q⟩ := smooth_rep f m
  have t := e.symm.isAddHaarMeasure_map ν
  have r : QuasiMeasurePreserving e.symm ν μ := by
    refine ⟨e.symm.continuous.aemeasurable,?_⟩
    rw [Measure.isAddLeftInvariant_eq_smul (ν.map e.symm) μ]
    intro s hs
    simp [hs]
  refine ⟨fun x => (g (e.symm x)).re,Complex.reCLM.contDiff.comp
    (d.comp e.symm.contDiff),?_⟩
  filter_upwards [r.ae (b.trans q)] with x i
  simpa using congrArg Complex.re i

end
end LiYau.Regularity
