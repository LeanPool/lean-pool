/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Source

/-! # Passing the weak equation to the space of smoothings -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} {w : E → ℝ} (i : IntegrableOn w K ν)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)


variable [Fintype ι] {T : VF E} {X : ι → VF E} {q : ι → Coeff E}

/-- The distributional equation obtained by integrating against adjoint tests. -/
def Weak (K : TopologicalSpace.Compacts E) (ν : Measure E) (w : E → ℝ)
    (T : VF E) (X : ι → VF E) (q : ι → Coeff E) :=
  ∀ f : 𝓓_{K}(E, ℝ), (∫ y in K, w y * adj T X q f y ∂ν) = 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_sum (f : ι → D) (x : E) : (∑ j, f j) x = ∑ j, f j x := by
  classical
  suffices ∀ S : Finset ι, (∑ j ∈ S, f j) x = ∑ j ∈ S, f j x from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s t ih => rw [Finset.sum_insert t,Finset.sum_insert t,← ih]; rfl

include i

theorem lift_second (V : VF E) (h : Admissible K a) (r : ℝ) (x : E) :
    diff V (diff V (lift i h r)) x =
      average K ν w (derivK (left V) (derivK (left V) a) r) x := by
  rw [diff_apply,show (diff V (lift i h r) : E → ℝ) = _ from funext (lift_diff i V h r)]
  exact average_diff i V (smoothK (smoothL V) (h.smooth r)) x

theorem avg_int {g : (B) → ℝ} (c : ContDiff ℝ ∞ g) (x : E) :
    IntegrableOn (fun y => w y * g (x,y)) K ν :=
  weighted_integrable i (c.continuous.comp (continuous_const.prodMk continuous_id))

theorem resolve (p : Weak K ν w T X q) : Resolves T X (space i) := by
  rintro _ ⟨a,h,rfl⟩
  refine ⟨lift i (h.sourceK T X q),⟨_,_,rfl⟩,fun j => lift i (h.fluxK (X j) (q j)),
    fun j => ⟨_,_,rfl⟩,fun r => ?_⟩
  ext x
  have t := p (slice h r x)
  have f := avg_int i ((h.sourceK T X q).smooth r) x
  have g (j : ι) := avg_int i (smoothK (smoothL (X j)) ((h.fluxK (X j) (q j)).smooth r)) x
  have d (j : ι) := avg_int i (smoothK (smoothL (X j))
    (smoothK (smoothL (X j)) (h.smooth r))) x
  have m := avg_int i (smoothK (smoothL T) (h.smooth r)) x
  simp only [slice_adj,mul_add,mul_sub,Finset.mul_sum] at t
  have G := integrable_finsetSum (μ := ν.restrict K) Finset.univ (fun j _ => g j)
  have D₂ := integrable_finsetSum (μ := ν.restrict K) Finset.univ (fun j _ => d j)
  erw [integral_sub (Integrable.add (Integrable.add f G) D₂) m,
    integral_add (Integrable.add f G) D₂, integral_add f G,
    integral_finsetSum _ (fun j _ => g j),integral_finsetSum _ (fun j _ => d j)] at t
  simp only [show ∀ u v : D, (u - v) x = u x - v x from fun _ _ => rfl,
    show ∀ u v : D, (u + v) x = u x + v x from fun _ _ => rfl,test_sum,lift_second,lift_diff,
    lift_apply,average]
  linarith only [t]


/-- All differentiated regularizations enjoy one common positive fractional gain. -/
theorem gain [ν.IsAddHaarMeasure] (p : Weak K ν w T X q) (b : Rank T X K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Order ν (n * (1-ε)) (tower (space i) n) :=
  iterate_gain b (scalable i) (stable i) (resolve i p) (order i)

end Localizer
end
end LiYau.Subelliptic
