/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Space

/-! # Uniform subelliptic gain for normalized weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
variable {H : ℝ → ℝ → (E × E) → ℝ}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} {w : ℝ → E → ℝ} (i : ∀ r, IntegrableOn (w r) K ν)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)

variable [Fintype ι] {T : Fields E} {X : ι → Fields E} {q : ι → Coefficients E}

open Subelliptic.Localizer (Weak slice avg_int smoothK smoothL slice_adj test_sum lift_second
  lift_diff lift_apply average)

theorem equation {w : E → ℝ} (l : IntegrableOn w K ν)
    {T : VF E} {X : ι → VF E} {q : ι → Coeff E} (p : Weak K ν w T X q)
    (h : Localizer.Admissible K a) (r : ℝ) :
    Equation T X (Localizer.lift l h r) (Localizer.lift l (h.sourceK T X q) r)
      (fun j => Localizer.lift l (h.fluxK (X j) (q j)) r) := by
  ext x
  have t := p (slice h r x)
  have f := avg_int l ((h.sourceK T X q).smooth r) x
  have g (j : ι) := avg_int l (smoothK (smoothL (X j)) ((h.fluxK (X j) (q j)).smooth r)) x
  have d (j : ι) := avg_int l (smoothK (smoothL (X j))
    (smoothK (smoothL (X j)) (h.smooth r))) x
  have m := avg_int l (smoothK (smoothL T) (h.smooth r)) x
  simp only [slice_adj,mul_add,mul_sub,Finset.mul_sum] at t
  have G := integrable_finsetSum (μ := ν.restrict K) Finset.univ (fun j _ => g j)
  have D₂ := integrable_finsetSum (μ := ν.restrict K) Finset.univ (fun j _ => d j)
  erw [integral_sub (Integrable.add (Integrable.add f G) D₂) m,
    integral_add (Integrable.add f G) D₂, integral_add f G,
    integral_finsetSum _ (fun j _ => g j),integral_finsetSum _ (fun j _ => d j)] at t
  simp only [show ∀ u v : D, (u - v) x = u x - v x from fun _ _ => rfl,
    show ∀ u v : D, (u + v) x = u x + v x from fun _ _ => rfl,test_sum,lift_second,lift_diff,
    lift_apply,Localizer.average]
  linarith only [t]

theorem resolve (p : ∀ r, Weak K ν (w r) (T.val r) (fun k => (X k).val r)
    (fun k => (q k).val r)) : Resolves T X (space i) := by
  rintro _ ⟨H,h,rfl⟩
  refine ⟨lift i (h.source T X q),⟨_,_,rfl⟩,fun j => lift i (h.flux (X j) (q j)),
    fun j => ⟨_,_,rfl⟩,fun r => ?_⟩
  exact equation (i r) (p r) (h.each r) r

theorem gain [ν.IsAddHaarMeasure] (p : ∀ r, Weak K ν (w r) (T.val r)
    (fun k => (X k).val r) (fun k => (q k).val r)) (b : Rank T X K)
    (m : ∀ r, (∫ y in K, |w r y| ∂ν) ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Order ν (n * (1-ε)) (tower (space i) n) :=
  iterate_gain b (scalable i) (stable i) (resolve i p) (order i m)

end
end LiYau.Varying
