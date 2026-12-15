/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Orbit tags for the finite square model. -/

@[expose] public section

open scoped BigOperators
namespace C183X
noncomputable section
/-- Interpret true as spin plus one and false as spin minus one. -/
def spin (x : Bool) : ℝ := if x then 1 else -1
/-- The edge weight that is one for agreeing spins and either `t` or its reciprocal for unequal
spins. -/
def edgeTilt (t : ℝ) (x y : Bool) := if x=y then 1 else if y then t else 1/t

theorem tag_pointwise {t : ℝ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) (x y : Bool) :
 spin x = edgeTilt t x y * spin y - (t+1)/(t-1)*(edgeTilt t x y-1) := by
 have hn := sub_ne_zero.mpr h₁
 cases x <;> cases y <;> simp [spin,edgeTilt] <;> field_simp <;> ring

/-- Single-edge transport for two signed masses: the unperturbed masses
agree and the tilted masses agree. Their *tagged* difference is transported,
without postulating equality of the endpoint spin laws. -/
theorem tag_transport {Ω : Type*} [Fintype Ω] (δ : Ω → ℝ) (x y : Ω → Bool)
    {t : ℝ} (h₀ : t ≠ 0) (h₁ : t ≠ 1)
    (hbase : ∑ ω, δ ω = 0) (htilt : ∑ ω, δ ω * edgeTilt t (x ω) (y ω) = 0) :
    ∑ ω, δ ω * spin (x ω) = ∑ ω, δ ω * edgeTilt t (x ω) (y ω) * spin (y ω) := by
 calc
  _ = ∑ ω, (δ ω * edgeTilt t (x ω) (y ω) * spin (y ω) -
          (t+1)/(t-1) * (δ ω * edgeTilt t (x ω) (y ω) - δ ω)) := by
    apply Finset.sum_congr rfl; intro ω _
    rw [tag_pointwise h₀ h₁ (x ω) (y ω)]; ring
  _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,htilt,hbase]; ring

/-- Strict positive bond covariance and clustering make the orbit-implied
harmonic identity impossible. Results for unfair flips are not inferred. -/
theorem orbit_correlation_obstruction {a m : ℝ} (s t : ℕ → ℝ)
    (hs : Filter.Tendsto s Filter.atTop (nhds (m ^ 2)))
    (ht : Filter.Tendsto t Filter.atTop (nhds (m ^ 2)))
    (hpos : m ^ 2 < a) : ¬ ∀ n, 2*a = s n + t n := by
 intro h
 have hlim := tendsto_nhds_unique_of_eventuallyEq (hs.add ht)
   (tendsto_const_nhds (x := 2*a)) (Filter.Eventually.of_forall fun n => (h n).symm)
 linarith
end
end C183X
