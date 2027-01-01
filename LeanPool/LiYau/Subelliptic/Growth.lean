/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Rate
public import LeanPool.LiYau.Subelliptic.Heat

/-! # Scale-dependent L² estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable {u v : ℝ → 𝓓_{K}(E, ℝ)} {s t : ℝ}

variable (ν) in
/-- A power growth bound on the L² size of a parameterized test function. -/
def Growth (s : ℝ) (u : F) := Rate s (fun r => size ν (u r))

/-- Apply the given vector field to each member of the parameterized test family. -/
def act (Z : VF E) (u : F) : F := fun r => diff Z (u r)
/-- Divide each member of the family by its parameter, shifting its order down by one. -/
def lower (u : F) : F := fun r => r⁻¹ • u r

theorem Growth.add (a : Growth ν s u) (b : Growth ν s v) : Growth ν s (u+v) := by
  apply Rate.le (Rate.add a b)
  intro r
  rw [abs_of_nonneg (size_pos _)]
  exact size_add _ _

theorem Growth.mono (a : Growth ν s u) (h : s ≤ t) : Growth ν t u := Rate.mono a h

theorem Growth.dot (a : Growth ν s u) (b : Growth ν t v) :
    Rate (s+t) (fun r => Subelliptic.dot ν (u r) (v r)) :=
  Rate.le (Rate.mul a b) (fun _ => schwarz _ _)

theorem Growth.coeff (a : Growth ν s u) (c : Coeff E) :
    Growth ν s (fun r => mul c (u r)) := by
  obtain ⟨B,_,h⟩ := size_mul (K := K) (ν := ν) c
  apply Rate.le (Rate.const_mul a B)
  intro r
  rw [abs_of_nonneg (size_pos _)]
  exact h _

theorem Growth.unscale (a : Growth ν s (lower u)) : Growth ν (1+s) u := by
  obtain ⟨C,p,h⟩ := a
  refine ⟨C,p,fun r j => ?_⟩
  have t := h r j
  have z : 0 < r := by linarith
  dsimp only [lower] at t
  rw [size_smul,abs_of_pos (inv_pos.mpr z),abs_mul,abs_of_pos (inv_pos.mpr z),
    inv_mul_le_iff₀ z] at t
  rw [Real.rpow_add z,Real.rpow_one,mul_left_comm C]
  exact t

variable [FiniteDimensional ℝ E] [Fintype ι] {X : ι → VF E} {T : VF E}
  {h : ι → ℝ → 𝓓_{K}(E, ℝ)}

theorem horizontal (p : ∀ r, Equation T X (u r) (v r) (fun i => h i r))
    (a : Growth ν s u) (b : Growth ν s v) (c : ∀ i, Growth ν s (h i)) (i : ι) :
    Growth ν s (act (X i) u) := by
  have l := Rate.sum fun j => ((Rate.sq (c j)).const_mul 2).add
    ((Rate.sq (a.coeff (divergence (X j)))).const_mul 2)
  have k := ((((Rate.sq b).add (Rate.sq a)).add
    (Rate.sq (a.coeff (divergence T)))).add l).const_mul 2
  apply Rate.of_sq (t := s+s) _ le_rfl
  apply k.le
  intro r
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (p r).horizontal i

end
end LiYau.Subelliptic
