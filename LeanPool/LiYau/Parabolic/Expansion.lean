/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Phase

/-! # Exact second-order expansion of the conjugated adjoint -/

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

theorem wave_second (v : Field J X) (p : P) (r : ℝ) (c : ContDiff ℝ ∞ f) (z : D) :
    along (space v) (along (space v) (wave p r * f)) z =
      wave p r z * (along (space v) (along (space v) f) z +
        r * (along (space v) (symbol v p * f) z + symbol v p z * along (space v) f z) +
        r^2 * (symbol v p z ^ 2 * f z)) := by
  have a : ContDiff ℝ ∞ (symbol v p) :=
    (symbol_smooth v).comp (contDiff_const.prodMk contDiff_id)
  have b := along_smooth (space_smooth v) c
  have l : ContDiff ℝ ∞ (fun _ : D => (r : ℂ)) := contDiff_const
  have h : ContDiff ℝ ∞ (symbol v p * f) := a.mul c
  have j : ContDiff ℝ ∞ ((fun _ : D => (r : ℂ)) * (symbol v p * f)) := l.mul h
  have k : ContDiff ℝ ∞ (along (space v) f + (fun _ => (r : ℂ)) * (symbol v p * f)) := b.add j
  rw [wave_first v p r c,wave_first v p r k]
  simp only [Pi.mul_apply,Pi.add_apply,along_add _ b j,along_mul _ l h]
  have t : along (space v) (fun _ => (r : ℂ)) z = 0 := by simp [along]
  rw [t]
  ring

variable [Fintype ι]
/-- The principal parabolic symbol from the time frequency and the squared horizontal symbols. -/
def principal (Y : ι → Field J X) (p : P) (z : D) : ℂ :=
  Complex.I * p.1 + ∑ i, symbol (Y i) p z ^ 2

variable [FiniteDimensional ℝ X]
/-- The first-order amplitude terms after applying the parabolic operator to the oscillatory
test. -/
def first (Y : ι → Field J X) (p : P) (f : D → ℂ) (z : D) : ℂ :=
  ∑ i, (along (space (Y i)) (symbol (Y i) p * f) z +
    symbol (Y i) p z * along (space (Y i)) f z -
    (euclideanCorrection Y i z.2 : ℂ) * (symbol (Y i) p z * f z))

theorem expansion (Y : ι → Field J X) (p : P) (r : ℝ) (c : ContDiff ℝ ∞ f) (z : D) :
    adj Y (wave p r * f) z = wave p r z * (adj Y f z +
      r * first Y p f z + r^2 * (principal Y p z * f z)) := by
  rw [adj,along_mul _ (wave_smooth p r) c,wave_time,adj,first,principal]
  simp only [add_mul,mul_add,Finset.mul_sum,Finset.sum_mul]
  have e : ∀ i, along (space (Y i)) (along (space (Y i)) (wave p r * f)) z -
        (euclideanCorrection Y i z.2 : ℂ) * along (space (Y i)) (wave p r * f) z =
      wave p r z * (along (space (Y i)) (along (space (Y i)) f) z -
        (euclideanCorrection Y i z.2 : ℂ) * along (space (Y i)) f z) +
      wave p r z * (r * (along (space (Y i)) (symbol (Y i) p * f) z +
        symbol (Y i) p z * along (space (Y i)) f z -
        (euclideanCorrection Y i z.2 : ℂ) * (symbol (Y i) p z * f z))) +
      wave p r z * (r^2 * (symbol (Y i) p z ^ 2 * f z)) := by
    intro i
    rw [wave_second _ _ _ c,wave_first _ _ _ c]
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  simp_rw [e,Finset.sum_add_distrib]
  ring

end
end LiYau.VectorForm.Parabolic
