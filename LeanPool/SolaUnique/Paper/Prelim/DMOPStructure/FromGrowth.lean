/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.DMOPStructure
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Growth and vanishing at the origin give (DMOP-structure) (`eq:DMOP-structure#from-growth`)

In the paper: the assumptions (DMOP-structure) "are satisfied, with `κ₀ ≡ 1`, by every
vector field satisfying (growth) and vanishing at the origin, as it follows from `(growth)₂` with
`z₂ = 0`". The constants are the original `ν₀ = ν`, `Λ₀ = Λ`. The function `κ₀ ≡ 1` lies in
`L^{p'}(Ω)` because `Ω` is bounded (standing assumption); connectedness and the
Lipschitz boundary are not used and are not assumed.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:DMOP-structure#from-growth`: a Carathéodory field satisfying (growth)
with `a(x,0) = 0` a.e. satisfies (DMOP-structure) with `ν₀ = ν`, `Λ₀ = Λ` and `κ₀ ≡ 1`. -/
theorem eq_DMOP_structure.from_growth {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0) :
    SatisfiesDMOPStructure Ω p hp hpn a ν Λ (fun _ => 1) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  refine ⟨ha, hν, hνΛ.le, memLp_const 1, ?_⟩
  unfold SatisfiesGrowth at hgrowth
  filter_upwards [hgrowth, ha0] with x hx hx0
  refine ⟨zero_le_one, ?_, ?_⟩
  · intro z
    refine ⟨?_, (hx z z 0).1⟩
    simpa only [hx0, sub_zero] using (hx z z 0).2
  · intro z₁ z₂ hne
    have hlen : 0 < len (z₁ - z₂) :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (norm_le_len (z₁ - z₂))
    exact (mul_pos hν (Real.rpow_pos_of_pos hlen p)).trans_le (hx z₁ z₁ z₂).2

end PLaplace.Paper

end
