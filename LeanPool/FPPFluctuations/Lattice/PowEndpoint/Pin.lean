/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! Deterministic confinement and comparison of the two pinned endpoint costs. -/

public section

namespace FPPLattice

open CurvatureVariance
open scoped ENNReal

/-- The strip cost between heights on the opposite faces, expressed in reals. -/
@[expose] noncomputable def powEndpointTime (n : ℕ) (ω : Config 1) (k y : ℤ) : ℝ :=
  (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal

theorem pow_endpoint_time_coe {n : ℕ} (hn : 2 ≤ n) (ω : Config 1) (k y : ℤ) :
    (powEndpointTime n ω k y : EReal) = stripTime 0 n ω (vtx 0 k) (vtx n y) :=
  EReal.coe_ennreal_toReal (stripTime_lt_top (by exact_mod_cast hn) ω
    (show InStrip 0 n (vtx 0 k) from ⟨le_rfl, Int.natCast_nonneg n⟩)
    (show InStrip 0 n (vtx n y) from ⟨Int.natCast_nonneg n, le_rfl⟩)).ne

/-- A competitor in the reversed minimum bounds the point-cost increment when
an upper start attains the reversed minimum at the pin. -/
theorem pow_endpoint_increment_ge {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {k s a y : ℤ} (hks : k < s) (hay : a < y) (q : ℝ)
    (ha : powLinearCost n q a ω =
      ((powEndpointTime n ω s a + q * ((s : ℝ) - a) : ℝ) : EReal))
    (hy : ∃ r : ℝ, powLinearCost n q y ω = (r : EReal)) :
    (powLinearCost n q y ω).toReal - (powLinearCost n q a ω).toReal +
      q * ((y : ℝ) - a) ≤ powEndpointTime n ω k y - powEndpointTime n ω k a := by
  obtain ⟨r, hr⟩ := hy
  have hh : powLinearCost n q y ω ≤
    (stripTime 0 n ω (vtx 0 s) (vtx n y) : EReal) + ↑(q * ((s : ℝ) - y)) := iInf_le _ s
  rw [hr, ← pow_endpoint_time_coe hn, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  have hm := pow_stripTime_toReal_add_le_of_lt hn ω hks hay
  change powEndpointTime n ω k a + powEndpointTime n ω s y ≤
    powEndpointTime n ω k y + powEndpointTime n ω s a at hm
  rw [hr, ha, EReal.toReal_coe, EReal.toReal_coe]
  linarith only [hh, hm]

/-- The corresponding increment bound below the pin uses a lower optimizing start. -/
theorem pow_endpoint_increment_ge_left {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {k s a y : ℤ} (hsk : s < k) (hya : y < a) (q : ℝ)
    (ha : powLinearCost n q a ω =
      ((powEndpointTime n ω s a + q * ((s : ℝ) - a) : ℝ) : EReal))
    (hy : ∃ r : ℝ, powLinearCost n q y ω = (r : EReal)) :
    (powLinearCost n q y ω).toReal - (powLinearCost n q a ω).toReal +
      q * ((y : ℝ) - a) ≤ powEndpointTime n ω k y - powEndpointTime n ω k a := by
  obtain ⟨r, hr⟩ := hy
  have hh : powLinearCost n q y ω ≤
    (stripTime 0 n ω (vtx 0 s) (vtx n y) : EReal) + ↑(q * ((s : ℝ) - y)) := iInf_le _ s
  rw [hr, ← pow_endpoint_time_coe hn, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  have hm := pow_stripTime_toReal_add_le_of_lt hn ω hsk hya
  change powEndpointTime n ω s y + powEndpointTime n ω k a ≤
    powEndpointTime n ω s a + powEndpointTime n ω k y at hm
  rw [hr, ha, EReal.toReal_coe, EReal.toReal_coe]
  linarith only [hh, hm]

private theorem pow_endpoint_iInf_eq {g : ℤ → ℝ} {a l u : ℤ} (ha : l ≤ a ∧ a ≤ u)
    (hout : ∀ y, y < l ∨ u < y → g a ≤ g y) :
    ∃ z, (l ≤ z ∧ z ≤ u) ∧ ∀ y, g z ≤ g y := by
  let I := Finset.Icc l u
  have haI : a ∈ I := Finset.mem_Icc.mpr ha
  obtain ⟨z, hz, hmin⟩ := I.exists_min_image g ⟨a, haI⟩
  refine ⟨z, Finset.mem_Icc.mp hz, fun y => ?_⟩
  by_cases hy : y ∈ I
  · exact hmin y hy
  · have hy' : y < l ∨ u < y := by
      have hh : ¬ (l ≤ y ∧ y ≤ u) := fun h => hy (Finset.mem_Icc.mpr h)
      omega
    exact (hmin a haI).trans (hout y hy')

/-- Confinement and an oscillation of at most one give an exact minimizer for
the first start that is also within one of optimal for the second start. -/
theorem pow_endpoint_exists_of_confined {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (μ : PtNorm 1) (t p lam : ℝ) {i j a l u : ℤ} (hij : i < j)
    (ha : l ≤ a ∧ a ≤ u)
    (hout : ∀ k : ℤ, k = i ∨ k = j → ∀ y : ℤ, y < l ∨ u < y →
      0 ≤ powEndpointTime n ω k y - powEndpointTime n ω k a -
        p * ((y : ℝ) - a) + lam * |(y : ℝ) - a|)
    (hsmall : powEndpointTime n ω i u - powEndpointTime n ω j u -
      (powEndpointTime n ω i l - powEndpointTime n ω j l) ≤ 1) :
    ∃ y : ℤ,
      let f := fun y : ℤ => -(n * slopeCost μ t) - p * ((y : ℝ) - n * t) + lam * |(y : ℝ) - a|
      ((stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(p * i + f y) =
        powPinCost μ n t p lam i a ω) ∧
      ((stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(p * j + f y) ≤
        powPinCost μ n t p lam j a ω + 1) := by
  let f := fun y : ℤ => -(n * slopeCost μ t) - p * ((y : ℝ) - n * t) + lam * |(y : ℝ) - a|
  let g (k y : ℤ) := powEndpointTime n ω k y + (p * k + f y)
  have hlo (k : ℤ) (hk : k = i ∨ k = j) (y : ℤ) (hy : y < l ∨ u < y) : g k a ≤ g k y := by
    have hh := hout k hk y hy
    dsimp only [g, f]
    simp only [sub_self, abs_zero, mul_zero]
    linarith only [hh]
  obtain ⟨x, hx, hxmin⟩ := pow_endpoint_iInf_eq ha (hlo i (Or.inl rfl))
  obtain ⟨z, hz, hzmin⟩ := pow_endpoint_iInf_eq ha (hlo j (Or.inr rfl))
  have hpin (k b : ℤ) (hb : ∀ y, g k b ≤ g k y) :
      powPinCost μ n t p lam k a ω = (g k b : EReal) := by
    unfold powPinCost termCost
    have he (y : ℤ) :
        (stripTime 0 n ω (vtx 0 k) (vtx n y) : EReal) +
          ↑(-(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) + lam * |(y : ℝ) - a|) =
        (g k y : EReal) := by
      rw [← pow_endpoint_time_coe hn, ← EReal.coe_add]
      congr 1
      dsimp only [g, f]
      ring
    simp_rw [he]
    exact le_antisymm (iInf_le _ b) (le_iInf fun y => EReal.coe_le_coe_iff.mpr (hb y))
  have hm := pow_monotone_stripTime_toReal_sub hn ω hij
  have hl := hm hz.1
  have hu := hm hx.2
  change powEndpointTime n ω i l - powEndpointTime n ω j l ≤
    powEndpointTime n ω i z - powEndpointTime n ω j z at hl
  change powEndpointTime n ω i x - powEndpointTime n ω j x ≤
    powEndpointTime n ω i u - powEndpointTime n ω j u at hu
  have hl' := hm hx.1
  have hu' := hm hz.2
  change powEndpointTime n ω i l - powEndpointTime n ω j l ≤
    powEndpointTime n ω i x - powEndpointTime n ω j x at hl'
  change powEndpointTime n ω i z - powEndpointTime n ω j z ≤
    powEndpointTime n ω i u - powEndpointTime n ω j u at hu'
  refine ⟨x, ?_, ?_⟩
  · change (stripTime 0 n ω (vtx 0 i) (vtx n x) : EReal) + ↑(p * i + f x) = _
    rw [← pow_endpoint_time_coe hn, ← EReal.coe_add, hpin i x hxmin]
  · change (stripTime 0 n ω (vtx 0 j) (vtx n x) : EReal) + ↑(p * j + f x) ≤ _
    rw [← pow_endpoint_time_coe hn, ← EReal.coe_add, hpin j z hzmin]
    change (g j x : EReal) ≤ (g j z : EReal) + ((1 : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h := hxmin z
    dsimp only [g] at h ⊢
    linarith only [h, hl', hu', hsmall]

end FPPLattice
