/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Volume

/-! Theorem 2.10 of Breuillard–Green–Tao with the identity-containing cover
from `Local.Approximate`. The normal form theorem applies to the coefficient
quotient, and the coset progression is its full preimage in the saturated window. -/

@[expose] public section

namespace BGT
open Local Local.Paths Local.Chart

namespace Local.Paths

open Classical in
theorem densityCount_pos (K a : ℝ) : 0 < densityCount K a := by
  unfold densityCount coverCount Spectral.cellCount
  exact pow_pos (Nat.succ_pos _) _

open Classical in
theorem packingCount_pos (K : ℝ) : 0 < packingCount K :=
  Nat.mul_pos (H_pos K) (densityCount_pos _ _)

open Classical in
theorem Regular.preimage {G : Type} {L : Local G} {K : ℝ} {A : Finset G}
    (h : L.Covered K A) (R : Regular L A K)
    {r : ℕ} {c a : ℝ} (pos : 0 < a) (le : a ≤ 1) {B : Finset R.Class}
    (norm : (R.quotient h).Normal B r r c)
    (ball : ∀ q, (R.chart h).d q ≤ a → q ∈ B) :
    ∃ P : Finset G, P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      A.card ≤ densityCount K a * P.card ∧ CosetNormal L P r r c := by
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset]
  have sub : R.inner (a / 10) ⊆ P := by
    intro x hx
    have hx' : x ∈ R.inner 1 := R.mono (by linarith : a / 10 ≤ 1) hx
    refine (mem x).mpr ⟨hx', ball _ ?_⟩
    change R.size (R.pi h x) ≤ a
    rw [R.size_pi h hx']
    linarith only [hx.2]
  exact ⟨P, ⟨L.e, sub (R.unit h (by positivity))⟩,
    fun x hx => ((mem x).mp hx).1.1.1, R.small_density h pos sub,
    R.Class, R.quotientData h, B, norm, mem⟩

end Local.Paths

open Classical in
/-- Breuillard–Green–Tao, Theorem 2.10, with Gupta's identity-containing local cover. -/
theorem theorem210 : BGT.Theorem210 := by
  intro K hK
  let D := packingCount K
  let a := cutoff D D / growth D
  have pos : 0 < a := div_pos (cutoff_pos D D) (growth_pos D)
  have le : a ≤ 1 := (div_le_self (cutoff_pos D D).le (growth_one D)).trans
    ((min_le_left _ _).trans ((limit_small D D).trans (by norm_num)))
  have count : (1 : ℝ) ≤ densityCount K a := by
    exact Nat.one_le_cast.mpr (densityCount_pos _ _)
  refine ⟨D, D, normalC D, densityCount K a, normalC_one D, count,?_⟩
  intro G L A h
  have h := h.covered
  obtain ⟨R⟩ := regular_exists hK h
  have pack := (R.chart h).dyadic (R.packing h hK)
  obtain ⟨r, hr, B, norm, ball⟩ := normal_exists (packingCount_pos K) pack
  obtain ⟨P, ne, sub, size, coset⟩ := R.preimage h pos le norm ball
  exact ⟨P, r, r, normalC D, ne, sub, by exact_mod_cast size, hr, hr, le_rfl, coset⟩

end BGT
