/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ScalarExponentialComparison

/-! # Zero limit for supplied forward rectangle crossings

Source: corrected §2.4 Lemma 2.3, lines 253–267; PROOF_ROUTE Section 2 item 4.
The curves are supplied, and only scalar differential inequalities are used.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- Supplied positive rectangle crossings have output tending to zero when their
input tends to zero. This is the decay part of the corrected forward Dulac argument.

Source: §2.4, lines 263–265. DAG: G11_RectangleCrossingLimit.
For a requested output bound δ>0 choose R>0 with u*exp(-c*R)<δ. The two
integrating-factor bounds give b≤u*exp(-c*time) and v≤a*exp(L*time).
Once a<v/exp(L*R), the latter forces time>R; the former then gives b<δ.
The strict positivity of b combines this ordinary zero limit with membership in
Ioi 0. No uniform upper bound on the crossing time or derivatives at input zero
is asserted. The filter may be trivial, and the duration and curves need not
have any parameter regularity. -/
theorem rectangleCrossingLimit {ι : Type*} {l : Filter ι}
    {a b time : ι → ℝ} {u v c L : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hL : 0 < L)
    (ha : Tendsto a l (𝓝 (0 : ℝ)))
    (hcross : ∀ᶠ i in l, 0 < a i ∧ 0 < b i ∧ 0 ≤ time i ∧
      ∃ X Y X' Y' : ℝ → ℝ,
        X 0 = u ∧ X (time i) = b i ∧ Y 0 = a i ∧ Y (time i) = v ∧
        (∀ t ∈ Icc 0 (time i), HasDerivWithinAt X (X' t) (Icc 0 (time i)) t) ∧
        (∀ t ∈ Icc 0 (time i), HasDerivWithinAt Y (Y' t) (Icc 0 (time i)) t) ∧
        (∀ t ∈ Icc 0 (time i), X' t ≤ -c * X t ∧ Y' t ≤ L * Y t)) :
    Tendsto b l (𝓝[>] (0 : ℝ)) := by
  have hpos : ∀ᶠ i in l, 0 < b i := hcross.mono (fun _ hi ↦ hi.2.1)
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l, b i < δ := by
    let R : ℝ := (u / δ + 1) / c
    have hR : 0 < R := div_pos (by positivity) hc
    have hcr : c * R = u / δ + 1 := by dsimp [R]; field_simp
    have hcontract : u * Real.exp (-c * R) < δ := by
      have he : u / δ < Real.exp (c * R) := by
        have := Real.add_one_le_exp (c * R)
        rw [hcr] at this ⊢
        linarith
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      exact (div_lt_iff₀ hδ).mp he |>.trans_eq (mul_comm _ _)
    have hinput := ha.eventually (eventually_lt_nhds
      (div_pos hv (Real.exp_pos (L * R))))
    filter_upwards [hcross, hinput] with i hi hai
    obtain ⟨hai_pos, _, hti, X, Y, X', Y', hX0, hXt, hY0, hYt, hX, hY, hbound⟩ := hi
    have hbexp : b i ≤ u * Real.exp (-c * time i) := by
      simpa only [hX0, hXt] using scalarExponentialComparison hti hX
        (fun t ht ↦ (hbound t ht).1)
    have hvexp : v ≤ a i * Real.exp (L * time i) := by
      simpa only [hY0, hYt] using scalarExponentialComparison hti hY
        (fun t ht ↦ (hbound t ht).2)
    have hRt : R < time i := by
      by_contra hn
      have htle := le_of_not_gt hn
      have hsmall : a i * Real.exp (L * R) < v :=
        (lt_div_iff₀ (Real.exp_pos _)).mp hai
      have he := Real.exp_monotone (mul_le_mul_of_nonneg_left htle hL.le)
      have := mul_le_mul_of_nonneg_left he hai_pos.le
      linarith
    exact hbexp.trans_lt ((mul_le_mul_of_nonneg_left
      (Real.exp_monotone (by nlinarith : -c * time i ≤ -c * R)) hu.le).trans_lt
        hcontract)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, hpos⟩
  · intro z hz
    exact hpos.mono (fun i hi ↦ hz.trans hi)
  · exact hsmall

end Hilbert16
