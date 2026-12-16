/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.UltraStatement
public import LeanPool.EffectiveBGT.Halving
public import LeanPool.EffectiveBGT.Counting
public import LeanPool.EffectiveBGT.Radii
public import LeanPool.EffectiveBGT.ExplicitStatement
public import LeanPool.EffectiveBGT.Reduced
public import LeanPool.EffectiveBGT.Volume

/-! Bounds for the singly exponential structure theorem from
[arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1).
Stacking full strings bounds the number of directions by 2E. Reaching the
inner ball then takes linearly many halvings, each costing at most E bits. -/

@[expose] public section

namespace BGT
open Local Local.Paths Local.Chart

namespace Local.Chart

open Classical in
theorem total_exponent {k b E : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (le : E ≤ bits k b) :
    6 * k + E * (halvings (2 * E) + 1) ≤ 512 * (bits k b) ^ 2 := by
  have p : 0 < k := by omega
  have u : k ≤ bits k b := by
    apply (le_self_pow₀ (show 1 ≤ k by omega) (by decide : 40 ≠ 0)).trans
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 768 * 2 ^ 99)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hb _))
  calc
    _ ≤ 6 * bits k b + bits k b * (halvings (2 * bits k b) + 1) := by unfold halvings; gcongr
    _ ≤ _ := by unfold halvings; nlinarith

private def reducedLossExponent : ℕ := 1 + 152 * 2

open Classical in
theorem reduced_bounds {k : ℕ} (hk : 2 ≤ k) :
    let m := bits k (max 1 (k - 2))
    4 * m ≤ k ^ 154 ∧ 512 * m ^ 2 ≤ k ^ explicitLossExponent := by
  by_cases sm : k < 32
  · have all : ∀ i : Fin 32, 2 ≤ i.val →
        4 * bits i.val (max 1 (i.val - 2)) ≤ i.val ^ 154 ∧
        512 * (bits i.val (max 1 (i.val - 2))) ^ 2 ≤ i.val ^ 154 * i.val ^ 155 := by
      decide +kernel
    simpa only [explicitLossExponent, pow_add] using all ⟨k, sm⟩ hk
  have p : 0 < k := by omega
  have r : 4 * 768 * 2 ^ 99 ≤ k ^ 23 :=
    (by decide : 4 * 768 * 2 ^ 99 ≤ 32 ^ 23).trans (Nat.pow_le_pow_left (by omega) _)
  have bd : 4 * bits k (max 1 (k - 2)) ≤ k ^ 152 := by
    unfold bits
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ r)
      (Nat.pow_le_pow_left (by omega : max 1 (k - 2) ≤ k) 89)).trans_eq (by ring)
  refine ⟨bd.trans (Nat.pow_le_pow_right p (by decide)),?_⟩
  calc
    _ = 32 * (4 * bits k (max 1 (k - 2))) ^ 2 := by ring
    _ ≤ k * (k ^ 152) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left bd _)
    _ = k ^ reducedLossExponent := by rw [reducedLossExponent, pow_add, pow_one, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right p (by decide : reducedLossExponent ≤ explicitLossExponent)

open Classical in
theorem normal_exponent {k E : ℕ} (hk : 2 ≤ k) (le : E ≤ bits k (max 1 (k - 2))) :
    normalC (2 * E) ≤ (2 : ℝ) ^ (k ^ 154) := by
  rw [normalC_eq, ← mul_assoc]
  exact two_pow_mono ((Nat.mul_le_mul_left 4 le).trans (reduced_bounds hk).1)

open Classical in
theorem costs {E P F : ℕ} (hp : P ≤ 2 ^ E) (hf : F ≤ P) :
    F * P ^ (halvings (2 * E)) ≤ 2 ^ (E * (halvings (2 * E) + 1)) := by
  rw [pow_mul, pow_succ']
  exact Nat.mul_le_mul (hf.trans hp) (Nat.pow_le_pow_left hp _)

end Local.Chart

namespace Local.Paths

open Classical in
theorem density_le_packing (K : Budget) : densityCount K (1 / 1000) ≤ packingCount K :=
  Nat.le_mul_of_pos_left _ (H_pos K)

open Classical in
theorem Regular.explicit_preimage {G : Type} {L : Local G} {K : Budget} {A : Finset G}
    (h : L.Covered K A) (R : Regular L A K)
    {r j p : ℕ} {c a : ℝ} (pos : 0 < a) (le : a ≤ 1) {B : Finset R.Class}
    (norm : (R.quotient h).Normal B r r c)
    (ball : ∀ q, (R.chart h).d q ≤ a → q ∈ B)
    (pack : (R.chart h).HalfPacking p) (scale : (1 / 1000 : ℝ) / 2 ^ j ≤ a) :
    ∃ P : Finset G, P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      A.card ≤ densityCount K (1 / 1000) * p ^ j * P.card ∧ CosetNormal L P r r c := by
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset]
  have sub : R.inner (a / 10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin h).mpr hx
    exact (mem x).mpr ⟨R.ball_window h le q, ball _ (R.ball_size_le h le q)⟩
  exact ⟨P, ⟨L.e, sub (R.unit h (by positivity))⟩,
    fun x hx => ((mem x).mp hx).1.1.1, R.covered_density h pack j scale sub,
    R.Class, R.quotientData h, B, norm, mem⟩

end Local.Paths

open Classical in
/-- A quantitative strengthening of Theorem 1.1 of
[arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1), with smaller bounds
for rank, step, reciprocal relative size and the normal form constant. -/
theorem theorem11Ultra : BGT.Theorem11Ultra := by
  intro K hK k G L A h
  have h := h.controlled
  let p := packingCount (reduced K)
  let E := Nat.clog 2 p
  let a := linearRadius (2 * E) / growth (2 * E)
  have pos : 0 < a := div_pos (linearRadius_pos _) (growth_pos _)
  have le : a ≤ 1 := (div_le_self (linearRadius_pos (2 * E)).le (growth_one _)).trans
    ((linearRadius_small _).trans (by norm_num))
  have hp : p ≤ 2 ^ E := Nat.le_pow_clog (by decide) p
  obtain ⟨R⟩ := regular_exists hK h
  have half := R.packing h hK
  obtain ⟨r, hr, B, norm, ball⟩ :=
    normal_linear hp ((R.chart h).dyadic_clog half)
  obtain ⟨P, ne, sub, size, coset⟩ :=
    R.explicit_preimage h pos le norm ball half (scale_reached (2 * E))
  have hk : 2 ≤ k := le_max_left _ _
  have rank : E ≤ bits k (max 1 (k - 2)) := by
    have e := packing_exponent (reduced K)
    rw [reduced_rate] at e
    exact e
  have bound : r ≤ k ^ 154 := by
    have a := (reduced_bounds hk).1
    omega
  have tot := (total_exponent hk (by omega) rank).trans (reduced_bounds hk).2
  have size_le := (costs hp (density_le_packing (reduced K))).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.le_add_left _ _).trans tot))
  refine ⟨P, r, r, normalC (2 * E), ne, sub,?_, bound, bound, normal_exponent hk rank, coset⟩
  exact_mod_cast size.trans (Nat.mul_le_mul_right P.card size_le)

open Classical in
theorem theorem11Sharp : BGT.Theorem11Sharp := by
  intro K hK k G L A h
  obtain ⟨P, r, s, c, ne, sub, size, rank, step, normal, coset⟩ := theorem11Ultra K hK G L A h
  have hk : 1 ≤ k := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have up : k ^ 154 ≤ k ^ explicitRankExponent := by
    apply pow_le_pow_right₀ hk
    decide
  refine ⟨P, r, s, c, ne, sub, size.trans ?_, rank.trans up, step.trans up, normal.trans ?_, coset⟩
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply two_pow_mono
    apply pow_le_pow_right₀ hk
    decide
  apply two_pow_mono
  apply pow_le_pow_right₀ hk
  decide

open Classical in
/-- The rounded formalized statement of Theorem 1.1 of
[arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1). -/
theorem theorem11 : BGT.Theorem11 := by
  intro K hK k G L A h
  obtain ⟨P, r, s, c, ne, sub, size, rank, step, normal, coset⟩ := theorem11Sharp K hK G L A h
  have hk : 1 ≤ k := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have up : k ^ explicitRankExponent ≤ k ^ 1300000 := by
    apply pow_le_pow_right₀ hk
    decide
  refine ⟨P, r, s, c, ne, sub, size.trans ?_, rank.trans up, step.trans up, normal.trans ?_, coset⟩
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply two_pow_mono
    apply pow_le_pow_right₀ hk
    decide
  apply two_pow_mono
  apply pow_le_pow_right₀ hk
  decide

end BGT
