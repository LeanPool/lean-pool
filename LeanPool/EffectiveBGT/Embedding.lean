/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.EmbeddingStatement
public import LeanPool.EffectiveBGT.InnerCover
public import LeanPool.EffectiveBGT.PatchFlag
public import LeanPool.EffectiveBGT.Explicit

/-! # Embedding in the approximate-group development -/

@[expose] public noncomputable section

namespace BGT
open Local Local.Paths Local.Chart Local.Paths.Regular

open Classical in
theorem Local.Chart.rank_exponent {k E : ℕ} (hk : 2 ≤ k) (le : E ≤ k ^ explicitPackingExponent) :
    2 * E ≤ k ^ explicitRankExponent :=
  (Nat.mul_le_mul hk le).trans_eq (pow_succ' _ explicitPackingExponent).symm

namespace Local.Paths.Regular
variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ}
  {D E p k : ℕ}

open Classical in
/-- The number of scale reductions allowed by the quantitative local embedding theorem. -/
def budget213 (D : ℕ) := 128 * (D + 1) + 128 * (D + 1) * (D + 1) * (D + 1) + 34 * D + 14

open Classical in
/-- A radius for the local embedding in the variant of Breuillard–Green–Tao,
Theorem 2.13, using `Local.Approximate`. -/
def radius213 (D : ℕ) := cutAt D / Chart.growth D / 10000

open Classical in
theorem radius_pos213 (D : ℕ) : 0 < radius213 D := by
  have := cut_pos D
  have := growth_pos D
  unfold radius213
  positivity

open Classical in
theorem radius_small213 (D : ℕ) : radius213 D ≤ 1 / 1000 :=
  (div_le_self (div_pos (cut_pos D) (growth_pos D)).le (by norm_num)).trans
    ((div_le_self (cut_pos D).le (growth_one D)).trans
      ((cut_small D).trans ((linearRadius_small _).trans (by norm_num))))

open Classical in
theorem scale213 (D : ℕ) : (1 / 1000 : ℝ) / 2 ^ (budget213 D) ≤ radius213 D := by
  rw [radius213, cutAt, spanAt, linearRadius, buffer, factorAt, ← pow_mul, ← pow_mul,
    div_div, div_div, div_div, div_div]
  apply one_div_le_one_div_of_le (by have := growth_pos D; positivity)
  have e := mul_le_mul (mul_le_mul_of_nonneg_left (growth_le_pow D)
    (by positivity : 0 ≤ (2 : ℝ) ^ (128 * (D + 1)) * 2 ^ (128 * (D + 1) * (D + 1) * (D + 1))))
    (by norm_num : (10000 : ℝ) ≤ 2 ^ 14) (by norm_num) (by positivity)
  simp only [← mul_assoc, ← pow_add]
  simp only [← pow_add] at e
  exact e.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

open Classical in
theorem volume213 (hk : 2 ≤ k) (le : E ≤ k ^ explicitPackingExponent) :
    E * (budget213 (2 * E) + 1) ≤ k ^ explicitEmbeddingVolumeExponent := by
  have h : 1 ≤ k := by omega
  have u : 2 * E + 1 ≤ 2 * k ^ explicitRankExponent := by
    have := rank_exponent hk le
    have := one_le_pow₀ h (n := explicitRankExponent)
    omega
  have b : budget213 (2 * E) + 1 ≤ 512 * (2 * E + 1) ^ 3 := by
    unfold budget213
    nlinarith [Nat.zero_le (E ^ 3)]
  calc
    _ ≤ k ^ explicitPackingExponent * (512 * (2 * k ^ explicitRankExponent) ^ 3) := by
      gcongr
      exact b.trans (by gcongr)
    _ = 2 ^ 12 * k ^ (explicitPackingExponent + explicitRankExponent * 3) := by
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ k ^ 12 * k ^ (explicitPackingExponent + explicitRankExponent * 3) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
    _ ≤ k ^ explicitEmbeddingVolumeExponent := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right h
        (by decide : 12 + (explicitPackingExponent + explicitRankExponent * 3) ≤
          explicitEmbeddingVolumeExponent)

open Classical in
theorem centres213 (hk : 2 ≤ k) (le : E ≤ k ^ explicitPackingExponent) (hp : p ≤ 2 ^ E) :
    p * (2 ^ 2) ^ E + p * (2 ^ 2) ^ E + 1 ≤ 2 ^ (k ^ explicitEmbeddingCoverExponent) := by
  have h : 1 ≤ k := by omega
  have w : 3 * E + 2 ≤ k ^ explicitEmbeddingCoverExponent := by
    have s : 5 ≤ k ^ 10 := (by decide : 5 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left hk _)
    rw [explicitEmbeddingCoverExponent, pow_add]
    nlinarith [one_le_pow₀ h (n := explicitPackingExponent)]
  have l : p * (2 ^ 2) ^ E ≤ 2 ^ (3 * E) := (Nat.mul_le_mul_right _ hp).trans_eq
    (by rw [← pow_mul, ← pow_add, show E + 2 * E = 3 * E by omega])
  apply le_trans _ (Nat.pow_le_pow_right (by decide) w)
  rw [pow_add]
  have := Nat.one_le_pow (3 * E) 2 (by decide)
  omega

variable (h : L.Covered K A) (R : Regular L A K)
  {r : ℕ} {g : Fin r → R.Class} {m : Fin r → ℝ} {S : ℕ → R.Class → Prop}

open Classical in
theorem global_ball (tower : Tower (cutAt D) (R.chart h) g m S) (le : r ≤ D) :
    GlobalCopy L (L.power (R.ballFin h (radius213 D)) 4) := by
  obtain ⟨H, gr, f, M⟩ := R.stage_model h tower le r 0 (zero_add _)
  let a := radius213 D
  have pos : 0 < a := radius_pos213 D
  have sm : a ≤ 1 / 1000 := radius_small213 D
  let V := L.power (R.ballFin h a) 4
  have mem {x} (hx : x ∈ V) : x ∈ R.inner a :=
    R.mono (by push_cast; linarith : 2 * ((↑(4 : ℕ) : ℝ) * (a / 10)) ≤ a)
      ((R.ball_product h pos sm (by decide : 4 ≤ 200)).2 hx)
  have part0 {x} (hx : x ∈ R.inner (4 * a)) :
      x ∈ R.part (R.stage h S 0) (spanAt D r) := by
    have w : 10000 * a = cutAt D / Chart.growth D := by unfold a radius213; ring
    have l := (div_le_self (cut_pos D).le (growth_one D))
    have low := (le_mul_of_one_le_left (cut_pos D).le
      (one_le_pow₀ (by linarith [large_factor D] : 1 ≤ factorAt D) (n := r))).trans (threshold le)
    refine ⟨R.mono (by linarith) hx,?_⟩
    apply tower.tiny ((cut_small D).trans (linearRadius_small _))
    change Chart.growth r * R.size _ ≤ _
    rw [R.size_pi h (R.mono (by linarith) hx)]
    have b := mul_le_mul (growth_mono le) hx.2 (R.nn (R.near h hx)) (growth_pos D).le
    rw [eq_div_iff (growth_pos D).ne'] at w
    linarith [mul_pos (growth_pos D) pos]
  have part1 {x} (hx : x ∈ R.inner a) := part0 (R.mono (by linarith : a ≤ 4 * a) hx)
  refine ⟨H, gr, f, fun _ hx _ hy e => M.inj (part1 (mem hx)) (part1 (mem hy)) e,
    M.hom.1,?_,?_⟩
  · intro x hx
    apply mul_eq_one_iff_eq_inv.mp
    have ix := R.inverse h (mem hx)
    have z := twice h ix (mem hx) (by linarith : 2 * (a + a) ≤ 4 * a) (by linarith)
    rw [← M.hom.2 (part1 ix) (part1 (mem hx)) (part0 z), L.total_eq (L.leftInv _), M.hom.1]
  intro x hx y hy z hz
  have u := mem hx
  have v := mem hy
  have e := part0 (twice h u v (by linarith : 2 * (a + a) ≤ 4 * a) (by linarith))
  rw [← M.hom.2 (part1 u) (part1 v) e]
  exact ⟨fun p => congrArg f (L.total_eq p), fun eq =>
    (M.inj e (part1 (mem hz)) eq) ▸ total_mul h u.1.1 v.1.1 (by decide)⟩

end Local.Paths.Regular

open Classical in
theorem theorem213 : Theorem213 := by
  intro K hK k G L A h
  have h := h.covered
  let p := packingCount K
  let E := Nat.clog 2 p
  let D := 2 * E
  have hp : p ≤ 2 ^ E := Nat.le_pow_clog (by decide) p
  have hk : 2 ≤ k := le_max_left _ _
  have rank : E ≤ k ^ explicitPackingExponent := packing_exponent_uniform K
  obtain ⟨R⟩ := regular_exists hK h
  have pack := R.packing h hK
  have dy := (R.chart h).dyadic_clog pack
  obtain ⟨r, le, g, m, S, tower⟩ := Tower.construct_at (cut_small D) hp dy
  let a := radius213 D
  have pos : 0 < a := radius_pos213 D
  have sm : a ≤ 1 / 1000 := radius_small213 D
  let B := R.ballFin h a
  have big := R.covered_density h pack (budget213 D) (scale213 D)
    (F := B) (fun _ hx => (R.mem_ballFin h).mpr hx)
  refine ⟨B, R.cover_ball h pos sm dy (by exact_mod_cast centres213 hk rank hp),
    fun _ hx => ((R.mem_ballFin h).mp hx).1.1,
    fun _ hx => ((R.ball_product h pos sm (by decide : 4 ≤ 200)).2 hx).1.1,
    big.trans (Nat.mul_le_mul_right _ ?_), R.global_ball h tower le⟩
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (volume213 hk rank))
  rw [pow_mul, pow_succ']
  exact Nat.mul_le_mul ((density_le_packing K).trans hp) (Nat.pow_le_pow_left hp _)

end BGT
