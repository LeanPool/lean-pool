/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DirectionNeighborhoodAux
import Mathlib.Tactic

/-!
# Helper lemmas for `endpointColumn`

For a lattice point `z` within `1` of `n N e`, the scaled point `y = (n N)⁻¹ • toPlane z` is within
`1 / (n N) ≤ 1 / N` of
`e`, so for `N ≥ 40 K` it is within `ρ = 1 / (40 K)` of `e` and the frame coordinates `(p, q) =
g.frame y` of `y` satisfy
`|p - 1|, |q| ≤ 4 K ρ = 1 / 10` (`DirectionNeighborhoodAux.coord_estimate`). Then `abPos g n z 0 = N
(p - s q) / (1 - s²)` lies in
`[7 N / 8, 6 N / 5]` (`kappa_bounds`), and `⌊· + 1/2⌋₊` lies in `[N / 4, 4 N]` for `N ≥ 1`
(`floor_bounds`).

* `kappa_bounds`: the ratio `(p - s q) / (1 - s²)` lies in `[7/8, 6/5]`.
* `floor_bounds`: `7 N / 8 ≤ ξ ≤ 6 N / 5` and `1 ≤ N` give `N / 4 ≤ ⌊ξ + 1/2⌋₊ ≤ 4 N`.
* `main`: the statement of `endpointColumn`, with `δ₀ = 1 / (40 K)` and `N₁ = ⌈40 K⌉₊`.
-/

@[expose] public section

open AhlbergHoffman.Strict.Improvement.DirectionNeighborhoodAux

namespace AhlbergHoffman.Strict.Improvement.EndpointColumnAux

/-- The ratio `(p - s q) / (1 - s²)` of the first `(A, B)` coordinate lies in `[7/8, 6/5]` when `p`
is within `1/10` of `1`,
`q` is within `1/10` of `0` and `0 < s < 1/4`. -/
theorem kappa_bounds {p q s : ℝ} (hp : |p - 1| ≤ 1 / 10) (hq : |q| ≤ 1 / 10) (hs0 : 0 < s)
    (hs1 : s < 1 / 4) : 7 / 8 ≤ (p - s * q) / (1 - s ^ 2) ∧ (p - s * q) / (1 - s ^ 2) ≤ 6 / 5 := by
  rw [abs_le] at hp hq
  have hd : 0 < 1 - s ^ 2 := by nlinarith
  have hd1 : 1 - s ^ 2 ≤ 1 := by nlinarith
  have hd2 : 15 / 16 ≤ 1 - s ^ 2 := by nlinarith
  have hsq1 : s * q ≤ s * (1 / 10) := mul_le_mul_of_nonneg_left hq.2 hs0.le
  have hsq2 : s * (-(1 / 10)) ≤ s * q := mul_le_mul_of_nonneg_left hq.1 hs0.le
  have hsε : s * (1 / 10) ≤ 1 / 40 := by nlinarith
  have hnum_lo : 7 / 8 ≤ p - s * q := by nlinarith
  have hnum_hi : p - s * q ≤ 9 / 8 := by nlinarith
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith
  · rw [div_le_iff₀ hd]
    nlinarith

/-- A real number between `7 N / 8` and `6 N / 5`, for `N ≥ 1`, has `⌊ξ + 1/2⌋₊` between `N / 4` and
`4 N`.
-/
theorem floor_bounds {N : ℕ} {ξ : ℝ} (hN : 1 ≤ N) (hlo : 7 / 8 * (N : ℝ) ≤ ξ) (hhi : ξ ≤ 6 / 5 * (N
: ℝ)) :
    (N : ℝ) / 4 ≤ (⌊ξ + 1 / 2⌋₊ : ℝ) ∧ (⌊ξ + 1 / 2⌋₊ : ℝ) ≤ 4 * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : 0 ≤ ξ + 1 / 2 := by linarith
  constructor
  · have h := Nat.lt_floor_add_one (ξ + 1 / 2)
    linarith
  · have h := Nat.floor_le ht0
    linarith

/-- The scaled point `y = (n N)⁻¹ • toPlane z` satisfies `(1/n) • toPlane z = N • y`. -/
theorem scale_eq (n : ℕ+) (N : ℕ) (hN : 0 < N) (z : ℤ × ℤ) :
    (1 / (n : ℝ)) • toPlane z = (N : ℝ) • ((1 / ((n : ℝ) * (N : ℝ))) • toPlane z) := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [smul_smul]
  congr 1
  field_simp

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The first `(A, B)` coordinate of a lattice point `z` with `(1/n) • toPlane z = N • y`. -/
theorem abPos_zero_eq (g : RoadGeometry f) (n : ℕ+) (N : ℕ) (z : ℤ × ℤ) (y : Plane)
    (hy : (1 / (n : ℝ)) • toPlane z = (N : ℝ) • y) :
    abPos g n z 0 = (N : ℝ) * ((g.frame y 0 - (g.s : ℝ) * g.frame y 1) / (1 - (g.s : ℝ) ^ 2)) := by
  unfold abPos
  rw [abCoord_zero, uyCoord_zero, hy, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The statement of `endpointColumn`. -/
theorem main (μ : PlaneNorm) (f : FlatFace μ) (e e' : Plane)
    (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) :
    ∃ (δ₀ : ℝ) (N₁ : ℕ), 0 < δ₀ ∧ ∀ g : RoadGeometry f, ‖frameV g - e‖ ≤ δ₀ → ‖frameW g - e'‖ ≤ δ₀ →
      ∀ (n : ℕ+) (N : ℕ), N₁ ≤ N → ∀ z : ℤ × ℤ, ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1 →
        (N : ℝ) / 4 ≤ (⌊abPos g n z 0 + 1 / 2⌋₊ : ℝ) ∧ (⌊abPos g n z 0 + 1 / 2⌋₊ : ℝ) ≤ 4 * (N : ℝ)
        := by
  obtain ⟨hne, he, he'⟩ : e ≠ e' ∧ f.h e = 1 ∧ f.h e' = 1 := by
    rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f.a_ne_b, h_a μ f, h_b μ f⟩
    · exact ⟨f.a_ne_b.symm, h_b μ f, h_a μ f⟩
  obtain ⟨K, hK, hKb⟩ := exists_coord_bound hne he he'
  have hK0 : 0 < K := by linarith
  set ρ : ℝ := 1 / (40 * K) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hKρ : K * ρ = 1 / 40 := by rw [hρ]; field_simp
  refine ⟨ρ, ⌈40 * K⌉₊, hρ0, ?_⟩
  intro g hv hw n N hN z hz
  have h40 : 40 * K ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hNnat : 1 ≤ N := by exact_mod_cast hN1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hnN : 0 < (n : ℝ) * N := by positivity
  set y : Plane := (1 / ((n : ℝ) * (N : ℝ))) • toPlane z with hy
  have hyz : ‖y - e‖ ≤ ρ := by
    have h1 : y - e = (1 / ((n : ℝ) * (N : ℝ))) • (toPlane z - ((n : ℝ) * (N : ℝ)) • e) := by
      rw [smul_sub, hy, smul_smul, one_div, inv_mul_cancel₀ hnN.ne', one_smul]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : 1 / ((n : ℝ) * (N : ℝ)) ≤ ρ := by
      rw [hρ]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    calc 1 / ((n : ℝ) * (N : ℝ)) * ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖
        ≤ 1 / ((n : ℝ) * (N : ℝ)) * 1 := by gcongr
      _ ≤ ρ := by linarith
  have h2Kρ : 2 * K * ρ ≤ 1 / 2 := by nlinarith
  obtain ⟨hp, hq⟩ := coord_estimate hK hKb hρ0.le h2Kρ hv hw hyz (eq_frame_comb g y)
  have h4 : 4 * K * ρ = 1 / 10 := by nlinarith
  rw [h4] at hp hq
  obtain ⟨hk1, hk2⟩ := kappa_bounds hp hq (s_pos g) (s_lt g)
  have hξ := abPos_zero_eq g n N z y (scale_eq n N hNnat z)
  have hlo : 7 / 8 * (N : ℝ) ≤ abPos g n z 0 := by
    rw [hξ]; nlinarith
  have hhi : abPos g n z 0 ≤ 6 / 5 * (N : ℝ) := by
    rw [hξ]; nlinarith
  exact floor_bounds hNnat hlo hhi

end AhlbergHoffman.Strict.Improvement.EndpointColumnAux
