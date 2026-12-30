/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
import LeanPool.FPPFluctuations.Lattice.LocTest.Mesh
import LeanPool.FPPFluctuations.Lattice.LocTest.StripShape
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.LocTest.Interior
import LeanPool.FPPFluctuations.Lattice.LocTest.StripCrude
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The wide-strip comparison via an inward move and a uniform mesh. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem pow_move_inside {k N : ℤ} (hk : 0 ≤ k) (hN : 2 * k ≤ N)
    (x : Vertex 1) (hx : InStrip 0 N x) :
    ∃ u : Vertex 1, k ≤ u.1 ∧ u.1 ≤ N - k ∧ ‖point u - point x‖ ≤ (k : ℝ) := by
  let c := max k (min x.1 (N - k))
  have h₁ : k ≤ c := le_max_left _ _
  have h₂ : c ≤ N - k := max_le (by omega) (min_le_right _ _)
  have hc : |x.1 - c| ≤ k := by
    obtain ⟨hl, hu⟩ := hx
    dsimp [c]
    rw [abs_le]
    constructor <;> omega
  obtain ⟨γ, hlen, _⟩ := exists_longitudinal_walk x c
  refine ⟨(c, x.2), h₁, h₂, ?_⟩
  have hh : (γ.length : ℤ) ≤ k := hlen.le.trans hc
  rw [norm_sub_rev]
  exact (norm_point_sub_le_length γ).trans (by exact_mod_cast hh)

theorem pow_wide_strip_upper {μ : PtNorm 1} {A B L Cs r δ : ℝ} {N : ℤ}
    {p x y : Vertex 1} {ω : Config 1}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖) (hL : 1 ≤ L)
    (hr : 2 ≤ r) (hCs : 12 ≤ Cs) (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (hs₄ : 4 ≤ δ ^ 2 * r)
    (hδL : 8 * L * δ ≤ 1) (hwide : 10 * δ * r ≤ (N : ℝ))
    (hfree : ∀ u v : Vertex 1, ‖point u - point p‖ ≤ 4 * r →
      ‖point v - point p‖ ≤ 4 * r →
      ∃ γ : (latticeGraph 1).Walk u v, (γ.length : ℝ) ≤ L * (‖point v - point u‖ + δ ^ 2 * r) ∧
        walkCost ω γ = passageTime ω u v ∧
        (passageTime ω u v : ℝ) ≤ μ.val (point v - point u) + δ ^ 2 * r)
    (hcrude : ∀ a b : Vertex 1, ‖point a - point p‖ ≤ 4 * r →
      ‖point b - point p‖ ≤ 4 * r → InStrip 0 N a → InStrip 0 N b →
      (squareTime Cs p (2 * r) N true ω a b).toReal ≤ A * (‖point b - point a‖ + δ ^ 2 * r))
    (hx : ‖point x - point p‖ ≤ 2 * r) (hy : ‖point y - point p‖ ≤ 2 * r)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y) :
    (squareTime Cs p (2 * r) N true ω x y).toReal ≤ μ.val (point y - point x) +
      (6 * A + 4 * B + (B + 1) * (64 * L + 1)) * (δ * r) := by
  let R := 2 * r
  have hRmul : 2 * R = 4 * r := by dsimp [R]; ring
  rw [← hRmul] at hfree hcrude
  let D := δ * r
  let s := δ ^ 2 * r
  let U := D / (8 * L)
  let k : ℕ := ⌈D⌉₊
  change 4 ≤ s at hs₄
  have hs : 1 ≤ s := by linarith
  have hR : 4 ≤ R := by dsimp [R]; linarith
  have hR₁ : 1 ≤ R := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hsδ : s = δ * D := by dsimp [s, D]; ring
  have hsD : s ≤ D := by
    rw [hsδ]
    exact mul_le_of_le_one_left hD.le (by linarith)
  have hLs : 8 * L * s ≤ D := by
    rw [hsδ, ← mul_assoc]
    exact mul_le_of_le_one_left hD.le hδL
  have hk₀ : D ≤ (k : ℝ) := Nat.le_ceil _
  have hk₁ : (k : ℝ) ≤ 2 * D := by
    have hh := Nat.ceil_lt_add_one hD.le
    change (k : ℝ) < D + 1 at hh
    linarith only [hh, hs₄, hsD]
  have hkR : 2 * (k : ℝ) ≤ R := by
    have hh := mul_le_mul_of_nonneg_right hδ₁ (show 0 ≤ r by linarith)
    have hh' : 4 * D ≤ R := by dsimp [R, D]; linarith only [hh]
    linarith only [hk₁, hh']
  have hkN' : 2 * (k : ℝ) ≤ (N : ℝ) := by
    change 10 * δ * r ≤ (N : ℝ) at hwide
    have hh : 10 * D ≤ (N : ℝ) := by dsimp [D]; linarith only [hwide]
    linarith only [hk₁, hh, hD]
  have hkN : (2 * (k : ℤ) : ℤ) ≤ N := by exact_mod_cast hkN'
  obtain ⟨u, huL, huR, hu⟩ := pow_move_inside (Int.natCast_nonneg k) hkN x hxs
  obtain ⟨v, hvL, hvR, hv⟩ := pow_move_inside (Int.natCast_nonneg k) hkN y hys
  push_cast at hu hv
  have hu' : ‖point u - point p‖ ≤ R + k :=
    (norm_sub_le_norm_sub_add_norm_sub _ (point x) _).trans (by linarith only [hu, hx])
  have hv' : ‖point v - point p‖ ≤ R + k :=
    (norm_sub_le_norm_sub_add_norm_sub _ (point y) _).trans (by linarith only [hv, hy])
  have huv := locTest_norm_displacement_le hu' hv'
  let n : ℕ := ⌈4 * R / U⌉₊
  have hnR : 4 * R / U ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < n := Nat.cast_pos.mp ((div_pos (by linarith) (by linarith)).trans_le hnR)
  have hsmall : (1 - 0 : ℝ) / n * ‖point v - point u‖ ≤ U := by
    have h := (div_le_iff₀ (show 0 < U by linarith)).1 hnR
    rw [sub_zero, div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).2 (by nlinarith only [h, huv, hkR])
  have hlen : L * ((1 - 0 : ℝ) / n * ‖point v - point u‖ + 4 + s) + 1 < k := by
    have hlen' := mul_le_mul_of_nonneg_left
      (show (1 - 0 : ℝ) / n * ‖point v - point u‖ + 4 + s ≤ U + 2 * s by
        linarith only [hsmall, hs₄]) (by linarith : 0 ≤ L)
    have hLU : L * U = D / 8 := by dsimp [U]; field_simp
    have hD₄ : 4 ≤ D := hs₄.trans hsD
    linarith only [hlen', hLU, hLs, hk₀, hD₄]
  have hball (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖point (floorVertex (locTestChord u v t)) - point p‖ ≤ 2 * R :=
    (locTest_chord_rounded_ball_le hu' hv' ht.1 ht.2).trans (by linarith only [hkR, hR])
  have hmargin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      let z := floorVertex (locTestChord u v t)
      L * ((1 - 0 : ℝ) / n * ‖point v - point u‖ + 4 + s) < (z.1 : ℝ) ∧
      L * ((1 - 0 : ℝ) / n * ‖point v - point u‖ + 4 + s) < (N : ℝ) - z.1 := by
    have huL' : (k : ℝ) ≤ u.1 := by exact_mod_cast huL
    have hvL' : (k : ℝ) ≤ v.1 := by exact_mod_cast hvL
    have huR' : (u.1 : ℝ) ≤ (N : ℝ) - k := by exact_mod_cast huR
    have hvR' : (v.1 : ℝ) ≤ (N : ℝ) - k := by exact_mod_cast hvR
    have hmix : (u.1 : ℝ) + t * ((v.1 : ℝ) - u.1) = (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) := by ring
    obtain ⟨hl, hr⟩ := locTest_chord_rounded_fst u v t
    rw [hmix] at hl hr
    have hlow := add_le_add (mul_le_mul_of_nonneg_left huL' (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hvL' ht.1)
    have hhigh := add_le_add (mul_le_mul_of_nonneg_left huR' (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hvR' ht.1)
    exact ⟨by linarith only [hr, hlow, hlen], by linarith only [hl, hhigh, hlen]⟩
  have hss : L * ((1 - 0 : ℝ) / n * ‖point v - point u‖ + 4 + s) + 2 * R ≤ Cs * R := by
    linarith only [hlen, hkR, mul_le_mul_of_nonneg_right hCs (by linarith : 0 ≤ R), hR]
  have hmid := locTest_mesh_strip_le hB hμ (by linarith : 0 ≤ L) hs hR₁ hCs hN hfree
    (show (0 : ℝ) ≤ 1 by norm_num) hn hball hmargin hss
  have hround (z : Vertex 1) : floorVertex (point z) = z := by
    apply Prod.ext
    · exact Int.floor_intCast _
    · funext j
      exact Int.floor_intCast _
  have hfirst : floorVertex (locTestChord u v 0) = u := by simp [locTestChord, hround]
  have hlast : floorVertex (locTestChord u v 1) = v := by
    rw [locTestChord, one_smul, add_sub_cancel, hround]
  rw [hfirst, hlast, sub_zero, one_mul] at hmid
  have hku : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
  have hus : InStrip 0 N u := ⟨hku.trans huL, huR.trans (by omega)⟩
  have hvs : InStrip 0 N v := ⟨hku.trans hvL, hvR.trans (by omega)⟩
  have hballx : ‖point x - point p‖ ≤ 2 * R := by linarith only [hx, hR]
  have hbally : ‖point y - point p‖ ≤ 2 * R := by linarith only [hy, hR]
  refine (locTest_attach_chord hA hB hμ hR₁ hCs hN hcrude hballx hbally
    (by linarith only [hkR, hu', hR]) (by linarith only [hkR, hv', hR])
    hxs hys hus hvs hu hv hmid).trans ?_
  have hdiv : 4 * R / U = (64 * L) / δ := by
    dsimp [R, U, D]
    field_simp
    ring
  have hns : (n : ℝ) ≤ (64 * L + 1) / δ := by
    have hn' := Nat.ceil_lt_add_one (show 0 ≤ 4 * R / U by positivity)
    change (n : ℝ) < 4 * R / U + 1 at hn'
    rw [hdiv] at hn'
    apply (le_div_iff₀ hδ).2
    have hh := mul_lt_mul_of_pos_right (show (n : ℝ) < (64 * L) / δ + 1 from hn') hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hh
    linarith only [hh, hδ₁]
  have hE : (4 * B + s) * (n : ℝ) ≤ (B + 1) * (64 * L + 1) * D := by
    calc
      _ ≤ ((B + 1) * s) * ((64 * L + 1) / δ) :=
        mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left hs₄ hB])
          hns (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [hsδ]; field_simp
  change μ.val (point y - point x) +
      (2 * A * ((k : ℝ) + s) + 2 * B * (k : ℝ) + (4 * B + s) * n) ≤ _
  nlinarith only [hE, mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 2 * B by positivity),
    mul_le_mul_of_nonneg_left (add_le_add hk₁ hsD) (show 0 ≤ 2 * A by positivity)]

end FPPLattice
