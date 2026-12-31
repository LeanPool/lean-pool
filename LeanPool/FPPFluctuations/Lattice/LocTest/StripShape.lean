/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
import LeanPool.FPPFluctuations.Lattice.LocTest.Mesh
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.LocTest.Interior
import LeanPool.FPPFluctuations.Lattice.LocTest.StripCrude
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The wide-strip comparison via an inward move and a uniform mesh. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem locTest_move_inside {k N : ℤ} (hk : 0 ≤ k) (hN : 2 * k ≤ N)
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

theorem locTest_attach_chord {μ : PtNorm 1} {A B s Cs R E k : ℝ}
    {N : ℤ} {p x y u v : Vertex 1} {ω : Config 1}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖)
    (hR : 1 ≤ R) (hCs : 12 ≤ Cs) (hN : 2 ≤ N)
    (hcrude : ∀ a b : Vertex 1, ‖point a - point p‖ ≤ 2 * R →
      ‖point b - point p‖ ≤ 2 * R → InStrip 0 N a → InStrip 0 N b →
      (squareTime Cs p R N true ω a b).toReal ≤ A * (‖point b - point a‖ + s))
    (hx : ‖point x - point p‖ ≤ 2 * R) (hy : ‖point y - point p‖ ≤ 2 * R)
    (hu : ‖point u - point p‖ ≤ 2 * R) (hv : ‖point v - point p‖ ≤ 2 * R)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y) (hus : InStrip 0 N u) (hvs : InStrip 0 N v)
    (hxu : ‖point u - point x‖ ≤ k) (hyv : ‖point v - point y‖ ≤ k)
    (hmid : (squareTime Cs p R N true ω u v).toReal ≤ μ.val (point v - point u) + E) :
    (squareTime Cs p R N true ω x y).toReal ≤
      μ.val (point y - point x) + (2 * A * (k + s) + 2 * B * k + E) := by
  have hxu' := (hcrude x u hx hu hxs hus).trans
    (mul_le_mul_of_nonneg_left (add_le_add hxu (le_refl _)) hA)
  have hyv' := (hcrude v y hv hy hvs hys).trans
    (mul_le_mul_of_nonneg_left (add_le_add (by simpa only [norm_sub_rev (point y) (point v)]
      using hyv) (le_refl _)) hA)
  have hfin {a b : Vertex 1} := locTest_squareTime_strip_finite
    (ω := ω) (p := p) (x := a) (y := b) hCs hR hN
  have h₁ := locTest_squareTime_strip_real_triangle (hfin hx hu hxs hus) (hfin hu hv hus hvs)
  have h₂ := locTest_squareTime_strip_real_triangle (hfin hx hv hxs hvs) (hfin hv hy hvs hys)
  have hs₁ := (hμ (point v - point y)).trans (mul_le_mul_of_nonneg_left hyv hB)
  have hs₂ : μ.val (point x - point u) ≤ B * k := (hμ (point x - point u)).trans
    (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hxu) hB)
  have hsub : point v - point u =
      (point v - point y) + (point y - point x) + (point x - point u) := by abel
  have hμ' : μ.val (point v - point u) ≤ μ.val (point y - point x) + 2 * B * k := by
    rw [hsub]
    refine (map_add_le_add μ.val _ _).trans ((add_le_add (map_add_le_add μ.val _ _)
      (le_refl _)).trans ?_)
    linarith only [hs₁, hs₂]
  linarith only [hxu', hyv', h₁, h₂, hmid, hμ']

theorem locTest_wide_strip_upper {μ : PtNorm 1} {A B L s Cs R : ℝ} {N : ℤ}
    {p x y : Vertex 1} {ω : Config 1}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖) (hL : 1 ≤ L)
    (hR : 4 ≤ R) (hCs : 12 ≤ Cs) (hN : 2 ≤ N) (hs : 1 ≤ s) (hs' : s ≤ R ^ (0.6 : ℝ))
    (hlarge : 2 * (16 * L + 1) * R ^ (0.8 : ℝ) ≤ min R (N : ℝ))
    (hfree : ∀ u v : Vertex 1, ‖point u - point p‖ ≤ 2 * R →
      ‖point v - point p‖ ≤ 2 * R →
      ∃ γ : (latticeGraph 1).Walk u v, (γ.length : ℝ) ≤ L * (‖point v - point u‖ + s) ∧
        walkCost ω γ = passageTime ω u v ∧
        (passageTime ω u v : ℝ) ≤ μ.val (point v - point u) + s)
    (hcrude : ∀ a b : Vertex 1, ‖point a - point p‖ ≤ 2 * R →
      ‖point b - point p‖ ≤ 2 * R → InStrip 0 N a → InStrip 0 N b →
      (squareTime Cs p R N true ω a b).toReal ≤ A * (‖point b - point a‖ + s))
    (hx : ‖point x - point p‖ ≤ R) (hy : ‖point y - point p‖ ≤ R)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y) :
    (squareTime Cs p R N true ω x y).toReal ≤ μ.val (point y - point x) +
      (2 * A * (16 * L + 2) + 2 * B * (16 * L + 1) + 5 * (4 * B + 1)) * R ^ (0.8 : ℝ) := by
  let U := R ^ (0.8 : ℝ)
  change 2 * (16 * L + 1) * U ≤ min R (N : ℝ) at hlarge
  let k : ℕ := ⌈16 * L * U⌉₊
  have hR₁ : 1 ≤ R := by linarith
  have hU : 1 ≤ U := Real.one_le_rpow hR₁ (by norm_num)
  have hk₀ : 16 * L * U ≤ (k : ℝ) := Nat.le_ceil _
  have hk₁ : (k : ℝ) ≤ (16 * L + 1) * U := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 16 * L * U by positivity)
    dsimp [k]
    linarith only [hh, hU]
  have hkR : 2 * (k : ℝ) ≤ R := by
    linarith only [mul_le_mul_of_nonneg_left hk₁ (by norm_num : (0 : ℝ) ≤ 2),
      hlarge.trans (min_le_left _ _)]
  have hkN' : 2 * (k : ℝ) ≤ (N : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hk₁ (by norm_num : (0 : ℝ) ≤ 2),
      hlarge.trans (min_le_right _ _)]
  have hkN : (2 * (k : ℤ) : ℤ) ≤ N := by exact_mod_cast hkN'
  obtain ⟨u, huL, huR, hu⟩ := locTest_move_inside (Int.natCast_nonneg k) hkN x hxs
  obtain ⟨v, hvL, hvR, hv⟩ := locTest_move_inside (Int.natCast_nonneg k) hkN y hys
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
  have hsU : s ≤ U :=
    hs'.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num))
  have hlen : L * ((1 - 0 : ℝ) / n * ‖point v - point u‖ + 4 + s) + 1 < k := by
    have hlen' := mul_le_mul_of_nonneg_left
      (show (1 - 0 : ℝ) / n * ‖point v - point u‖ + 4 + s ≤ 6 * U by
        linarith only [hsmall, hU, hsU]) (by linarith : 0 ≤ L)
    nlinarith only [hlen', hk₀, mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ U), hU]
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
  have hns : (n : ℝ) ≤ 5 * R ^ (0.2 : ℝ) := by
    have hdiv : R / U = R ^ (0.2 : ℝ) := by
      dsimp [U]
      calc
        R / R ^ (0.8 : ℝ) = R ^ (1 : ℝ) / R ^ (0.8 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_sub (by linarith : 0 < R)]
          norm_num
    have hn' := Nat.ceil_lt_add_one (show 0 ≤ 4 * R / U by positivity)
    rw [mul_div_assoc, hdiv] at hn'
    have hpow := Real.one_le_rpow hR₁ (show 0 ≤ (0.2 : ℝ) by norm_num)
    exact le_of_lt (by dsimp [n]; rw [mul_div_assoc, hdiv]; linarith only [hn', hpow])
  have hE : (4 * B + s) * (n : ℝ) ≤ (5 * (4 * B + 1)) * U := by
    have hRs : 1 ≤ R ^ (0.6 : ℝ) := Real.one_le_rpow hR₁ (by norm_num)
    have hm : 4 * B + s ≤ (4 * B + 1) * R ^ (0.6 : ℝ) := by
      nlinarith only [hs', mul_le_mul_of_nonneg_left hRs (show 0 ≤ 4 * B by positivity)]
    calc
      _ ≤ ((4 * B + 1) * R ^ (0.6 : ℝ)) * (5 * R ^ (0.2 : ℝ)) :=
        mul_le_mul hm hns (by positivity) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.rpow_add (by linarith : 0 < R)]
        rw [show (0.6 : ℝ) + 0.2 = 0.8 by norm_num]
        dsimp [U]
        ring
  change μ.val (point y - point x) +
      (2 * A * ((k : ℝ) + s) + 2 * B * (k : ℝ) + (4 * B + s) * n) ≤
    μ.val (point y - point x) +
      (2 * A * (16 * L + 2) + 2 * B * (16 * L + 1) + 5 * (4 * B + 1)) * U
  nlinarith only [hE, mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 2 * B by positivity),
    mul_le_mul_of_nonneg_left (add_le_add hk₁ hsU) (show 0 ≤ 2 * A by positivity)]

end FPPLattice
