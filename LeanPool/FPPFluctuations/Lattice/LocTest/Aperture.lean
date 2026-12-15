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
import LeanPool.FPPFluctuations.Lattice.LocTest.StripCrude
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.LocTest.Interior
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Moments.Shear

/-! Geometrically spaced bands give the logarithmic upper error for bounded-slope chords. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem locTest_squareTime_strip_symm (Cs : ℝ) (p : Vertex 1) (R : ℝ) (N : ℤ)
    (ω : Config 1) (x y : Vertex 1) :
    squareTime Cs p R N true ω x y = squareTime Cs p R N true ω y x := by
  have h (u v : Vertex 1) : squareTime Cs p R N true ω u v ≤ squareTime Cs p R N true ω v u := by
    refine le_iInf₂ fun γ hγ => ?_
    rw [← walkCost_reverse ω γ]
    exact squareTime_le_walkCost ω γ.reverse
      (fun z hz => hγ.1 z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz))
      (fun _ => IsStripWalk.reverse (hγ.2 rfl))
  exact le_antisymm (h x y) (h y x)

private theorem locTest_norm_le_three_horizontal {x y : Vertex 1} (hxy : x.1 ≤ y.1)
    (hs : |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)|) :
    ‖point y - point x‖ ≤ 3 * ((y.1 : ℝ) - x.1) := by
  have hh : 0 ≤ (y.1 : ℝ) - x.1 := by exact_mod_cast sub_nonneg.mpr hxy
  rw [Int.cast_sub, Int.cast_sub, abs_of_nonneg hh] at hs
  have hsnd (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  have he := CurvatureVariance.Paper.Moments.norm_le_abs_fst_add_norm_snd (point y - point x)
  rw [hsnd] at he
  change _ ≤ |(y.1 : ℝ) - x.1| + |(y.2 0 : ℝ) - x.2 0| at he
  rw [abs_of_nonneg hh] at he
  linarith only [he, hs]

private theorem locTest_dyadic_margins {D H R : ℝ} (hH : 0 < H) (hH₁ : 1 ≤ H)
    (hDH : 2 * H ≤ D) (hD : D ≤ 2 * R) :
    let w := D / (2 * H)
    let j := ⌊Real.log w / Real.log 2⌋₊
    let t (i : ℕ) : ℝ := 1 / (2 * (2 : ℝ) ^ i)
    (∀ i, 0 < t i) ∧ t 0 = 1 / 2 ∧ (∀ i, t (i + 1) = t i / 2) ∧ Antitone t ∧
      (∀ i, t i ≤ 1 / 2) ∧ H ≤ t j * D ∧ t j * D ≤ 2 * H ∧
      (j : ℝ) ≤ Real.log R / Real.log 2 := by
  intro w j t
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 1 ≤ w := (le_div_iff₀ (by positivity)).2 (by simpa using hDH)
  have hj : (2 : ℝ) ^ j ≤ w := (Real.pow_le_iff_le_log (by norm_num) (by linarith)).2
    ((le_div_iff₀ hlog2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hw) hlog2.le)))
  have hj' : w < (2 : ℝ) ^ (j + 1) := Real.lt_pow_of_log_lt (by norm_num)
    ((div_lt_iff₀ hlog2).mp (by
      push_cast
      exact Nat.lt_floor_add_one (Real.log w / Real.log 2)))
  have hlt : ∀ i, 0 < t i := fun _ => by dsimp [t]; positivity
  have ht0 : t 0 = 1 / 2 := by simp [t]
  have hts (i : ℕ) : t (i + 1) = t i / 2 := by
    dsimp [t]
    rw [pow_succ]
    ring
  have ht_mono : Antitone t := antitone_nat_of_succ_le fun i => by
    rw [hts]
    linarith only [hlt i]
  have htU (i : ℕ) : t i ≤ 1 / 2 := (ht_mono (Nat.zero_le i)).trans_eq ht0
  have hrmin : H ≤ t j * D := by
    have hh := (le_div_iff₀ (show 0 < 2 * H by positivity)).mp hj
    dsimp [t]
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ (by positivity)).2 (by linarith only [hh])
  have hrmax : t j * D ≤ 2 * H := by
    have hh := (div_lt_iff₀ (show 0 < 2 * H by positivity)).mp hj'
    rw [pow_succ] at hh
    dsimp [t]
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [hh])
  have hlogj : (j : ℝ) ≤ Real.log R / Real.log 2 := by
    have hwr : w ≤ R := (div_le_iff₀ (by positivity)).2 (by
      nlinarith only [hD, mul_le_mul_of_nonneg_left hH₁ (by linarith : 0 ≤ 2 * R)])
    exact (Nat.floor_le (div_nonneg (Real.log_nonneg hw) hlog2.le)).trans
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hwr) hlog2.le)
  exact ⟨hlt, ht0, hts, ht_mono, htU, hrmin, hrmax, hlogj⟩

private theorem locTest_aperture_ordered {μ : PtNorm 1} {A B L s Cs R : ℝ} {N : ℤ}
    {p x y : Vertex 1} {ω : Config 1}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : ∀ w : Pt 1, μ.1 w ≤ B * ‖w‖)
    (hL : 1 ≤ L) (hs : 1 ≤ s) (hR : 4 ≤ R) (hlog : 1 ≤ Real.log R)
    (hCs : 12 ≤ Cs) (hN : 2 ≤ N)
    (hfree : ∀ u v : Vertex 1, ‖point u - point p‖ ≤ 2 * R →
      ‖point v - point p‖ ≤ 2 * R →
      ∃ γ : (latticeGraph 1).Walk u v, (γ.length : ℝ) ≤ L * (‖point v - point u‖ + s) ∧
        walkCost ω γ = passageTime ω u v ∧
        (passageTime ω u v : ℝ) ≤ μ.1 (point v - point u) + s)
    (hcrude : ∀ a b : Vertex 1, ‖point a - point p‖ ≤ 2 * R →
      ‖point b - point p‖ ≤ 2 * R → InStrip 0 N a → InStrip 0 N b →
      (squareTime Cs p R N true ω a b).toReal ≤ A * (‖point b - point a‖ + s))
    (hx : ‖point x - point p‖ ≤ R) (hy : ‖point y - point p‖ ≤ R)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y) (hxy : x.1 ≤ y.1)
    (hslope : |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)|) :
    (squareTime Cs p R N true ω x y).toReal ≤ μ.1 (point y - point x) +
      (2 * A * (96 * L + 3) + 2 * B * (96 * L + 2) +
        2 * (4 * B + 1) * (24 * L + 1) / Real.log 2) * s * Real.log R := by
  let D : ℝ := y.1 - (x.1 : ℝ)
  let H := 16 * L * s
  let E := 2 * A * (96 * L + 3) + 2 * B * (96 * L + 2) +
    2 * (4 * B + 1) * (24 * L + 1) / Real.log 2
  have hH : 0 < H := by dsimp [H]; positivity
  have hH₁ : 1 ≤ H := by dsimp [H]; nlinarith only [hL, hs, mul_le_mul_of_nonneg_right hL (by
    linarith : 0 ≤ s)]
  have hR₁ : 1 ≤ R := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEd : A * (96 * L + 1) ≤ E := by
    dsimp [E]
    have h₁ : 0 ≤ 2 * B * (96 * L + 2) := by positivity
    have h₂ : 0 ≤ 2 * (4 * B + 1) * (24 * L + 1) / Real.log 2 := by positivity
    nlinarith only [h₁, h₂, hA, mul_nonneg hA (by linarith : 0 ≤ L)]
  have hE : 0 ≤ E := (by positivity : 0 ≤ A * (96 * L + 1)).trans hEd
  have hd := locTest_norm_le_three_horizontal hxy hslope
  have hD : D ≤ 2 * R := by
    have ha := stripCompare_abs_fst_le_norm (point y - point x)
    change |D| ≤ _ at ha
    exact (le_abs_self D).trans (ha.trans (locTest_norm_displacement_le hx hy))
  have hx' : ‖point x - point p‖ ≤ 2 * R := by linarith
  have hy' : ‖point y - point p‖ ≤ 2 * R := by linarith
  change _ ≤ μ.1 (point y - point x) + E * s * Real.log R
  by_cases hshort : D < 2 * H
  · have hh := hcrude x y hx' hy' hxs hys
    have hd' : ‖point y - point x‖ + s ≤ (96 * L + 1) * s := by dsimp [H] at hshort; linarith
    have hp := mul_le_mul_of_nonneg_right hEd (by linarith : 0 ≤ s)
    have hlog' := le_mul_of_one_le_right (mul_nonneg hE (by linarith : 0 ≤ s)) hlog
    linarith only [hh, mul_le_mul_of_nonneg_left hd' hA, hp, hlog', apply_nonneg μ.1 (point y -
      point x)]
  have hDH : 2 * H ≤ D := le_of_not_gt hshort
  have hD₀ : 0 < D := by linarith
  let j := ⌊Real.log (D / (2 * H)) / Real.log 2⌋₊
  let t (i : ℕ) : ℝ := 1 / (2 * (2 : ℝ) ^ i)
  obtain ⟨hlt, htzero, hts, ht_mono, htU, hrmin, hrmax, hlogj⟩ :=
    locTest_dyadic_margins hH hH₁ hDH hD
  have ht0 : t 0 = 1 / 2 := htzero
  let n : ℕ := ⌈24 * L⌉₊
  have hnR : 24 * L ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < n := Nat.cast_pos.mp (by linarith only [hnR, hL] : (0 : ℝ) < n)
  have hnU : (n : ℝ) ≤ 24 * L + 1 := (Nat.ceil_lt_add_one (show 0 ≤ 24 * L by positivity)).le
  let g (a : ℝ) := floorVertex (locTestChord x y a)
  let S (a b : ℝ) := (squareTime Cs p R N true ω (g a) (g b)).toReal
  let M := μ.1 (point y - point x)
  let W := (4 * B + s) * (n : ℝ)
  have hball {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
      ‖point (g a) - point p‖ ≤ 2 * R :=
    (locTest_chord_rounded_ball_le hx hy h₀ h₁).trans (by linarith)
  have hmargin {r a : ℝ} (ha : r ≤ a) (hb : a ≤ 1 - r) :
      r * D - 1 < ((g a).1 : ℝ) ∧ r * D ≤ (N : ℝ) - (g a).1 := by
    obtain ⟨hl, hu⟩ := locTest_chord_rounded_fst x y a
    have hxl : 0 ≤ (x.1 : ℝ) := by exact_mod_cast hxs.1
    have hyr : (y.1 : ℝ) ≤ N := by exact_mod_cast hys.2
    change (↑(g a).1 : ℝ) ≤ x.1 + a * D at hl
    change (x.1 : ℝ) + a * D < (g a).1 + 1 at hu
    have h₁ := mul_le_mul_of_nonneg_right ha hD₀.le
    have h₂ := mul_le_mul_of_nonneg_right hb hD₀.le
    constructor <;> dsimp [D] at * <;> nlinarith only [hl, hu, hxl, hyr, h₁, h₂]
  have hstrip {a : ℝ} (ha : t j ≤ a) (hb : a ≤ 1 - t j) : InStrip 0 N (g a) := by
    obtain ⟨hl, hu⟩ := hmargin ha hb
    have h₁ : (0 : ℝ) ≤ (g a).1 := by linarith only [hl, hrmin, hH₁]
    have h₂ : ((g a).1 : ℝ) ≤ N := by linarith only [hu, hrmin, hH₁]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have htri {a b d : ℝ} (ha : a ∈ Set.Icc (t j) (1 - t j))
      (hb : b ∈ Set.Icc (t j) (1 - t j)) (hd' : d ∈ Set.Icc (t j) (1 - t j)) :
      S a d ≤ S a b + S b d := by
    have hb' (i : ℝ) (hi : i ∈ Set.Icc (t j) (1 - t j)) :=
      hball (le_trans (hlt j).le hi.1) (by linarith only [hi.2, hlt j])
    exact locTest_squareTime_strip_real_triangle
      (locTest_squareTime_strip_finite hCs hR₁ hN (hb' a ha) (hb' b hb)
        (hstrip ha.1 ha.2) (hstrip hb.1 hb.2))
      (locTest_squareTime_strip_finite hCs hR₁ hN (hb' b hb) (hb' d hd')
        (hstrip hb.1 hb.2) (hstrip hd'.1 hd'.2))
  have hband {r a b : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (hclear : H ≤ r * D)
      (ha : r ≤ a) (hb : b ≤ 1 - r) (hab : a ≤ b) (hlen : b - a ≤ r) :
      S a b ≤ (b - a) * M + W := by
    have hδ : L * ((b - a) / n * ‖point y - point x‖) ≤ r * D / 8 := by
      have hlen' : L * (b - a) * ‖point y - point x‖ ≤ L * r * (3 * D) := by
        gcongr
      have hn' := mul_le_mul_of_nonneg_right hnR (mul_nonneg hr.le hD₀.le)
      rw [show L * ((b - a) / n * ‖point y - point x‖) =
        (L * (b - a) * ‖point y - point x‖) / n by ring]
      exact (div_le_iff₀ (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)).2
        (by nlinarith only [hlen', hn'])
    have hsL : L * (4 + s) ≤ 5 * L * s := by
      nlinarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ L)]
    have hl : L * ((b - a) / n * ‖point y - point x‖ + 4 + s) < r * D - 1 := by
      have hLs : 1 ≤ L * s := by
        nlinarith only [mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ s), hs]
      dsimp [H] at hclear
      nlinarith only [hδ, hsL, hLs, hclear]
    apply locTest_mesh_strip_le hB hμ (by linarith) hs hR₁ hCs hN hfree hab hn
    · intro z hz
      exact hball (by linarith only [hz.1, ha, hr]) (by linarith only [hz.2, hb, hr])
    · intro z hz
      obtain ⟨hleft, hright⟩ := hmargin (ha.trans hz.1) (hz.2.trans hb)
      exact ⟨hl.trans hleft, by linarith only [hl, hright]⟩
    · have hrd := mul_le_mul_of_nonneg_right hr' hD₀.le
      linarith only [hl, hrd, hD, mul_le_mul_of_nonneg_right hCs (by linarith : 0 ≤ R), hR]
  have ht_mem {i : ℕ} (hi : i ≤ j) : t i ∈ Set.Icc (t j) (1 - t j) :=
    ⟨ht_mono hi, by linarith only [htU i, htU j]⟩
  have ht_mem' {i : ℕ} (hi : i ≤ j) : 1 - t i ∈ Set.Icc (t j) (1 - t j) :=
    ⟨by linarith only [htU i, htU j], by linarith only [ht_mono hi]⟩
  have hmid : ∀ i ≤ j, S (t i) (1 - t i) ≤ (1 - 2 * t i) * M + 2 * i * W := by
    intro i
    induction i with
    | zero =>
      intro _
      have hself : S (t 0) (t 0) = 0 := by
        have hsq := locTest_support_in_square (Cs := Cs) (hball (hlt 0).le ((htU 0).trans (by
          norm_num)))
          (.nil : (latticeGraph 1).Walk (g (t 0)) (g (t 0))) (by
            simp; nlinarith only [hCs, hR, mul_nonneg (sub_nonneg.mpr hCs) (show 0 ≤
              R by linarith)])
        have hballself := hsq _ SimpleGraph.Walk.nil.start_mem_support
        exact congrArg ENNReal.toReal (locTest_squareTime_self (N := N) ω hballself)
      have he : 1 - t 0 = t 0 := by rw [ht0]; norm_num
      rw [he, hself, ht0]
      norm_num
    | succ i ih =>
      intro hi
      have hc : H ≤ t (i + 1) * D := hrmin.trans
        (mul_le_mul_of_nonneg_right (ht_mono hi) hD₀.le)
      have hstep := hts i
      have h₁ := hband (a := t (i + 1)) (b := t i) (hlt (i + 1)) (htU _) hc (le_refl _)
        (by linarith only [htU i, htU (i + 1)]) (ht_mono (Nat.le_succ i)) (by linarith only [hstep])
      have h₂ := hband (a := 1 - t i) (b := 1 - t (i + 1)) (hlt (i + 1)) (htU _) hc
        (by linarith only [htU i, htU (i + 1)]) (le_refl _)
        (sub_le_sub_left (ht_mono (Nat.le_succ i)) 1) (by linarith only [hstep])
      have hi' := (Nat.le_succ i).trans hi
      have h₃ := htri (ht_mem hi) (ht_mem hi') (ht_mem' hi)
      have h₄ := htri (ht_mem hi') (ht_mem' hi') (ht_mem' hi)
      push_cast
      nlinarith only [h₁, h₂, h₃, h₄, ih hi']
  let u := g (t j)
  let v := g (1 - t j)
  have hu : ‖point u - point x‖ ≤ (96 * L + 2) * s := by
    have h₁ := locTest_chord_round_le (locTestChord x y (t j))
    have h₂ := locTest_chord_dist x y (hlt j).le
    rw [show locTestChord x y 0 = point x by simp [locTestChord], sub_zero] at h₂
    have h₃ := mul_le_mul_of_nonneg_left hd (hlt j).le
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (point u) (locTestChord x y (t j)) (point x)
    dsimp [H] at hrmax
    dsimp [u, g] at h₄
    nlinarith only [h₁, h₂, h₃, h₄, hrmax, hs]
  have hv : ‖point v - point y‖ ≤ (96 * L + 2) * s := by
    have h₁ := locTest_chord_round_le (locTestChord x y (1 - t j))
    have h₂ := locTest_chord_dist x y (show 1 - t j ≤ 1 by linarith only [hlt j])
    rw [show locTestChord x y 1 = point y by rw [locTestChord, one_smul, add_sub_cancel],
      show 1 - (1 - t j) = t j by ring] at h₂
    have h₃ := mul_le_mul_of_nonneg_left hd (hlt j).le
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (point v) (locTestChord x y (1 - t j)) (point y)
    rw [norm_sub_rev (locTestChord x y (1 - t j)) (point y)] at h₄
    dsimp [H] at hrmax
    dsimp [v, g] at h₄
    nlinarith only [h₁, h₂, h₃, h₄, hrmax, hs]
  have htailx := hcrude x u hx' (hball (hlt j).le (by linarith only [htU j])) hxs
    (hstrip (le_refl _) (by linarith only [htU j]))
  have htaily := hcrude v y (hball (by linarith only [htU j]) (by linarith only [hlt j])) hy'
    (hstrip (by linarith only [htU j]) (le_refl _)) hys
  rw [norm_sub_rev (point y) (point v)] at htaily
  have hmid' : (squareTime Cs p R N true ω u v).toReal ≤ M + 2 * j * W :=
    (hmid j (le_refl _)).trans (by nlinarith only [mul_nonneg (hlt j).le (show 0 ≤
      M from apply_nonneg μ.1 _)])
  have hfin {a b : Vertex 1} := locTest_squareTime_strip_finite (ω := ω) (p := p) (x := a) (y :=
    b) hCs hR₁ hN
  have hu' := hball (hlt j).le (show t j ≤ 1 by linarith only [htU j])
  have hv' := hball (show 0 ≤ 1 - t j by linarith only [htU j]) (by linarith only [hlt j])
  have hus := hstrip (le_refl (t j)) (by linarith only [htU j])
  have hvs := hstrip (show t j ≤ 1 - t j by linarith only [htU j]) (le_refl (1 - t j))
  have h₁ := locTest_squareTime_strip_real_triangle (hfin hx' hu' hxs hus) (hfin hu' hv' hus hvs)
  have h₂ := locTest_squareTime_strip_real_triangle (hfin hx' hv' hxs hvs) (hfin hv' hy' hvs hys)
  have hW : W ≤ (4 * B + 1) * s * (24 * L + 1) := by
    have hh : 4 * B + s ≤ (4 * B + 1) * s := by
      nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * B by positivity)]
    exact mul_le_mul hh hnU (Nat.cast_nonneg _) (by positivity)
  have hsum : 2 * (j : ℝ) * W ≤
      (2 * (4 * B + 1) * (24 * L + 1) / Real.log 2) * s * Real.log R := by
    calc
      _ ≤ (2 * (Real.log R / Real.log 2)) * ((4 * B + 1) * s * (24 * L + 1)) :=
        mul_le_mul (by linarith only [hlogj]) hW (by dsimp [W]; positivity) (by positivity)
      _ = _ := by ring
  have hend (d : ℝ) (hd' : d ≤ (96 * L + 2) * s) :
      A * (d + s) ≤ A * (96 * L + 3) * s * Real.log R := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hd' (le_refl s)) hA
    have hh' := le_mul_of_one_le_right (show 0 ≤ A * (96 * L + 3) * s by positivity) hlog
    nlinarith only [hh, hh']
  have hBterm : 0 ≤ 2 * B * (96 * L + 2) * s * Real.log R := by positivity
  dsimp [E]
  nlinarith only [h₁, h₂, hmid', htailx.trans (hend _ hu), htaily.trans (hend _ hv), hsum, hBterm]

theorem locTest_aperture_strip_upper {μ : PtNorm 1} {A B L s Cs R : ℝ} {N : ℤ}
    {p x y : Vertex 1} {ω : Config 1}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : ∀ w : Pt 1, μ.1 w ≤ B * ‖w‖)
    (hL : 1 ≤ L) (hs : 1 ≤ s) (hR : 4 ≤ R) (hlog : 1 ≤ Real.log R)
    (hCs : 12 ≤ Cs) (hN : 2 ≤ N)
    (hfree : ∀ u v : Vertex 1, ‖point u - point p‖ ≤ 2 * R →
      ‖point v - point p‖ ≤ 2 * R →
      ∃ γ : (latticeGraph 1).Walk u v, (γ.length : ℝ) ≤ L * (‖point v - point u‖ + s) ∧
        walkCost ω γ = passageTime ω u v ∧
        (passageTime ω u v : ℝ) ≤ μ.1 (point v - point u) + s)
    (hcrude : ∀ a b : Vertex 1, ‖point a - point p‖ ≤ 2 * R →
      ‖point b - point p‖ ≤ 2 * R → InStrip 0 N a → InStrip 0 N b →
      (squareTime Cs p R N true ω a b).toReal ≤ A * (‖point b - point a‖ + s))
    (hx : ‖point x - point p‖ ≤ R) (hy : ‖point y - point p‖ ≤ R)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y)
    (hslope : |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)|) :
    (squareTime Cs p R N true ω x y).toReal ≤ μ.1 (point y - point x) +
      (2 * A * (96 * L + 3) + 2 * B * (96 * L + 2) +
        2 * (4 * B + 1) * (24 * L + 1) / Real.log 2) * s * Real.log R := by
  rcases le_total x.1 y.1 with hxy | hyx
  · exact locTest_aperture_ordered hA hB hμ hL hs hR hlog hCs hN hfree hcrude hx hy hxs hys hxy
      hslope
  · have hslope' : |((x.2 0 - y.2 0 : ℤ) : ℝ)| ≤ 2 * |((x.1 - y.1 : ℤ) : ℝ)| := by
      simpa only [Int.cast_sub, abs_sub_comm] using hslope
    have hh := locTest_aperture_ordered hA hB hμ hL hs hR hlog hCs hN hfree hcrude hy hx hys hxs
      hyx hslope'
    rw [locTest_squareTime_strip_symm Cs p R N ω x y, ← neg_sub (point x) (point y), map_neg_eq_map]
    exact hh

end FPPLattice
