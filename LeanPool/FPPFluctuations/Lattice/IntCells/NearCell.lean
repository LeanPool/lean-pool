/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import Mathlib.MeasureTheory.Measure.Restrict
import LeanPool.FPPFluctuations.Lattice.IntCells.Chord
import LeanPool.FPPFluctuations.Lattice.IntCells.Mesh
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Cells
import Mathlib.Tactic.Linarith

/-! Simultaneous lower bounds for one pair of intrinsic cells at variable cut times. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

private theorem intCell_cell_separation {X Y : ℝ} {i j : ℤ}
    (hi : X ∈ Icc (i : ℝ) (i + 1)) (hj : Y ∈ Icc (j : ℝ) (j + 1)) :
    |(Y - X) - ((j : ℝ) - i)| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith only [hi.2, hj.1], by linarith only [hi.1, hj.2]⟩

private theorem intCell_pair_weight {H θ r X Y U Z : ℝ} {i j : ℤ} (hH : 0 < H)
    (hθ : θ ≤ 1 / 32) (hr : 1 ≤ r) (hr' : r ≤ H + 3)
    (hi : X ∈ Icc (i : ℝ) (i + 1)) (hj : Y ∈ Icc (j : ℝ) (j + 1))
    (hclose : |(Z - U) - (Y - X)| ≤ 2 * θ) :
    intTimeFactor r + Real.sqrt |Z - U| ≤ H + 6 + Real.sqrt |(j : ℝ) - i| := by
  have ht : intTimeFactor r ≤ H + 4 := by
    unfold intTimeFactor
    split
    · have h₁ := Real.rpow_le_rpow (zero_le_one.trans hr) (by assumption)
        (show 0 ≤ (1 / 10 : ℝ) by norm_num)
      rw [Real.one_rpow] at h₁
      linarith only [h₁, hH]
    · apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith only [hr', hH, sq_nonneg H]
  have hs := intCell_cell_separation hi hj
  have hstep := abs_add_le ((Z - U) - (Y - X)) ((Y - X) - ((j : ℝ) - i))
  have hstep' := abs_add_le ((Z - U) - ((j : ℝ) - i)) ((j : ℝ) - i)
  rw [show (Z - U) - (Y - X) + (Y - X - ((j : ℝ) - i)) = (Z - U) - ((j : ℝ) - i) by ring] at hstep
  rw [sub_add_cancel] at hstep'
  have he : |Z - U| ≤ |(j : ℝ) - i| + 2 := by linarith only [hs, hclose, hstep, hstep', hθ]
  have hh : Real.sqrt |Z - U| ≤ Real.sqrt |(j : ℝ) - i| + 2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith only [he, Real.sq_sqrt (abs_nonneg ((j : ℝ) - i)),
      Real.sqrt_nonneg |(j : ℝ) - i|]
  linarith only [ht, hh]

private theorem intCell_measure_finite_union {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (E : I → Set Ω) (B : ℝ≥0∞) (h : ∀ i, P (E i) ≤ B) :
    P (⋃ i, E i) ≤ (Fintype.card I : ℝ≥0∞) * B := by
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _ : I, B := tsum_le_tsum h
    _ = _ := by rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem intCell_near_cell_tail
    (P : Measure (Config 1)) (μ : PtNorm 1) (H θ U D : ℝ)
    (hH : 0 < H) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 32) (hU : 0 < U) (hD : 0 < D) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ (n t q w : ℝ) (hq : 0 < q), 0 < n → 0 < w → w ≤ n → |t| ≤ 1 →
        1 ≤ θ * n → 1 ≤ θ * w → n * secondDiff μ t (w / n) = q →
        ∀ v : ℝ, 1 ≤ v →
        (∀ x : Vertex 1, P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - n| ≤ θ * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * w ∧
            (U * v ^ 2 < intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              U * v ^ 2 < intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (U * Real.exp (-v))) →
        (∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          P {ω | D * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) + Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v))) →
        ∀ a i j : ℤ,
        P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
          scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧ scCoordY t w y ∈ Icc (j : ℝ) (j + 1) ∧
          |((y - x).2 0 : ℝ) - t * (y - x).1| ≤ n / 4 ∧
          intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x y <
            |scCoordY t w y - scCoordY t w x| - C - C * v ^ 2 * (1 + Real.sqrt |(j : ℝ) - i|)} ≤
          ENNReal.ofReal (B * Real.exp (-v)) := by
  classical
  let h := θ / 2
  have hh : 0 < h := half_pos hθ
  obtain ⟨M, hM⟩ := exists_nat_ge ((1 : ℝ) / h)
  obtain ⟨N, hN⟩ := exists_nat_ge (H / h)
  let I := Fin (M + 1) × Fin (N + 1) × Fin (M + 1)
  have hI : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨(0, 0, 0)⟩
  let C := 2 * (H + 3) + 2 * θ + D * (H + 7) + 2 * U
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨(Fintype.card I : ℝ) * (2 * U + 1), C, by positivity, hC, ?_⟩
  intro n t q w hq hn hw hwn ht htn htw heq v hv hcap hpair a i j
  let b := symmSecant μ t (w / n)
  let A (p : Fin (M + 1)) := intCellAnchor n t w a (-1) ((i : ℝ) + h * (p : ℕ))
  let Z (r : Fin (N + 1)) (s : Fin (M + 1)) :=
    intCellAnchor n t w a (h * (r : ℕ) + 1) ((j : ℝ) + h * (s : ℕ))
  let cap (u : Vertex 1) : Set (Config 1) := {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - n| ≤ θ * n ∧
    |(d.2 0 : ℝ) - t * d.1| ≤ θ * w ∧
    (U * v ^ 2 < intFreeCost μ t b q hq ω u (u + d) ∨
      U * v ^ 2 < intFreeCost μ t b q hq ω (u - d) u)}
  let W (d : Vertex 1) := intTimeFactor (scCoordR n d) + Real.sqrt |scCoordY t w d|
  let chord (u z : Vertex 1) : Set (Config 1) :=
    if 0 < (z - u).1 ∧ |((z - u).2 0 : ℝ) / ((z - u).1 : ℝ)| ≤ 2 then
      {ω | D * q * v ^ 2 * W (z - u) < |(passageTime ω u z : ℝ) - ((z - u).1 : ℝ) *
        slopeCost μ (((z - u).2 0 : ℝ) / ((z - u).1 : ℝ))|}
    else ∅
  have hchord (u z : Vertex 1) : P (chord u z) ≤ ENNReal.ofReal (Real.exp (-v)) := by
    dsimp only [chord]
    split
    · rename_i htest
      exact intCell_measure_chord_of_vtx μ t n w (D * q * v ^ 2) v u z htest.1 hpair htest.2
    · simp
  let E (k : I) := (cap (A k.1) ∪ cap (Z k.2.1 k.2.2)) ∪ chord (A k.1) (Z k.2.1 k.2.2)
  have hE (k : I) : P (E k) ≤ ENNReal.ofReal ((2 * U + 1) * Real.exp (-v)) := by
    have hc : P (cap (A k.1) ∪ cap (Z k.2.1 k.2.2)) ≤
        ENNReal.ofReal (U * Real.exp (-v)) + ENNReal.ofReal (U * Real.exp (-v)) :=
      (measure_union_le _ _).trans (add_le_add (hcap _) (hcap _))
    exact (measure_union_le _ _).trans ((add_le_add hc (hchord _ _)).trans (by
      have h₁ : 0 ≤ U * Real.exp (-v) := by positivity
      rw [← ENNReal.ofReal_add h₁ h₁, ← ENNReal.ofReal_add (add_nonneg h₁ h₁) (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf
      exact le_rfl))
  refine (measure_mono (t := ⋃ k, E k) ?_).trans
    ((intCell_measure_finite_union P E _ hE).trans ?_)
  · rintro ω ⟨x, y, hx, hxy, hyH, hi, hj, hnear, hbad⟩
    have hx₀ : |((x.1 : ℝ) - a) / n - 0| ≤ θ / 2 := by simpa only [hx, sub_self, zero_div,
      abs_zero] using hh.le
    have hxyR : 0 ≤ (y.1 : ℝ) - a := by exact_mod_cast hxy
    have hy₀ : ((y.1 : ℝ) - a) / n ∈ Icc 0 H :=
      ⟨div_nonneg hxyR hn.le, (div_le_iff₀ hn).2 hyH⟩
    obtain ⟨r, hr⟩ := intCell_mesh_cover hh hN hy₀
    obtain ⟨p, hp⟩ := intCell_mesh_cover hh hM
      (show scCoordY t w x - (i : ℝ) ∈ Icc 0 1 from
        ⟨by linarith only [hi.1], by linarith only [hi.2]⟩)
    obtain ⟨s, hs⟩ := intCell_mesh_cover hh hM
      (show scCoordY t w y - (j : ℝ) ∈ Icc 0 1 from
        ⟨by linarith only [hj.1], by linarith only [hj.2]⟩)
    let u := A p
    let z := Z r s
    have hp' : |scCoordY t w x - ((i : ℝ) + h * (p : ℕ))| ≤ θ / 2 := by
      rwa [← sub_sub]
    have hs' : |scCoordY t w y - ((j : ℝ) + h * (s : ℕ))| ≤ θ / 2 := by
      rwa [← sub_sub]
    have hu := intCell_anchor_cover hn hw htn htw a x 0 _ true hx₀ hp'
    have hz := intCell_anchor_cover hn hw htn htw a y (h * (r : ℕ)) _ false hr hs'
    simp only [ite_true, zero_sub] at hu
    simp only [Bool.false_eq_true, ite_false] at hz
    change |((x - u).1 : ℝ) - n| ≤ θ * n ∧ |((x - u).2 0 : ℝ) - t * (x - u).1| ≤ θ * w at hu
    change |((z - y).1 : ℝ) - n| ≤ θ * n ∧ |((z - y).2 0 : ℝ) - t * (z - y).1| ≤ θ * w at hz
    have hxyR' : 0 ≤ ((y - x).1 : ℝ) := by simpa only [Prod.fst_sub, Int.cast_sub, hx] using hxyR
    have hyH' : ((y - x).1 : ℝ) ≤ H * n := by simpa only [Prod.fst_sub, Int.cast_sub, hx] using hyH
    obtain ⟨hm₁, hm₂, htest, hclose⟩ :=
      intCell_chord_time_height hn hw hwn ht hθ' x y u z hxyR' hyH' hnear hu.1 hz.1 hu.2 hz.2
    have hm : 0 < (z - u).1 := by exact_mod_cast hn.trans_le hm₁
    apply mem_iUnion.mpr
    refine ⟨(p, r, s), ?_⟩
    by_contra hgood
    change ω ∉ (cap u ∪ cap z) ∪ chord u z at hgood
    have hu' : intFreeCost μ t b q hq ω u x ≤ U * v ^ 2 := by
      by_contra! hbad'
      apply hgood
      exact Or.inl (Or.inl ⟨x - u, hu.1, hu.2, Or.inl (by rwa [add_sub_cancel])⟩)
    have hz' : intFreeCost μ t b q hq ω y z ≤ U * v ^ 2 := by
      by_contra! hbad'
      apply hgood
      exact Or.inl (Or.inr ⟨z - y, hz.1, hz.2, Or.inr (by rwa [sub_sub_cancel])⟩)
    have hmid : |(passageTime ω u z : ℝ) - ((z - u).1 : ℝ) *
        slopeCost μ (((z - u).2 0 : ℝ) / ((z - u).1 : ℝ))| ≤ q * (D * v ^ 2 * W (z - u)) := by
      by_contra! hbad'
      apply hgood
      apply Or.inr
      dsimp only [chord]
      rw [ite_eq_left ⟨hm, htest⟩]
      change D * q * v ^ 2 * W (z - u) < _
      exact (by simpa only [mul_assoc, mul_left_comm D q] using hbad')
    have hshape := intCell_chord_reduced_lower μ hn hq hw heq ω u z hm hmid
    change _ ≤ intFreeCost μ t b q hq ω u z at hshape
    have hdist : |scCoordY t w y - scCoordY t w x| ≤ |scCoordY t w z - scCoordY t w u| + 2 * θ := by
      have hh' := abs_sub (scCoordY t w z - scCoordY t w u)
        ((scCoordY t w z - scCoordY t w u) - (scCoordY t w y - scCoordY t w x))
      rw [sub_sub_cancel] at hh'
      linarith only [hh', hclose]
    have hr₁ : 1 ≤ scCoordR n (z - u) := (le_div_iff₀ hn).2 (by simpa only [one_mul] using hm₁)
    have hr₂ : scCoordR n (z - u) ≤ H + 3 := (div_le_iff₀ hn).2 hm₂
    have hW : W (z - u) ≤ H + 6 + Real.sqrt |(j : ℝ) - i| := by
      dsimp only [W]
      rw [scLargeLower_coordY_sub]
      exact intCell_pair_weight hH hθ' hr₁ hr₂ hi hj hclose
    have htri₁ := intCell_freeCost_triangle μ t b q hq ω u x y
    have htri₂ := intCell_freeCost_triangle μ t b q hq ω u y z
    have hVs : D * v ^ 2 * W (z - u) ≤
        D * (H + 7) * v ^ 2 * (1 + Real.sqrt |(j : ℝ) - i|) := calc
      _ ≤ D * v ^ 2 * (H + 6 + Real.sqrt |(j : ℝ) - i|) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ D * v ^ 2 * ((H + 7) * (1 + Real.sqrt |(j : ℝ) - i|)) := by
        gcongr
        nlinarith only [mul_nonneg hH.le (Real.sqrt_nonneg |(j : ℝ) - i|), Real.sqrt_nonneg |(j :
          ℝ) - i|]
      _ = _ := by ring
    have hU₂ : 2 * U * v ^ 2 ≤ 2 * U * v ^ 2 * (1 + Real.sqrt |(j : ℝ) - i|) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [Real.sqrt_nonneg |(j : ℝ) - i|])
    have hC₁ : 2 * (H + 3) + 2 * θ ≤ C := by
      have hnonnegative : 0 ≤ D * (H + 7) := by positivity
      dsimp only [C]
      linarith only [hnonnegative, hU]
    have hC₂ : D * (H + 7) + 2 * U ≤ C := by dsimp only [C]; linarith only [hH, hθ]
    have hVC := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg v)) (show 0 ≤ 1 + Real.sqrt |(j : ℝ) - i| by
        positivity)
    change intFreeCost μ t b q hq ω x y < _ at hbad
    linarith only [hbad, hshape, hr₂, hdist, hu', hz', htri₁, htri₂, hVs, hU₂, hC₁, hVC]
  · have hI₀ : 0 ≤ (Fintype.card I : ℝ) := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hI₀, mul_assoc]

end FPPLattice
