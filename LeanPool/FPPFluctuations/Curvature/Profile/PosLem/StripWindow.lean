/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.RegInputs.Scale
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform strip-to-plane comparison on a bounded transverse window. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- On the chart, the transverse scale is bounded by a constant times the length. -/
theorem posLem_scaleW_le_linear (μ : PtNorm 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s → scaleW μ s t ≤ D * s := by
  obtain ⟨C, hC, hshift⟩ := reg_scaleR_shift μ
  have hR₁ : 0 < scaleR μ 1 0 := (FPPLattice.Provider.scaleR_spec μ one_pos 0).1
  let D := (C * (scaleR μ 1 0 + Real.sqrt (5 / 4))) ^ 2
  refine ⟨D, by dsimp [D]; positivity, fun t ht s hs => ?_⟩
  have hscale : scaleR μ 1 t ≤ C * (scaleR μ 1 0 + Real.sqrt (5 / 4)) := by
    have h := hshift 0 t (by norm_num) (ht.trans (by norm_num)) 1 le_rfl
    simp only [sub_zero, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt ht) _) hC.le)
  have hpos : 0 < scaleR μ s t := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1
  have h := (scaleR_le_sqrt_mul μ one_pos hs t).trans
    (mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _))
  have hh := pow_le_pow_left₀ hpos.le h 2
  rwa [div_one, mul_pow, Real.sq_sqrt (zero_le_one.trans hs), mul_comm s] at hh

/-- Pairs on the two faces with starts in the chosen interval and bounded transverse
displacement. -/
@[expose] def posLemWindow (a : ℤ) (s : ℕ) (t h W B : ℝ) (x y : Vertex 1) : Prop :=
  x.1 = a ∧ y.1 = a + s ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + W ∧
    |lineOffset t 0 (y - x)| ≤ B * W

private theorem posLem_window_vertical {a : ℤ} {s : ℕ} {t h W B : ℝ} {x y : Vertex 1}
    (hxy : posLemWindow a s t h W B x y) :
    |(y.2 0 : ℝ) - x.2 0 - t * s| ≤ B * W := by
  obtain ⟨hx, hy, _, _, h⟩ := hxy
  change |((y.2 0 - x.2 0 : ℤ) : ℝ) - 0 - t * ((y.1 - x.1 : ℤ) : ℝ)| ≤ B * W at h
  have heq : y.1 - x.1 = (s : ℤ) := by omega
  simpa only [heq, Int.cast_natCast, Int.cast_sub, sub_zero] using h

private theorem posLem_window_centers {a : ℤ} {s : ℕ} {t h W B : ℝ} {x y : Vertex 1}
    (hxy : posLemWindow a s t h W B x y) :
    |(x.2 0 : ℝ) - h| ≤ W ∧ |(y.2 0 : ℝ) - (h + t * s)| ≤ (B + 1) * W := by
  have hx : |(x.2 0 : ℝ) - h| ≤ W :=
    abs_le.2 ⟨by linarith only [hxy.2.2.1, hxy.2.2.2],
      by linarith only [hxy.2.2.2]⟩
  refine ⟨hx, ?_⟩
  have hy := posLem_window_vertical hxy
  rw [show (y.2 0 : ℝ) - (h + t * s) =
      ((y.2 0 : ℝ) - x.2 0 - t * s) + ((x.2 0 : ℝ) - h) by ring]
  exact (abs_add_le ..).trans (by linarith only [hy, hx])

private theorem posLem_window_index (j : ℕ) (q : ℤ) (z : ℝ) (hz : |(q : ℝ) - z| + 1 ≤ j) :
    ∃ i : Fin (2 * j + 1), q = round z + i.val - j := by
  have hh := (abs_sub_le (q : ℝ) z (round z : ℝ)).trans
    (add_le_add (le_rfl : |(q : ℝ) - z| ≤ _) (abs_sub_round z))
  have hq : |q - round z| ≤ (j : ℤ) := by
    exact_mod_cast (show |(q : ℝ) - round z| ≤ (j : ℝ) by linarith only [hh, hz])
  let n := (q - round z + j).toNat
  obtain ⟨hl, hu⟩ := abs_le.mp hq
  have hn : (n : ℤ) = q - round z + j := Int.toNat_of_nonneg (by omega)
  exact ⟨⟨n, by omega⟩, by dsimp; omega⟩

private theorem posLem_tendsto_strip_bound {k c θ : ℝ} (hk : 0 < k) (hc : 0 < c) (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-(c * (k * (n : ℝ) ^ (1 / 4 : ℝ)) ^ θ)))
      atTop (𝓝 0) := by
  let p := θ / 4
  have hp : 0 < p := by dsimp [p]; positivity
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / p) (c * k ^ θ) (by positivity)).comp
    ((tendsto_rpow_atTop hp).comp hcast)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  change ((n : ℝ) ^ p) ^ (2 / p) * Real.exp (- (c * k ^ θ) * (n : ℝ) ^ p) = _
  rw [← Real.rpow_mul hn0, show p * (2 / p) = 2 by field_simp [hp.ne'],
    Real.rpow_two, Real.mul_rpow hk.le (Real.rpow_nonneg hn0 _), ← Real.rpow_mul hn0]
  have he : (1 / 4 : ℝ) * θ = p := by dsimp [p]; ring
  rw [he]
  congr 2
  ring

/-- A polynomial union bound absorbs the strip comparison errors on the window. -/
theorem posLem_strip_window {P : Measure (Config 1)} (μ : PtNorm 1)
    {D B k ε p : ℝ} (hD : 0 < D) (hB : 0 < B) (hk : 0 < k) (hε : 0 < ε) (hp : 0 < p)
    {c C θ : ℝ} (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ)
    (hstrip : ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
      |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ (5 / 4 + B * D) * ((y.1 - x.1 : ℤ) : ℝ) →
      ∀ v : ℝ, 1 ≤ v →
      P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) :
    ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℕ, N ≤ l → 2 ≤ l → l ≤ s →
      k * (l : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ l t → scaleW μ l t ≤ D * l →
      ∀ a : ℤ, ∀ h : ℝ,
      P {ω | ∃ x y : Vertex 1, posLemWindow a s t h (scaleW μ l t) B x y ∧
        ε * scaleR μ l t < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
        ENNReal.ofReal p := by
  classical
  let J := ⌈(B + 1) * D + 1⌉₊
  let A := C * (2 * (J : ℝ) + 1) ^ 2
  have hlim := tendsto_const_nhds (x := A) |>.mul (posLem_tendsto_strip_bound (mul_pos hε hk) hc hθ)
  rw [mul_zero] at hlim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hp))
  have hlim' := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlim'.eventually_ge_atTop (1 / (ε * k)))
  refine ⟨max N₁ N₂, fun t ht l s hl hl₂ hls hlo hW a h => ?_⟩
  let Q := scaleR μ l t
  let W := scaleW μ l t
  let j := J * l
  let T := Fin (2 * j + 1)
  let x (i : T) := vtx a (round h + i.val - j)
  let y (i : T) := vtx (a + s) (round (h + t * s) + i.val - j)
  let E (i : T × T) := {ω | posLemWindow a s t h W B (x i.1) (y i.2) ∧
    ε * Q < (stripTime a (a + s) ω (x i.1) (y i.2)).toReal - (passageTime ω (x i.1) (y i.2) : ℝ)}
  have h₁ : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hJ : (B + 1) * D + 1 ≤ J := Nat.le_ceil _
  have hj : (B + 1) * W + 1 ≤ (j : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α := ℝ) l),
      mul_le_mul_of_nonneg_left hW (show 0 ≤ B + 1 by positivity), h₁]
  have hcover : {ω | ∃ z w : Vertex 1, posLemWindow a s t h W B z w ∧
      ε * Q < (stripTime z.1 w.1 ω z w).toReal - (passageTime ω z w : ℝ)} ⊆ ⋃ i, E i := by
    rintro ω ⟨z, w, hzw, hz⟩
    obtain ⟨hx, hy⟩ := posLem_window_centers hzw
    have hW₀ : 0 ≤ W := by dsimp [W, scaleW]; positivity
    obtain ⟨i, hi⟩ := posLem_window_index j (z.2 0) h
      (by nlinarith only [hx, hj, mul_nonneg hB.le hW₀])
    obtain ⟨i', hi'⟩ := posLem_window_index j (w.2 0) (h + t * s)
      (by linarith only [hy, hj])
    have heqz : z = x i := Prod.ext hzw.1 (funext fun k => by
      simpa only [x, vtx, Fin.fin_one_eq_zero k] using hi)
    have heqw : w = y i' := Prod.ext hzw.2.1 (funext fun k => by
      simpa only [y, vtx, Fin.fin_one_eq_zero k] using hi')
    subst z w
    exact mem_iUnion.2 ⟨(i, i'), hzw, hz⟩
  have hv : 1 ≤ ε * (k * (l : ℝ) ^ (1 / 4 : ℝ)) := by
    have h := (div_le_iff₀ (mul_pos hε hk)).mp (hN₂ l ((le_max_right _ _).trans hl))
    change 1 ≤ (l : ℝ) ^ (1 / 4 : ℝ) * (ε * k) at h
    linarith only [h]
  have hv' : ε * (k * (l : ℝ) ^ (1 / 4 : ℝ)) ≤ ε * Q :=
    mul_le_mul_of_nonneg_left hlo hε.le
  let v := ε * (k * (l : ℝ) ^ (1 / 4 : ℝ))
  have hpair (i : T × T) : P (E i) ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
    by_cases hw : posLemWindow a s t h W B (x i.1) (y i.2)
    · have hhor : ((y i.2).1 - (x i.1).1 : ℤ) = s := by
        change a + (s : ℤ) - a = s
        omega
      have hw₂ : (x i.1).1 + 2 ≤ (y i.2).1 := by omega
      have hyv := posLem_window_vertical hw
      have hvert : |(((y i.2).2 0 - (x i.1).2 0 : ℤ) : ℝ)| ≤
          (5 / 4 + B * D) * (((y i.2).1 - (x i.1).1 : ℤ) : ℝ) := by
        rw [hhor, Int.cast_natCast, Int.cast_sub]
        have htri := abs_add_le ((y i.2).2 0 - (x i.1).2 0 - t * s : ℝ) (t * s)
        rw [sub_add_cancel, abs_mul t, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)] at htri
        have hls' : (l : ℝ) ≤ s := by exact_mod_cast hls
        nlinarith only [htri, hyv, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) s),
          mul_le_mul_of_nonneg_left hW hB.le, mul_le_mul_of_nonneg_left hls' (mul_pos hB hD).le]
      exact (measure_mono (s := E i) (fun _ hz => hv'.trans_lt hz.2)).trans
        (hstrip _ _ hw₂ hvert _ hv)
    · have heq : E i = ∅ := by
        ext ω
        simp only [E, mem_ofPred_eq, hw, false_and, mem_empty_iff_false]
      rw [heq, measure_empty]
      exact zero_le
  refine (measure_mono hcover).trans ((measure_iUnion_le E).trans ?_)
  refine (tsum_le_tsum hpair).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ←
  ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (Fintype.card (T × T) : ℝ) ≤ (2 * (J : ℝ) + 1) ^ 2 * (l : ℝ) ^ 2 := by
    simp only [T, j, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat,
      Nat.cast_one, ← sq, Nat.cast_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    nlinarith only [h₁]
  have hn := hN₁ l ((le_max_left _ _).trans hl)
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  have hvdef : v = (ε * k) * (l : ℝ) ^ (1 / 4 : ℝ) := by dsimp [v]; ring
  rw [← hvdef] at hn
  calc
    _ = A * ((l : ℝ) ^ 2 * Real.exp (-(c * v ^ θ))) := by dsimp only [A]; ring
    _ ≤ p := hn.le

end FPPCurvature
