/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale comparisons for the approaching walks at a marked radius. -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem sep_tendsto_size :
    Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
  (tendsto_pow_atTop (by decide : 20 ≠ 0)).comp tendsto_natCast_atTop_atTop

/-- A marked radius is eventually much larger than a layer and much smaller than the site's
distance from either end. -/
theorem sep_mark_window (h₀ B η : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (hB : 0 < B) (hη : 0 <
η) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ ∀ r ∈ markRadii h₀ k,
      ((k : ℝ) ^ 19) ≤ r ∧ ((k : ℝ) ^ 19) / r ≤ η ∧
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) ∧
      ∀ (m d : ℕ) (o : Site), o ∈ siteSet h₀ (k ^ 20) (k ^ 19) d m →
        8 * r ≤ (o.1 : ℝ) * ((k : ℝ) ^ 19) ∧
        (o.1 : ℝ) * ((k : ℝ) ^ 19) + 8 * r ≤ (m : ℝ) * ((k : ℝ) ^ 19) := by
  let a := (1 : ℝ) - h₀ / 8
  let β := h₀ / 16
  have hβ : 0 < β := by dsimp [β]; positivity
  have hγ : 0 < (101 / 100 : ℝ) - a := by dsimp [a]; linarith
  have hδ : 0 < (1 - h₀ / 4) - (19 / 20 : ℝ) := by linarith
  have ht (x : ℝ) (hx : 0 < x) (q : ℝ) (hq : 0 < q) :
      ∀ᶠ k : ℕ in atTop, ((k : ℝ) ^ 20) ^ (-x) ≤ q :=
    ((tendsto_rpow_neg_atTop hx).comp sep_tendsto_size).eventually (eventually_le_nhds hq)
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht β hβ (1 / 8) (by norm_num),
    ht ((101 / 100 : ℝ) - a) hγ (4 / (2 * B)) (by positivity),
    ht _ hδ η hη] with k hk hsite hlarge hsmall
  refine ⟨hk, ?_⟩
  intro r hr
  obtain ⟨j, _, hj, hlo, hhi⟩ := (mem_markRadii_iff h₀ k r).mp hr
  let n := (k : ℝ) ^ 20
  have hn : 0 < n := by dsimp [n]; positivity
  have hLrN : k ^ 19 ≤ r := by
    rw [hj]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hLr : (k : ℝ) ^ 19 ≤ (r : ℝ) := by exact_mod_cast hLrN
  have hratio (x y : ℝ) : n ^ x / n ^ y = n ^ (x - y) :=
    (Real.rpow_sub hn x y).symm
  have hLpow : (k : ℝ) ^ 19 = n ^ (19 / 20 : ℝ) := by
    dsimp [n]
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hbeta : a - (1 - h₀ / 16) = -β := by dsimp [a, β]; ring
  have hsite' : 8 * (r : ℝ) ≤ n ^ (1 - h₀ / 16) := by
    have hb : (r : ℝ) / n ^ (1 - h₀ / 16) ≤ 1 / 8 := calc
      _ ≤ n ^ a / n ^ (1 - h₀ / 16) := by gcongr
      _ = n ^ (-β) := by rw [hratio, hbeta]
      _ ≤ _ := hsite
    linarith only [(div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp hb]
  refine ⟨hLr, ?_, ?_, ?_⟩
  · calc
      _ ≤ n ^ (19 / 20 : ℝ) / n ^ (1 - h₀ / 4) := by rw [← hLpow]; gcongr
      _ = n ^ (-((1 - h₀ / 4) - 19 / 20)) := by rw [hratio]; congr 1; ring
      _ ≤ η := hsmall
  · have hq : (r : ℝ) / n ^ (101 / 100 : ℝ) ≤ 4 / (2 * B) := calc
      _ ≤ n ^ a / n ^ (101 / 100 : ℝ) := by gcongr
      _ = n ^ (-((101 / 100 : ℝ) - a)) := by rw [hratio]; congr 1; ring
      _ ≤ _ := hlarge
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp hq |>.trans_eq (by ring)
  · intro m d o ho
    have hs := (Finset.mem_filter.mp ho).2
    push_cast at hs
    have hl := hsite'.trans hs.1
    exact ⟨hl, by linarith only [hl, hs.2.1]⟩

/-- The polylogarithmic slack and central offset are small in radius units. -/
theorem sep_mark_polylog (μ : PtNorm 1) (h₀ Cpl Bpl η c : ℝ)
    (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (hC : 0 < Cpl) (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ t : ℝ, |t| ≤ 1 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      0 < scaleR μ r t ∧ 0 < scaleW μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t ≤ η * scaleR μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t ≤ η * scaleW μ r t := by
  let β := ((1 - h₀ / 4) - 19 / 20) / 10
  have hβ : 0 < β := by dsimp [β]; linarith
  have he : ∀ᶠ n : ℝ in atTop, ‖Real.log n ^ Bpl‖ ≤ η * c / Cpl * ‖n ^ β‖ :=
    (isLittleO_log_rpow_rpow_atTop Bpl hβ).bound (by positivity)
  have he' := sep_tendsto_size.eventually he
  filter_upwards [he', sep_mark_window h₀ 2 1 hh₀ hh₀' (by norm_num) one_pos]
    with k hlog ⟨hk, hmark⟩ t ht r hr
  obtain ⟨hLr, _, _, _⟩ := hmark r hr
  obtain ⟨_, _, _, hlo, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  let n := (k : ℝ) ^ 20
  let L := (k : ℝ) ^ 19
  let A := Cpl * Real.log n ^ Bpl
  have hL : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hn' := zero_lt_one.trans_le hn
  have hrp := hLp.trans_le hLr
  have hLpow : L = n ^ (19 / 20 : ℝ) := by
    dsimp [L, n]
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hratio : n ^ β ≤ ((r : ℝ) / L) ^ (1 / 10 : ℝ) := calc
    _ = (n ^ (1 - h₀ / 4) / L) ^ (1 / 10 : ℝ) := by
      rw [hLpow, ← Real.rpow_sub hn', ← Real.rpow_mul hn'.le]
      congr 1
      dsimp [β]
      ring
    _ ≤ _ := by gcongr
  change ‖Real.log n ^ Bpl‖ ≤ η * c / Cpl * ‖n ^ β‖ at hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at hlog
  have hA' : A ≤ η * (c * ((r : ℝ) / L) ^ (1 / 10 : ℝ)) := calc
    A ≤ Cpl * (η * c / Cpl * n ^ β) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = η * (c * n ^ β) := by field_simp
    _ ≤ _ := by gcongr
  have hG := hg t ht L r hL hLr
  have hQr : 0 < scaleR μ r t := (by positivity : 0 < c * (r : ℝ) ^ (1 / 4 : ℝ)).trans_le hG.2
  have hQL : 0 < scaleR μ L t :=
    (by positivity : 0 < c * L ^ (1 / 4 : ℝ)).trans_le (hg t ht L L hL le_rfl).2
  have hmono : scaleR μ L t ≤ scaleR μ r t :=
    scaleR_mono μ hLp hLr t
  have hslack : A * scaleR μ L t ≤ η * scaleR μ r t := calc
    _ ≤ (η * (c * ((r : ℝ) / L) ^ (1 / 10 : ℝ))) * scaleR μ L t :=
      mul_le_mul_of_nonneg_right hA' hQL.le
    _ = η * (c * ((r : ℝ) / L) ^ (1 / 10 : ℝ) * scaleR μ L t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG.1 hη.le
  have hoffset : A * scaleW μ L t ≤ η * scaleW μ r t := by
    rw [scaleW, scaleW, pow_two, pow_two, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul hslack hmono hQL.le (by positivity)
  have hW : 0 < scaleW μ r t := by rw [scaleW]; positivity
  push_cast
  exact ⟨hQr, hW, hslack, hoffset⟩

end FPPCurvature
