/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Scales
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Window
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Endpoint corrections and rounding the equal-height crossing in the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A near-minimum with the adjusted endpoints costs at most the old walk plus the change in
the cut minima and the tolerance. Its absolute upper bound comes from the adjusted minimum. -/
theorem restore_correct_cut_endpoints (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {L : ℕ} {a b y w y' w' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hp : IsLayeredWalk L a b p)
    {S S' E δ T : ℝ} (hδ : 0 < δ)
    (hS : cutReduced μ t L ω a b y w = (S : EReal))
    (hS' : cutReduced μ t L ω a b y' w' = (S' : EReal))
    (hS'T : S' ≤ T) (hchange : |S' - S| ≤ E)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    ∃ q : (latticeGraph 1).Walk (cutSite L a y') (cutSite L b w'),
      IsLayeredWalk L a b q ∧
      kernelCost μ t ω q ≤ kernelCost μ t ω p + (E + δ) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ T + δ := by
  obtain ⟨q, hq, hqc⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS' hδ
  have hc := compact_cutReduced_le_walk μ t ω p hp
  rw [hS, EReal.coe_le_coe_iff, ← sep_kernelCost_eq_reducedCost μ t ω p htangent] at hc
  refine ⟨q, hq, ?_, hqc.le.trans (add_le_add_left hS'T δ)⟩
  rw [sep_kernelCost_eq_reducedCost μ t ω q htangent]
  linarith only [hqc, hc, (abs_le.mp hchange).2]

/-- At the far cut, round the line of slope `t` from the exact entry site. The transverse
displacement is at most half a lattice spacing, regardless of the entry height. -/
theorem restore_equal_height_round (t : ℝ) (L : ℕ) (a b y : ℤ) :
    let w := round ((y : ℝ) + t * (((b - a : ℤ) : ℝ) * L))
    |lineOffset t 0 (cutSite L b w - cutSite L a y)| ≤ 1 / 2 := by
  dsimp only
  have h := abs_sub_round ((y : ℝ) + t * (((b - a : ℤ) : ℝ) * L))
  rw [abs_sub_comm] at h
  convert h using 2
  simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub, ← sub_mul, Int.cast_mul, Int.cast_natCast, sub_zero]
  ring

/-- The roundoff between the original and the rounded equal-height cut site, in radius units. -/
theorem restore_equal_height_scaled (μ : PtNorm 1) (t r : ℝ) (L : ℕ) (o : Vertex 1)
    (a b y : ℤ) (hW : 0 < scaleW μ r t) :
    let w := round ((y : ℝ) + t * (((b - a : ℤ) : ℝ) * L))
    |scaledY μ t o r (cutSite L b w) - scaledY μ t o r (cutSite L a y)| ≤
      1 / (2 * scaleW μ r t) := by
  dsimp only
  let w := round ((y : ℝ) + t * (((b - a : ℤ) : ℝ) * L))
  have he : scaledY μ t o r (cutSite L b w) - scaledY μ t o r (cutSite L a y) =
      lineOffset t 0 (cutSite L b w - cutSite L a y) / scaleW μ r t := by
    rw [scaledY, scaledY, ← sub_div]
    congr 1
    simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, sub_zero]
    ring
  rw [he, abs_div, abs_of_pos hW, ← div_div]
  exact div_le_div_of_nonneg_right (restore_equal_height_round t L a b y) hW.le

/-- The upper test on joined shells gives a short ordinary connector whose two transverse
endpoints agree up to lattice rounding. The endpoints can be anywhere in a bounded range of
heights on the original radius scale. -/
theorem restore_short_crossing_of_tests (Z M C γ K CK p : ℝ)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hC : 0 < C) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 20) (hK : 0 < K)
    (hCK : 0 < CK) (hp : 0 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (_hL : 2 ≤ L) (r : ℝ) (_hr : 0 < r)
      (_hQr : 0 < scaleR μ r t)
      (_hscale : ∀ l : ℝ, 1 ≤ l → l ≤ 2 * r →
        scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
      (_hprofile : ∀ l : ℝ, 1 ≤ l → ∀ w : ℝ,
        profileK μ t l w ≤ CK * (1 + |w| / scaleW μ l t) ^ p * scaleR μ l t)
      (i₀ y₀ : ℤ) (c₂ u ε' : ℝ) (_hε' : 0 ≤ ε') (_hε₁ : ε' ≤ 1)
      (ω : Config 1)
      (_hTests : TestsWithError μ t L (i₀ - ⌊r / L⌋₊) (i₀ + ⌊r / L⌋₊) (2 * r) c₂ u ε'
        (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * L)) r x y)) ^ C *
          chiRatio r r ^ γ * (1 + r / l) ^ γ * scaleR μ l t) ω)
      (a b y w : ℤ) (_ha : i₀ - ⌊r / L⌋₊ ≤ a) (_hab : a < b) (_hb : b ≤ i₀ + ⌊r / L⌋₊),
      let l := ((b : ℝ) - a) * L
      let x := cutSite L a y
      let z := cutSite L b w
      let o := cutSite L i₀ y₀
      l ≤ r → 1 ≤ scaleW μ l t → 1 ≤ u * l →
      |lineOffset t 0 (z - x)| ≤ 1 →
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r z| ≤ M →
      ∃ q : (latticeGraph 1).Walk x z, IsLayeredWalk L a b q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
          B * (l / r) ^ (1 / 20 : ℝ) * scaleR μ r t := by
  obtain ⟨A, hA, hErr⟩ := compact_joined_error hC (le_refl (1 : ℝ)) hγ hγ' hK
    (by norm_num : (1 : ℝ) ≤ 2 + 2 / (1 : ℝ) ^ 2)
  let B₁ := 2 * CK * (2 : ℝ) ^ p * K
  let B₂ := A * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ)
  let B := B₁ + B₂ + 1
  refine ⟨B, by dsimp [B, B₁, B₂]; positivity, ?_⟩
  intro μ t L hL r hr hQr hscale hprofile i₀ y₀ c₂ u ε' hε' hε₁ ω hTests a b y w ha hab hb
  dsimp only
  intro hlr hWL hu hdisp hx hz
  let l := ((b : ℝ) - a) * L
  let x := cutSite L a y
  let z := cutSite L b w
  let Δ := lineOffset t 0 (z - x)
  let Q := scaleR μ r t
  let τ := (l / r) ^ (1 / 20 : ℝ) * Q
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl₁ : 1 ≤ l := hL₁.trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)))
  have hl₂ : l ≤ 2 * r := by linarith
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos (div_pos (zero_lt_one.trans_le hl₁) hr) _) hQr
  have hprofileH (m : ℝ) (hm : 0 ≤ m) (x y : Vertex 1)
      (hx : |scaledY μ t (cutSite L i₀ y₀) r x| ≤ m)
      (hy : |scaledY μ t (cutSite L i₀ y₀) r y| ≤ m) :
      profileH μ t (y₀ - t * (i₀ * L)) (1 * r) x y ≤ (2 + 2 / (1 : ℝ) ^ 2) * (1 + m) := by
    simpa only [one_mul] using
      compact_profileH_bound μ t r r L i₀ y₀ one_pos hQr (by simp) hm hx hy
  have hE := hErr μ t (y₀ - t * (i₀ * L)) Z r (cutSite L i₀ y₀) hr hZ hQr
    (by simpa only [mul_one] using hscale) hprofileH M l hM hl₁
    (by simpa only [mul_one] using hl₂) x z hx hz
  simp only [one_mul] at hE
  have hKl := hprofile l hl₁ Δ
  have hΔ : |Δ| / scaleW μ l t ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le hWL)).2 (hdisp.trans hWL)
  have hQl : 0 ≤ scaleR μ l t := Real.sSup_nonneg fun _ hw => hw.1.le
  have hcoef : (1 + ε') * profileK μ t l Δ ≤ B₁ * τ := calc
    _ ≤ (1 + ε') * (CK * (1 + |Δ| / scaleW μ l t) ^ p * scaleR μ l t) :=
      mul_le_mul_of_nonneg_left hKl (by linarith)
    _ ≤ 2 * (CK * (2 : ℝ) ^ p * scaleR μ l t) := by
      gcongr
      · linarith
      · linarith
    _ ≤ 2 * (CK * (2 : ℝ) ^ p * (K * (l / r) ^ (1 / 20 : ℝ) * Q)) := by
      gcongr
      exact (hscale l hl₁ hl₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hr).mpr hlr) (by norm_num))
          hK.le) hQr.le)
    _ = _ := by dsimp [B₁, τ]; ring
  have ht := hTests.2.2 a b ha hab hb (by simpa only [l, sub_mul] using hl₂) y w (hdisp.trans hu)
  let S := (layeredTime L a b ω y w).toReal -
    tangentLine μ t (deriv (slopeCost μ) t) (cutSite L b w - cutSite L a y)
  have hS : cutReduced μ t L ω a b y w = (S : EReal) :=
    compact_cutReduced_eq_real hL hab μ t ω y w
  rw [hS, EReal.coe_le_coe_iff] at ht
  obtain ⟨q, hq, hcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS hτ
  refine ⟨q, hq, hcost.le.trans ?_⟩
  change _ ≤ (B₁ + B₂ + 1) * (l / r) ^ (1 / 20 : ℝ) * Q
  have hE' : C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * L)) r x z)) ^ C *
      chiRatio r r ^ γ * (1 + r / l) ^ γ * scaleR μ l t ≤ B₂ * τ := by
    simpa only [B₂, τ, mul_assoc] using hE
  change S ≤ (1 + ε') * profileK μ t l Δ +
    C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * L)) r x z)) ^ C *
      chiRatio r r ^ γ * (1 + r / l) ^ γ * scaleR μ l t at ht
  rw [mul_assoc, ← show (l / r) ^ (1 / 20 : ℝ) * Q = τ from rfl, add_mul, add_mul, one_mul]
  linarith only [ht, hcoef, hE']

end FPPCurvature
