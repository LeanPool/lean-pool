/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The absolute bound on the real minimum reduced cost between separated cuts. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At time separation comparable to (r), the cut tests and the profile bound give absolute bounds.
-/
theorem compact_cut_absolute
    {μ : PtNorm 1} {t r H c u ε T K C p B D : ℝ} {o : Vertex 1}
    {L : ℕ} {a b : ℤ} {ω : Config 1} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (hL : 2 ≤ L) (hr : 0 < r) (hH : 1 ≤ H) (hQ : 0 < scaleR μ r t)
    (hB : 0 ≤ B) (hK : 0 < K) (hC : 0 < C) (hp : 0 ≤ p) (hD : 0 < D)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hT : 0 ≤ T)
    (htest : TestsWithError μ t L a b (H * r) c u ε E ω)
    (hqpos : ∀ l : ℝ, 1 ≤ l → 0 < scaleR μ l t)
    (hqup : ∀ l : ℝ, 1 ≤ l → l ≤ H * r →
      scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
    (hKupper : ∀ l : ℝ, 1 ≤ l → ∀ w : ℝ,
      0 ≤ profileK μ t l w ∧
        profileK μ t l w ≤ C * (1 + |w| / scaleW μ l t) ^ p * scaleR μ l t)
    (hErr : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ H * r → ∀ x y : Vertex 1,
      |scaledY μ t o r x| ≤ B → |scaledY μ t o r y| ≤ B →
      E l x y ≤ T * (l / r) ^ (1 / 20 : ℝ) * scaleR μ r t)
    {i j y w : ℤ} (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b)
    (hlhi : ((j - i) * L : ℝ) ≤ H * r)
    (hcomparable : scaleW μ r t ≤ D * scaleW μ (((j : ℝ) - i) * L) t)
    (hsmall : 2 * B * scaleW μ r t ≤ u * (((j : ℝ) - i) * L))
    (hy : |scaledY μ t o r (cutSite L i y)| ≤ B) (hw : |scaledY μ t o r (cutSite L j w)| ≤ B) :
    ∃ S : ℝ, cutReduced μ t L ω i j y w = (S : EReal) ∧
      |S| ≤ ((1 + ε) * C * (1 + 2 * B * D) ^ p * K * H ^ (1 / 10 : ℝ) +
        T * H ^ (1 / 20 : ℝ)) * scaleR μ r t := by
  let l := ((j : ℝ) - i) * L
  let z := cutSite L i y
  let z' := cutSite L j w
  let v := lineOffset t 0 (z' - z)
  have hl : (L : ℝ) ≤ l := by
    have hh : (1 : ℝ) ≤ (j : ℝ) - i := by
      have hh' : i + 1 ≤ j := Int.add_one_le_iff.mpr hij
      exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + i ≤ j by omega))
    simpa only [one_mul, l] using mul_le_mul_of_nonneg_right hh (show 0 ≤ (L : ℝ) by positivity)
  have hl₁ : 1 ≤ l := (show (1 : ℝ) ≤ L by exact_mod_cast (show 1 ≤ L by omega)).trans hl
  have hlpos : 0 < l := zero_lt_one.trans_le hl₁
  have hW : 0 < scaleW μ r t := sq_pos_of_pos hQ
  have hWl : 0 < scaleW μ l t := sq_pos_of_pos (hqpos l hl₁)
  have hd : |v| ≤ 2 * B * scaleW μ r t := by
    have hh := abs_sub (scaledY μ t o r z') (scaledY μ t o r z)
    rw [compact_scaledY_sub, abs_div, abs_of_pos hW] at hh
    exact (div_le_iff₀ hW).mp (hh.trans (by linarith only [hy, hw]))
  have hnorm : |v| / scaleW μ l t ≤ 2 * B * D := by
    apply (div_le_iff₀ hWl).mpr
    exact hd.trans (by rw [mul_assoc (2 * B) D]; gcongr)
  have hQl : 0 ≤ scaleR μ l t := (hqpos l hl₁).le
  have hb : profileK μ t l v ≤ C * (1 + 2 * B * D) ^ p * scaleR μ l t := by
    refine (hKupper l hl₁ v).2.trans ?_
    gcongr
  have hn : 0 ≤ profileK μ t l v := (hKupper l hl₁ v).1
  have hru : l / r ≤ H := (div_le_iff₀ hr).mpr hlhi
  have hQbound : scaleR μ l t ≤ K * H ^ (1 / 10 : ℝ) * scaleR μ r t :=
    (hqup l hl₁ hlhi).trans (by gcongr)
  have hE : E l z z' ≤ (T * H ^ (1 / 20 : ℝ)) * scaleR μ r t :=
    (hErr l hl hlhi z z' hy hw).trans (by gcongr)
  let S := (layeredTime L i j ω y w).toReal -
    tangentLine μ t (deriv (slopeCost μ) t) (z' - z)
  have hS : cutReduced μ t L ω i j y w = (S : EReal) :=
    compact_cutReduced_eq_real hL hij μ t ω y w
  have hlo := htest.2.1 i j hai hij hjb hlhi y w
  have hhi := htest.2.2 i j hai hij hjb hlhi y w (hd.trans hsmall)
  rw [hS, EReal.coe_le_coe_iff] at hlo hhi
  change (1 - ε) * profileK μ t l v - E l z z' ≤ S at hlo
  change S ≤ (1 + ε) * profileK μ t l v + E l z z' at hhi
  have hP : 0 ≤ (1 + ε) * C * (1 + 2 * B * D) ^ p * K * H ^ (1 / 10 : ℝ) :=
    by positivity
  have hb' : (1 + ε) * profileK μ t l v ≤
      ((1 + ε) * C * (1 + 2 * B * D) ^ p * K * H ^ (1 / 10 : ℝ)) * scaleR μ r t := by
    calc
      _ ≤ (1 + ε) * (C * (1 + 2 * B * D) ^ p * scaleR μ l t) := by gcongr
      _ ≤ (1 + ε) * (C * (1 + 2 * B * D) ^ p * (K * H ^ (1 / 10 : ℝ) * scaleR μ r t)) := by gcongr
      _ = _ := by ring
  refine ⟨S, hS, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlo, hE, mul_nonneg (sub_nonneg.mpr hε') hn, mul_nonneg hP hQ.le]
  · linarith only [hhi, hE, hb']

end FPPCurvature
