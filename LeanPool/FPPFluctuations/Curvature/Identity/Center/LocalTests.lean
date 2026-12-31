/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Chord
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Offsets
import LeanPool.FPPFluctuations.Curvature.Identity.Center.StepBudget
import LeanPool.FPPFluctuations.Curvature.Identity.Center.TestComparisons
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The three joined comparisons in one doubling step, in either direction of travel. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem center_nontrivial_cut_walk {L : ℕ} (hL : 0 < L) {i j y w : ℤ} (hij : i < j)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) : ¬p.Nil := by
  intro hp
  have hlen := Walk.length_eq_zero_iff.mpr hp
  have h := p.getVert_of_length_le (show p.length ≤ 0 by omega)
  rw [Walk.getVert_zero] at h
  have hh : i * (L : ℤ) = j * (L : ℤ) := congrArg Prod.fst h
  have hLZ : 0 < (L : ℤ) := by exact_mod_cast hL
  exact (mul_lt_mul_of_pos_right hij hLZ).ne hh

private theorem center_cut_shape_simple {μ : PtNorm 1} {t u e c lmax : ℝ} {L : ℕ}
    {ω : Config 1} {a b i j y w : ℤ} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (htest : TestsWithError μ t L a b lmax c u e E ω)
    (ha : a ≤ i) (hij : i < j) (hb : j ≤ b) (he : 0 ≤ e)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (hp : IsLayeredWalk L i j p)
    {l M : ℝ} (hl : ((j : ℝ) - i) * L = l) (hmax : l ≤ lmax) :
    let d := lineOffset t 0 (cutSite L j w - cutSite L i y)
    0 ≤ profileK μ t l d → E l (cutSite L i y) (cutSite L j w) ≤ M →
      (1 - 3 * e) * profileK μ t l d - M ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  dsimp only
  intro hK hE
  have h := (htest.2.1 i j ha hij hb (by rwa [hl]) y w).trans (compact_cutReduced_le_walk μ t ω p
    hp)
  rw [hl, EReal.coe_le_coe_iff] at h
  linarith only [h, hE, mul_nonneg he hK]

/-- Linear, upper, and small-slope shape comparisons for a pair of half-portions.
The padded half is first when traveling outward from the visit. The orientation of
both increments in the tangent profile is the orientation of the original walk. -/
theorem center_local_joined_tests {μ : PtNorm 1} {t h u e c lmax R B : ℝ} {L : ℕ}
    (hL : 1 ≤ L) {ω : Config 1} {a b i j k y₀ y₁ y₂ : ℤ}
    {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (htest : TestsWithError μ t L a b lmax c u e E ω)
    (reverse : Bool)
    (ha : a ≤ if reverse then i else i - 1) (hb : (if reverse then k + 1 else k) ≤ b)
    (hij : i < j) (hjk : j < k)
    (hR : 0 ≤ R) (hc : 0 ≤ c) (he : 0 ≤ e) (he' : e ≤ 1) (hB : 0 ≤ B)
    {r l : ℝ} (hr : 0 < r) (hrl : r ≤ l) (hLl : (L : ℝ) ≤ l) (hmax : 2 * l ≤ lmax)
    (hLag₁ : ((j : ℝ) - i) * L = l) (hLag₂ : ((k : ℝ) - j) * L = l)
    (hW : 1 ≤ scaleW μ l t)
    (hpadRounding : (1 / 2 : ℝ) ≤ (u / 2) * L)
    (p : (latticeGraph 1).Walk (cutSite L i y₀) (cutSite L j y₁))
    (q : (latticeGraph 1).Walk (cutSite L j y₁) (cutSite L k y₂))
    (hp : IsLayeredWalk L (if reverse then i else i - 1) j p)
    (hq : IsLayeredWalk L j (if reverse then k + 1 else k) q)
    (hK : ∀ d : ℝ, 0 ≤ profileK μ t l d)
    (hslack : ((reducedCost μ t (deriv (slopeCost μ) t) ω p +
        reducedCost μ t (deriv (slopeCost μ) t) ω q : ℝ) : EReal) ≤
          cutReduced μ t L ω i k y₀ y₂ + ((B * scaleR μ r t : ℝ) : EReal)) :
    let x₀ := cutSite L i y₀
    let x₁ := cutSite L j y₁
    let x₂ := cutSite L k y₂
    let o := if reverse then x₂ else x₀
    let wL := lineOffset t 0 (x₁ - x₀)
    let wR := lineOffset t 0 (x₂ - x₁)
    let w₁ := if reverse then wR else wL
    let w₂ := if reverse then wL else wR
    let AL := reducedCost μ t (deriv (slopeCost μ) t) ω p
    let AR := reducedCost μ t (deriv (slopeCost μ) t) ω q
    let A₁ := if reverse then AR else AL
    let A₂ := if reverse then AL else AR
    let X := |w₁| / scaleW μ l t
    let Y := |w₁ + w₂| / scaleW μ (2 * l) t
    let M := (R + 3) * (2 + X + Y) * scaleW μ l t
    |lineOffset t h o| ≤ R * scaleW μ r t →
    |w₁ + w₂| ≤ u * (2 * l) →
    ∀ Err : ℝ,
      (∀ d : ℝ, (L : ℝ) ≤ d → d ≤ 2 * l → ∀ v w : Vertex 1,
        |lineOffset t h v| ≤ M → |lineOffset t h w| ≤ M → E d v w ≤ Err) →
    (c / 2) * X * scaleR μ l t - Err ≤ A₁ ∧
    -Err ≤ A₂ ∧
    A₁ + A₂ ≤ (1 + e) * profileK μ t (2 * l) (w₁ + w₂) + Err + B * scaleR μ l t ∧
    (|w₁| ≤ (u / 2) * l → |w₂| ≤ (u / 2) * l →
      (1 - 3 * e) * profileK μ t l w₁ - (2 * Err + 2 * μ.val (pt2 0 1)) ≤ A₁ ∧
      (1 - 3 * e) * profileK μ t l w₂ - Err ≤ A₂) := by
  dsimp only
  intro ho hUpper Err hE
  let x₀ := cutSite L i y₀
  let x₁ := cutSite L j y₁
  let x₂ := cutSite L k y₂
  let wL := lineOffset t 0 (x₁ - x₀)
  let wR := lineOffset t 0 (x₂ - x₁)
  let w₁ := if reverse then wR else wL
  let w₂ := if reverse then wL else wR
  let X := |w₁| / scaleW μ l t
  let Y := |w₁ + w₂| / scaleW μ (2 * l) t
  let M := (R + 3) * (2 + X + Y) * scaleW μ l t
  let AL := reducedCost μ t (deriv (slopeCost μ) t) ω p
  let AR := reducedCost μ t (deriv (slopeCost μ) t) ω q
  let o := if reverse then x₂ else x₀
  let far := if reverse then x₀ else x₂
  have hl := hr.trans_le hrl
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ha₀ : a ≤ i := by cases reverse <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ha
  <;> omega
  have hb₀ : k ≤ b := by cases reverse <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hb
  <;> omega
  have hLag : ((k : ℝ) - i) * L = 2 * l := by
    linarith only [hLag₁, hLag₂]
  have hw : w₁ + w₂ = lineOffset t 0 (x₂ - x₀) := by
    have hh : wL + wR = lineOffset t 0 (x₂ - x₀) := by
      dsimp only [wL, wR]
      rw [← lineOffset_sub t 0 x₀ x₁, ← lineOffset_sub t 0 x₁ x₂, ← lineOffset_sub t 0 x₀ x₂]
      ring
    cases reverse
    · exact hh
    · exact (add_comm _ _).trans hh
  have hFlip (x y : Vertex 1) : |lineOffset t 0 (x - y)| = |lineOffset t 0 (y - x)| := by
    rw [← lineOffset_sub t 0 y x, ← lineOffset_sub t 0 x y, abs_sub_comm]
  have hXeq : |lineOffset t 0 (x₁ - o)| = |w₁| := by
    cases reverse
    · rfl
    · exact hFlip x₁ x₂
  have hYeq : |lineOffset t 0 (far - o)| = |w₁ + w₂| := by
    rw [hw]
    cases reverse
    · rfl
    · exact hFlip x₀ x₂
  have hZ := center_step_offsets μ t h R hr hrl hLl hR hW o x₁ far ho
  dsimp only at hZ
  rw [hXeq, hYeq] at hZ
  obtain ⟨hoM, h₁M, hfM, hzM⟩ := hZ
  have h₀M : |lineOffset t h x₀| ≤ M := by cases reverse <;> assumption
  have h₂M : |lineOffset t h x₂| ≤ M := by cases reverse <;> assumption
  have hE' (d : ℝ) (hd : (L : ℝ) ≤ d) (hd' : d ≤ 2 * l) (v w : Vertex 1)
      (hv : |lineOffset t h v| ≤ M) (hw : |lineOffset t h w| ≤ M) : E d v w ≤ Err :=
    hE d hd hd' v w hv hw
  change |w₁ + w₂| ≤ u * (2 * l) at hUpper
  rw [hw] at hUpper
  have hupp := htest.2.2 i k ha₀ (hij.trans hjk) hb₀ (by rwa [hLag]) y₀ y₂
    (by rwa [hLag])
  have hC := hslack.trans (add_le_add hupp (le_refl (_ : EReal)))
  rw [hLag, ← hw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hC
  have hUp : AL + AR ≤ (1 + e) * profileK μ t (2 * l) (w₁ + w₂) + Err + B * scaleR μ l t :=
    hC.trans (by
      have hh := hE' (2 * l) (by linarith only [hLl, hl]) le_rfl _ _ h₀M h₂M
      exact add_le_add (add_le_add le_rfl hh)
        (mul_le_mul_of_nonneg_left (scaleR_mono μ hr hrl t) hB))
  have hsl (w : ℝ) (hw : |w| ≤ (u / 2) * l) (v : ℝ) (hv : |v - L * (w / l)| ≤ 1 / 2) :
      |v| ≤ u * L ∧ |v| ≤ (L / l) * |w| + 1 / 2 := by
    have h := abs_add_le (v - L * (w / l)) (L * (w / l))
    rw [sub_add_cancel, abs_mul, abs_div, abs_of_pos hLr, abs_of_pos hl] at h
    have hh := h.trans (add_le_add hv (mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mpr hw) hLr.le))
    constructor
    · linarith only [hh, hpadRounding]
    · rw [show (L : ℝ) / l * |w| = L * (|w| / l) by ring]
      linarith only [h, hv]
  have hl2 : l ≤ 2 * l := by linarith only [hl]
  have hLl2 : l + L ≤ 2 * l := by linarith only [hLl]
  have hpne := center_nontrivial_cut_walk (show 0 < L by omega) hij p
  have hqne := center_nontrivial_cut_walk (show 0 < L by omega) hjk q
  cases reverse
  · have hLp : ((j : ℝ) - ((i - 1 : ℤ) : ℝ)) * L = l + L := by
      push_cast
      linarith only [hLag₁]
    have hpa : a ≤ i - 1 := ha
    have hqb : k ≤ b := hb
    have hlinp := center_linear_in_layers hL htest hpa (by omega : i - 1 < j)
      (hjk.le.trans hqb) (by rw [hLp]; exact hLl2.trans hmax) p hp hpne
    have hlinq := center_linear_in_layers hL htest (ha₀.trans hij.le) hjk hqb
      (by rw [hLag₂]; exact hl2.trans hmax) q hq hqne
    rw [hLp] at hlinp
    rw [hLag₂] at hlinq
    have hEp := hE' (l + L) (by linarith only [hl]) hLl2 _ _ h₀M h₁M
    have hEq := hE' l hLl hl2 _ _ h₁M h₂M
    have hlin₁ := sub_le_sub (center_linear_compare μ t hc (by positivity) hl hLl2 wL) hEp
    have hlin₂ := div_nonneg (mul_nonneg hc (abs_nonneg wR))
      (Provider.scaleR_spec μ hl t).1.le
    change c * |wR| / scaleR μ l t - E l x₁ x₂ ≤ AR at hlinq
    refine ⟨hlin₁.trans hlinp, (show -Err ≤ AR by linarith only [hlinq, hEq, hlin₂]), hUp, ?_⟩
    intro hs₁ _hs₂
    obtain ⟨z, hz⟩ := center_round_left L i y₀ t (wL / l)
    let x' := cutSite L (i - 1) z
    obtain ⟨hv, hv'⟩ := hsl wL hs₁ (lineOffset t 0 (x₀ - x')) hz
    have hz' : |lineOffset t h x'| ≤ M := hzM x' (by
      change |lineOffset t 0 (x' - x₀)| ≤ (L / l) * |wL| + 1 / 2
      rwa [hFlip x' x₀])
    have hlow := center_shape_padded_left (show 0 < L by omega) htest hpa hij
      (hjk.le.trans hqb) he he' (z := z) p hp
    dsimp only at hlow
    rw [hLag₁] at hlow
    have hlow' := hlow (hLl2.trans hmax) hv hz (hK wL)
    refine ⟨?_, center_cut_shape_simple htest (ha₀.trans hij.le) hjk hqb he q hq
      hLag₂ (hl2.trans hmax) (hK wR) hEq⟩
    have hE₁ := hE' (l + L) (by linarith only [hl]) hLl2 x' x₁ hz' h₁M
    have hE₂ := hE' L le_rfl (hLl.trans hl2) x' x₀ hz' h₀M
    exact (sub_le_sub_left (by linarith only [hE₁, hE₂]) _).trans hlow'
  · have hLq : ((((k + 1 : ℤ) : ℝ)) - j) * L = l + L := by
      push_cast
      linarith only [hLag₂]
    have hpa : a ≤ i := ha
    have hqb : k + 1 ≤ b := hb
    have hlinq := center_linear_in_layers hL htest (ha₀.trans hij.le) (by omega : j < k + 1)
      hqb (by rw [hLq]; exact hLl2.trans hmax) q hq hqne
    have hlinp := center_linear_in_layers hL htest hpa hij (hjk.le.trans hb₀)
      (by rw [hLag₁]; exact hl2.trans hmax) p hp hpne
    rw [hLq] at hlinq
    rw [hLag₁] at hlinp
    have hEq := hE' (l + L) (by linarith only [hl]) hLl2 _ _ h₁M h₂M
    have hEp := hE' l hLl hl2 _ _ h₀M h₁M
    have hlin₁ := sub_le_sub (center_linear_compare μ t hc (by positivity) hl hLl2 wR) hEq
    have hlin₂ := div_nonneg (mul_nonneg hc (abs_nonneg wL))
      (Provider.scaleR_spec μ hl t).1.le
    have hUp' := hUp
    rw [add_comm AL AR] at hUp'
    change c * |wL| / scaleR μ l t - E l x₀ x₁ ≤ AL at hlinp
    refine ⟨hlin₁.trans hlinq, (show -Err ≤ AL by linarith only [hlinp, hEp, hlin₂]), hUp', ?_⟩
    intro hs₁ _hs₂
    obtain ⟨z, hz⟩ := center_round_right L k y₂ t (wR / l)
    let x' := cutSite L (k + 1) z
    obtain ⟨hv, hv'⟩ := hsl wR hs₁ (lineOffset t 0 (x' - x₂)) hz
    have hz' : |lineOffset t h x'| ≤ M := hzM x' hv'
    have hlow := center_shape_padded_right (show 0 < L by omega) htest (ha₀.trans hij.le)
      hjk hqb he he' (z := z) q hq
    dsimp only at hlow
    rw [hLag₂] at hlow
    have hlow' := hlow (hLl2.trans hmax) hv hz (hK wR)
    refine ⟨?_, center_cut_shape_simple htest hpa hij (hjk.le.trans hb₀) he p hp
      hLag₁ (hl2.trans hmax) (hK wL) hEp⟩
    have hE₁ := hE' (l + L) (by linarith only [hl]) hLl2 x₁ x' h₁M hz'
    have hE₂ := hE' L le_rfl (hLl.trans hl2) x₂ x' h₂M hz'
    exact (sub_le_sub_left (by linarith only [hE₁, hE₂]) _).trans hlow'

end FPPCurvature
