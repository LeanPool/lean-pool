/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Boundary
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Chord
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Applying the joined tests to exact cut portions and to portions with one extra layer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The linear comparison for any portion whose support is contained in the interval of
layers supplied to the test. -/
theorem center_linear_in_layers {μ : PtNorm 1} {t u ε c lmax : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {ω : Config 1} {a b i j : ℤ} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (htest : TestsWithError μ t L a b lmax c u ε E ω)
    (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) (hmax : ((j : ℝ) - i) * L ≤ lmax)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L i j π)
    (hne : ¬π.Nil) :
    c * |lineOffset t 0 (y - x)| / scaleR μ (((j : ℝ) - i) * L) t -
        E (((j : ℝ) - i) * L) x y ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  let l := ((j : ℝ) - i) * L
  have hre : (i : ℝ) * L + l = (j : ℝ) * L := by dsimp [l]; ring
  have hL₀ : 0 ≤ (L : ℝ) := by positivity
  have hs : (1 : ℝ) ≤ (j : ℝ) - i := by
    have hh := Int.add_one_le_iff.mpr hij
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (add_comm 1 i ▸ hh))
  have hl : (L : ℝ) ≤ l := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hL₀
  refine htest.1 l ((i : ℝ) * L) hl hmax
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hai) hL₀)
    (hre ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hjb) hL₀)
    x y π (hπ.mono hai hjb) ?_
  intro v hv
  obtain ⟨hlv, hhv⟩ := compact_walk_columns hL π hπ hne v hv
  rw [hre]
  exact ⟨by exact_mod_cast hlv, by exact_mod_cast hhv⟩

private theorem center_profile_of_chord_tests (μ : PtNorm 1) (t : ℝ) {l L w v ε E₁ E₂ A : ℝ}
    (hL : 0 < L) (hLl : L ≤ l) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hv : |v - L * (w / l)| ≤ 1 / 2) (hK : 0 ≤ profileK μ t l w)
    (h : (1 - ε) * profileK μ t (l + L) (w + v) - E₁ ≤
      (1 + ε) * profileK μ t L v + E₂ + A) :
    (1 - 3 * ε) * profileK μ t l w - (E₁ + E₂ + 2 * μ.val (pt2 0 1)) ≤ A := by
  exact center_chord_padding_budget μ t hL hLl hε hε' hv hK (by rwa [add_sub_cancel])

/-- Shape lower bound on a portion whose arbitrary first visit may use the preceding layer.
The joined cost of a rounded chord continuation through that layer is subtracted. -/
theorem center_shape_padded_left {μ : PtNorm 1} {t u ε c lmax : ℝ} {L : ℕ} (hL : 0 < L)
    {ω : Config 1} {a b i j y w z : ℤ} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (htest : TestsWithError μ t L a b lmax c u ε E ω)
    (ha : a ≤ i - 1) (hij : i < j) (hb : j ≤ b) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w))
    (hπ : IsLayeredWalk L (i - 1) j π) :
    let l := ((j : ℝ) - i) * L
    let x := cutSite L i y
    let Y := cutSite L j w
    let x' := cutSite L (i - 1) z
    let W := lineOffset t 0 (Y - x)
    let v := lineOffset t 0 (x - x')
    l + L ≤ lmax → |v| ≤ u * L → |v - L * (W / l)| ≤ 1 / 2 → 0 ≤ profileK μ t l W →
      (1 - 3 * ε) * profileK μ t l W - (E (l + L) x' Y + E L x' x + 2 * μ.val (pt2 0 1)) ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  dsimp only
  intro hl hv hround hK
  let l := ((j : ℝ) - i) * (L : ℝ)
  let x := cutSite L i y
  let Y := cutSite L j w
  let x' := cutSite L (i - 1) z
  let W := lineOffset t 0 (Y - x)
  let v := lineOffset t 0 (x - x')
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hLl : (L : ℝ) ≤ l := by
    have hh : (1 : ℝ) ≤ (j : ℝ) - i := le_sub_iff_add_le.mpr (by
      exact_mod_cast (add_comm 1 i ▸ Int.add_one_le_iff.mpr hij))
    simpa only [l, one_mul] using mul_le_mul_of_nonneg_right hh hL'.le
  have hfull : ((j : ℝ) - ((i - 1 : ℤ) : ℝ)) * L = l + L := by
    push_cast
    dsimp [l]
    ring
  have hpad : ((i : ℝ) - ((i - 1 : ℤ) : ℝ)) * L = L := by push_cast; ring
  have hdx : lineOffset t 0 (Y - x') = W + v := by
    dsimp only [W, v]
    rw [← lineOffset_sub t 0 x' Y, ← lineOffset_sub t 0 x Y, ← lineOffset_sub t 0 x' x]
    ring
  have hlow := htest.2.1 (i - 1) j ha (by omega) hb (hfull ▸ hl) z w
  have hupp := htest.2.2 (i - 1) i ha (by omega) (hij.le.trans hb)
    (by rw [hpad]; linarith only [hL', hLl, hl]) z y (by rwa [hpad])
  change (((1 - ε) * profileK μ t _ (lineOffset t 0 (Y - x')) - E _ x' Y : ℝ) : EReal) ≤ _ at hlow
  rw [hfull, hdx] at hlow
  rw [hpad] at hupp
  have he := (hlow.trans (center_cutReduced_extend_left hij.le μ t ω hπ)).trans
    (add_le_add hupp (le_refl (_ : EReal)))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at he
  exact center_profile_of_chord_tests μ t hL' hLl hε hε' hround hK he

/-- Shape lower bound when the arbitrary last visit may use the next layer. -/
theorem center_shape_padded_right {μ : PtNorm 1} {t u ε c lmax : ℝ} {L : ℕ} (hL : 0 < L)
    {ω : Config 1} {a b i j y w z : ℤ} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (htest : TestsWithError μ t L a b lmax c u ε E ω)
    (ha : a ≤ i) (hij : i < j) (hb : j + 1 ≤ b) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w))
    (hπ : IsLayeredWalk L i (j + 1) π) :
    let l := ((j : ℝ) - i) * L
    let x := cutSite L i y
    let Y := cutSite L j w
    let Y' := cutSite L (j + 1) z
    let W := lineOffset t 0 (Y - x)
    let v := lineOffset t 0 (Y' - Y)
    l + L ≤ lmax → |v| ≤ u * L → |v - L * (W / l)| ≤ 1 / 2 → 0 ≤ profileK μ t l W →
      (1 - 3 * ε) * profileK μ t l W - (E (l + L) x Y' + E L Y Y' + 2 * μ.val (pt2 0 1)) ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  dsimp only
  intro hl hv hround hK
  let l := ((j : ℝ) - i) * (L : ℝ)
  let x := cutSite L i y
  let Y := cutSite L j w
  let Y' := cutSite L (j + 1) z
  let W := lineOffset t 0 (Y - x)
  let v := lineOffset t 0 (Y' - Y)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hLl : (L : ℝ) ≤ l := by
    have hh : (1 : ℝ) ≤ (j : ℝ) - i := le_sub_iff_add_le.mpr (by
      exact_mod_cast (add_comm 1 i ▸ Int.add_one_le_iff.mpr hij))
    simpa only [l, one_mul] using mul_le_mul_of_nonneg_right hh hL'.le
  have hfull : ((((j + 1 : ℤ) : ℝ)) - i) * L = l + L := by
    push_cast
    dsimp [l]
    ring
  have hpad : ((((j + 1 : ℤ) : ℝ)) - j) * L = L := by push_cast; ring
  have hdx : lineOffset t 0 (Y' - x) = W + v := by
    dsimp only [W, v]
    rw [← lineOffset_sub t 0 x Y', ← lineOffset_sub t 0 x Y, ← lineOffset_sub t 0 Y Y']
    ring
  have hlow := htest.2.1 i (j + 1) ha (by omega) hb (hfull ▸ hl) y z
  have hupp := htest.2.2 j (j + 1) (ha.trans hij.le) (by omega) hb
    (by rw [hpad]; linarith only [hL', hLl, hl]) w z (by rwa [hpad])
  change (((1 - ε) * profileK μ t _ (lineOffset t 0 (Y' - x)) - E _ x Y' : ℝ) : EReal) ≤ _ at hlow
  rw [hfull, hdx] at hlow
  rw [hpad] at hupp
  have he := (hlow.trans (center_cutReduced_extend_right hij.le μ t ω hπ)).trans
    (add_le_add hupp (le_refl (_ : EReal)))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at he
  exact center_profile_of_chord_tests μ t hL' hLl hε hε' hround hK he

end FPPCurvature
