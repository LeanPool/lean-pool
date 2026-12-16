/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Errors
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The walk, segment and short-distance estimates in Proposition l:compact. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The scaled height difference is the offset of the displacement in units of (W_r). -/
theorem compact_scaledY_sub (μ : PtNorm 1) (t : ℝ) (o x y : Vertex 1) (r : ℝ) :
    scaledY μ t o r y - scaledY μ t o r x = lineOffset t 0 (y - x) / scaleW μ r t := by
  rw [scaledY, scaledY, ← sub_div, lineOffset_sub]
  congr 2
  abel

/-- The scaled time difference depends only on the two columns. -/
theorem compact_scaledU_sub (o x y : Vertex 1) (r : ℝ) :
    scaledU o r y - scaledU o r x = ((y.1 : ℝ) - x.1) / r := by
  simp only [scaledU, Int.cast_sub, ← sub_div, sub_sub_sub_cancel_right]

/-- Enlarge the indices of a layered walk to a window containing every layer it uses. -/
theorem compact_layered_in_window {L : ℕ} (hL : 1 ≤ L) {a b i j : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L i j π)
    (hx : a * L ≤ x.1 - L) (hy : y.1 + L ≤ b * L) :
    IsLayeredWalk L a b π := by
  by_cases hn : π.Nil
  · cases hn
    simp [IsLayeredWalk]
  obtain ⟨i', j', _, hπ', hStart, hEnd⟩ := compact_tight_layers hL π hπ hn
  have hL' : 0 < (L : ℤ) := by omega
  exact hπ'.mono (le_of_mul_le_mul_right (hx.trans hStart) hL')
    (le_of_mul_le_mul_right (hEnd.trans hy) hL')

/-- A nonempty walk in a tested window can be tested at the length of its used layers. -/
theorem compact_linear_short {μ : PtNorm 1} {t : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {a b : ℤ} {lmax c u ε : ℝ} {E : ℝ → Vertex 1 → Vertex 1 → ℝ} {ω : Config 1}
    (hmax : ((b : ℝ) - a) * L ≤ lmax) (htest : TestsWithError μ t L a b lmax c u ε E ω)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    (hne : ¬π.Nil) :
    ∃ l : ℝ, (L : ℝ) ≤ l ∧ l ≤ ((b : ℝ) - a) * L ∧ l ≤ |(y.1 : ℝ) - x.1| + 2 * L ∧
      c * |lineOffset t 0 (y - x)| / scaleR μ l t - E l x y ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  obtain ⟨i, j, hij, hπ', hStart, hEnd⟩ := compact_tight_layers hL π hπ hne
  let i' := max a i
  let j' := min b j
  have htight : IsLayeredWalk L i' j' π := by
    refine ⟨fun d hd => ⟨(hπ.1 d hd).1, max_le (hπ.1 d hd).2.1 (hπ'.1 d hd).2.1,
      lt_min (hπ.1 d hd).2.2 (hπ'.1 d hd).2.2⟩, hπ.2⟩
  have hij' : i' < j' := by
    cases π with
    | nil => exact (hne Walk.Nil.nil).elim
    | cons h q =>
      have hd := htight.1 ⟨(_, _), h⟩ List.mem_cons_self
      exact hd.2.1.trans_lt hd.2.2
  have hL' : 0 ≤ (L : ℝ) := by positivity
  have hi'a : (a : ℝ) ≤ i' := by exact_mod_cast le_max_left a i
  have hj'b : (j' : ℝ) ≤ b := by exact_mod_cast min_le_left b j
  have hi'i : (i : ℝ) ≤ i' := by exact_mod_cast le_max_right a i
  have hj'j : (j' : ℝ) ≤ j := by exact_mod_cast min_le_right b j
  have hmin : (1 : ℝ) ≤ (j' : ℝ) - i' := by
    have hh : i' + 1 ≤ j' := Int.add_one_le_iff.mpr hij'
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (add_comm 1 i' ▸ hh))
  have hs : (x.1 : ℝ) - L ≤ (i : ℝ) * L := by exact_mod_cast hStart
  have he : (j : ℝ) * L ≤ (y.1 : ℝ) + L := by exact_mod_cast hEnd
  let l := ((j' : ℝ) - i') * L
  have hlo : (L : ℝ) ≤ l := by
    simpa only [one_mul, l] using mul_le_mul_of_nonneg_right hmin hL'
  have hhi : l ≤ ((b : ℝ) - a) * L :=
    mul_le_mul_of_nonneg_right (sub_le_sub hj'b hi'a) hL'
  have hgap : l ≤ |(y.1 : ℝ) - x.1| + 2 * L := by
    apply (show l ≤ (y.1 : ℝ) - x.1 + 2 * L by
      dsimp [l]
      linarith only [hs, he, mul_le_mul_of_nonneg_right hi'i hL',
        mul_le_mul_of_nonneg_right hj'j hL']).trans
    exact add_le_add (le_abs_self ((y.1 : ℝ) - x.1)) le_rfl
  have hright : (i' : ℝ) * L + l = (j' : ℝ) * L := by dsimp [l]; ring
  refine ⟨l, hlo, hhi, hgap, htest.1 l ((i' : ℝ) * L) hlo (hhi.trans hmax)
    (mul_le_mul_of_nonneg_right hi'a hL') ?_ x y π hπ ?_⟩
  · simpa only [hright] using mul_le_mul_of_nonneg_right hj'b hL'
  · intro z hz
    obtain ⟨hlo', hhi'⟩ := compact_walk_columns hL π htight hne z hz
    constructor
    · exact_mod_cast hlo'
    · simpa only [hright] using
        (show (z.1 : ℝ) ≤ (j' : ℝ) * L by exact_mod_cast hhi')

private theorem compact_reducedCost_take_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (i : ℕ) :
    reducedCost μ t (deriv (slopeCost μ) t) ω π =
      reducedCost μ t (deriv (slopeCost μ) t) ω (π.take i) +
        reducedCost μ t (deriv (slopeCost μ) t) ω (π.drop i) := by
  rw [compact_reducedCost_split μ t ω π (i := i) (j := i) le_rfl]
  simp only [segmentReduced, segmentCost, Nat.sub_self, List.take_zero, List.map_nil,
    List.sum_nil, sub_self, tangentLine, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Int.cast_zero, mul_zero, add_zero]

private theorem compact_layered_take {L : ℕ} {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (i : ℕ) :
    IsLayeredWalk L a b (π.take i) := by
  have hd : (π.take i).darts.Sublist π.darts := by rw [Walk.darts_take]; exact List.take_sublist _ _
  exact ⟨fun d h => hπ.1 d (hd.subset h), hπ.2.sublist (hd.map _)⟩

private theorem compact_layered_drop {L : ℕ} {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (i : ℕ) :
    IsLayeredWalk L a b (π.drop i) := by
  have hd : (π.drop i).darts.Sublist π.darts := by rw [Walk.darts_drop]; exact List.drop_sublist _ _
  exact ⟨fun d h => hπ.1 d (hd.subset h), hπ.2.sublist (hd.map _)⟩

/-- The linear test bounds the maximum height by splitting the walk at a visit attaining it. -/
theorem compact_walk_height {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {L : ℕ} {a b : ℤ} {Y : Vertex 1 → ℝ} {Q B c D : ℝ}
    (hQ : 0 < Q) (hc : 0 < c)
    (hlin : ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y),
      IsLayeredWalk L a b π → ∀ M : ℝ, 0 ≤ M → |Y x| ≤ M → |Y y| ≤ M →
        c * |Y y - Y x| - D * (1 + M) ^ (1 / 2 : ℝ) ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω π / Q)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    (hx : |Y x| ≤ B)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * Q) :
    ∀ z ∈ π.support, |Y z| ≤ 1 + 2 * (B + B / c) + (2 * D / c) ^ 2 := by
  classical
  have hnonempty : π.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr π.start_mem_support⟩
  obtain ⟨z, hz, hmax⟩ := π.support.toFinset.exists_max_image (fun w => |Y w|) hnonempty
  have hmax' : ∀ w ∈ π.support, |Y w| ≤ |Y z| :=
    fun w hw => hmax w (List.mem_toFinset.mpr hw)
  obtain ⟨i, hzi, _⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
  have hpre := hlin (π.take i) (compact_layered_take π hπ i) (|Y z|) (abs_nonneg _)
    (hmax' x π.start_mem_support) (by rw [hzi])
  have hsuf := hlin (π.drop i) (compact_layered_drop π hπ i) (|Y z|) (abs_nonneg _)
    (by rw [hzi]) (hmax' y π.end_mem_support)
  conv at hpre => lhs; rw [hzi]
  conv at hsuf => lhs; rw [hzi]
  have htotal := (div_le_iff₀ hQ).mpr hcost
  rw [compact_reducedCost_take_split μ t ω π i, add_div] at htotal
  have hoff : |Y z| ≤ |Y z - Y x| + B := by
    calc
      |Y z| = |(Y z - Y x) + Y x| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl hx)
  have hineq : c * |Y z| ≤ c * B + B + 2 * D * (1 + |Y z|) ^ (1 / 2 : ℝ) := by
    linarith only [hpre, hsuf, htotal, mul_nonneg hc.le (abs_nonneg (Y y - Y z)),
      mul_le_mul_of_nonneg_left hoff hc.le]
  have hbound : |Y z| ≤ (B + B / c) + (2 * D / c) * (1 + |Y z|) ^ (1 / 2 : ℝ) := by
    have he := (le_div_iff₀ hc).mpr
      (show |Y z| * c ≤ c * B + B + 2 * D * (1 + |Y z|) ^ (1 / 2 : ℝ) by
        linarith only [hineq])
    convert he using 1
    field_simp
  exact fun w hw => (hmax' w hw).trans (compact_absorb_height (abs_nonneg _) hbound)

/-- Bounded height lets the linear test bound the costs of both complementary pieces. -/
theorem compact_segment_bound {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {L : ℕ} {a b : ℤ} {Y : Vertex 1 → ℝ} {Q B M D : ℝ}
    (hQ : 0 < Q) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlower : ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y),
      IsLayeredWalk L a b π → |Y x| ≤ M → |Y y| ≤ M →
        -(D * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    (hheight : ∀ z ∈ π.support, |Y z| ≤ M)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * Q)
    {i j : ℕ} (hij : i ≤ j) :
    |segmentReduced μ t ω π i j| ≤ (B + 2 * D) * Q := by
  have hi := hheight _ (π.getVert_mem_support i)
  have hj := hheight _ (π.getVert_mem_support j)
  have hp := hlower (π.take i) (compact_layered_take π hπ i)
    (hheight x π.start_mem_support) hi
  have hs := hlower (π.drop j) (compact_layered_drop π hπ j) hj
    (hheight y π.end_mem_support)
  have hm := hlower ((π.drop i).take (j - i)) (compact_layered_take_drop π hπ i (j - i)) hi
    (by simpa only [Walk.drop_getVert, Nat.add_sub_of_le hij] using hj)
  rw [← compact_segmentReduced_eq μ t ω π hij] at hm
  rw [compact_reducedCost_split μ t ω π hij] at hcost
  exact abs_le.mpr ⟨by linarith only [hm, mul_nonneg hB hQ.le, mul_nonneg hD hQ.le],
    by linarith only [hp, hs, hcost]⟩

end FPPCurvature
