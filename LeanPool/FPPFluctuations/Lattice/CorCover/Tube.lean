/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-! Finite edge sets around chart chords and the area bound for their cardinalities. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private def coverNeighbor (x : Vertex 1) (i : Fin 4) : Vertex 1 :=
  if i = 0 then vtx (x.1 + 1) (x.2 0)
  else if i = 1 then vtx (x.1 - 1) (x.2 0)
  else if i = 2 then vtx x.1 (x.2 0 + 1)
  else vtx x.1 (x.2 0 - 1)

private theorem coverNeighbor_adj (x : Vertex 1) (i : Fin 4) :
    (latticeGraph 1).Adj x (coverNeighbor x i) := by
  apply cor_adj_iff.mpr
  fin_cases i <;> simp [coverNeighbor, vtx, sub_sub_cancel_left]

private theorem exists_coverNeighbor {x y : Vertex 1} (h : (latticeGraph 1).Adj x y) :
    ∃ i, y = coverNeighbor x i := by
  rcases cor_adj_iff.mp h with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hl with h | h
    · refine ⟨0, corVertex_ext ?_ ?_⟩
      · change y.1 = x.1 + 1
        omega
      · exact hh
    · refine ⟨1, corVertex_ext ?_ ?_⟩
      · change y.1 = x.1 - 1
        omega
      · exact hh
  · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hh with h | h
    · refine ⟨2, corVertex_ext hl ?_⟩
      change y.2 0 = x.2 0 + 1
      omega
    · refine ⟨3, corVertex_ext hl ?_⟩
      change y.2 0 = x.2 0 - 1
      omega

private def coverNeighborEdge (x : Vertex 1) (i : Fin 4) : Edge 1 :=
  ⟨s(x, coverNeighbor x i), (SimpleGraph.mem_edgeSet _).mpr (coverNeighbor_adj x i)⟩

private noncomputable def squareEdges (k : ℤ) (x y r : ℝ) : Finset (Edge 1) := by
  classical
  exact ((Finset.Icc ⌈x - r⌉ ⌊x + r⌋ ×ˢ Finset.Icc ⌈y - r⌉ ⌊y + r⌋) ×ˢ
    (Finset.univ : Finset (Fin 4))).image
      (fun p => coverNeighborEdge (corVtx k p.1.1 p.1.2) p.2)

private theorem mem_squareEdges_of_adj {k : ℤ} {x y r : ℝ} {a b : Vertex 1}
    (h : (latticeGraph 1).Adj a b) (hx : |(corColumn k a : ℝ) - x| ≤ r)
    (hy : |(a.2 0 : ℝ) - y| ≤ r) :
    (⟨s(a,b), (SimpleGraph.mem_edgeSet _).mpr h⟩ : Edge 1) ∈ squareEdges k x y r := by
  classical
  obtain ⟨i, rfl⟩ := exists_coverNeighbor h
  have ha : corVtx k (corColumn k a) (a.2 0) = a := by
    apply corVertex_ext
    · change a.1 + k * a.2 0 - k * a.2 0 = a.1
      ring
    · rfl
  have hc (z : ℤ) (c : ℝ) (hz : |(z : ℝ) - c| ≤ r) :
      z ∈ Finset.Icc ⌈c - r⌉ ⌊c + r⌋ := by
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hz
    constructor <;> linarith only [h₁, h₂]
  refine Finset.mem_image.mpr ⟨((corColumn k a, a.2 0), i), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc _ _ hx, hc _ _ hy⟩,
      Finset.mem_univ _⟩
  · simp only [ha, coverNeighborEdge]

private theorem card_intIcc_real_le (c r : ℝ) (hr : 0 ≤ r) :
    ((Finset.Icc ⌈c - r⌉ ⌊c + r⌋).card : ℝ) ≤ 2 * r + 1 := by
  by_cases h : ⌈c - r⌉ ≤ ⌊c + r⌋
  · rw [← Int.cast_natCast, Int.card_Icc_of_le (a := ⌈c - r⌉) (b := ⌊c + r⌋) (by omega),
    Int.cast_sub, Int.cast_add,
      Int.cast_one]
    linarith only [Int.floor_le (c + r), Int.le_ceil (c - r)]
  · have he : Finset.Icc ⌈c - r⌉ ⌊c + r⌋ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun _ hz => h ((Finset.mem_Icc.mp hz).1.trans (Finset.mem_Icc.mp hz).2)
    rw [he, Finset.card_empty, Nat.cast_zero]
    linarith only [hr]

private theorem card_squareEdges_le (k : ℤ) (x y r : ℝ) (hr : 1 ≤ r) :
    ((squareEdges k x y (2 * r)).card : ℝ) ≤ 100 * r ^ 2 := by
  classical
  have h := Finset.card_image_le (s := (Finset.Icc ⌈x - 2 * r⌉ ⌊x + 2 * r⌋ ×ˢ
    Finset.Icc ⌈y - 2 * r⌉ ⌊y + 2 * r⌋) ×ˢ (Finset.univ : Finset (Fin 4)))
    (f := fun p => coverNeighborEdge (corVtx k p.1.1 p.1.2) p.2)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  have hc (c : ℝ) : ((Finset.Icc ⌈c - 2 * r⌉ ⌊c + 2 * r⌋).card : ℝ) ≤ 5 * r := by
    refine (card_intIcc_real_le c (2 * r) (by linarith only [hr])).trans ?_
    linarith only [hr]
  calc
    _ ≤ ((Finset.Icc ⌈x - 2 * r⌉ ⌊x + 2 * r⌋).card : ℝ) *
        (Finset.Icc ⌈y - 2 * r⌉ ⌊y + 2 * r⌋).card * 4 := by exact_mod_cast h
    _ ≤ (5 * r) * (5 * r) * 4 := by gcongr <;> apply hc
    _ = _ := by ring

/-- Linear interpolation between two scalar chart coordinates. -/
@[expose] noncomputable def corCoverLerp (a b t : ℝ) : ℝ := (1 - t) * a + t * b

private noncomputable def tubeSteps (d r : ℝ) : ℕ := ⌈d / r⌉₊

/-- Use incident edges of chart squares centered at evenly spaced points along the chord. -/
noncomputable def corCoverTube (k : ℤ) (x₀ y₀ x₁ y₁ d r : ℝ) : Finset (Edge 1) := by
  classical
  let m := tubeSteps d r
  exact (Finset.range (m + 1)).biUnion fun i =>
    squareEdges k (corCoverLerp x₀ x₁ (i / (m : ℝ))) (corCoverLerp y₀ y₁ (i / (m : ℝ))) (2 * r)

theorem corCoverTube_card_le (k : ℤ) (x₀ y₀ x₁ y₁ : ℝ) {d r : ℝ}
    (hd : 0 ≤ d) (hr : 1 ≤ r) :
    ((corCoverTube k x₀ y₀ x₁ y₁ d r).card : ℝ) ≤ 100 * (d + 2 * r) * r := by
  classical
  let m := tubeSteps d r
  have hr0 : 0 < r := by linarith only [hr]
  have hm : (m : ℝ) < d / r + 1 := Nat.ceil_lt_add_one (div_nonneg hd hr0.le)
  unfold corCoverTube
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((squareEdges k (corCoverLerp x₀ x₁ (i / (m : ℝ)))
            (corCoverLerp y₀ y₁ (i / (m : ℝ))) (2 * r)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (m + 1), 100 * r ^ 2 :=
      Finset.sum_le_sum fun _ _ => card_squareEdges_le k _ _ r hr
    _ = ((m : ℝ) + 1) * (100 * r ^ 2) := by simp
    _ ≤ (d / r + 2) * (100 * r ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity)
    _ = _ := by field_simp

theorem mem_corCoverTube_of_adj {k : ℤ} {x₀ y₀ x₁ y₁ d r t : ℝ} {a b : Vertex 1}
    (h : (latticeGraph 1).Adj a b) (hd : 0 < d) (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : |x₁ - x₀| ≤ d) (hy : |y₁ - y₀| ≤ d)
    (ha₁ : |(corColumn k a : ℝ) - corCoverLerp x₀ x₁ t| ≤ r)
    (ha₂ : |(a.2 0 : ℝ) - corCoverLerp y₀ y₁ t| ≤ r) :
    (⟨s(a,b), (SimpleGraph.mem_edgeSet _).mpr h⟩ : Edge 1) ∈
      corCoverTube k x₀ y₀ x₁ y₁ d r := by
  classical
  let m := tubeSteps d r
  have hm : d / r ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : 0 < (m : ℝ) := (div_pos hd hr).trans_le hm
  let i := ⌊t * (m : ℝ)⌋₊
  have ht0 : 0 ≤ t * (m : ℝ) := mul_nonneg ht.1 hm0.le
  have hif : (i : ℝ) ≤ t * (m : ℝ) := Nat.floor_le ht0
  have hti : t * (m : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have him : (i : ℝ) ≤ m := hif.trans (mul_le_of_le_one_left hm0.le ht.2)
  have he : |t - i / (m : ℝ)| ≤ 1 / m := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm0).mpr hif))]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm0]
    exact (by linarith only [hti] : t * ↑m ≤ 1 + ↑i)
  have hclose (c₀ c₁ : ℝ) (hc : |c₁ - c₀| ≤ d) :
      |corCoverLerp c₀ c₁ t - corCoverLerp c₀ c₁ (i / (m : ℝ))| ≤ r := by
    rw [show corCoverLerp c₀ c₁ t - corCoverLerp c₀ c₁ (i / (m : ℝ)) =
      (t - i / (m : ℝ)) * (c₁ - c₀) by unfold corCoverLerp; ring, abs_mul]
    refine (mul_le_mul he hc (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0, mul_comm]
    exact (div_le_iff₀ hr).mp hm
  have hcombine (z c₀ c₁ : ℝ) (hc : |c₁ - c₀| ≤ d)
      (hz : |z - corCoverLerp c₀ c₁ t| ≤ r) :
      |z - corCoverLerp c₀ c₁ (i / (m : ℝ))| ≤ 2 * r := by
    have hh := (abs_sub_le z (corCoverLerp c₀ c₁ t) (corCoverLerp c₀ c₁ (i / (m : ℝ)))).trans
      (add_le_add hz (hclose c₀ c₁ hc))
    linarith only [hh]
  unfold corCoverTube
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr ?_,
    mem_squareEdges_of_adj h (hcombine _ _ _ hx ha₁) (hcombine _ _ _ hy ha₂)⟩
  exact Nat.lt_succ_of_le (by exact_mod_cast him)

end FPPLattice
