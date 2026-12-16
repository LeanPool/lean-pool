/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Geometry
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! Concatenation of rounded binary-tree steps in the containing strip. -/

public section

namespace FPPLattice

open CurvatureVariance
open scoped ENNReal

theorem powTree_scale_mono (n : ℕ) {j J : ℕ} (hj : j ≤ J) :
    corDyadicScale n J ≤ corDyadicScale n j := by
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hj

theorem powTree_column_mem (n : ℕ) (k : ℤ) (l u : ℝ) (j i : ℕ) :
    InStrip 0 n (powTreeVertex n k l u j i) := by
  have hs : corDyadicScale n j ≤ n := by
    simpa only [corDyadicScale, pow_zero, div_one] using
      powTree_scale_mono n (Nat.zero_le j)
  have hs' : 0 ≤ corDyadicScale n j := by unfold corDyadicScale; positivity
  have h₀ : 0 ≤ powTreeColumn n j := sub_nonneg.mpr hs
  have h₁ : powTreeColumn n j ≤ n := sub_le_self _ hs'
  have hm : Monotone (round : ℝ → ℤ) := by
    intro x y hxy
    simp only [round_eq]
    exact Int.floor_mono (add_le_add_left hxy _)
  have h₂ := hm h₀
  have h₃ := hm h₁
  rw [← Int.cast_zero, round_intCast] at h₂
  rw [← Int.cast_natCast, round_intCast] at h₃
  exact ⟨h₂, h₃⟩

theorem powTree_strip_real_triangle {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {x y z : Vertex 1} (hx : InStrip 0 n x) (hy : InStrip 0 n y) (hz : InStrip 0 n z) :
    (stripTime 0 n ω x z).toReal ≤ (stripTime 0 n ω x y).toReal + (stripTime 0 n ω y z).toReal := by
  have hn' : (0 : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hn
  rw [← ENNReal.toReal_add (stripTime_lt_top hn' ω hx hy).ne (stripTime_lt_top hn' ω hy hz).ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(stripTime_lt_top hn' ω hx hy).ne, (stripTime_lt_top hn' ω hy hz).ne⟩)
    (stripTime_triangle 0 n ω x y z)

/-- The simultaneous level bounds are added along the ancestors of a terminal node. -/
theorem powTree_reduced_cost_le_sum (μ : PtNorm 1) (n : ℕ) (hn : 2 ≤ n) (k : ℤ)
    (l u t : ℝ) (ω : Config 1) (J : ℕ) (B : ℕ → ℝ)
    (hstep : ∀ j < J, ∀ i < 2 ^ (j + 1),
      let a := powTreeVertex n k l u j (i / 2)
      let b := powTreeVertex n k l u (j + 1) i
      a.1 + 2 ≤ b.1 ∧
        (stripTime a.1 b.1 ω a b).toReal - powTangent μ t (point b - point a) ≤ B j)
    (i : ℕ) (hi : i < 2 ^ J) :
    (stripTime 0 n ω (vtx 0 k) (powTreeVertex n k l u J i)).toReal -
      powTangent μ t (point (powTreeVertex n k l u J i) - point (vtx 0 k)) ≤
        ∑ j ∈ Finset.range J, B j := by
  have hk : InStrip 0 n (vtx 0 k) := ⟨le_rfl, Int.natCast_nonneg n⟩
  induction J generalizing i with
  | zero =>
    have he : i = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hi
    rw [he, powTree_vertex_zero, stripTime_self, ENNReal.toReal_zero, sub_self,
      Finset.range_zero, Finset.sum_empty]
    change 0 - (0 * slopeCost μ t + deriv (slopeCost μ) t * (0 - t * 0)) ≤ 0
    simp
  | succ J ih =>
    let a := powTreeVertex n k l u J (i / 2)
    let b := powTreeVertex n k l u (J + 1) i
    have ha := powTree_column_mem n k l u J (i / 2)
    have hb := powTree_column_mem n k l u (J + 1) i
    have hp := ih (fun j hj => hstep j (hj.trans (Nat.lt_succ_self J))) (i / 2)
      (powTree_parent_lt hi)
    obtain ⟨hab, hcost⟩ := hstep J (Nat.lt_succ_self J) i hi
    change a.1 + 2 ≤ b.1 at hab
    have hcomp : (stripTime 0 n ω a b).toReal ≤ (stripTime a.1 b.1 ω a b).toReal :=
      ENNReal.toReal_mono
        (stripTime_lt_top hab ω (show InStrip a.1 b.1 a from ⟨le_rfl, by omega⟩)
          (show InStrip a.1 b.1 b from ⟨by omega, le_rfl⟩)).ne
        (stripTime_anti ha.1 hb.2 ω a b)
    have htri := powTree_strip_real_triangle hn ω hk ha hb
    have htan : powTangent μ t (point b - point (vtx 0 k)) =
        powTangent μ t (point b - point a) + powTangent μ t (point a - point (vtx 0 k)) := by
      rw [← powTree_tangent_add, sub_add_sub_cancel]
    change (stripTime 0 n ω (vtx 0 k) b).toReal -
      powTangent μ t (point b - point (vtx 0 k)) ≤ _
    rw [htan, Finset.sum_range_succ]
    linarith only [htri, hcomp, hp, hcost]

end FPPLattice
