/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Energy

/-! # Energy estimate with a horizontal divergence source -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
variable [Fintype ι] {X : ι → VF E} {T : VF E}
  {f g : 𝓓_{K}(E, ℝ)} {h : ι → 𝓓_{K}(E, ℝ)}

/-- Equation after smoothing. The divergence coefficients can be
incorporated into the two source terms. -/
def Equation (T : VF E) (X : ι → VF E) (f g : D) (h : ι → D) :=
  diff T f - ∑ i, diff (X i) (diff (X i) f) = g + ∑ i, diff (X i) (h i)

omit [FiniteDimensional ℝ E] in
theorem Equation.test (p : Equation T X f g h) (v : D) :
    dot ν (diff T f) v = dot ν g v +
      ∑ i, dot ν (diff (X i) (diff (X i) f + h i)) v := by
  have t := congrArg (fun u => dot ν u v) (sub_eq_iff_eq_add.mp p)
  simp only [map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply,Finset.sum_add_distrib] at t ⊢
  linarith

theorem Equation.energy (p : Equation T X f g h) :
    ∑ i, size ν (diff (X i) f) ^ 2 =
      dot ν g f + dot ν f (mul (divergence T) f) / 2 -
      ∑ i, (dot ν (h i) (diff (X i) f) +
        dot ν (diff (X i) f + h i) (mul (divergence (X i)) f)) := by
  have b := p.test (ν := ν) f
  have a : dot ν (diff T f) f = - dot ν f (mul (divergence T) f) / 2 := by
    have l := parts (ν := ν) T f f
    rw [symm f (diff T f)] at l
    linarith
  rw [a] at b
  simp only [parts,map_add,LinearMap.add_apply,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,Finset.sum_add_distrib,size_sq] at b ⊢
  linarith


omit [FiniteDimensional ℝ E] in
theorem cross (u v z : D) :
    -(dot ν v u + dot ν (u+v) z) ≤ size ν u ^ 2 / 2 + 2 * size ν v ^ 2 + 2 * size ν z ^ 2 := by
  rw [map_add,LinearMap.add_apply]
  linarith [(neg_le_abs _).trans (schwarz (ν := ν) v u),
    (neg_le_abs _).trans (schwarz (ν := ν) u z),
    (neg_le_abs _).trans (schwarz (ν := ν) v z),
    sq_nonneg (size ν u - 2*size ν v),sq_nonneg (size ν u - 2*size ν z),
    sq_nonneg (size ν v - size ν z),sq_nonneg (size ν v),sq_nonneg (size ν z)]

theorem Equation.horizontal (p : Equation T X f g h) (i : ι) :
    size ν (diff (X i) f) ^ 2 ≤
      2 * (size ν g ^ 2 + size ν f ^ 2 + size ν (mul (divergence T) f) ^ 2 +
        ∑ j, (2 * size ν (h j) ^ 2 + 2 * size ν (mul (divergence (X j)) f) ^ 2)) := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    cross (ν := ν) (diff (X j) f) (h j) (mul (divergence (X j)) f))
  simp only [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_div] at b
  have m := Finset.single_le_sum (f := fun j => size ν (diff (X j) f) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have l := p.energy (ν := ν)
  rw [Finset.sum_add_distrib] at l ⊢
  linarith [sq_nonneg (size ν f),(le_abs_self _).trans (schwarz (ν := ν) g f),
    (le_abs_self _).trans (schwarz (ν := ν) f (mul (divergence T) f)),
    sq_nonneg (size ν g - size ν f),sq_nonneg (size ν f - size ν (mul (divergence T) f)),
    sq_nonneg (size ν g),sq_nonneg (size ν (mul (divergence T) f))]

end
end LiYau.Subelliptic
