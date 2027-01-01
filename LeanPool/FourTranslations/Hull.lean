/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Fan
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.LinearCombination

/-! # Agreement with convex - hull definitions of triangles and regular polygons -/

@[expose] public section

namespace FourTranslations
open Conjugates Finset
open scoped Real
noncomputable section

variable {n i j : ℕ} {r o x a b c : ℂ}

theorem convex_left (a b : ℂ) : Convex ℝ {x | 0 ≤ turn a b x} := by
  intro x hx y hy s t hs ht h
  change 0 ≤ turn a b x at hx
  change 0 ≤ turn a b y at hy
  have e : turn a b (s • x + t • y) = s * turn a b x + t * turn a b y := by
    rw [turn, show s • x + t • y - a = s • (x - a) + t • (y - a) by
      rw [smul_sub, smul_sub, sub_add_sub_comm,← add_smul, h, one_smul],
      cross_add, cross_smul, cross_smul, turn, turn]
  exact (add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)).trans e.ge

theorem triangle_subset {K : Set ℂ} (hk : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) (p : 0 < turn a b c) : triangle a b c ⊆ K := by
  intro x hx
  let w : Fin 3 → ℝ := ![turn b c x / turn a b c, turn c a x / turn a b c, turn a b x / turn a b c]
  let z : Fin 3 → ℂ := ![a, b, c]
  have wn (i : Fin 3) (_ : i ∈ univ) : 0 ≤ w i := by
    fin_cases i
    · exact div_nonneg hx.2.1 p.le
    · exact div_nonneg hx.2.2 p.le
    exact div_nonneg hx.1 p.le
  have ws : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change _ / turn a b c + _ / turn a b c + _ / turn a b c = (1 : ℝ)
    rw [← add_div,← add_div, turns, div_self p.ne']
  have vz (i : Fin 3) (_ : i ∈ univ) : z i ∈ K := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have v := hk.sum_mem wn ws vz
  have eq : ∑ i, w i • z i = x := by
    rw [Fin.sum_univ_three]
    change (turn b c x / turn a b c) • a + (turn c a x / turn a b c) • b +
      (turn a b x / turn a b c) • c = x
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      field_simp [p.ne'] <;>
      simp only [turn, cross_def, Complex.sub_re, Complex.sub_im] <;> ring
  rwa [eq] at v

theorem triangle_eq_convexHull (p : 0 < turn a b c) :
    triangle a b c = convexHull ℝ {a, b, c} := by
  apply Set.Subset.antisymm
  · exact triangle_subset (convex_convexHull ..) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) p
  apply convexHull_min _ ((convex_left a b).inter ((convex_left b c).inter (convex_left c a)))
  have q : 0 ≤ turn b c a := (turn_cyc a b c) ▸ p.le
  have v : 0 ≤ turn c a b := (turn_cyc c a b).symm ▸ p.le
  have self (x y : ℂ) : turn x y x = 0 := by simp [turn]
  have self' (x y : ℂ) : turn x y y = 0 := by simp [turn]
  rintro z (rfl | rfl | e)
  · simp [self, self', q]
  · simp [self, self', v]
  rw [Set.mem_singleton_iff] at e; subst z; simp [self, self', p.le]

theorem sum_radial (hn : 3 ≤ n) (r : ℂ) : ∑ i ∈ range n, radial n r i = 0 := by
  unfold radial
  rw [← mul_sum, (step_primitive (by omega : 0 < n)).geom_sum_eq_zero (by omega), mul_zero]

/-- The finite set of cyclic vertices of the regular polygon. -/
def corners (n : ℕ) (o r : ℂ) : Set ℂ := {x | ∃ i < n, x = vertex n o r i}

theorem center_in_hull (hn : 3 ≤ n) (o r : ℂ) : o ∈ convexHull ℝ (corners n o r) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ∑ _i ∈ range n, (n : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn']
  have h (i) (hi : i ∈ range n) : vertex n o r i ∈ convexHull ℝ (corners n o r) :=
    subset_convexHull ℝ _ ⟨i, mem_range.mp hi, rfl⟩
  have v := (convex_convexHull ..).sum_mem (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg n)) e h
  rw [← smul_sum] at v
  have eq : ∑ i ∈ range n, vertex n o r i = (n : ℝ) • o := by
    simp [vertex, sum_add_distrib, sum_radial hn]
  rwa [eq, inv_smul_smul₀ hn'] at v

theorem regular_subset_hull (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    regular n o r ⊆ convexHull ℝ (corners n o r) := by
  rintro x ⟨i, hi, hx⟩
  apply triangle_subset (convex_convexHull ..) (center_in_hull hn o r)
    (subset_convexHull ℝ _ ⟨i, hi, rfl⟩) _ (fan_pos hn hr o i) hx
  apply subset_convexHull
  rcases Nat.eq_or_lt_of_le hi with e | e
  · exact ⟨0, by omega, by rw [show i + 1 = n from e, vertex_end hn]⟩
  exact ⟨i + 1, e, rfl⟩

private theorem three_sines (u v : ℝ) :
    Real.sin (2 * u) + Real.sin (2 * v) - Real.sin (2 * (u + v)) =
    4 * Real.sin u * Real.sin v * Real.sin (u + v) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination
    -2 * Real.sin u * Real.cos u * Real.sin_sq_add_cos_sq v -
    2 * Real.sin v * Real.cos v * Real.sin_sq_add_cos_sq u

private theorem cross_steps (r : ℂ) (i k : ℕ) :
    cross (radial n r i) (radial n r (i + k)) =
    ‖r‖^2 * Real.sin (2 * ((k : ℝ) / n * π)) := by
  have e : radial n r (i + k) = radial n r i * step n ^ k := by
    rw [radial, radial, pow_add, mul_assoc]
  rw [e]
  conv_lhs => lhs; rw [← mul_one (radial n r i)]
  rw [cross_mul, radial_norm, step_pow]
  simp only [cross, map_one, one_mul, im_rot]
  ring_nf

private theorem chord (hn : 3 ≤ n) (r : ℂ) (i k : ℕ) (hk : k + 1 ≤ n) :
    0 ≤ turn (radial n r i) (radial n r (i + 1)) (radial n r (i + 1 + k)) := by
  have f (a b c : ℂ) : turn a b c = cross a b + cross b c - cross a c := by
    simp only [turn, cross_def, Complex.sub_re, Complex.sub_im]; ring
  let u := 1 / (n : ℝ) * π
  let v := (k : ℝ) / n * π
  have p : 0 ≤ u := by unfold u; positivity
  have q : 0 ≤ v := by unfold v; positivity
  have e : (((1 + k : ℕ) : ℝ) / n * π) = u + v := by unfold u v; push_cast; ring
  have top : u + v ≤ π := by
    rw [← e]
    apply mul_le_of_le_one_left Real.pi_pos.le
    exact (div_le_one (by positivity : 0 < (n : ℝ))).mpr (by exact_mod_cast (by omega : 1 + k ≤ n))
  rw [f, cross_steps r i 1, cross_steps r (i + 1) k, add_assoc i 1 k, cross_steps,
    e, Nat.cast_one,← mul_add,← mul_sub, three_sines]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi p (show u ≤ π by linarith)))
    (Real.sin_nonneg_of_nonneg_of_le_pi q (show v ≤ π by linarith)))
    (Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg p q) top))

theorem supporting_side (hn : 3 ≤ n) (hi : i < n) (hj : j < n) (r o : ℂ) :
    0 ≤ turn (vertex n o r i) (vertex n o r (i + 1)) (vertex n o r j) := by
  simp only [vertex, add_comm o, turn_shift]
  rcases lt_trichotomy i j with lt | e | gt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from lt)
    rw [hk]
    exact chord hn r i k (by omega)
  · rw [e]; simp [turn]
  have p : radial n r j = radial n r (j + n) := by
    rw [radial, radial, pow_add, (step_primitive (by omega : 0 < n)).pow_eq_one, mul_one]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j + n by omega)
  rw [p, hk]; exact chord hn r i k (by omega)

/-- A cyclic real sequence of zero sum crosses zero in the weak sense. -/
private theorem change_sign (hn : 0 < n) (f : ℕ → ℝ) (end_eq : f n = f 0)
    (h : ∑ i ∈ range n, f i = 0) : ∃ i < n, 0 ≤ f i ∧ f (i + 1) ≤ 0 := by
  by_contra! miss
  obtain ⟨i, hi, gi⟩ := exists_le_of_sum_le (f := fun _ => (0 : ℝ)) (g := f)
    (show (range n).Nonempty from ⟨0, mem_range.mpr hn⟩) (by simp [h])
  have forward (j) (hj : j < n) (g : 0 < f j) (k) (le : j ≤ k) (bound : k ≤ n) :
      0 < f k := by
    induction k, le using Nat.le_induction with
    | base => exact g
    | succ l _ ih => exact miss l (by omega) (ih (by omega)).le
  have pos : 0 < f 0 := by
    rw [← end_eq]
    have lt := mem_range.mp hi
    have step := miss i lt gi
    by_cases e : i + 1 = n
    · rwa [← e]
    exact forward (i + 1) (by omega) step _ (by omega) le_rfl
  have top := sum_pos (s := range n) (f := f)
    (fun k hk => forward 0 hn pos k (Nat.zero_le _) (mem_range.mp hk).le)
    (show (range n).Nonempty from ⟨0, mem_range.mpr hn⟩)
  exact top.ne' h

theorem regular_eq_convexHull (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    regular n o r = convexHull ℝ (corners n o r) := by
  refine Set.Subset.antisymm (regular_subset_hull hn hr o) ?_
  intro x hx
  let f (i : ℕ) := cross (radial n r i) (x - o)
  have end_eq : f n = f 0 := by simp [f, radial_end hn, radial_zero]
  have e : ∑ i ∈ range n, f i = 0 := by
    simp only [f, cross_def, sum_sub_distrib,← sum_mul,← Complex.re_sum,← Complex.im_sum,
      sum_radial hn, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero]
  obtain ⟨i, hi, left, right⟩ := change_sign (by omega : 0 < n) f end_eq e
  have outer : 0 ≤ turn (vertex n o r i) (vertex n o r (i + 1)) x := by
    refine convexHull_min ?_ (convex_left _ _) hx
    rintro y ⟨j, hj, rfl⟩
    exact supporting_side hn hi hj r o
  refine ⟨i, hi, ?_, outer, ?_⟩
  · simpa only [turn, add_sub_cancel_left] using left
  rw [turn_cyc]
  simpa only [turn, add_sub_cancel_left, cross_comm (x - o), neg_nonneg] using right

end
end FourTranslations
