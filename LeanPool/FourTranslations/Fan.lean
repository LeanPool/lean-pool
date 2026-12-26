/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Faces

/-! # The radial triangulation of a regular polygon -/

@[expose] public section

namespace FourTranslations
open Conjugates Filter Topology Finset
open scoped Real
noncomputable section

variable {n i j : ℕ} {r o x d : ℂ} {s u : ℝ}

/-- The `i`th cyclic vertex for a given center and initial complex radius. -/
def vertex (n : ℕ) (o r : ℂ) (i : ℕ) := o + radial n r i

theorem vertex_end (hn : 3 ≤ n) (o r : ℂ) :
    vertex n o r n = vertex n o r 0 := by simp [vertex, radial_zero, radial_end hn]

theorem fan_pos (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) (i : ℕ) :
    0 < turn o (vertex n o r i) (vertex n o r (i + 1)) := by
  classical
  simpa [turn, vertex] using radial_pos hn hr i

theorem half_circle (hn : 3 ≤ n) (hij : i ≤ j) (le : 2 * j ≤ 2 * i + n) (r : ℂ) :
    0 ≤ cross (radial n r i) (radial n r j) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hk : 2 * k ≤ n := by omega
  have bound : 2 * (k : ℝ) / n ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hk)
  have eq : radial n r (i + k) = radial n r i * step n ^ k := by
    rw [radial, radial, pow_add, mul_assoc]
  rw [eq]
  conv_rhs => lhs; rw [← mul_one (radial n r i)]
  rw [cross_mul, step_pow]
  apply mul_nonneg (sq_nonneg _)
  simp only [cross, map_one, one_mul, im_rot]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_left Real.pi_pos.le bound)

private theorem in_sector {a b y z : ℂ} (p : 0 < cross a b)
    (l : 0 < cross a y) (r : 0 < cross y b) (ha : 0 ≤ cross a z)
    (hb : 0 ≤ cross b z) : cross z y ≤ 0 := by
  classical
  have e : cross z y * cross a b = -(cross a z * cross y b + cross b z * cross a y) := by
    simp only [cross_def]; ring
  apply nonpos_of_mul_nonpos_left _ p
  rw [e]
  exact neg_nonpos.mpr (add_nonneg (mul_nonneg ha r.le) (mul_nonneg hb l.le))

private theorem sector_miss (hn : 3 ≤ n) (hr : r ≠ 0) (hij : i < j)
    (le : 2 * j ≤ 2 * i + n)
    (hx : x ∈ core o (vertex n o r i) (vertex n o r (i + 1))) :
    cross (radial n r j) (x - o) ≤ 0 := by
  classical
  have l := hx.1
  have w := hx.2.2
  rw [turn_cyc] at w
  simp only [vertex, turn, add_sub_cancel_left] at l w
  exact in_sector (radial_pos hn hr i) l w (half_circle hn hij.le le r)
    (half_circle hn (by omega) (by omega) r)

theorem sector_unique (hn : 3 ≤ n) (hr : r ≠ 0) (hi : i < n) (hj : j < n)
    (hx : x ∈ core o (vertex n o r i) (vertex n o r (i + 1)))
    (hy : x ∈ core o (vertex n o r j) (vertex n o r (j + 1))) : i = j := by
  classical
  wlog lt : i < j generalizing i j
  · rcases le_iff_eq_or_lt.mp (le_of_not_gt lt) with h | h
    · exact h.symm
    exact (this hj hi hy hx h).symm
  by_cases le : 2 * j ≤ 2 * i + n
  · have g := hy.1
    simp only [vertex, turn, add_sub_cancel_left] at g
    exact (not_lt_of_ge (sector_miss hn hr lt le hx) g).elim
  have g := sector_miss hn hr (show j < i + n by omega) (by omega) hy
  have e : radial n r (i + n) = radial n r i := by
    rw [radial, pow_add, (step_primitive (by omega : 0 < n)).pow_eq_one, mul_one, radial]
  rw [e] at g
  have h := hx.1
  simp only [vertex, turn, add_sub_cancel_left] at h
  exact (not_lt_of_ge g h).elim

/-- The positively oriented triangle from the center to two consecutive vertices. -/
def fan (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) (i : ℕ) : Face :=
  ⟨o, vertex n o r i, vertex n o r (i + 1), fan_pos hn hr o i⟩

theorem regular_region (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    regular n o r = region ((List.range n).map (fan hn hr o)) := by
  classical
  ext x
  simp [region, regular, fan, Face.closed, vertex]

theorem regular_polygonal (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    Polygonal (regular n o r) := by
  classical
  refine ⟨_, ?_, regular_region hn hr o⟩
  simp [show n ≠ 0 by omega]

open Classical in
theorem triangle_hit_eq (f : Face) (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (x : ℂ) :
    hit f.closed x d s u = if triangleHit f.a f.b f.c x d s u then 1 else 0 := by
  classical
  have e := occupied_iff ((triangle_stable f.pos hd hs hu x).mono fun _ k => k.1)
  simp only [hit, Face.closed, e]

theorem hit_fan (hn : 3 ≤ n) (hr : r ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (o x : ℂ) : hit (regular n o r) x d s u =
    ∑ i ∈ range n, hit (fan hn hr o i).closed x d s u := by
  classical
  let T (i : ℕ) := triangleHit o (vertex n o r i) (vertex n o r (i + 1)) x d s u
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i < n,
      (probe x d s u t ∈ (fan hn hr o i).closed ↔ T i) ∧
      (probe x d s u t ∈ (fan hn hr o i).openSet ↔ T i) := by
    simpa only [Finset.mem_coe, mem_range, fan, Face.closed, Face.openSet, T] using
      (eventually_all_finite (range n).finite_toSet).mpr
        (fun i _ => triangle_stable (fan_pos hn hr o i) hd hs hu x)
  have occ : occupied (regular n o r) x d s u ↔ ∃ i < n, T i := by
    apply occupied_iff
    filter_upwards [ev] with _ h
    exact exists_congr fun i => and_congr_right fun hi => (h i hi).1
  have eq (i : ℕ) : hit (fan hn hr o i).closed x d s u = if T i then 1 else 0 :=
    triangle_hit_eq _ hd hs hu _
  simp only [hit, occ] at *
  by_cases e : ∃ i < n, T i
  · obtain ⟨i, hi, ti⟩ := e
    rw [ite_eq_left (show ∃ i < n, T i from ⟨i, hi, ti⟩),
      sum_eq_single_of_mem i (mem_range.mpr hi), eq, ite_eq_left ti]
    intro j hj ne
    rw [eq, ite_eq_right]
    intro tj
    obtain ⟨_, h⟩ := ev.exists
    exact ne (sector_unique hn hr (mem_range.mp hj) hi ((h _ (mem_range.mp hj)).2.mpr tj)
      ((h i hi).2.mpr ti))
  rw [ite_eq_right e]
  exact (sum_eq_zero fun i hi =>
    (eq i).trans (ite_eq_right (fun h => e ⟨i, mem_range.mp hi, h⟩))).symm

end
end FourTranslations
