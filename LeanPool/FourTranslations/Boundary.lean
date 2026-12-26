/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Fan

/-! # Boundary evaluation

The same evaluation proves the endpoint formula for a polygon and
checks a dissection certificate. Collinear subdivision is valid even
for backtracking segments.
-/
@[expose] public section

namespace FourTranslations
open Filter Topology Finset
noncomputable section

/-- Whether the projected point is beyond the ray's base, using `s` to break ties. -/
def ahead (d x : ℂ) (s : ℝ) (a : ℂ) : Prop :=
  if proj d (a - x) = 0 then s < 0 else 0 < proj d (a - x)

open Classical in
/-- The signed contribution of an oriented edge to the perturbed ray count. -/
def crossing (d x : ℂ) (s u : ℝ) (a b : ℂ) : ℤ :=
  if ¬ahead d x s a ∧ ahead d x s b ∧ leftOf a b x d s u then 1
  else if ¬ahead d x s b ∧ ahead d x s a ∧ ¬leftOf a b x d s u then - 1 else 0

variable {d x a b c : ℂ} {s u : ℝ} {n : ℕ} {r : ℂ}

private theorem neg_iff {z : ℝ} {P : Prop} (h : z ≠ 0 ∧ (0 < z ↔ P)) : z < 0 ↔ ¬P := by
  classical
  rw [← h.2, not_lt, le_iff_lt_or_eq]
  simp [h.1]

theorem crossing_stable (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (a b x : ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), wind d (probe x d s u t) a b = crossing d x s u a b := by
  classical
  by_cases e : a = b
  · subst b
    simp [wind, pass, turn, crossing,← and_assoc]
  filter_upwards [proj_stable hd hs a x u, proj_stable hd hs b x u, side_stable hd hs hu e x]
    with t f g h
  simp only [crossing, ahead, wind, pass, neg_iff f, neg_iff g, neg_iff h, f.2, g.2, h.2]
  congr 1
  congr 1

theorem crossing_flip (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (x a b : ℂ) :
    crossing d x s u a b = -crossing d x s u b a := by
  classical
  obtain ⟨t, h, k⟩ := ((crossing_stable hd hs hu a b x).and (crossing_stable hd hs hu b a x)).exists
  rw [← h,← k, wind_flip]

theorem crossing_collinear (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (x : ℂ)
    (eq : turn a b c = 0) :
    crossing d x s u a b + crossing d x s u b c = crossing d x s u a c := by
  classical
  by_cases h : a = b
  · subst b; simp [crossing,← and_assoc]
  by_cases g : b = c
  · subst c; simp [crossing,← and_assoc]
  by_cases k : c = a
  · subst c
    rw [crossing_flip hd hs hu x a b, neg_add_cancel]
    simp [crossing,← and_assoc]
  obtain ⟨t, p, q, r, i, j, l⟩ := ((clear_eventually hd hs hu h x).and
    ((clear_eventually hd hs hu g x).and ((clear_eventually hd hs hu k x).and
    ((crossing_stable hd hs hu a b x).and ((crossing_stable hd hs hu b c x).and
    (crossing_stable hd hs hu c a x)))))).exists
  have no : probe x d s u t ∉ core a b c := by
    rintro ⟨v, w, z⟩
    linarith only [v, w, z, eq, turns a b c (probe x d s u t)]
  have e := wind_triangle eq.ge p q r
  rw [ite_eq_right no, i, j, l] at e
  rw [crossing_flip hd hs hu x a c]
  exact eq_neg_of_add_eq_zero_left e

/-- A test of oriented segments which respects subdivision. -/
structure ChainTest where
  /-- The integer weight of a directed edge. -/
  edge : ℂ → ℂ → ℤ
  flip (a b : ℂ) : edge a b = -edge b a
  split (a b c : ℂ) : turn a b c = 0 → edge a b + edge b c = edge a c

/-- A chain test obtained by counting signed crossings of a perturbed ray. -/
def ray (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (x : ℂ) : ChainTest where
  edge := crossing d x s u
  flip := crossing_flip hd hs hu x
  split _ _ _ := crossing_collinear hd hs hu x

/-- The total weight of the three cyclically oriented edges of a face. -/
def ChainTest.face (w : ChainTest) (f : Face) :=
  w.edge f.a f.b + w.edge f.b f.c + w.edge f.c f.a

/-- The total weight of the oriented boundary edges of a regular polygon. -/
def ChainTest.rim (w : ChainTest) (n : ℕ) (o r : ℂ) :=
  ∑ i ∈ range n, w.edge (vertex n o r i) (vertex n o r (i + 1))

theorem hit_boundary (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (x : ℂ) (f : Face) :
    hit f.closed x d s u = (ray hd hs hu x).face f := by
  classical
  have ev := triangle_stable f.pos hd hs hu x
  obtain ⟨t, h, g, i, j, l⟩ := (ev.and ((triangle_count f.pos hd hs hu x).and
    ((crossing_stable hd hs hu f.a f.b x).and ((crossing_stable hd hs hu f.b f.c x).and
    (crossing_stable hd hs hu f.c f.a x))))).exists
  change indicator _ _ = _ at g
  rw [triangle_hit_eq f hd hs hu x]
  simp only [indicator, h.1, i, j, l] at g
  exact g

theorem fan_boundary (w : ChainTest) (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    (∑ i ∈ range n, w.face (fan hn hr o i)) = w.rim n o r := by
  classical
  let g := fun i => w.edge o (vertex n o r i)
  have eq (i : ℕ) : w.face (fan hn hr o i) =
      w.edge (vertex n o r i) (vertex n o r (i + 1)) + (g i - g (i + 1)) := by
    simp only [ChainTest.face, fan, g]
    rw [w.flip (vertex n o r (i + 1)) o]; abel
  simp only [eq, sum_add_distrib, sum_range_sub', ChainTest.rim]
  simp [g, vertex_end hn]

theorem regular_boundary (hn : 3 ≤ n) (hr : r ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (o x : ℂ) : hit (regular n o r) x d s u = (ray hd hs hu x).rim n o r := by
  classical
  rw [hit_fan hn hr hd hs hu,← fan_boundary _ hn hr]
  exact sum_congr rfl fun i _ => hit_boundary hd hs hu _ _

end
end FourTranslations
