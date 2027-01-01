/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Probe

/-! # Closed faces and generic tests

The closure argument matters because points of the cuts may belong
to several closed sets. All counts are taken off the supporting lines.
-/
@[expose] public section

namespace FourTranslations
open Filter Topology Set
noncomputable section

variable {a b c x d : ℂ} {s u : ℝ}

theorem continuous_turn (a b : ℂ) : Continuous (turn a b) := by
  classical
  unfold turn cross
  fun_prop

theorem closed_triangle (a b c : ℂ) : IsClosed (triangle a b c) :=
  (isClosed_le continuous_const (continuous_turn a b)).inter
    ((isClosed_le continuous_const (continuous_turn b c)).inter
      (isClosed_le continuous_const (continuous_turn c a)))

theorem open_core (a b c : ℂ) : IsOpen (core a b c) :=
  (isOpen_lt continuous_const (continuous_turn a b)).inter
    ((isOpen_lt continuous_const (continuous_turn b c)).inter
      (isOpen_lt continuous_const (continuous_turn c a)))

theorem core_subset (a b c : ℂ) : core a b c ⊆ triangle a b c :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem triangle_interior (v : x ∈ core a b c) : x ∈ interior (triangle a b c) :=
  interior_maximal (core_subset a b c) (open_core a b c) v

theorem closure_core (pos : 0 < turn a b c) : closure (core a b c) = triangle a b c := by
  classical
  apply Set.Subset.antisymm (closure_minimal (core_subset _ _ _) (closed_triangle _ _ _))
  intro x h
  let p (t : ℝ) := x + t • ((a - x) + (b - x) + (c - x))
  have lim : Tendsto p (𝓝[>] 0) (𝓝 x) := by
    have hp : Continuous p := by unfold p; fun_prop
    simpa [p] using hp.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply mem_closure_of_tendsto lim
  filter_upwards [eventually_pos, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 3)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))] with t ht le
  have formula (y z w : ℂ) :
      turn y z (x + t • ((y - x) + (z - x) + (w - x))) =
        (1 - 3 * t) * turn y z x + t * turn y z w := by
    simp only [turn, cross_def, Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have check (y z w : ℂ) (e : turn y z w = turn a b c) (g : 0 ≤ turn y z x) :
      0 < turn y z (x + t • ((y - x) + (z - x) + (w - x))) := by
    rw [formula, e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) g) (mul_pos ht pos)
  refine ⟨check _ _ _ rfl h.1, ?_, ?_⟩
  · simpa only [p, add_comm, add_left_comm, add_assoc] using check b c a (turn_cyc a b c).symm h.2.1
  simpa only [p, add_comm, add_left_comm, add_assoc] using check c a b (turn_cyc c a b) h.2.2

theorem first_ne (h : 0 < turn a b c) : a ≠ b := by
  classical
  intro e; simp [turn, e] at h

theorem next_ne (h : 0 < turn a b c) : b ≠ c :=
  first_ne ((turn_cyc a b c) ▸ h : 0 < turn b c a)

theorem last_ne (h : 0 < turn a b c) : c ≠ a :=
  first_ne ((turn_cyc c a b).symm ▸ h : 0 < turn c a b)

open Classical in
/-- The integer-valued indicator of a planar set. -/
def indicator (P : Set ℂ) (x : ℂ) : ℤ := if x ∈ P then 1 else 0

/-- The stable membership predicate of a perturbed probe in one triangle. -/
def triangleHit (a b c x d : ℂ) (s u : ℝ) :=
  leftOf a b x d s u ∧ leftOf b c x d s u ∧ leftOf c a x d s u

theorem triangle_stable (pos : 0 < turn a b c) (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (x : ℂ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (probe x d s u t ∈ triangle a b c ↔ triangleHit a b c x d s u) ∧
      (probe x d s u t ∈ core a b c ↔ triangleHit a b c x d s u) := by
  classical
  filter_upwards [side_stable hd hs hu (first_ne pos) x, side_stable hd hs hu (next_ne pos) x,
    side_stable hd hs hu (last_ne pos) x] with t e f g
  simp only [triangle, core, Set.mem_ofPred_eq, triangleHit, le_iff_lt_or_eq, Ne.symm e.1,
    Ne.symm f.1, Ne.symm g.1, or_false, e.2, f.2, g.2, and_self]

theorem triangle_count (pos : 0 < turn a b c) (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (x : ℂ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), let y := probe x d s u t
      indicator (triangle a b c) y = wind d y a b + wind d y b c + wind d y c a := by
  classical
  filter_upwards [triangle_stable pos hd hs hu x, clear_eventually hd hs hu (first_ne pos) x,
    clear_eventually hd hs hu (next_ne pos) x, clear_eventually hd hs hu (last_ne pos) x]
    with t e f g h
  simp only [indicator, wind_triangle pos.le f g h]
  exact ite_cond_congr (propext (e.1.trans e.2.symm))

/-- The perturbed probe lies in the set for all sufficiently small positive parameters. -/
def occupied (P : Set ℂ) (x d : ℂ) (s u : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), probe x d s u t ∈ P

open Classical in
/-- The integer indicator of stable probe membership. -/
def hit (P : Set ℂ) (x d : ℂ) (s u : ℝ) : ℤ := if occupied P x d s u then 1 else 0

theorem occupied_iff {P : Set ℂ} {p : Prop}
    (e : ∀ᶠ t in 𝓝[>] (0 : ℝ), probe x d s u t ∈ P ↔ p) :
    occupied P x d s u ↔ p := by
  classical
  constructor
  · intro a
    obtain ⟨_, f, g⟩ := (e.and a).exists
    exact f.mp g
  exact fun h => e.mono (fun _ f => f.mpr h)

/-- Boundary - free evaluation of an arbitrary union. -/
theorem region_stable (l : List Face) (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (x : ℂ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), let y := probe x d s u t
      (y ∈ region l ↔ ∃ f ∈ l, triangleHit f.a f.b f.c x d s u) ∧
      (y ∈ region l → y ∈ interior (region l)) := by
  have e := (eventually_all_finite (List.finite_toSet l)).mpr
    (fun f _ => triangle_stable f.pos hd hs hu x)
  filter_upwards [e] with t a
  refine ⟨exists_congr fun f => and_congr_right fun h => (a f h).1, ?_⟩
  rintro ⟨f, h, b⟩
  exact interior_mono (show f.closed ⊆ region l from fun _ v => ⟨f, h, v⟩)
    (triangle_interior ((a f h).2.mpr ((a f h).1.mp b)))

theorem Polygonal.stable {P : Set ℂ} (h : Polygonal P) (hd : d ≠ 0)
    (hs : s ≠ 0) (hu : u ≠ 0) (x : ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), let y := probe x d s u t
      (y ∈ P ↔ occupied P x d s u) ∧ (y ∈ P → y ∈ interior P) := by
  obtain ⟨l, _, rfl⟩ := h
  have e := region_stable l hd hs hu x
  have a := occupied_iff (e.mono fun _ k => k.1)
  simpa only [a] using e

end
end FourTranslations
