/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.BlockSizes

/-!
# Interpolation by additive symmetries

A common kernel can realize three prescribed values unless the points and their images satisfy a
particular relation between their sums.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G]

variable (two : ∀ x : G, x + x = 0)
include two

lemma period_pair {H : AddSubgroup G} {f : G → Bool}
    (per : ∀ d ∈ H, ∀ r, f (r + d) = f r) {x y : G} (h : x + y ∈ H) :
    f y = f x := by
  have e := per _ h x
  rwa [← add_assoc, two, zero_add] at e

/-- Move an unselected point by the anchor before choosing the interpolating kernel. -/
def adjust (f : G → Bool) (x t : G) : G := if f t then t else t + x

lemma avoids {H : AddSubgroup G} {f : G → Bool}
    (per : ∀ d ∈ H, ∀ r, f (r + d) = f r) (zero : f 0 = false)
    {x : G} (hx : f x = true) (t : G) : adjust f x t ∉ H := by
  unfold adjust
  split
  · next e =>
    intro h
    have w := per _ h 0
    simp [zero, e] at w
  · next e =>
    intro h
    exact e ((period_pair two per h).symm.trans hx)

lemma adjust_sum {H : AddSubgroup G} {f : G → Bool}
    (per : ∀ d ∈ H, ∀ r, f (r + d) = f r) {x y z : G}
    (eq : f y = f z → x + y + z ∉ H) : x + adjust f x y + adjust f x z ∉ H := by
  unfold adjust
  by_cases e : f y = f z
  · rw [e]
    cases f z <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · intro h
      rw [← add_assoc x y x, add_right_comm x y x, two, zero_add, ← add_assoc, add_comm _ x,
          ← add_assoc] at h
      exact eq e h
    · exact eq e
  · intro h
    have mix : y + z ∈ H := by
      cases a : f y <;> cases b : f z
      · exact (e (a.trans b.symm)).elim
      · simp only [a, b, Bool.false_eq_true, ↓reduceIte] at h
        rwa [← add_assoc, add_right_comm x y x, two, zero_add] at h
      · simp only [a, b, Bool.false_eq_true, ↓reduceIte] at h
        rwa [← add_assoc, add_right_comm _ z x, add_right_comm x y x, two, zero_add] at h
      · exact (e (a.trans b.symm)).elim
    exact e (period_pair two per mix).symm

omit two in
lemma chosen_values (u x : G) (f : G → Bool) {K : AddSubgroup G}
    (cover : ∀ y, y ∈ K ∨ y + x ∈ K) {t : G} (no : adjust f x t ∉ K) :
    flip u (outside K) t = flip u f t := by
  by_cases h : f t = true
  · have n : t ∉ K := by simpa [adjust, h] using no
    simp [flip, outside, n, h]
  · have n : t + x ∉ K := by simpa [adjust, h] using no
    simp [flip, outside, (cover t).resolve_right n, h]

lemma match_left (finiteG : Fintype G) (A : G → C) (u : G) (f : G → Bool)
    (per : ∀ d ∈ spanAt A u, ∀ r, f (r + d) = f r) (zero : f 0 = false)
    {x y z : G} (hx : f x = true) (eq : f y = f z → x + y + z ∉ spanAt A u) :
    fits A (flip u f) x y z := by
  have nx : x ∉ spanAt A u := by simpa [adjust, hx] using avoids two per zero hx x
  obtain ⟨K, inc, cover, ax, ay, az⟩ :=
    choose_kernel two finiteG _ nx (avoids two per zero hx y) (avoids two per zero hx z)
      (adjust_sum two per eq)
  refine ⟨_, keep_colors two A u inc, add_outside two K cover u, ?_,
    chosen_values u x f cover ay, chosen_values u x f cover az⟩
  simp [flip, outside, ax, hx]

lemma bad_left (finiteG : Fintype G) (A : G → C) (u : G) (f : G → Bool)
    (per : ∀ d ∈ spanAt A u, ∀ r, f (r + d) = f r) (zero : f 0 = false)
    {x y z : G} (hx : f x = true) (bad : ¬fits A (flip u f) x y z) :
    x + y + z ∈ spanAt A u ∧ flip u f x + flip u f y + flip u f z = x + y + z + u := by
  have same : f y = f z := by
    by_contra e
    exact bad (match_left two finiteG A u f per zero hx (fun h => (e h).elim))
  have sum : x + y + z ∈ spanAt A u := by
    by_contra h
    exact bad (match_left two finiteG A u f per zero hx (fun _ => h))
  refine ⟨sum, ?_⟩
  simp only [flip, hx, same, ↓reduceIte]
  cases f z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [add_right_comm x u y, add_right_comm _ u z]
  · rw [add_add_add_comm x u y u, two, add_zero, ← add_assoc]

lemma bad_triple (finiteG : Fintype G) (A : G → C) (u : G) (f : G → Bool)
    (per : ∀ d ∈ spanAt A u, ∀ r, f (r + d) = f r) (zero : f 0 = false)
    {x y z : G} (bad : ¬fits A (flip u f) x y z) :
    x + y + z ∈ spanAt A u ∧ flip u f x + flip u f y + flip u f z = x + y + z + u := by
  by_cases hx : f x = true
  · exact bad_left two finiteG A u f per zero hx bad
  by_cases hy : f y = true
  · have b : ¬fits A (flip u f) y x z := by
      rintro ⟨L, h, a, r, s, t⟩
      exact bad ⟨L, h, a, s, r, t⟩
    simpa only [add_comm y x, add_comm (flip u f y) (flip u f x)] using
      bad_left two finiteG A u f per zero hy b
  by_cases hz : f z = true
  · have b : ¬fits A (flip u f) z y x := by
      rintro ⟨L, h, a, r, s, t⟩
      exact bad ⟨L, h, a, t, s, r⟩
    have rev (a b c : G) : a + b + c = c + b + a := by rw [add_comm _ c, add_comm a b, add_assoc]
    have q := bad_left two finiteG A u f per zero hz b
    rwa [rev z y x, rev (flip u f z) (flip u f y) (flip u f x)] at q
  refine (bad ⟨id, ⟨Function.bijective_id, fun _ _ => rfl⟩, fun _ _ => rfl, ?_⟩).elim
  simp [flip, hx, hy, hz]

end
end DiscreteTheory.Motion
