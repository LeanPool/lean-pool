/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.PlaneSection

/-!
# Reduction by a linear form and the socle degree
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

/-- Reduction modulo the linear form cutting out the new line at infinity. -/
def cut (a b : ℝ) : Form →ₐ[ℝ] Form :=
  aeval ![X 0, X 1, -(C a * X 0) - C b * X 1]

@[simp] theorem cut_h : cut a b (Plane a b) = 0 := by
  simp [cut, Plane]
  ring

theorem cut_diff (a b : ℝ) (p : Form) : ∃ d : Form, p = cut a b p + Plane a b * d := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [cut]⟩
  | add p q u v =>
    obtain ⟨c, hc⟩ := u
    obtain ⟨d, hd⟩ := v
    exact ⟨c + d, by rw [map_add]; linear_combination hc + hd⟩
  | mul_X p i u =>
    obtain ⟨c, hc⟩ := u
    have hi : ∃ d, X i = cut a b (X i) + Plane a b * d := by
      fin_cases i
      · exact ⟨0, by simp [cut]⟩
      · exact ⟨0, by simp [cut]⟩
      · exact ⟨1, by simp [cut, Plane]⟩
    obtain ⟨d, hd⟩ := hi
    refine ⟨c * X i + cut a b p * d, ?_⟩
    rw [map_mul]
    linear_combination (X i) * hc + (cut a b p) * hd

/-- The class of `p` modulo `(f, g)` is divisible by the linear form `h`. -/
def Lost (f g h p : Form) := ∃ z, p - h * z ∈ relations f g

theorem lost_iff : Lost f g h p ↔ ∃ u v w, u * f + v * g + w * h = p := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, v, hu⟩ := Ideal.mem_span_pair.mp hz
    exact ⟨u, v, z, by linear_combination hu⟩
  · rintro ⟨u, v, w, he⟩
    exact ⟨w, Ideal.mem_span_pair.mpr ⟨u, v, by linear_combination he⟩⟩

theorem lost_cut : Lost f g (Plane a b) p ↔
    cut a b p ∈ relations (cut a b f) (cut a b g) := by
  rw [lost_iff, relations, Ideal.mem_span_pair]
  constructor
  · rintro ⟨u, v, w, he⟩
    exact ⟨cut a b u, cut a b v,
      by simpa only [map_add, map_mul, cut_h, mul_zero, add_zero] using congrArg (cut a b) he⟩
  · rintro ⟨u, v, he⟩
    obtain ⟨s, hs⟩ := cut_diff a b f
    obtain ⟨t, ht⟩ := cut_diff a b g
    obtain ⟨r, hr⟩ := cut_diff a b p
    exact ⟨u, v, r - u * s - v * t, by linear_combination u * hs + v * ht + he - hr⟩

theorem lost_slices (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hh : h.IsHomogeneous 1) (hp : p.IsHomogeneous k) (hl : Lost f g h p) :
    ∃ (u v : Slice.low n k) (w : Slice.low 1 k), u.val * f + v.val * g + w.val * h = p := by
  obtain ⟨u, v, w, he⟩ := lost_iff.mp hl
  obtain ⟨u', hu⟩ := slice_multiple k hf u
  obtain ⟨v', hv⟩ := slice_multiple k hg v
  obtain ⟨w', hw⟩ := slice_multiple k hh w
  refine ⟨u', v', w', ?_⟩
  rw [← hu, ← hv, ← hw, ← map_add, ← map_add, he, homogeneousComponent_of_mem hp, ite_eq_left rfl]

private theorem vanish (_hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hfg : IsRelPrime f g) (_g0 : g ≠ 0) (hr : Regular f g (Plane a b))
    (hk : k < n) {A B C : Form} (ha : A.IsHomogeneous k)
    (he : A * f + B * g = Plane a b * C) : cut a b A = 0 := by
  have hc := hr C (Ideal.mem_span_pair.mpr ⟨A, B, he⟩)
  obtain ⟨u, v, h⟩ := Ideal.mem_span_pair.mp hc
  obtain ⟨w, hw⟩ := hfg.symm.dvd_of_dvd_mul_right
    (show g ∣ (A - u * Plane a b) * f from
      ⟨v * Plane a b - B, by linear_combination he - (Plane a b) * h⟩)
  have he' : w * g + u * Plane a b = A := by linear_combination -hw
  obtain ⟨s, hs⟩ := slice_multiple k hg w
  obtain ⟨t, ht⟩ := slice_multiple k (plane_degree a b) u
  have hs0 : s.val = 0 := (Slice.low_degree s.property).resolve_left (fun h => hk.not_ge h.1)
  have hA := congrArg (homogeneousComponent k) he'
  rw [map_add, hs, ht, hs0, zero_mul, zero_add,
    homogeneousComponent_of_mem ha, ite_eq_left rfl] at hA
  rw [← hA, map_mul, cut_h, mul_zero]

/-- In the binary section the socle has no part below degree 2n−2. -/
theorem step (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) (f0 : f ≠ 0) (g0 : g ≠ 0)
    (hfg : IsRelPrime f g) (hr : Regular f g (Plane a b)) (hk : k < n - 1 + (n - 1))
    (hp : p.IsHomogeneous k) (hx : Lost f g (Plane a b) (p * X 0))
    (hy : Lost f g (Plane a b) (p * X 1)) : Lost f g (Plane a b) p := by
  obtain ⟨A, B, T, hx⟩ := lost_slices hf hg (plane_degree _ _) (hp.mul (isHomogeneous_X _ _)) hx
  obtain ⟨D, E, U, hy⟩ := lost_slices hf hg (plane_degree _ _) (hp.mul (isHomogeneous_X _ _)) hy
  let j := k + 1 - n
  have hdeg (u : Slice.low n (k + 1)) : u.val.IsHomogeneous j := by
    rcases Slice.low_degree u.property with ⟨_, h⟩ | he
    · exact h
    · rw [he]; exact isHomogeneous_zero _ _ _
  have small : j + 1 < n := by unfold j;omega
  have cross : (X 1 * A.val - X 0 * D.val) * f + (X 1 * B.val - X 0 * E.val) * g =
      Plane a b * (X 0 * U.val - X 1 * T.val) := by
    linear_combination (X 1) * hx - (X 0) * hy
  have hd (u v : Slice.low n (k + 1)) :
      (X 1 * u.val - X 0 * v.val).IsHomogeneous (j + 1) := by
    rw [add_comm j 1]
    exact ((isHomogeneous_X _ _).mul (hdeg u)).sub ((isHomogeneous_X _ _).mul (hdeg v))
  have ha := vanish hf hg hfg g0 hr small (hd A D) cross
  have hr' : Regular g f (Plane a b) := by simpa [Regular, relations, Set.pair_comm g f] using hr
  have hb := vanish hg hf hfg.symm f0 hr' small (hd B E) ((add_comm _ _).trans cross)
  have cv {r s : Form} (he : cut a b (X 1 * r - X 0 * s) = 0) : X 0 ∣ cut a b r := by
    apply xdiv (c := cut a b s)
    simpa [cut, sub_eq_zero] using he
  obtain ⟨u, hu⟩ := cv ha
  obtain ⟨v, hv⟩ := cv hb
  apply lost_cut.mpr
  refine Ideal.mem_span_pair.mpr ⟨u, v, ?_⟩
  apply mul_left_cancel₀ (X_ne_zero (0 : Fin 3))
  have h0 := congrArg (cut a b) hx
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, cut_h, mul_zero, add_zero,
    show cut a b (X 0) = X 0 by simp [cut], hu, hv] at h0
  linear_combination h0

end ForgetDB.Harmonics.Signed.Gichev.ELK
