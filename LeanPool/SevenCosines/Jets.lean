/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Reduce

/-! # Second Frobenius differences for local ring elements -/

@[expose] public section

namespace Sept
noncomputable section
variable {K E : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}

/-- The Frobenius difference operator (x squared minus its automorphic image) divided by two. -/
def delta (σ : K ≃ₐ[ℚ] K) (x : K) := (x ^ 2 - σ x) / 2

theorem delta_add (σ : K ≃ₐ[ℚ] K) (x y : K) :
    delta σ (x + y) = delta σ x + delta σ y + x * y := by
  simp only [delta, map_add]; ring
theorem delta_mul (σ : K ≃ₐ[ℚ] K) (x y : K) :
    delta σ (x * y) = delta σ x * y ^ 2 + x ^ 2 * delta σ y - 2 * (delta σ x * delta σ y) := by
  simp only [delta, map_mul]; ring
theorem delta_neg (σ : K ≃ₐ[ℚ] K) (x : K) :
    delta σ (-x) = x ^ 2 - delta σ x := by
  simp only [delta, map_neg]; ring
theorem delta_sq (σ : K ≃ₐ[ℚ] K) (x : K) :
    delta σ (x ^ 2) = 2 * (delta σ x * (x ^ 2 - delta σ x)) := by
  simp only [delta, map_pow]; ring
theorem delta_inv (σ : K ≃ₐ[ℚ] K) {x : K} (hx : x ≠ 0) :
    delta σ (x⁻¹) = -(delta σ x) * (x⁻¹) ^ 2 * (σ x)⁻¹ := by
  have H := (map_ne_zero_iff σ σ.injective).mpr hx
  simp only [delta, map_inv₀]; field_simp; ring

/-- The residue data of a coordinate and its first two Frobenius differences. -/
structure Jet (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (x : K) (u v w : E) : Prop where
  val : atTwo f x u
  first : atTwo f (delta σ x) v
  second : atTwo f (delta σ (delta σ x)) w

variable {x y : K} {u v w a b c : E}

omit [CharZero K] in
theorem atTwo.two (f : Ints K →+* E) : atTwo f 2 0 := by
  have h : (1 : E) + 1 = 0 := by grind
  simpa only [one_add_one_eq_two, h] using (atTwo.one f).add (atTwo.one f)

theorem atTwo.dmul (hx : atTwo f x u) (dx : atTwo f (delta σ x) v)
    (hy : atTwo f y a) (dy : atTwo f (delta σ y) b) :
    atTwo f (delta σ (x * y)) (v * a ^ 2 + u ^ 2 * b) := by
  rw [delta_mul]
  simpa using ((dx.mul (hy.pow 2)).add ((hx.pow 2).mul dy)).sub
    ((atTwo.two f).mul (dx.mul dy))

theorem atTwo.dsq (hx : atTwo f x u) (dx : atTwo f (delta σ x) v) :
    atTwo f (delta σ (x ^ 2)) 0 := by
  rw [delta_sq]
  simpa using (atTwo.two f).mul (dx.mul ((hx.pow 2).sub dx))

theorem Jet.add (h : Jet f σ x u v w) (g : Jet f σ y a b c) :
    Jet f σ (x + y) (u + a) (v + b + u * a)
      (w + c + v * b + (v * a ^ 2 + u ^ 2 * b) + (v + b) * (u * a)) := by
  refine ⟨h.val.add g.val, ?_, ?_⟩
  · rw [delta_add]
    exact (h.first.add g.first).add (h.val.mul g.val)
  · rw [delta_add, delta_add, delta_add]
    exact (((h.second.add g.second).add (h.first.mul g.first)).add
      (h.val.dmul h.first g.val g.first)).add ((h.first.add g.first).mul (h.val.mul g.val))

theorem Jet.neg (h : Jet f σ x u v w) :
    Jet f σ (-x) u (v + u ^ 2) (w + v ^ 2 + u ^ 2 * v) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show -u = u by grind] using h.val.neg
  · rw [delta_neg]
    simpa only [show u ^ 2 - v = v + u ^ 2 by grind] using (h.val.pow 2).sub h.first
  · rw [delta_neg, sub_eq_add_neg, delta_add, delta_neg]
    have H := ((h.val.dsq h.first).add ((h.first.pow 2).sub h.second)).add
      ((h.val.pow 2).mul h.first.neg)
    rwa [show (0 : E) + (v ^ 2 - w) + u ^ 2 * (-v) = w + v ^ 2 + u ^ 2 * v by grind] at H

theorem Jet.mul (h : Jet f σ x u v w) (g : Jet f σ y a b c) :
    Jet f σ (x * y) (u * a) (v * a ^ 2 + u ^ 2 * b)
      (w * a ^ 4 + u ^ 4 * c + (v * b) ^ 2 + v * a ^ 2 * (u ^ 2 * b)) := by
  refine ⟨h.val.mul g.val, h.val.dmul h.first g.val g.first, ?_⟩
  have h1 := h.first.dmul h.second (g.val.pow 2) (g.val.dsq g.first)
  have h2 := (h.val.pow 2).dmul (h.val.dsq h.first) g.first g.second
  have h3 : atTwo f (delta σ (2 : K)) 1 := by
    have H : delta σ (2 : K) = 1 := by norm_num [delta, map_ofNat]
    rw [H]; exact atTwo.one f
  have h4 := (atTwo.two f).dmul h3 (h.first.mul g.first)
    (h.first.dmul h.second g.first g.second)
  have h5 := (atTwo.two f).mul (h.first.mul g.first)
  rw [delta_mul, sub_eq_add_neg, delta_add, delta_neg, delta_add]
  have F := ((((h1.add h2).add ((h.first.mul (g.val.pow 2)).mul ((h.val.pow 2).mul g.first))).add
    ((h5.pow 2).sub h4))).add (((h.first.mul (g.val.pow 2)).add
    ((h.val.pow 2).mul g.first)).mul h5.neg)
  convert F using 1
  grind only

omit [CharP E 2] in
theorem Jet.one (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) : Jet f σ 1 1 0 0 := by
  refine ⟨atTwo.one _, ?_, ?_⟩ <;> simpa [delta] using atTwo.zero f

omit [CharP E 2] in
theorem Jet.base_root (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K)
    (h : atTwo f x u) (hs : σ x = x ^ 2) : Jet f σ x u 0 0 := by
  refine ⟨h, ?_, ?_⟩ <;> simpa [delta, hs] using atTwo.zero f

end
end Sept
