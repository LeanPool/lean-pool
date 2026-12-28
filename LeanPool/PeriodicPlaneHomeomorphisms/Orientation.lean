/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Int.Units
public import LeanPool.PeriodicPlaneHomeomorphisms.WindingNumber

/-!
# The degree of a homeomorphism of the plane

A homeomorphism `g` of `ℂ` tends to infinity at infinity, and has there a winding number, which is
`1` or `-1`. It is the *degree* of `g`; the homeomorphism preserves the orientation if it is `1`,
and reverses it if it is `-1`. No differentiability is needed.

* `degree`: the degree, as a homomorphism from the group of homeomorphisms of `ℂ` to `{1, -1}`.
* `degree_eq_iff`: the degree of `g` is `n` if and only if `g(w) = wⁿ exp(l(w))` near infinity,
  with `l` continuous.
* `exists_zpow_mul_exp`: for each `a`, the degree is also the winding number of `g(w) - g(a)` when
  `w` turns around `a`, and `g(w) - g(a) = (w - a)ⁿ exp(l(w))` with `l` continuous on `ℂ ∖ {a}`.
* `degree_conj`: the complex conjugation has degree `-1`.
-/

@[expose] public noncomputable section

namespace LeanPool.PeriodicPlaneHomeomorphisms

open Complex Set Filter Topology
open scoped Real ComplexConjugate

variable {a : ℂ} {f : ℂ → ℂ} {n : ℤ}

/-! ### Winding numbers at infinity -/

theorem hasWindingNumber_sub (a b : ℂ) : HasWindingNumber (cocompact ℂ) a (fun w => w - b) 1 := by
  simpa using hasWindingNumber_prod (a := a) (fun _ => 1) {b}

/-- The winding number at infinity does not depend on the centre of the circles. -/
theorem HasWindingNumber.change_centre (h : HasWindingNumber (cocompact ℂ) a f n) (b : ℂ) :
    HasWindingNumber (cocompact ℂ) b f n := by
  obtain ⟨l, hl⟩ := h
  have h1 := ((hasWindingNumber_sub b a).zpow n).mul (isCircularFilter_cocompact b)
    (hasWindingNumber_exp (hl.mono fun w hw => hw.1))
  rw [one_mul, add_zero] at h1
  exact h1.congr (hl.mono fun w hw => hw.2.symm)

/-- A constant does not change the winding number at infinity of a map which tends to infinity. -/
theorem HasWindingNumber.sub_const (h : HasWindingNumber (cocompact ℂ) a f n)
    (hf : Tendsto f (cocompact ℂ) (cocompact ℂ)) (hc : ∀ᶠ w in cocompact ℂ, ContinuousAt f w)
    (c : ℂ) : HasWindingNumber (cocompact ℂ) a (fun w => f w - c) n := by
  have h1 := HasWindingNumber.comp (f := fun w => w - c) (hasWindingNumber_sub 0 c) (g := f)
    (n := n) (by simpa using h) hf hc
  rwa [mul_one] at h1

/-! ### The degree -/

theorem tendsto_cocompact (g : ℂ ≃ₜ ℂ) : Tendsto g (cocompact ℂ) (cocompact ℂ) :=
  g.isClosedEmbedding.tendsto_cocompact

theorem coe_pow (g : ℂ ≃ₜ ℂ) (k : ℕ) : ⇑(g ^ k) = g^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Function.iterate_succ, ← ih]; rfl

/-- A homeomorphism of `ℂ` has a winding number at infinity. -/
theorem exists_hasWindingNumber (g : ℂ ≃ₜ ℂ) : ∃ n, HasWindingNumber (cocompact ℂ) 0 g n := by
  obtain ⟨m, l, hl, hl'⟩ := exists_zpow_mul_exp_compl (f := fun w => g w - g 0) 0 (by fun_prop)
    fun w hw => sub_ne_zero.2 (g.injective.ne hw)
  have h1 : HasWindingNumber (cocompact ℂ) 0 (fun w => g w - g 0) m :=
    ⟨l, (isCircularFilter_cocompact 0).ne.mono fun w hw =>
      ⟨hl.continuousAt (isOpen_ne.mem_nhds hw), hl' w hw⟩⟩
  have h2 := h1.sub_const (((Homeomorph.subRight (g 0)).isClosedEmbedding.tendsto_cocompact).comp
    (tendsto_cocompact g)) (.of_forall fun _ => by fun_prop) (-g 0)
  exact ⟨m, by simpa using h2⟩

/-- The winding number at infinity, as a homomorphism to the multiplicative monoid `ℤ`. -/
def intDegree : (ℂ ≃ₜ ℂ) →* ℤ where
  toFun g := (exists_hasWindingNumber g).choose
  map_one' := (exists_hasWindingNumber 1).choose_spec.unique (isCircularFilter_cocompact 0)
    (hasWindingNumber_id.congr (.of_forall fun w => sub_zero w))
  map_mul' g k := by
    have h1 := (exists_hasWindingNumber g).choose_spec.comp (a := 0) (g := k)
      (by simpa using (exists_hasWindingNumber k).choose_spec) (tendsto_cocompact k)
      (.of_forall fun _ => k.continuous.continuousAt)
    rw [mul_comm] at h1
    exact (exists_hasWindingNumber (g * k)).choose_spec.unique (isCircularFilter_cocompact 0) h1

/-- The degree of a homeomorphism of `ℂ`: the number, `1` or `-1`, of turns of `g(w)` around `0`
when `w` turns once around `0` on a large circle. The homeomorphism preserves the orientation if
the degree is `1`, and reverses it if the degree is `-1`. -/
def degree : (ℂ ≃ₜ ℂ) →* ℤˣ := intDegree.toHomUnits

variable (g : ℂ ≃ₜ ℂ)

theorem hasWindingNumber_degree : HasWindingNumber (cocompact ℂ) 0 g (degree g : ℤ) :=
  (exists_hasWindingNumber g).choose_spec

variable {g} in
/-- The degree is characterised by the winding number at infinity. -/
theorem degree_eq_iff {u : ℤˣ} : degree g = u ↔ HasWindingNumber (cocompact ℂ) 0 g (u : ℤ) :=
  ⟨fun h => h ▸ hasWindingNumber_degree g, fun h => Units.ext
    ((hasWindingNumber_degree g).unique (isCircularFilter_cocompact 0) h)⟩

/-- The degree of a homeomorphism `g` is also the winding number of `g(w) - g(a)` around each
point `a`, with a logarithm which is continuous on the plane without `a`. -/
theorem exists_zpow_mul_exp (a : ℂ) : ∃ l : ℂ → ℂ, ContinuousOn l {a}ᶜ ∧
    ∀ w ≠ a, g w - g a = (w - a) ^ (degree g : ℤ) * exp (l w) := by
  obtain ⟨m, l, hl, hl'⟩ := exists_zpow_mul_exp_compl (f := fun w => g w - g a) a (by fun_prop)
    fun w hw => sub_ne_zero.2 (g.injective.ne hw)
  have h1 : HasWindingNumber (cocompact ℂ) a (fun w => g w - g a) m :=
    ⟨l, (isCircularFilter_cocompact a).ne.mono fun w hw =>
      ⟨hl.continuousAt (isOpen_ne.mem_nhds hw), hl' w hw⟩⟩
  have h2 := ((hasWindingNumber_degree g).change_centre a).sub_const (tendsto_cocompact g)
    (.of_forall fun _ => g.continuous.continuousAt) (g a)
  rw [h1.unique (isCircularFilter_cocompact a) h2] at hl'
  exact ⟨l, hl, hl'⟩

/-- The degree of a homeomorphism `g` is the winding number of `g(w) - g(a)` on the small circles
with centre `a`. -/
theorem hasWindingNumber_nhdsNE_degree (a : ℂ) :
    HasWindingNumber (𝓝[≠] a) a (fun w => g w - g a) (degree g : ℤ) := by
  obtain ⟨l, hl, hl'⟩ := exists_zpow_mul_exp g a
  exact ⟨l, (isCircularFilter_nhdsNE a).ne.mono fun w hw =>
    ⟨hl.continuousAt (isOpen_ne.mem_nhds hw), hl' w hw⟩⟩

variable {g} in
/-- If `g` preserves the orientation, `g(w) - g(a) = (w - a) exp(l(w))` with `l` continuous on the
plane without `a`. -/
theorem exists_mul_exp (h : degree g = 1) (a : ℂ) :
    ∃ l : ℂ → ℂ, ContinuousOn l {a}ᶜ ∧ ∀ w ≠ a, g w - g a = (w - a) * exp (l w) := by
  simpa [h] using exists_zpow_mul_exp g a

variable {g} in
/-- If `g` preserves the orientation, composition with `g` transports the winding numbers at
`g(a)` to `a`. -/
theorem HasWindingNumber.comp_homeomorph (h : degree g = 1)
    (hf : HasWindingNumber (𝓝[≠] (g a)) (g a) f n) :
    HasWindingNumber (𝓝[≠] a) a (fun w => f (g w)) n := by
  have h1 := hf.comp (hasWindingNumber_nhdsNE_degree g a) (by
    refine tendsto_nhdsWithin_iff.2 ⟨g.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    exact (isCircularFilter_nhdsNE a).ne.mono fun w hw => g.injective.ne hw)
    (.of_forall fun _ => g.continuous.continuousAt)
  rwa [h, Units.val_one, one_mul] at h1

/-- The complex conjugation reverses the orientation. -/
theorem degree_conj : degree conjCLE.toHomeomorph = -1 := by
  refine degree_eq_iff.2 ⟨fun w => 2 * (Real.log ‖w‖ : ℝ), ?_⟩
  filter_upwards [(isCircularFilter_cocompact 0).ne] with w hw
  refine ⟨continuousAt_const.mul (continuous_ofReal.continuousAt.comp
    (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hw))), ?_⟩
  have h1 : exp (2 * (Real.log ‖w‖ : ℝ)) = conj w * w := by
    rw [two_mul, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 hw), conj_mul']
    ring
  rw [h1, sub_zero]
  change conj w = w ^ (-1 : ℤ) * (conj w * w)
  rw [zpow_neg_one]
  field_simp

end LeanPool.PeriodicPlaneHomeomorphisms
