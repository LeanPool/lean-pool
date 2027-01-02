/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.ConeSection
public import LeanPool.Gichev.Extension.Fourteen

/-!
# Isolated common zeros of harmonic quintics
-/

@[expose] public section

open Filter Topology MvPolynomial
noncomputable section
namespace Conic

/-- Common zeros of two ternary forms on the unit sphere. -/
def zeroSet (f g : Form) : Set (Fin 3 → ℝ) :=
  {z | unit z ∧ eval z f = 0 ∧ eval z g = 0}
/-- Points of a set isolated from its other points by a neighborhood. -/
def isolated (S : Set (Fin 3 → ℝ)) := {v | v ∈ S ∧ ∀ᶠ u in 𝓝 v, u ∈ S → u = v}

theorem onCone {a b : ℝ} {w : Fin 3 → ℝ} (h : unit w) (hc : cone a b w = 0) :
    w ∈ zeroSet (U a b) (V a b) := by
  unfold cone at hc
  exact ⟨h, by rw [U, F_eval, hc, mul_zero, zero_mul], by rw [V, F_eval, hc, mul_zero, zero_mul]⟩

/-- Move from v to a different triple of squares on the same ellipse, lifting
    each coordinate with its initial sign. This works even at the axes. -/
theorem not_isolated_on_cone {a b : ℝ} (ha : 1 < a) (hb : b < 0)
    {v : Fin 3 → ℝ} (hu : unit v) (hw : cone a b v = 0) :
    v ∉ isolated (zeroSet (U a b) (V a b)) := by
  rintro ⟨_, hi⟩
  obtain ⟨q, hq, hwq, hne⟩ := move_square ha hb (v 0)
  let d (t : ℝ) (i : Fin 3) := (1 - t) * (v i) ^ 2 + t * (q i) ^ 2
  let w (t : ℝ) (i : Fin 3) := if v i < 0 then -√(d t i) else √(d t i)
  have hc : Continuous w := by
    refine continuous_pi fun i => ?_
    have hd : Continuous (fun t => d t i) := by unfold d; fun_prop
    exact Continuous.if_const _ (hd.sqrt.neg) hd.sqrt
  have hw0 : w 0 = v := by
    funext i
    simp only [sub_zero, one_mul, zero_mul, add_zero, Real.sqrt_sq_eq_abs, w, d]
    split
    · rw [abs_of_neg (by assumption), neg_neg]
    · rw [abs_of_nonneg (by linarith)]
  have htend : Tendsto w (𝓝[>] 0) (𝓝 v) := by
    have hh := hc.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)
    rw [ContinuousWithinAt, hw0] at hh
    exact hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, he, ht, h1⟩ := ((htend.eventually hi).and (hpos.and hlt)).exists
  have hs (i : Fin 3) : w t i ^ 2 = (1 - t) * (v i) ^ 2 + t * (q i) ^ 2 := by
    have hp : 0 ≤ d t i := add_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg _))
      (mul_nonneg ht.le (sq_nonneg _))
    unfold w
    split <;> simpa only [neg_sq] using Real.sq_sqrt hp
  have hm : w t ∈ zeroSet (U a b) (V a b) := by
    apply onCone
    · unfold unit at hu hq ⊢
      rw [hs, hs, hs]
      linear_combination (1 - t) * hu + t * hq
    · unfold cone at hw hwq ⊢
      rw [hs, hs, hs]
      linear_combination (1 - t) * hw + t * hwq
  have hx := hs 0
  rw [he hm] at hx
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp (show t * (q 0 ^ 2 - v 0 ^ 2) = 0 by
    linear_combination -hx)).resolve_left ht.ne'))

theorem Plus.isolated_eq {a b : ℝ} (p : Plus a b) :
    isolated (zeroSet (U a b) (V a b)) = offCone a b := by
  ext v
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, fun e => not_isolated_on_cone p.ha p.hb h.1.1 e h⟩
  · intro h
    refine ⟨⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    have hf := Set.finite_of_ncard_ne_zero (show (offCone a b).ncard ≠ 0 by rw [p.fourteen]; decide)
    have hc : Continuous (cone a b) := by unfold cone; fun_prop
    have he : ∀ᶠ u in 𝓝 v, cone a b u ≠ 0 :=
      (isOpen_ne_fun hc continuous_const).mem_nhds h.2.2.2
    have hs : ∀ᶠ u in 𝓝 v, u ∉ offCone a b \ {v} :=
      (hf.sdiff (t := {v})).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [he, hs] with u hu hn hm
    by_contra hne
    exact hn ⟨⟨hm.1, hm.2.1, hm.2.2, hu⟩, hne⟩

theorem quintic_isolated :
    ∃ f g : Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f, g] ∧ (isolated (zeroSet f g)).ncard = 14 ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z ∈ zeroSet f g, ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 := by
  obtain ⟨a, b, p⟩ := plus_exists
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := p.pair
  refine ⟨_, _, h₁, h₂, h₃, h₄, h₅, by rw [p.isolated_eq, p.fourteen], ?_⟩
  intro P hp
  obtain ⟨z, hu, hc, h⟩ := avoid_planes p.ha p.hb P hp
  exact ⟨z, onCone hu hc, h⟩

end Conic
end
