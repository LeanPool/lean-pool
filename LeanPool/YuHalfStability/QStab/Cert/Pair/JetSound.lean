/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.Jet
public import LeanPool.YuHalfStability.QStab.Cert.Pair.BallSound
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# C-B1 arithmetic core: real semantics of the jets (soundness)

`Box`, `Box.mem`, `J.d`, the box enclosure `JEnc X g j` of a function `g : (Fin 3 → ℝ) → ℝ` by a jet
`j`, and the
pointwise real arithmetic `funArith` on such functions (design `tasks/L3_CB1_DESIGN.md`, with the
approved
derivative-flag invariant: `JEnc` states, outside the validity gate, that the derivative balls of
`j` are flagged).

* `jetArith_rel X hX : ArithRel funArith jetArith (JEnc X)`: every jet operation of `Jet.lean`
(variant N,
  including the zero-jet shortcuts `addKa`/`addKb`/`mulZ`) preserves the enclosure of values and of
  the scaled
  partial derivatives `X.h k · ∂ₖ g(p)` along each coordinate line `t ↦ g (Function.update p k t)`
  (chain rule: `HasDerivAt.fun_add/fun_neg/fun_mul/fun_inv/sqrt`), from the raw ball lemmas of
  `BallSound.lean`;
* `funArith_eval p : ArithRel funArith realArith (fun g x => g p = x)`.

This file contains no `sorry`.
-/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## Boxes, jets, encodings -/

/-- A box: centre `c` and half-widths `h`. -/
structure Box where
  /-- centre -/
  c : Fin 3 → ℝ
  /-- half-widths -/
  h : Fin 3 → ℝ

/-- `p` lies in the box. -/
def Box.mem (X : Box) (p : Fin 3 → ℝ) : Prop := ∀ k, |p k - X.c k| ≤ X.h k

/-- The three derivative balls of a jet. -/
def J.d (a : J) : Fin 3 → B := ![a.d0, a.d1, a.d2]

/-- The jet `j` encloses the function `g` on the box `X`: the derivative flags are set, and, if `j`
is valid,
for every `p ∈ X` the value ball contains `g p` and the `k`-th derivative ball contains `X.h k · ∂ₖ
g(p)`. -/
def JEnc (X : Box) (g : (Fin 3 → ℝ) → ℝ) (j : J) : Prop :=
  (j.d0.ok = true ∧ j.d1.ok = true ∧ j.d2.ok = true) ∧
    (j.ok = true → ∀ p, X.mem p →
      Bmem j.v (g p) ∧
        ∀ k : Fin 3, ∃ g' : ℝ, HasDerivAt (fun t => g (Function.update p k t)) g' (p k) ∧
          Bmem (j.d k) (X.h k * g'))

/-- Pointwise real arithmetic on functions of the three coordinates. -/
noncomputable def funArith : Arith ((Fin 3 → ℝ) → ℝ) where
  ofRat n d := fun _ => realArith.ofRat n d
  add f g := fun p => realArith.add (f p) (g p)
  neg f := fun p => realArith.neg (f p)
  mul f g := fun p => realArith.mul (f p) (g p)
  inv f := fun p => realArith.inv (f p)
  sqrt f := fun p => realArith.sqrt (f p)
  sq f := fun p => realArith.sq (f p)

/-! ## Evaluation -/

theorem funArith_eval (p : Fin 3 → ℝ) : ArithRel funArith realArith (fun g x => g p = x) where
  ofRat _ _ := rfl
  add ha hb := by rw [← ha, ← hb]; rfl
  neg ha := by rw [← ha]; rfl
  mul ha hb := by rw [← ha, ← hb]; rfl
  inv ha := by rw [← ha]; rfl
  sqrt ha := by rw [← ha]; rfl
  sq ha := by rw [← ha]; rfl

/-! ## Elementary facts -/

theorem bsel_true {α : Type} (t e : α) : bsel true t e = t := rfl

theorem bsel_false {α : Type} (t e : α) : bsel false t e = e := rfl

theorem J.ok_eq_true (a : J) :
    J.ok a = true ↔ a.v.ok = true ∧ a.d0.ok = true ∧ a.d1.ok = true ∧ a.d2.ok = true := by
  simp [J.ok, band_eq_true']

theorem Bin_mk (a : B) (k : Bool) (x : ℝ) : Bin ⟨a.M, a.R, k⟩ x ↔ Bin a x := Iff.rfl

theorem Bmem_of_Bin {a : B} {x : ℝ} (h : Bin a x) : Bmem a x := fun _ => h

theorem isZ0_spec {a : B} (h : B.isZ0 a = true) : a.R = 0 ∧ a.M = B.cO := by
  have h' : Nat.beq a.R 0 = true ∧ Nat.beq a.M B.cO = true := by
    unfold B.isZ0 bsel at h
    revert h
    cases Nat.beq a.R 0 <;> cases Nat.beq a.M B.cO <;> simp
  exact ⟨Nat.eq_of_beq_eq_true h'.1, Nat.eq_of_beq_eq_true h'.2⟩

/-- An exact zero ball contains only `0`. -/
theorem eq_zero_of_isZ0 {a : B} {x : ℝ} (hz : B.isZ0 a = true) (h : Bin a x) : x = 0 := by
  obtain ⟨hR, hM⟩ := isZ0_spec hz
  unfold Bin B.mid B.rad at h
  rw [hR, hM, cO_cast] at h
  simp only [sub_self, zero_div, Nat.cast_zero, sub_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- The zero balls `⟨cO, 0, k⟩` contain `0`. -/
theorem Bin_zeroBall (k : Bool) : Bin ⟨B.cO, 0, k⟩ 0 := by
  unfold Bin B.mid B.rad
  rw [cO_cast]
  simp

theorem Bin_zero : Bin B.zero 0 := Bin_zeroBall true

theorem isC_spec {a0 a1 a2 : B} (h : J.isC a0 a1 a2 = true) :
    B.isZ0 a0 = true ∧ B.isZ0 a1 = true ∧ B.isZ0 a2 = true := by
  unfold J.isC bsel at h
  revert h
  cases B.isZ0 a0 <;> cases B.isZ0 a1 <;> cases B.isZ0 a2 <;> simp

/-- `J.d` of an explicit jet. -/
theorem J.d_mk (v a0 a1 a2 : B) (k : Fin 3) :
    J.d ⟨v, a0, a1, a2⟩ k = ![a0, a1, a2] k := rfl

/-! ## Per-coordinate derivative data -/

/-- The derivative datum of `g` at `p` along `k`, enclosed (raw) by the ball `b`. -/
def DD (X : Box) (g : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) (k : Fin 3) (b : B) : Prop :=
  ∃ g' : ℝ, HasDerivAt (fun t => g (Function.update p k t)) g' (p k) ∧ Bin b (X.h k * g')

/-- Unpacking `JEnc` at a valid jet and a point of the box. -/
theorem JEnc.at {X : Box} {g : (Fin 3 → ℝ) → ℝ} {a : J} (ha : JEnc X g a) (hv : a.v.ok = true)
    {p : Fin 3 → ℝ} (hp : X.mem p) :
    Bin a.v (g p) ∧ DD X g p 0 a.d0 ∧ DD X g p 1 a.d1 ∧ DD X g p 2 a.d2 := by
  obtain ⟨⟨h0, h1, h2⟩, hmain⟩ := ha
  have hok : J.ok a = true := (J.ok_eq_true a).mpr ⟨hv, h0, h1, h2⟩
  obtain ⟨hval, hder⟩ := hmain hok p hp
  refine ⟨hval hv, ?_, ?_, ?_⟩
  · obtain ⟨g', hg', hb⟩ := hder 0
    exact ⟨g', hg', hb h0⟩
  · obtain ⟨g', hg', hb⟩ := hder 1
    exact ⟨g', hg', hb h1⟩
  · obtain ⟨g', hg', hb⟩ := hder 2
    exact ⟨g', hg', hb h2⟩

/-- Packing `JEnc` from per-point data for an explicit jet whose derivative flags are set. -/
theorem JEnc.mk' {X : Box} {g : (Fin 3 → ℝ) → ℝ} {v a0 a1 a2 : B}
    (h0 : a0.ok = true) (h1 : a1.ok = true) (h2 : a2.ok = true)
    (h : v.ok = true → ∀ p, X.mem p → Bin v (g p) ∧ DD X g p 0 a0 ∧ DD X g p 1 a1 ∧ DD X g p 2 a2) :
    JEnc X g ⟨v, a0, a1, a2⟩ := by
  refine ⟨⟨h0, h1, h2⟩, fun hok p hp => ?_⟩
  have hv : v.ok = true := ((J.ok_eq_true _).mp hok).1
  obtain ⟨hval, d0, d1, d2⟩ := h hv p hp
  refine ⟨Bmem_of_Bin hval, fun k => ?_⟩
  fin_cases k
  · obtain ⟨g', hg', hb⟩ := d0; exact ⟨g', hg', Bmem_of_Bin hb⟩
  · obtain ⟨g', hg', hb⟩ := d1; exact ⟨g', hg', Bmem_of_Bin hb⟩
  · obtain ⟨g', hg', hb⟩ := d2; exact ⟨g', hg', Bmem_of_Bin hb⟩

/-! ## Constants -/

theorem JEnc_ofRat (X : Box) (n : Int) (d : Nat) :
    JEnc X (funArith.ofRat n d) (jetArith.ofRat n d) := by
  change JEnc X (fun _ => (n : ℝ) / (d : ℝ)) ⟨B.ofRat n d, B.zero, B.zero, B.zero⟩
  refine JEnc.mk' rfl rfl rfl fun hv p _ => ⟨Bmem_ofRat n d hv, ?_, ?_, ?_⟩ <;>
    exact ⟨0, hasDerivAt_const _ _, by rw [mul_zero]; exact Bin_zero⟩

/-! ## Negation -/

private theorem dd_neg {X : Box} {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3} {b : B}
    (h : DD X f p k b) : DD X (funArith.neg f) p k (B.negR b true) := by
  obtain ⟨f', hf', hb⟩ := h
  refine ⟨-f', HasDerivAt.fun_neg hf', ?_⟩
  rw [mul_neg]
  exact Bin_negR true hb

theorem JEnc_neg (X : Box) {f : (Fin 3 → ℝ) → ℝ} {a : J} (ha : JEnc X f a) :
    JEnc X (funArith.neg f) (jetArith.neg a) := by
  rcases a with ⟨av, a0, a1, a2⟩
  change JEnc X (funArith.neg f) ⟨B.negR av av.ok, B.negR a0 true, B.negR a1 true, B.negR a2 true⟩
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  have hav : av.ok = true := hv
  obtain ⟨hval, d0, d1, d2⟩ := JEnc.at ha hav hp
  exact ⟨Bin_negR _ hval, dd_neg d0, dd_neg d1, dd_neg d2⟩

/-! ## Sum -/

private theorem dd_add {X : Box} {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a b : B} (ha : DD X f p k a) (hb : DD X g p k b) :
    DD X (funArith.add f g) p k (B.addR a b true) := by
  obtain ⟨f', hf', ha⟩ := ha
  obtain ⟨g', hg', hb⟩ := hb
  refine ⟨f' + g', HasDerivAt.fun_add hf' hg', ?_⟩
  rw [mul_add]
  exact Bin_addR true ha hb

/-- `f + g` where the derivative of `g` is enclosed by an exact zero ball: the derivative ball of
`f`. -/
private theorem dd_add_zero {X : Box} {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a b : B} (ha : DD X f p k a) (hb : DD X g p k b) (hz : B.isZ0 b = true) :
    DD X (funArith.add f g) p k ⟨a.M, a.R, true⟩ := by
  obtain ⟨f', hf', ha⟩ := ha
  obtain ⟨g', hg', hb⟩ := hb
  refine ⟨f' + g', HasDerivAt.fun_add hf' hg', ?_⟩
  have h0 := eq_zero_of_isZ0 hz hb
  rw [mul_add, h0, add_zero]
  exact ha

private theorem dd_zero_add {X : Box} {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a b : B} (ha : DD X f p k a) (hb : DD X g p k b) (hz : B.isZ0 a = true) :
    DD X (funArith.add f g) p k ⟨b.M, b.R, true⟩ := by
  obtain ⟨f', hf', ha⟩ := ha
  obtain ⟨g', hg', hb⟩ := hb
  refine ⟨f' + g', HasDerivAt.fun_add hf' hg', ?_⟩
  have h0 := eq_zero_of_isZ0 hz ha
  rw [mul_add, h0, zero_add]
  exact hb

private theorem JEnc_addG (X : Box) {f g : (Fin 3 → ℝ) → ℝ}
    {av a0 a1 a2 bv b0 b1 b2 : B} (ha : JEnc X f ⟨av, a0, a1, a2⟩) (hb : JEnc X g ⟨bv, b0, b1, b2⟩)
      :
    JEnc X (funArith.add f g) (J.addG av a0 a1 a2 bv b0 b1 b2) := by
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  obtain ⟨hav, hbv⟩ := band_eq_true'.mp hv
  obtain ⟨va, da0, da1, da2⟩ := JEnc.at ha hav hp
  obtain ⟨vb, db0, db1, db2⟩ := JEnc.at hb hbv hp
  exact ⟨Bin_addR _ va vb, dd_add da0 db0, dd_add da1 db1, dd_add da2 db2⟩

private theorem JEnc_addKa (X : Box) {f g : (Fin 3 → ℝ) → ℝ}
    {av a0 a1 a2 bv b0 b1 b2 : B} (ha : JEnc X f ⟨av, a0, a1, a2⟩) (hb : JEnc X g ⟨bv, b0, b1, b2⟩)
    (hzv : B.isZ0 bv = true) (hzd : J.isC b0 b1 b2 = true) :
    JEnc X (funArith.add f g) (J.addKa av a0 a1 a2 bv) := by
  obtain ⟨hz0, hz1, hz2⟩ := isC_spec hzd
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  obtain ⟨hav, hbv⟩ := band_eq_true'.mp hv
  obtain ⟨va, da0, da1, da2⟩ := JEnc.at ha hav hp
  obtain ⟨vb, db0, db1, db2⟩ := JEnc.at hb hbv hp
  have hg0 := eq_zero_of_isZ0 hzv vb
  refine ⟨?_, dd_add_zero da0 db0 hz0, dd_add_zero da1 db1 hz1, dd_add_zero da2 db2 hz2⟩
  change Bin ⟨av.M, av.R, _⟩ (f p + g p)
  rw [hg0, add_zero]
  exact va

private theorem JEnc_addKb (X : Box) {f g : (Fin 3 → ℝ) → ℝ}
    {av a0 a1 a2 bv b0 b1 b2 : B} (ha : JEnc X f ⟨av, a0, a1, a2⟩) (hb : JEnc X g ⟨bv, b0, b1, b2⟩)
    (hzv : B.isZ0 av = true) (hzd : J.isC a0 a1 a2 = true) :
    JEnc X (funArith.add f g) (J.addKb av bv b0 b1 b2) := by
  obtain ⟨hz0, hz1, hz2⟩ := isC_spec hzd
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  obtain ⟨hav, hbv⟩ := band_eq_true'.mp hv
  obtain ⟨va, da0, da1, da2⟩ := JEnc.at ha hav hp
  obtain ⟨vb, db0, db1, db2⟩ := JEnc.at hb hbv hp
  have hf0 := eq_zero_of_isZ0 hzv va
  refine ⟨?_, dd_zero_add da0 db0 hz0, dd_zero_add da1 db1 hz1, dd_zero_add da2 db2 hz2⟩
  change Bin ⟨bv.M, bv.R, _⟩ (f p + g p)
  rw [hf0, zero_add]
  exact vb

theorem JEnc_add (X : Box) {f g : (Fin 3 → ℝ) → ℝ} {a b : J}
    (ha : JEnc X f a) (hb : JEnc X g b) : JEnc X (funArith.add f g) (jetArith.add a b) := by
  rcases a with ⟨av, a0, a1, a2⟩
  rcases b with ⟨bv, b0, b1, b2⟩
  change JEnc X (funArith.add f g) (J.addF av a0 a1 a2 bv b0 b1 b2)
  unfold J.addF
  cases hzb : B.isZ0 bv
  · rw [bsel_false]
    cases hza : B.isZ0 av
    · rw [bsel_false]; exact JEnc_addG X ha hb
    · rw [bsel_true]
      cases hca : J.isC a0 a1 a2
      · rw [bsel_false]; exact JEnc_addG X ha hb
      · rw [bsel_true]; exact JEnc_addKb X ha hb hza hca
  · rw [bsel_true]
    cases hcb : J.isC b0 b1 b2
    · rw [bsel_false]; exact JEnc_addG X ha hb
    · rw [bsel_true]; exact JEnc_addKa X ha hb hzb hcb

/-! ## Product -/

private theorem dd_mul {X : Box} {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a b av bv : B} (ha : DD X f p k a) (hb : DD X g p k b) (hva : Bin av (f p)) (hvb : Bin bv (g
      p)) :
    DD X (funArith.mul f g) p k (B.dot2 a bv av b true) := by
  obtain ⟨f', hf', ha⟩ := ha
  obtain ⟨g', hg', hb⟩ := hb
  refine ⟨f' * g p + f p * g', ?_, ?_⟩
  · have h := hf'.fun_mul hg'
    simp only [Function.update_eq_self] at h
    exact h
  · have e : X.h k * (f' * g p + f p * g') = X.h k * f' * g p + f p * (X.h k * g') := by ring
    rw [e]
    exact Bin_dot2 true ha hvb hva hb

/-- Products where one factor is the exact zero jet: value and derivatives vanish. -/
private theorem dd_mul_zero_l {X : Box} {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a b : B} (ha : DD X f p k a) (hb : DD X g p k b) (hza : B.isZ0 a = true) (hf0 : f p = 0) :
    DD X (funArith.mul f g) p k B.zero := by
  obtain ⟨f', hf', ha⟩ := ha
  obtain ⟨g', hg', hb⟩ := hb
  refine ⟨f' * g p + f p * g', ?_, ?_⟩
  · have h := hf'.fun_mul hg'
    simp only [Function.update_eq_self] at h
    exact h
  · have h0 := eq_zero_of_isZ0 hza ha
    have e : X.h k * (f' * g p + f p * g') = X.h k * f' * g p + f p * (X.h k * g') := by ring
    rw [e, h0, hf0]
    simpa using Bin_zero

private theorem dd_mul_zero_r {X : Box} {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a b : B} (ha : DD X f p k a) (hb : DD X g p k b) (hzb : B.isZ0 b = true) (hg0 : g p = 0) :
    DD X (funArith.mul f g) p k B.zero := by
  obtain ⟨f', hf', ha⟩ := ha
  obtain ⟨g', hg', hb⟩ := hb
  refine ⟨f' * g p + f p * g', ?_, ?_⟩
  · have h := hf'.fun_mul hg'
    simp only [Function.update_eq_self] at h
    exact h
  · have h0 := eq_zero_of_isZ0 hzb hb
    have e : X.h k * (f' * g p + f p * g') = X.h k * f' * g p + f p * (X.h k * g') := by ring
    rw [e, h0, hg0]
    simpa using Bin_zero

private theorem JEnc_mulG (X : Box) {f g : (Fin 3 → ℝ) → ℝ}
    {av a0 a1 a2 bv b0 b1 b2 : B} (ha : JEnc X f ⟨av, a0, a1, a2⟩) (hb : JEnc X g ⟨bv, b0, b1, b2⟩)
      :
    JEnc X (funArith.mul f g) (J.mulG av a0 a1 a2 bv b0 b1 b2) := by
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  obtain ⟨hav, hbv⟩ := band_eq_true'.mp hv
  obtain ⟨va, da0, da1, da2⟩ := JEnc.at ha hav hp
  obtain ⟨vb, db0, db1, db2⟩ := JEnc.at hb hbv hp
  exact ⟨Bin_mulR _ va vb, dd_mul da0 db0 va vb, dd_mul da1 db1 va vb, dd_mul da2 db2 va vb⟩

private theorem JEnc_mulZa (X : Box) {f g : (Fin 3 → ℝ) → ℝ}
    {av a0 a1 a2 bv b0 b1 b2 : B} (ha : JEnc X f ⟨av, a0, a1, a2⟩) (hb : JEnc X g ⟨bv, b0, b1, b2⟩)
    (hzv : B.isZ0 av = true) (hzd : J.isC a0 a1 a2 = true) :
    JEnc X (funArith.mul f g) (J.mulZ av bv) := by
  obtain ⟨hz0, hz1, hz2⟩ := isC_spec hzd
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  obtain ⟨hav, hbv⟩ := band_eq_true'.mp hv
  obtain ⟨va, da0, da1, da2⟩ := JEnc.at ha hav hp
  obtain ⟨_, db0, db1, db2⟩ := JEnc.at hb hbv hp
  have hf0 := eq_zero_of_isZ0 hzv va
  refine ⟨?_, dd_mul_zero_l da0 db0 hz0 hf0, dd_mul_zero_l da1 db1 hz1 hf0,
    dd_mul_zero_l da2 db2 hz2 hf0⟩
  change Bin ⟨B.cO, 0, _⟩ (f p * g p)
  rw [hf0, zero_mul]
  exact Bin_zeroBall _

private theorem JEnc_mulZb (X : Box) {f g : (Fin 3 → ℝ) → ℝ}
    {av a0 a1 a2 bv b0 b1 b2 : B} (ha : JEnc X f ⟨av, a0, a1, a2⟩) (hb : JEnc X g ⟨bv, b0, b1, b2⟩)
    (hzv : B.isZ0 bv = true) (hzd : J.isC b0 b1 b2 = true) :
    JEnc X (funArith.mul f g) (J.mulZ av bv) := by
  obtain ⟨hz0, hz1, hz2⟩ := isC_spec hzd
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  obtain ⟨hav, hbv⟩ := band_eq_true'.mp hv
  obtain ⟨_, da0, da1, da2⟩ := JEnc.at ha hav hp
  obtain ⟨vb, db0, db1, db2⟩ := JEnc.at hb hbv hp
  have hg0 := eq_zero_of_isZ0 hzv vb
  refine ⟨?_, dd_mul_zero_r da0 db0 hz0 hg0, dd_mul_zero_r da1 db1 hz1 hg0,
    dd_mul_zero_r da2 db2 hz2 hg0⟩
  change Bin ⟨B.cO, 0, _⟩ (f p * g p)
  rw [hg0, mul_zero]
  exact Bin_zeroBall _

theorem JEnc_mul (X : Box) {f g : (Fin 3 → ℝ) → ℝ} {a b : J}
    (ha : JEnc X f a) (hb : JEnc X g b) : JEnc X (funArith.mul f g) (jetArith.mul a b) := by
  rcases a with ⟨av, a0, a1, a2⟩
  rcases b with ⟨bv, b0, b1, b2⟩
  change JEnc X (funArith.mul f g) (J.mulF av a0 a1 a2 bv b0 b1 b2)
  unfold J.mulF
  cases hza : B.isZ0 av
  · rw [bsel_false]
    cases hzb : B.isZ0 bv
    · rw [bsel_false]; exact JEnc_mulG X ha hb
    · rw [bsel_true]
      cases hcb : J.isC b0 b1 b2
      · rw [bsel_false]; exact JEnc_mulG X ha hb
      · rw [bsel_true]; exact JEnc_mulZb X ha hb hzb hcb
  · rw [bsel_true]
    cases hca : J.isC a0 a1 a2
    · rw [bsel_false]; exact JEnc_mulG X ha hb
    · rw [bsel_true]; exact JEnc_mulZa X ha hb hza hca

/-! ## Inverse -/

private theorem dd_inv {X : Box} {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a q : B} (ha : DD X f p k a) (hq : Bin q (-((f p)⁻¹ * (f p)⁻¹))) (hne : f p ≠ 0) :
    DD X (funArith.inv f) p k (B.mulR a q true) := by
  obtain ⟨f', hf', ha⟩ := ha
  refine ⟨-f' / (f p) ^ 2, ?_, ?_⟩
  · have hne' : (fun t => f (Function.update p k t)) (p k) ≠ 0 := by
      simp only [Function.update_eq_self]; exact hne
    have h := hf'.fun_inv hne'
    simp only [Function.update_eq_self] at h
    exact h
  · have e : X.h k * (-f' / (f p) ^ 2) = X.h k * f' * (-((f p)⁻¹ * (f p)⁻¹)) := by
      field_simp
    rw [e]
    exact Bin_mulR true ha hq

theorem JEnc_inv (X : Box) {f : (Fin 3 → ℝ) → ℝ} {a : J} (ha : JEnc X f a) :
    JEnc X (funArith.inv f) (jetArith.inv a) := by
  rcases a with ⟨av, a0, a1, a2⟩
  change JEnc X (funArith.inv f)
    (J.invF av a0 a1 a2 (B.negR (B.mulR (B.invR av true) (B.invR av true) true) true)
      (band av.ok (B.invV av)))
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  have hk : band av.ok (B.invV av) = true := hv
  obtain ⟨hav, hiv⟩ := band_eq_true'.mp hk
  obtain ⟨va, da0, da1, da2⟩ := JEnc.at ha hav hp
  have hne := ne_zero_of_invV hiv va
  have hw := Bin_invR true hiv va
  have hq : Bin (B.negR (B.mulR (B.invR av true) (B.invR av true) true) true) (-((f p)⁻¹ * (f
    p)⁻¹)) :=
    Bin_negR true (Bin_mulR true hw hw)
  exact ⟨Bin_invR _ hiv va, dd_inv da0 hq hne, dd_inv da1 hq hne, dd_inv da2 hq hne⟩

/-! ## Square root -/

private theorem dd_sqrt {X : Box} {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {k : Fin 3}
    {a w : B} (ha : DD X f p k a) (hw : Bin w (Real.sqrt (f p) + Real.sqrt (f p))⁻¹) (hne : f p ≠
      0) :
    DD X (funArith.sqrt f) p k (B.mulR a w true) := by
  obtain ⟨f', hf', ha⟩ := ha
  refine ⟨f' / (2 * Real.sqrt (f p)), ?_, ?_⟩
  · have hne' : (fun t => f (Function.update p k t)) (p k) ≠ 0 := by
      simp only [Function.update_eq_self]; exact hne
    have h := hf'.sqrt hne'
    simp only [Function.update_eq_self] at h
    exact h
  · have e : X.h k * (f' / (2 * Real.sqrt (f p))) =
        X.h k * f' * (Real.sqrt (f p) + Real.sqrt (f p))⁻¹ := by
      rw [← two_mul]; ring
    rw [e]
    exact Bin_mulR true ha hw

theorem JEnc_sqrt (X : Box) {f : (Fin 3 → ℝ) → ℝ} {a : J} (ha : JEnc X f a) :
    JEnc X (funArith.sqrt f) (jetArith.sqrt a) := by
  rcases a with ⟨av, a0, a1, a2⟩
  change JEnc X (funArith.sqrt f)
    (J.sqrtF av a0 a1 a2 (B.addR (B.sqrtR av true) (B.sqrtR av true) true)
      (band av.ok (band (B.sqrtV av) (B.invV (B.addR (B.sqrtR av true) (B.sqrtR av true) true)))))
  refine JEnc.mk' rfl rfl rfl fun hv p hp => ?_
  have hk : band av.ok (band (B.sqrtV av) (B.invV (B.addR (B.sqrtR av true) (B.sqrtR av true)
    true))) =
      true := hv
  obtain ⟨hav, hv2⟩ := band_eq_true'.mp hk
  obtain ⟨hsv, hiv⟩ := band_eq_true'.mp hv2
  obtain ⟨va, da0, da1, da2⟩ := JEnc.at ha hav hp
  have hpos := pos_of_sqrtV hsv va
  have hs := Bin_sqrtR true hsv va
  have ht := Bin_addR true hs hs
  have hw := Bin_invR true hiv ht
  exact ⟨Bin_sqrtR _ hsv va, dd_sqrt da0 hw hpos.ne', dd_sqrt da1 hw hpos.ne',
    dd_sqrt da2 hw hpos.ne'⟩

/-! ## The relation -/

/-- The jet relation.  The hypothesis `hX` (nonnegative half-widths) is part of the
design contract; the proof does not need it, since `JEnc` already scales derivative
balls by `X.h k`. -/
theorem jetArith_rel (X : Box) (hX : ∀ k, 0 ≤ X.h k) : ArithRel funArith jetArith (JEnc X) := by
  have _ := hX
  exact
    { ofRat := fun n d => JEnc_ofRat X n d
      add := fun ha hb => JEnc_add X ha hb
      neg := fun ha => JEnc_neg X ha
      mul := fun ha hb => JEnc_mul X ha hb
      inv := fun ha => JEnc_inv X ha
      sqrt := fun ha => JEnc_sqrt X ha
      sq := fun ha => JEnc_mul X ha ha }

end QStab.Cert.Pair
