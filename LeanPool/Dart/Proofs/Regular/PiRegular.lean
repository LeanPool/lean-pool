/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.ChainConditions.Semiperfect

/-! # π-regular rings, corner rings, and Tuganbaev's Proposition 23.4(5)

The theorem proved here is

> **a π-regular, orthogonally finite ring is semilocal** (indeed semiperfect)

(A. A. Tuganbaev, *Rings Close to Regular*, Kluwer 2002, Proposition 23.4(5)), which is the
`←` half of DART's `LOG_000390` that Bass's Theorem P does not supply.

The route is entirely elementwise, so that no corner ring has to be bundled: writing `e` for a
primitive idempotent, an element `a` of the corner `eRe` (spelled `e * a = a`, `a * e = a`) is
shown to be either nilpotent or invertible *in the corner* (`IsPiRegular.corner_dichotomy`), and
in the nilpotent case to lie in `J(R)` (`IsPiRegular.mem_jacobson_of_corner_isNilpotent`).
Orthogonal finiteness then splits `1` into finitely many orthogonal primitive idempotents
(`exists_splitsIntoPrimitives_one`), and each `S ē` is a simple left `S`-module for
`S = R ⧸ J(R)`, so `S` is semisimple.
-/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]



/-- **π-regularity**, elementwise: some positive power of every element is von Neumann regular.
This is DART's `PROP_000046` (`P46`) with the `RingProperty` wrapper stripped off. -/
def IsPiRegular (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n

/-- **Strongly π-regular ⟹ π-regular.**  This is Azumaya's implication, but it is *not* the
one-line argument one might expect: `xⁿ = xⁿ⁺¹y` does not directly exhibit a von Neumann regular
power, and the honest proof is Dischinger's hard step, already formalized in
`DartLean/Slop/RingProperties/P45/Def.lean` as `P45.exists_regular_witness`. -/
theorem isPiRegular_of_exists_pow_eq_pow_succ_mul
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) : IsPiRegular R := by
  intro a
  obtain ⟨n, y, hn, hy⟩ := H a
  have hAA : a ^ n * (a ^ n * y ^ n) = a ^ n := by
    have h := P45.pow_eq_pow_add_mul_pow a y n hy n
    rw [← mul_assoc, ← pow_add]
    exact h.symm
  obtain ⟨z, hz⟩ := P45.exists_regular_witness H (a ^ n) (y ^ n) hAA
  exact ⟨z, n, hn, by rw [mul_assoc]; exact hz⟩

section Corner

/-- A left corner identity survives raising to a positive power. -/
theorem corner_mul_pow {e a : R} (hea : e * a = a) {n : ℕ} (hn : 0 < n) : e * a ^ n = a ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  rw [pow_succ', ← mul_assoc, hea]

/-- A right corner identity survives raising to a positive power. -/
theorem corner_pow_mul {e a : R} (hae : a * e = a) {n : ℕ} (hn : 0 < n) : a ^ n * e = a ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  rw [pow_succ, mul_assoc, hae]

/-- `e * y * e` already lies in the corner `eRe`, on the left. -/
theorem corner_mul_self_left {e y : R} (he : IsIdempotentElem e) :
    e * (e * y * e) = e * y * e := by
  calc e * (e * y * e) = e * e * y * e := by noncomm_ring
    _ = e * y * e := by rw [he.eq]

/-- `e * y * e` already lies in the corner `eRe`, on the right. -/
theorem corner_self_mul_right {e y : R} (he : IsIdempotentElem e) :
    e * y * e * e = e * y * e := by
  calc e * y * e * e = e * y * (e * e) := by noncomm_ring
    _ = e * y * e := by rw [he.eq]

/-- **The corner dichotomy.**  In a π-regular ring, every element of the corner `eRe` of a
*primitive* idempotent `e` is either nilpotent or invertible in `eRe`.  (Equivalently: `eRe` is a
local ring — Tuganbaev, *Rings Close to Regular*, Prop. 23.4.) -/
theorem IsPiRegular.corner_dichotomy (hreg : IsPiRegular R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) {a : R} (hea : e * a = a) (hae : a * e = a) :
    IsNilpotent a ∨ ∃ b : R, e * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = e := by
  have hei : IsIdempotentElem e := he.isIdempotentElem
  obtain ⟨x, n, hn, hx⟩ := hreg a
  obtain ⟨x', hx'def⟩ : ∃ y : R, y = e * x * e := ⟨_, rfl⟩
  have hex' : e * x' = x' := by rw [hx'def]; exact corner_mul_self_left hei
  have hx'e : x' * e = x' := by rw [hx'def]; exact corner_self_mul_right hei
  have hpe : a ^ n * e = a ^ n := corner_pow_mul hae hn
  have hep : e * a ^ n = a ^ n := corner_mul_pow hea hn
  have hax : a ^ n * x' * a ^ n = a ^ n := by
    rw [hx'def]
    calc a ^ n * (e * x * e) * a ^ n = (a ^ n * e) * x * (e * a ^ n) := by noncomm_ring
      _ = a ^ n * x * a ^ n := by rw [hpe, hep]
      _ = a ^ n := hx
  obtain ⟨f, hfdef⟩ : ∃ y : R, y = a ^ n * x' := ⟨_, rfl⟩
  have hf : IsIdempotentElem f := by
    change f * f = f
    rw [hfdef]
    calc a ^ n * x' * (a ^ n * x') = (a ^ n * x' * a ^ n) * x' := by noncomm_ring
      _ = a ^ n * x' := by rw [hax]
  have hef : e * f = f := by rw [hfdef, ← mul_assoc, hep]
  have hfe : f * e = f := by rw [hfdef, mul_assoc, hx'e]
  rcases he.eq_zero_or_eq hf hef hfe with h0 | h1
  · -- `aⁿ x' = 0`, so `aⁿ = 0`
    left
    refine ⟨n, ?_⟩
    calc a ^ n = a ^ n * x' * a ^ n := hax.symm
      _ = f * a ^ n := by rw [hfdef]
      _ = 0 := by rw [h0, zero_mul]
  · -- `aⁿ x' = e`; the mirror product is an idempotent of the corner too
    obtain ⟨g, hgdef⟩ : ∃ y : R, y = x' * a ^ n := ⟨_, rfl⟩
    have hg : IsIdempotentElem g := by
      change g * g = g
      rw [hgdef]
      calc x' * a ^ n * (x' * a ^ n) = x' * (a ^ n * x' * a ^ n) := by noncomm_ring
        _ = x' * a ^ n := by rw [hax]
    have heg : e * g = g := by rw [hgdef, ← mul_assoc, hex']
    have hge : g * e = g := by rw [hgdef, mul_assoc, hpe]
    rcases he.eq_zero_or_eq hg heg hge with hg0 | hg1
    · exfalso
      have hzero : a ^ n = 0 := by
        calc a ^ n = a ^ n * x' * a ^ n := hax.symm
          _ = a ^ n * g := by rw [hgdef, mul_assoc]
          _ = 0 := by rw [hg0, mul_zero]
      have : e = 0 := by rw [← h1, hfdef, hzero, zero_mul]
      exact he.ne_zero this
    · right
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
      refine ⟨a ^ m * x', ?_, ?_, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [pow_zero, one_mul]; exact hex'
        · rw [← mul_assoc, corner_mul_pow hea hm]
      · rw [mul_assoc, hx'e]
      · rw [← mul_assoc, ← pow_succ' a m, ← hfdef]
        exact h1
      · -- `b' := x' aᵐ` is a left inverse; a left and a right inverse agree
        have hb'a : x' * a ^ m * a = e := by
          rw [mul_assoc, ← pow_succ a m, ← hgdef]
          exact hg1
        have hab : a * (a ^ m * x') = e := by
          rw [← mul_assoc, ← pow_succ' a m, ← hfdef]; exact h1
        have heq : x' * a ^ m = a ^ m * x' := by
          calc x' * a ^ m = x' * a ^ m * e := by
                rcases Nat.eq_zero_or_pos m with rfl | hm
                · rw [pow_zero, mul_one, hx'e]
                · rw [mul_assoc, corner_pow_mul hae hm]
            _ = x' * a ^ m * (a * (a ^ m * x')) := by rw [hab]
            _ = (x' * a ^ m * a) * (a ^ m * x') := by noncomm_ring
            _ = e * (a ^ m * x') := by rw [hb'a]
            _ = a ^ m * x' := by
                rcases Nat.eq_zero_or_pos m with rfl | hm
                · simp only [pow_zero, one_mul]; exact hex'
                · rw [← mul_assoc, corner_mul_pow hea hm]
        rw [← heq]
        exact hb'a

/-- **A nilpotent element of the corner of a primitive idempotent lies in `J(R)`.**  This is the
inclusion `J(eRe) ⊆ J(R)` (Lam, *FCNR*, (21.10)) specialised to the local corner ring supplied by
`IsPiRegular.corner_dichotomy`; it is proved directly, without bundling `eRe`. -/
theorem IsPiRegular.mem_jacobson_of_corner_isNilpotent (hreg : IsPiRegular R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) {a : R} (hea : e * a = a) (hae : a * e = a)
    (hnil : IsNilpotent a) : a ∈ Ring.jacobson R := by
  have hei : IsIdempotentElem e := he.isIdempotentElem
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro r
  -- `r * a = (r * a) * e`, so `1 + r*a` is a unit iff `1 + e*(r*a) = 1 + (e*r*e)*a` is
  obtain ⟨s, hsdef⟩ : ∃ y : R, y = e * r * e := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ y : R, y = s * a := ⟨_, rfl⟩
  have hes : e * s = s := by rw [hsdef]; exact corner_mul_self_left hei
  have hse : s * e = s := by rw [hsdef]; exact corner_self_mul_right hei
  have heu : e * u = u := by rw [hudef, ← mul_assoc, hes]
  have hue : u * e = u := by rw [hudef, mul_assoc, hae]
  have hunil : IsNilpotent u := by
    rcases hreg.corner_dichotomy he heu hue with h | ⟨b, _, _, _, hba⟩
    · exact h
    · exfalso
      -- `b * s` is a left inverse of `a`, which is impossible for a nonzero corner and `a`
      -- nilpotent
      have hca : (b * s) * a = e := by rw [mul_assoc, ← hudef]; exact hba
      have hpow : ∀ k : ℕ, (b * s) ^ (k + 1) * a ^ (k + 1) = e := by
        intro k
        induction k with
        | zero => simpa using hca
        | succ k ih =>
          calc (b * s) ^ (k + 1 + 1) * a ^ (k + 1 + 1)
              = (b * s) ^ (k + 1) * ((b * s) * a) * a ^ (k + 1) := by
                rw [pow_succ, pow_succ' a (k + 1)]; noncomm_ring
            _ = (b * s) ^ (k + 1) * (e * a ^ (k + 1)) := by rw [hca, mul_assoc]
            _ = (b * s) ^ (k + 1) * a ^ (k + 1) := by rw [corner_mul_pow hea (Nat.succ_pos k)]
            _ = e := ih
      obtain ⟨k, hk⟩ := hnil
      have hak : a ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
      have := hpow k
      rw [hak, mul_zero] at this
      exact he.ne_zero this.symm
  have h1 : IsUnit (1 + u) := hunil.isUnit_one_add
  have h2 : IsUnit (1 + (r * a) * e) := by
    rw [TauCeti.isUnit_one_add_mul_comm]
    have : e * (r * a) = u := by rw [hudef, hsdef]; rw [mul_assoc, mul_assoc, hea, ← mul_assoc]
    rw [this]
    exact h1
  rwa [mul_assoc, hae] at h2

end Corner

section Splitting

/-- `SplitsIntoPrimitives e`: the idempotent `e` is the sum of a finite, pairwise-orthogonal list
of primitive idempotents, all of them lying in the corner `eRe`. -/
def SplitsIntoPrimitives (e : R) : Prop :=
  ∃ l : List R, (∀ a ∈ l, TauCeti.IsPrimitiveIdempotent a) ∧
    l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) ∧
    (∀ a ∈ l, e * a = a ∧ a * e = a) ∧ l.sum = e

theorem splitsIntoPrimitives_zero : SplitsIntoPrimitives (0 : R) :=
  ⟨[], by simp, by simp, by simp, by simp⟩

theorem splitsIntoPrimitives_of_isPrimitiveIdempotent {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) : SplitsIntoPrimitives e := by
  refine ⟨[e], ?_, by simp, ?_, by simp⟩
  · simp only [List.mem_singleton]
    rintro a rfl
    exact he
  · simp only [List.mem_singleton]
    rintro a rfl
    exact ⟨he.isIdempotentElem.eq, he.isIdempotentElem.eq⟩

/-- Splittings add along an orthogonal decomposition. -/
theorem splitsIntoPrimitives_add {e₁ e₂ : R} (h₁₂ : e₁ * e₂ = 0) (h₂₁ : e₂ * e₁ = 0)
    (h₁ : SplitsIntoPrimitives e₁) (h₂ : SplitsIntoPrimitives e₂) :
    SplitsIntoPrimitives (e₁ + e₂) := by
  obtain ⟨l₁, hp₁, ho₁, hc₁, hs₁⟩ := h₁
  obtain ⟨l₂, hp₂, ho₂, hc₂, hs₂⟩ := h₂
  refine ⟨l₁ ++ l₂, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hp₁ a h
    · exact hp₂ a h
  · refine List.pairwise_append.mpr ⟨ho₁, ho₂, ?_⟩
    intro a ha b hb
    have hae : a * e₁ = a := (hc₁ a ha).2
    have heb : e₂ * b = b := (hc₂ b hb).1
    have hbe : b * e₂ = b := (hc₂ b hb).2
    have hea : e₁ * a = a := (hc₁ a ha).1
    constructor
    · calc a * b = (a * e₁) * (e₂ * b) := by rw [hae, heb]
        _ = a * (e₁ * e₂) * b := by noncomm_ring
        _ = 0 := by rw [h₁₂, mul_zero, zero_mul]
    · calc b * a = (b * e₂) * (e₁ * a) := by rw [hbe, hea]
        _ = b * (e₂ * e₁) * a := by noncomm_ring
        _ = 0 := by rw [h₂₁, mul_zero, zero_mul]
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨hea, hae⟩ := hc₁ a h
      constructor
      · rw [add_mul, hea, show e₂ * a = 0 by rw [← hea, ← mul_assoc, h₂₁, zero_mul], add_zero]
      · rw [mul_add, hae, show a * e₂ = 0 by rw [← hae, mul_assoc, h₁₂, mul_zero], add_zero]
    · obtain ⟨hea, hae⟩ := hc₂ a h
      constructor
      · rw [add_mul, hea, show e₁ * a = 0 by rw [← hea, ← mul_assoc, h₁₂, zero_mul], zero_add]
      · rw [mul_add, hae, show a * e₁ = 0 by rw [← hae, mul_assoc, h₂₁, mul_zero], zero_add]
  · rw [List.sum_append, hs₁, hs₂]

/-- **Orthogonal finiteness splits `1` into primitive idempotents.**  If `R` contains no infinite
family of nonzero orthogonal idempotents then `1` is a finite sum of pairwise-orthogonal primitive
idempotents.  (If `R` is the zero ring the empty list does the job.)

The proof is the standard splitting recursion: an idempotent that is *not* such a sum is nonzero
and imprimitive, so it splits as `f + g` with `f, g` nonzero and orthogonal, and at least one of
`f, g` is again not such a sum; iterating peels off an infinite orthogonal family. -/
theorem exists_splitsIntoPrimitives_one
    (horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0) :
    SplitsIntoPrimitives (1 : R) := by
  by_contra hbad
  -- the type of "bad" idempotents
  set B : Type u := {e : R // IsIdempotentElem e ∧ ¬ SplitsIntoPrimitives e} with hBdef
  have hstep : ∀ b : B, ∃ (p : R × B),
      IsIdempotentElem p.1 ∧ p.1 ≠ 0 ∧
      p.1 * (p.2 : R) = 0 ∧ (p.2 : R) * p.1 = 0 ∧
      (b : R) * p.1 = p.1 ∧ p.1 * (b : R) = p.1 ∧
      (b : R) * (p.2 : R) = (p.2 : R) ∧ (p.2 : R) * (b : R) = (p.2 : R) := by
    rintro ⟨e, hei, hns⟩
    have hne : e ≠ 0 := by
      rintro rfl
      exact hns splitsIntoPrimitives_zero
    have hnp : ¬ TauCeti.IsPrimitiveIdempotent e := fun hp => hns
      (splitsIntoPrimitives_of_isPrimitiveIdempotent hp)
    have hex : ∃ f : R, IsIdempotentElem f ∧ e * f = f ∧ f * e = f ∧ f ≠ 0 ∧ f ≠ e := by
      by_contra hno
      push Not at hno
      refine hnp (TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq.mpr ⟨hei, hne, ?_⟩)
      intro f hf hef hfe
      by_cases h0 : f = 0
      · exact Or.inl h0
      · exact Or.inr (hno f hf hef hfe h0)
    obtain ⟨f, hf, hef, hfe, hf0, hfe'⟩ := hex
    have hg : IsIdempotentElem (e - f) := by
      change (e - f) * (e - f) = e - f
      rw [sub_mul, mul_sub, mul_sub, hei.eq, hef, hfe, hf.eq]
      abel
    have hg0 : e - f ≠ 0 := sub_ne_zero_of_ne (Ne.symm hfe')
    have hfg : f * (e - f) = 0 := by rw [mul_sub, hfe, hf.eq, sub_self]
    have hgf : (e - f) * f = 0 := by rw [sub_mul, hef, hf.eq, sub_self]
    have heg : e * (e - f) = e - f := by rw [mul_sub, hei.eq, hef]
    have hge : (e - f) * e = e - f := by rw [sub_mul, hei.eq, hfe]
    have hsum : f + (e - f) = e := by abel
    have hor : ¬ SplitsIntoPrimitives f ∨ ¬ SplitsIntoPrimitives (e - f) := by
      by_contra hc
      push Not at hc
      exact hns (hsum ▸ splitsIntoPrimitives_add hfg hgf hc.1 hc.2)
    rcases hor with h | h
    · exact ⟨(e - f, ⟨f, hf, h⟩), hg, hg0, hgf, hfg, heg, hge, hef, hfe⟩
    · exact ⟨(f, ⟨e - f, hg, h⟩), hf, hf0, hfg, hgf, hef, hfe, heg, hge⟩
  choose F hF using hstep
  have hone : (1 : R) ∈ {e : R | IsIdempotentElem e ∧ ¬ SplitsIntoPrimitives e} :=
    ⟨IsIdempotentElem.one, hbad⟩
  set b : ℕ → B := fun n => Nat.rec (⟨1, hone⟩ : B) (fun _ x => (F x).2) n with hbdef
  set h : ℕ → R := fun n => (F (b n)).1 with hhdef
  have hbsucc : ∀ n, b (n + 1) = (F (b n)).2 := fun n => rfl
  -- the tails are corner elements of the earlier stages
  have hchain : ∀ n m : ℕ, n ≤ m →
      (b n : R) * (b m : R) = (b m : R) ∧ (b m : R) * (b n : R) = (b m : R) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base =>
      exact ⟨(b n).property.1.eq, (b n).property.1.eq⟩
    | succ m hm ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hs := hF (b m)
      rw [hbsucc m]
      constructor
      · calc (b n : R) * ((F (b m)).2 : R) = (b n : R) * ((b m : R) * ((F (b m)).2 : R)) := by
              rw [hs.2.2.2.2.2.2.1]
          _ = ((b n : R) * (b m : R)) * ((F (b m)).2 : R) := by noncomm_ring
          _ = ((F (b m)).2 : R) := by rw [ih1, hs.2.2.2.2.2.2.1]
      · calc ((F (b m)).2 : R) * (b n : R)
            = (((F (b m)).2 : R) * (b m : R)) * (b n : R) := by rw [hs.2.2.2.2.2.2.2]
          _ = ((F (b m)).2 : R) * ((b m : R) * (b n : R)) := by noncomm_ring
          _ = ((F (b m)).2 : R) := by rw [ih2, hs.2.2.2.2.2.2.2]
  refine horth ⟨h, ⟨fun n => (hF (b n)).1, ?_⟩, fun n => (hF (b n)).2.1⟩
  have key : ∀ i j : ℕ, i < j → h i * h j = 0 ∧ h j * h i = 0 := by
    intro i j hij
    have hcj : (b (i + 1) : R) * (b j : R) = (b j : R) ∧
        (b j : R) * (b (i + 1) : R) = (b j : R) := hchain (i + 1) j hij
    have hsi := hF (b i)
    have hsj := hF (b j)
    have hj1 : (b (i + 1) : R) * h j = h j := by
      calc (b (i + 1) : R) * h j = (b (i + 1) : R) * ((b j : R) * h j) := by rw [hsj.2.2.2.2.1]
        _ = ((b (i + 1) : R) * (b j : R)) * h j := by noncomm_ring
        _ = h j := by rw [hcj.1, hsj.2.2.2.2.1]
    have hj2 : h j * (b (i + 1) : R) = h j := by
      calc h j * (b (i + 1) : R) = (h j * (b j : R)) * (b (i + 1) : R) := by rw [hsj.2.2.2.2.2.1]
        _ = h j * ((b j : R) * (b (i + 1) : R)) := by noncomm_ring
        _ = h j := by rw [hcj.2, hsj.2.2.2.2.2.1]
    have hi1 : h i * (b (i + 1) : R) = 0 := by rw [hbsucc i]; exact hsi.2.2.1
    have hi2 : (b (i + 1) : R) * h i = 0 := by rw [hbsucc i]; exact hsi.2.2.2.1
    constructor
    · calc h i * h j = h i * ((b (i + 1) : R) * h j) := by rw [hj1]
        _ = (h i * (b (i + 1) : R)) * h j := by noncomm_ring
        _ = 0 := by rw [hi1, zero_mul]
    · calc h j * h i = (h j * (b (i + 1) : R)) * h i := by rw [hj2]
        _ = h j * ((b (i + 1) : R) * h i) := by noncomm_ring
        _ = 0 := by rw [hi2, mul_zero]
  intro i j hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (key i j hlt).1
  · exact (key j i hlt).2

end Splitting

section Semilocal

/-- A semiprimitive ring has no nonzero element `x` with `x S x = 0`: such an `x` generates a
square-zero left ideal, hence lies in the Jacobson radical. -/
theorem eq_zero_of_forall_mul_mul_eq_zero {S : Type*} [Ring S] (hJ : Ring.jacobson S = ⊥)
    {x : S} (hx : ∀ s : S, x * s * x = 0) : x = 0 := by
  have hmem : x ∈ Ring.jacobson S := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
    calc (x * y) ^ 2 = x * y * x * y := by rw [sq]; noncomm_ring
      _ = 0 := by rw [hx y, zero_mul]
  rw [hJ] at hmem
  simpa using hmem

/-- **The simple summands.**  If `e` is a primitive idempotent of a π-regular ring `R` then the
left ideal `S ē` of `S = R ⧸ J(R)` generated by the image of `e` is an atom, i.e. a simple left
`S`-module.

This is where the corner theory is used: a nonzero submodule `N ≤ S ē` contains some `x ≠ 0`, and
semiprimitivity of `S` produces `s` with `ē s x ≠ 0`; lifting `ē s x` to the corner `eRe` gives an
element outside `J(R)`, which by `IsPiRegular.mem_jacobson_of_corner_isNilpotent` cannot be
nilpotent, hence is invertible in `eRe` — and its inverse pushes `ē` into `N`. -/
theorem isAtom_span_singleton_quotient (hreg : IsPiRegular R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    IsAtom (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) e} :
      Ideal (R ⧸ Ring.jacobson R)) := by
  have hei : IsIdempotentElem e := he.isIdempotentElem
  set π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  have hεi : IsIdempotentElem (π e) := hei.map π
  have hεne : π e ≠ 0 := by
    intro h
    exact he.ne_zero (eq_zero_of_isIdempotentElem_of_mem_jacobson hei
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hJS : Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := Ring.jacobson_quotient_jacobson R
  constructor
  · intro h
    exact hεne (by simpa [h] using (Ideal.mem_span_singleton_self (π e)))
  · intro N hN
    by_contra hNbot
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
    have hxI : x ∈ (Ideal.span {π e} : Ideal (R ⧸ Ring.jacobson R)) := hN.le hxN
    have hxε : x * π e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hεi).mp hxI
    -- find `s` with `ē s x ≠ 0`
    have hex : ∃ s : R ⧸ Ring.jacobson R, π e * s * x ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hx0 (eq_zero_of_forall_mul_mul_eq_zero hJS fun s => ?_)
      calc x * s * x = x * π e * s * x := by rw [hxε]
        _ = x * (π e * s * x) := by noncomm_ring
        _ = 0 := by rw [hno s, mul_zero]
    obtain ⟨s, hs⟩ := hex
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, hddef⟩ : ∃ d : R, d = e * (r * y) * e := ⟨_, rfl⟩
    have hπd : π d = π e * π r * π y := by
      rw [hddef]
      have : π (e * (r * y) * e) = π e * (π r * π y) * π e := by simp [map_mul]
      rw [this]
      calc π e * (π r * π y) * π e = π e * π r * (π y * π e) := by noncomm_ring
        _ = π e * π r * π y := by rw [hxε]
    have hd0 : π d ≠ 0 := by rw [hπd]; simpa [mul_assoc] using hs
    have hedge : e * d = d := by rw [hddef]; exact corner_mul_self_left hei
    have hdedge : d * e = d := by rw [hddef]; exact corner_self_mul_right hei
    rcases hreg.corner_dichotomy he hedge hdedge with hnil | ⟨b, _, _, _, hbd⟩
    · exact hd0 (Ideal.Quotient.eq_zero_iff_mem.mpr
        (hreg.mem_jacobson_of_corner_isNilpotent he hedge hdedge hnil))
    · -- `b d = e`, so `ē = (bBar ē sBar) x ∈ N`
      have hεmem : π e ∈ N := by
        have h2 : π b * π d = π e := by rw [← map_mul]; exact congrArg π hbd
        have hcalc : π b * π e * π r * π y = π e := by
          calc π b * π e * π r * π y = π b * (π e * π r * π y) := by noncomm_ring
            _ = π b * π d := by rw [hπd]
            _ = π e := h2
        rw [← hcalc]
        simpa [smul_eq_mul] using N.smul_mem (π b * π e * π r) hxN
      exact absurd (le_antisymm hN.le (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hεmem)) hN.ne

/-- **Tuganbaev, Prop. 23.4(5) (semilocal half): a π-regular, orthogonally finite ring is
semilocal.**  Orthogonal finiteness splits `1` into finitely many orthogonal primitive
idempotents `eᵢ`; each `S ēᵢ` is a simple left `S`-module by `isAtom_span_singleton_quotient`,
and they sum to `S`, so `S = R ⧸ J(R)` is semisimple. -/
theorem isSemisimpleRing_quotient_jacobson_of_isPiRegular (hreg : IsPiRegular R)
    (horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one (R := R) horth
  refine IsSemisimpleModule.of_sSup_simples_eq_top ?_
  set N : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    sSup {m : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) |
      IsSimpleModule (R ⧸ Ring.jacobson R) m} with hNdef
  have hstep : ∀ a : R, TauCeti.IsPrimitiveIdempotent a →
      ∀ x : R ⧸ Ring.jacobson R, x * Ideal.Quotient.mk (Ring.jacobson R) a ∈ N := by
    intro a ha x
    have hsimple : IsSimpleModule (R ⧸ Ring.jacobson R)
        (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} :
          Ideal (R ⧸ Ring.jacobson R)) :=
      isSimpleModule_iff_isAtom.mpr (isAtom_span_singleton_quotient hreg ha)
    have hle : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} :
        Ideal (R ⧸ Ring.jacobson R)) ≤ N := le_sSup hsimple
    exact hle (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have key : ∀ l' : List R, (∀ a ∈ l', TauCeti.IsPrimitiveIdempotent a) →
      ∀ x : R ⧸ Ring.jacobson R,
        x * Ideal.Quotient.mk (Ring.jacobson R) l'.sum ∈ N := by
    intro l'
    induction l' with
    | nil => intro _ x; simp
    | cons a t ih =>
      intro hp x
      have hsum' : (a :: t).sum = a + t.sum := by simp
      rw [hsum', map_add, mul_add]
      exact N.add_mem (hstep a (hp a List.mem_cons_self) x)
        (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) x)
  refine eq_top_iff.mpr fun x _ => ?_
  have := key l hprim x
  rwa [hsum, map_one, mul_one] at this

/-- The `P24`-shaped restatement: a π-regular, orthogonally finite ring is semilocal. -/
theorem isArtinianRing_quotient_jacobson_of_isPiRegular (hreg : IsPiRegular R)
    (horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0) :
    IsArtinianRing (R ⧸ Ring.jacobson R) :=
  isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp
    (isSemisimpleRing_quotient_jacobson_of_isPiRegular hreg horth)

end Semilocal

end DartLean
