/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Geometry

/-! # Uniformity of path uniqueness in the level and the correction -/

@[expose] public section
noncomputable section

/-! ## Transport of the comparison geometry to a corrected level

No lifting prime needs to be fresh. Even when a branch label divides
the old level, the two different labels in descent are relatively prime
to each other and Bézout recovers divisibility by the whole old level.
-/

section

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {m r s d : ℕ} {A B D : Coeff}

theorem Level.of_coprime_scales (h : Level d m (shift r D))
    (k : Level d m (shift s D)) (hcop : Nat.Coprime r s) : Level d m D := by
  intro i hi hd
  obtain ⟨x, hx⟩ := h i hi hd
  obtain ⟨y, hy⟩ := k i hi hd
  let a := (r ^ i).gcdA (s ^ i)
  let b := (r ^ i).gcdB (s ^ i)
  have hbez : (r : ℤ) ^ i * a + (s : ℤ) ^ i * b = 1 := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
      (hcop.pow i i).gcd_eq_one, Int.natCast_one]
  refine ⟨a * x + b * y, ?_⟩
  simp only [shift] at hx hy
  linear_combination a * hx + b * hy - D i * hbez

/-- B is the nonconstant part in the variable mt of a physical correction A. -/
def Normal (d m : ℕ) (A B : Coeff) : Prop :=
  Degree d B ∧ ∀ i, 0 < i → i ≤ d → A i = (m : ℤ) ^ i * B i

lemma Level.normal (h : Level d m A) : ∃ B, Normal d m A B := by
  choose f hf using fun i : ℕ => show ∃ b : ℤ,
      (0 < i → i ≤ d → A i = (m : ℤ) ^ i * b) ∧ (d < i → b = 0) from by
    by_cases hi : 0 < i ∧ i ≤ d
    · obtain ⟨b, hb⟩ := h i hi.1 hi.2
      exact ⟨b, fun _ _ => hb, fun hd => (not_lt.mpr hi.2 hd).elim⟩
    exact ⟨0, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim, fun _ => rfl⟩
  exact ⟨f, fun i => (hf i).2, fun i => (hf i).1⟩

lemma Normal.level (h : Normal d m A B) : Level d m A :=
  fun i hi hd => ⟨B i, h.2 i hi hd⟩

namespace Geometry

variable {α ι : Type*} (F : Geometry α ι) (m : ℕ) (τ : α → Coeff)

/-- Comparison with central coefficients normalized after the correction by `τ`. -/
def At (C : ℝ) (u v : Pt α) (c : Hor ι) (B : Coeff) : Prop :=
  ∃ A, F.Comp C u v c A ∧ Normal F.pos.d m (A + shift v.2 (τ u.1) - shift u.2 (τ v.1)) B

/-- Branch whose corrected central coefficients satisfy the level condition. -/
def Via (C : ℝ) (u v : Pt α) (a : ℕ) (c : Hor ι) : Prop :=
  ∃ D, F.Branch C u v a c D ∧
    Level F.pos.d m (D + shift (v.2 * a) (τ u.1) - shift (u.2 * a) (τ v.1))

variable {m τ F} {C : ℝ} {u v w : Pt α} {c e f : Hor ι}

lemma At.reverse (h : F.At m τ C u v c B) : F.At m τ C v u (-c) (-B) := by
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨-A, F.reverse hA, fun i hi => by simp [hB.1 i hi], ?_⟩
  intro i hi hd
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  have h := hB.2 i hi hd
  simp only [Pi.sub_apply, Pi.add_apply] at h
  linear_combination -h

lemma At.two (hC : C ≤ F.limit) (hu : u.2 ∈ F.pos.P) (hv : v.2 ∈ F.pos.P)
    (hw : w.2 ∈ F.pos.P) (h : F.At m τ C u w c A) (k : F.At m τ C v w e B) :
    F.Via m τ C u v w.2 (c - e) := by
  obtain ⟨D, hD, hA⟩ := h
  obtain ⟨L, hL, hB⟩ := k
  refine ⟨_, F.two hC hu hv hw hD hL, ?_⟩
  convert (hA.level.scale v.2).sub (hB.level.scale u.2) using 1
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, shift, Nat.cast_mul, mul_pow]
  ring

lemma At.three {x x' y y' : α} {p q r s : ℕ} (hC : C ≤ F.limit)
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P) (hs : s ∈ F.pos.P)
    (h : F.At m τ C (x, p) (y, q) c D) (k : F.At m τ C (x', p) (y', q) e B)
    (l : F.At m τ C (x, r) (x', s) f A) :
    F.Via m τ C (y, r) (y', s) p (f - c + e) := by
  obtain ⟨D', hD, h₁⟩ := h
  obtain ⟨B', hB, h₂⟩ := k
  obtain ⟨A', hA, h₃⟩ := l
  refine ⟨_, F.three hC hp hq hr hs hD hB hA, ?_⟩
  convert ((h₃.level.scale q).sub (h₁.level.scale s)).add (h₂.level.scale r) using 1
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, shift, Nat.cast_mul, mul_pow]
  ring

lemma Via.descend {a b : ℕ} (hC : C ≤ F.limit)
    (ha : a ∈ F.pos.P) (hb : b ∈ F.pos.P) (hne : a ≠ b)
    (h : F.Via m τ C u v a c) (k : F.Via m τ C u v b c) :
    ∃ e D, F.At m τ (F.grow C) u v e D := by
  obtain ⟨A, hA, h₁⟩ := h
  obtain ⟨B, hB, h₂⟩ := k
  obtain ⟨e, D, hD, he⟩ := F.descend hC ha hb hne hA hB
  suffices hl : Level F.pos.d m (D + shift v.2 (τ u.1) - shift u.2 (τ v.1)) by
    obtain ⟨D', hD'⟩ := hl.normal
    exact ⟨e, D', D, hD, hD'⟩
  apply Level.of_coprime_scales (r := a) (s := b) _ _
    ((Nat.coprime_primes (F.pos.prime _ ha) (F.pos.prime _ hb)).mpr hne)
  · intro i hi hd
    convert h₁ i hi hd using 1
    simp only [Pi.sub_apply, Pi.add_apply, shift, Nat.cast_mul, mul_pow, (he i hi hd).1]
    ring
  intro i hi hd
  convert h₂ i hi hd using 1
  simp only [Pi.sub_apply, Pi.add_apply, shift, Nat.cast_mul, mul_pow, (he i hi hd).2]
  ring

end Geometry
end Chowla.CentralLift

end

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι}

/-- Comparison system obtained by transporting the geometry to level `m`. -/
def Geometry.system (F : Geometry α ι) (m : ℕ) (τ : α → Coeff) : System α ι where
  pos := F.pos
  base := F.base
  limit := F.limit
  grow := F.grow
  base_ge := F.base_ge
  grows := F.grows
  monotone := F.monotone
  Comp := F.At m τ
  degree := fun {_ _ _ _ _} h => h.choose_spec.2.1
  location := fun {_ _ _ _ _} h => F.location h.choose_spec.1
  extend := by
    rintro _ _ _ _ _ _ ⟨D, hD, h⟩ hle
    exact ⟨D, F.extend hD hle, h⟩
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := F.Via m τ
  palette := F.palette
  J := F.J
  J₀ := F.J₀
  colors := fun {_ _ _ _ _} hC h => F.colors hC h.choose_spec.1
  color_cap := F.color_cap
  initial_cap := F.initial_cap
  two := fun {_ _ _ _ _ _ _ _} hC hu hv hw h k => Geometry.At.two hC hu hv hw h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hC hp hq hr hs h k l => Geometry.At.three hC hp hq hr
    hs h k l
  descend := fun {_ _ _ _ _ _} hC ha hb hne h k => Geometry.Via.descend hC ha hb hne h k

namespace Separation
variable (S : Separation F) {m : ℕ} {τ : α → Coeff}

/-- The physical coordinates are recovered by adding the two endpoint
corrections. At internal vertices these cancel exactly. -/
def Route (m : ℕ) (τ : α → Coeff) (n : ℕ) (x y : α) (a b : ℕ) (B : Coeff) : Prop :=
  ∃ A, S.Path n x y a b A ∧ ∀ i, 0 < i → i ≤ F.pos.d →
    (A + shift a (τ x) - shift b (τ y)) i = (m : ℤ) ^ i * B i

lemma one_route {x y : α} {p q r : ℕ} {c : Hor ι} {B : Coeff}
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P)
    (h : F.At m τ F.limit (x, p) (y, q) c B) :
    S.Route m τ 1 x y (q * r) (p * r) (shift r B) := by
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨_, S.one hp hq hr hA, ?_⟩
  intro i hi hd
  have he := hB.2 i hi hd
  simp only [Pi.sub_apply, Pi.add_apply, shift, Nat.cast_mul, mul_pow] at he ⊢
  linear_combination (r : ℤ) ^ i * he

lemma append_route {n a b d : ℕ} {x y z : α} {A B : Coeff} (hn : n ≤ 2)
    (h : S.Route m τ n x y a b A) (k : S.Route m τ 1 y z b d B) :
    S.Route m τ (n + 1) x z a d (A + B) := by
  obtain ⟨D, hD, hA⟩ := h
  obtain ⟨L, hL, hB⟩ := k
  refine ⟨_, S.append hn hD hL, ?_⟩
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

lemma unique_route {n p q b : ℕ} {x y : α} {A B : Coeff}
    (hm : 0 < m) (hn : n ≤ 3) (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P)
    (hxp : p ∉ S.bad x) (hxq : q ∉ S.bad x)
    (h : S.Route m τ 1 x y (p * q) b A) (k : S.Route m τ n x y (p * q) b B) :
    ∀ i, 0 < i → i ≤ F.pos.d → A i = B i := by
  obtain ⟨D, hD, hA⟩ := h
  obtain ⟨L, hL, hB⟩ := k
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply, Pi.add_apply, S.unique hn hp hq hxp hxq hD hL i hi hd] at h₁
  exact mul_left_cancel₀ (show (m : ℤ) ^ i ≠ 0 by positivity) (h₁.symm.trans h₂)

/-- The same forbidden sets serve at all levels. -/
def marks (m : ℕ) (hm : 0 < m) (τ : α → Coeff) : Marked (F.system m τ) where
  bad := S.bad
  Path := S.Route m τ
  one := fun {_ _ _ _ _ _ _} hp hq hr h => S.one_route hp hq hr h
  append := fun {_ _ _ _ _ _ _ _ _} hn h k => S.append_route hn h k
  unique := fun {_ _ _ _ _ _ _ _} hn hp hq hxp hxq h k => S.unique_route hm hn hp hq hxp hxq h k

end Separation
end Chowla.CentralLift
