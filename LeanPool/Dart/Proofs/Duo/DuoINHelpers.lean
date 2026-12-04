/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P84.Def
public import LeanPool.Dart.Proofs.RingProperties.P91.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def
public import LeanPool.Dart.Proofs.RingProperties.P106.Def
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Left duo, right Ikeda–Nakayama rings

Elementwise toolkit for rings that are **left duo** (`P84.left`: every left ideal is two-sided)
and **right IN** (`P106.right`: `l(T ⊓ T') = l(T) + l(T')` for right ideals `T`, `T'`).
Right ideals of `R` are left ideals of `Rᵐᵒᵖ`; every statement below is phrased in `R` itself.

* `DuoIN.rightIN` — the right IN identity, unfolded into `R`.
* `DuoIN.inf_ne_bot_of_isLocalRing` — a local right IN ring is right uniform.
* `DuoIN.exists_mul_eq_mul_ne_zero` — a local left duo right IN ring is left uniform:
  `Ry ⊓ Rw ≠ 0` for `y, w ≠ 0`.
* `DuoIN.exists_ne_zero_mul_nonunit_eq_zero` — nonzero right socle in a local ring gives `s ≠ 0`
  with `s j = 0` for every nonunit `j` (`l(J) ≠ 0`, the right Kasch condition).
* `DuoIN.rightDual_of_isLocalRing` — Camillo–Nicholson–Yousif 2000, Lemma 9, in the local left
  duo case: such a ring with nonzero right socle is right dual, `r(l(T)) = T`.
* `DuoIN.rightDuo_of_rightDual` — left duo ∧ right dual ⟹ right duo.
-/

@[expose] public section



universe u

namespace DartLean

namespace DuoIN

open MulOpposite

variable {R : Type u} [Ring R]

/-- Right IN (`P106.right`), unfolded into `R`: if `a` left-annihilates `T ⊓ T'` (right ideals,
given as left ideals of `Rᵐᵒᵖ`), then `a = b + c` with `b T = 0` and `c T' = 0`. -/
theorem rightIN (h : P106.right R) (T T' : Ideal Rᵐᵒᵖ) (a : R)
    (ha : ∀ x ∈ T ⊓ T', a * x.unop = 0) :
    ∃ b c : R, (∀ x ∈ T, b * x.unop = 0) ∧ (∀ x ∈ T', c * x.unop = 0) ∧ a = b + c := by
  obtain ⟨b, c, hb, hc, habc⟩ := (h T T' (op a)).mp fun x hx => by
    apply unop_injective
    simpa using ha x hx
  refine ⟨b.unop, c.unop, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simpa using congrArg unop (hb x hx)
  · simpa using congrArg unop (hc x hx)
  · rw [← unop_add, ← habc, unop_op]

/-- A two-sided left ideal of `R`, seen as a right ideal (a left ideal of `Rᵐᵒᵖ`). -/
def toOp (B : Ideal R) [B.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {z | z.unop ∈ B}
  add_mem' ha hb := B.add_mem ha hb
  zero_mem' := B.zero_mem
  smul_mem' r z hz := by
    change z.unop * r.unop ∈ B
    exact Ideal.mul_mem_right _ _ hz

theorem mem_toOp {B : Ideal R} [B.IsTwoSided] {z : Rᵐᵒᵖ} : z ∈ toOp B ↔ z.unop ∈ B := Iff.rfl

/-- Membership in the principal right ideal `yR`, i.e. `Ideal.span {op y}` in `Rᵐᵒᵖ`. -/
theorem mem_span_op {y : R} {z : Rᵐᵒᵖ} :
    z ∈ Ideal.span ({op y} : Set Rᵐᵒᵖ) ↔ ∃ r : R, z.unop = y * r := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.unop, by simp⟩
  · rintro ⟨r, hr⟩
    exact ⟨op r, by apply unop_injective; simp [hr]⟩

section Local

variable [IsLocalRing R]

/-- **A local right IN ring is right uniform** (Camillo–Nicholson–Yousif 2000, Cor. 4, in the
local case): if `T ⊓ T' = 0` then right IN gives `1 = b + c` with `b T = 0`, `c T' = 0`; for
`T, T' ≠ 0` both `b` and `c` are nonunits, impossible in a local ring. -/
theorem inf_ne_bot_of_isLocalRing (h106 : P106.right R) {T T' : Ideal Rᵐᵒᵖ}
    (hT : T ≠ ⊥) (hT' : T' ≠ ⊥) : T ⊓ T' ≠ ⊥ := by
  intro hbot
  obtain ⟨b, c, hb, hc, hbc⟩ := rightIN h106 T T' 1 fun x hx => by
    rw [hbot, Submodule.mem_bot] at hx
    simp [hx]
  obtain ⟨t, htT, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  obtain ⟨t', htT', ht0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT'
  have hbn : ¬ IsUnit b := fun hu =>
    ht0 (unop_injective (by simpa using hu.mul_right_eq_zero.mp (hb t htT)))
  have hcn : ¬ IsUnit c := fun hu =>
    ht0' (unop_injective (by simpa using hu.mul_right_eq_zero.mp (hc t' htT')))
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hbc.symm with hu | hu
  · exact hbn hu
  · exact hcn hu

/-- **A local left duo right IN ring is left uniform**: for `y, w ≠ 0` the (two-sided, by left
duo) ideals `Ry` and `Rw` meet nontrivially, by right uniformity. -/
theorem exists_mul_eq_mul_ne_zero (h84 : P84.left R) (h106 : P106.right R) {y w : R}
    (hy : y ≠ 0) (hw : w ≠ 0) : ∃ p q : R, p * y = q * w ∧ p * y ≠ 0 := by
  have : (Ideal.span ({y} : Set R)).IsTwoSided := h84 _
  have : (Ideal.span ({w} : Set R)).IsTwoSided := h84 _
  have hne : ∀ v : R, v ≠ 0 → ∀ [(Ideal.span ({v} : Set R)).IsTwoSided],
      toOp (Ideal.span ({v} : Set R)) ≠ ⊥ := fun v hv _ hc => by
    have : op v ∈ toOp (Ideal.span ({v} : Set R)) := mem_toOp.mpr (Ideal.mem_span_singleton_self v)
    rw [hc, Submodule.mem_bot] at this
    exact hv (op_injective (by simpa using this))
  obtain ⟨z, ⟨hzy, hzw⟩, hz0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (inf_ne_bot_of_isLocalRing h106 (hne y hy) (hne w hw))
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp (mem_toOp.mp hzy)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (mem_toOp.mp hzw)
  refine ⟨p, q, hp.trans hq.symm, ?_⟩
  rw [hp]
  exact fun h => hz0 (unop_injective (by simpa using h))

/-- **Nonzero right socle in a local ring gives `l(J) ≠ 0`**: a minimal right ideal `sR` has
`sJ ⊊ sR` (else `s = s j a` with `1 - j a` a unit), so `s J = 0`. -/
theorem exists_ne_zero_mul_nonunit_eq_zero (h100 : P100.right R) :
    ∃ s : R, s ≠ 0 ∧ ∀ j : R, ¬ IsUnit j → s * j = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : Ideal Rᵐᵒᵖ, IsAtom L := by
    by_contra h
    push Not at h
    exact h100 (by
      rw [Ring.socle_def]
      exact sSup_eq_bot.mpr fun L hL => (h L (isSimpleModule_iff_isAtom.mp hL)).elim)
  obtain ⟨s, hsL, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  refine ⟨s.unop, fun h => hs0 (unop_injective (by simpa using h)), fun j hj => ?_⟩
  by_contra hsj
  have hmem : op j * s ∈ L := L.smul_mem (op j) hsL
  have hle : Ideal.span ({op j * s} : Set Rᵐᵒᵖ) ≤ L := (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hne : Ideal.span ({op j * s} : Set Rᵐᵒᵖ) ≠ ⊥ := fun hc => hsj (by
    have := Ideal.span_singleton_eq_bot.mp hc
    simpa using congrArg unop this)
  have heq := (hL.le_iff.mp hle).resolve_left hne
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (heq ▸ hsL : s ∈ _)
  -- `s.unop = s.unop * (j * a.unop)`
  have h1 : s.unop * (1 - j * a.unop) = 0 := by
    have := congrArg unop ha
    simp only [unop_mul, unop_op] at this
    rw [mul_sub, mul_one, ← mul_assoc, this, sub_self]
  have hja : ¬ IsUnit (j * a.unop) := fun hu => hj (IsLocalRing.isUnit_left_of_isUnit_mul hu)
  have hu : IsUnit (1 - j * a.unop) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel 1 (j * a.unop)) with h | h
    · exact h
    · exact absurd h hja
  exact hs0 (unop_injective (by simpa using hu.mul_left_eq_zero.mp h1))

/-- **Camillo–Nicholson–Yousif 2000, Lemma 9, local left duo case.**  A local, left duo, right
IN ring with a nonzero `s` such that `s J = 0` (right Kasch) is right dual: `r(l(T)) = T` for
    every right ideal `T`.

For `y ∈ r(l(T)) ∖ T` put `K = {k : y k ∈ T}`, a proper right ideal, so `K ⊆ J`.  Right IN for
`T` and `yR` (whose meet is `yK`) gives `l(yK) = l(y)`.  Take `s ≠ 0` with `s J = 0`; left
uniformity gives `0 ≠ p y = q s`, and then `p y K = q s K = 0`, so `p ∈ l(yK) = l(y)`: a
contradiction. -/
theorem rightDual_of_kasch (h84 : P84.left R) (h106 : P106.right R)
    (hK : ∃ s : R, s ≠ 0 ∧ ∀ j : R, ¬ IsUnit j → s * j = 0) : P91.right R := by
  intro B
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  by_contra hxB
  -- `y₀ = x.unop` left-annihilated by everything that left-annihilates `B`
  have hlB : ∀ b : R, (∀ t ∈ B, b * t.unop = 0) → b * x.unop = 0 := fun b hb => by
    have := hx (op b) fun t ht => by apply unop_injective; simpa using hb t ht
    simpa using congrArg unop this
  let K : Ideal Rᵐᵒᵖ :=
    { carrier := {k | k * x ∈ B}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, add_mul] at *; exact B.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, zero_mul]; exact B.zero_mem
      smul_mem' := fun r k hk => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *; exact B.smul_mem r hk }
  have hmemK : ∀ k : Rᵐᵒᵖ, k ∈ K ↔ k * x ∈ B := fun k => Iff.rfl
  -- `l(yK) = l(y)`
  have hlyK : ∀ p : R, (∀ k ∈ K, p * (x.unop * k.unop) = 0) → p * x.unop = 0 := by
    intro p hp
    obtain ⟨b, c, hb, hc, rfl⟩ := rightIN h106 B (Ideal.span {x}) p fun z ⟨hzB, hzx⟩ => by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hzx
      simpa using hp k ((hmemK k).mpr hzB)
    rw [add_mul, hlB b hb, hc x (Ideal.mem_span_singleton_self x), add_zero]
  -- `K ⊆ J`
  have hKJ : ∀ k ∈ K, ¬ IsUnit k.unop := fun k hk hu => hxB (by
    have hu' : IsUnit k := isUnit_unop.mp hu
    obtain ⟨v, rfl⟩ := hu'
    have := B.smul_mem (↑v⁻¹ : Rᵐᵒᵖ) ((hmemK _).mp hk)
    simpa [smul_eq_mul, ← mul_assoc] using this)
  obtain ⟨s, hs0, hsJ⟩ := hK
  have hx0 : x.unop ≠ 0 := fun h => hxB (by
    rw [show x = 0 from unop_injective (by simpa using h)]; exact B.zero_mem)
  obtain ⟨p, q, hpq, hp0⟩ := exists_mul_eq_mul_ne_zero h84 h106 hx0 hs0
  apply hp0
  apply hlyK p
  intro k hk
  rw [← mul_assoc, hpq, mul_assoc, hsJ _ (hKJ k hk), mul_zero]

/-- `rightDual_of_kasch` with the right Kasch element supplied by a nonzero right socle. -/
theorem rightDual_of_isLocalRing (h84 : P84.left R) (h106 : P106.right R)
    (h100 : P100.right R) : P91.right R :=
  rightDual_of_kasch h84 h106 (exists_ne_zero_mul_nonunit_eq_zero h100)

end Local

/-- **Left duo ∧ right dual ⟹ right duo.**  A right ideal `T = r(l(T))` is two-sided because
`l(T)` is a left ideal, hence two-sided by left duo. -/
theorem rightDuo_of_rightDual (h84 : P84.left R) (h91 : P91.right R) : P84.right R := by
  intro I
  let L : Ideal R :=
    { carrier := {z | ∀ c ∈ I, z * c.unop = 0}
      add_mem' := fun ha hb c hc => by simp only [Set.mem_ofPred_eq] at *; rw [add_mul, ha c hc,
        hb c hc, add_zero]
      zero_mem' := fun c _ => zero_mul _
      smul_mem' := fun r z hz c hc => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
        rw [mul_assoc, hz c hc, mul_zero] }
  have : L.IsTwoSided := h84 L
  constructor
  intro a b ha
  have hI := h91 I
  rw [← SetLike.mem_coe, ← hI] at ha ⊢
  intro y hy
  have hyL : y.unop ∈ L := fun c hc => by simpa using congrArg unop (hy c hc)
  have hyb : y.unop * b.unop ∈ L := Ideal.mul_mem_right _ _ hyL
  have := ha (b * y) fun c hc => by
    apply unop_injective
    simpa [mul_assoc] using hyb c hc
  rw [mul_assoc]
  exact this

end DuoIN

end DartLean
