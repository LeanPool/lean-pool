/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def

/-! # Database of Ring Theory logic entry 000248 -/

@[expose] public section

universe u

namespace DartLean

namespace T248Aux

open MulOpposite

variable {R : Type u} [Ring R]

/-- Membership in a principal **right** ideal `a * R`, transported to `Rᵐᵒᵖ`: submodules of
`Rᵐᵒᵖ` over `Rᵐᵒᵖ` are exactly the right ideals of `R`, and `Rᵐᵒᵖ ∙ op a` is `op (a * R)`. -/
theorem T248_mem_span_op (a x : R) :
    op x ∈ (Submodule.span Rᵐᵒᵖ {op a} : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) ↔ ∃ r : R, x = a * r := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.unop, by simpa [smul_eq_mul, eq_comm] using congrArg MulOpposite.unop hc⟩
  · rintro ⟨r, rfl⟩
    exact ⟨op r, by simp [smul_eq_mul]⟩

/-- **Brauer's lemma** for a semiprime ring: if `A` is a minimal right ideal of `R` (an atom of
the submodule lattice of `Rᵐᵒᵖ`) and `R` is semiprime, then `A = e * R` for a nonzero idempotent
`e`, and `e * R * e` is a division ring — the last fact is packaged as "every nonzero `u` with
`e * u = u = u * e` has a right inverse relative to `e`".

Sketch: pick `0 ≠ a ∈ A`; semiprimeness gives `r` with `a * r * a ≠ 0`. Put `b := a * r`, so
`b * a ≠ 0` and `b * a ∈ A`, hence minimality gives `(b * a) * R = A ∋ b`, i.e. `b = b * a * t`.
Then `e := a * t ∈ A` satisfies `b * e = b`, and `{x ∈ A | b * x = 0}` is a right ideal properly
contained in `A` (it misses `e`), hence zero; since `b * (e * e - e) = 0` and `e * e - e ∈ A`,
`e` is idempotent, and `e ≠ 0` because `b * e = b ≠ 0`. Finally for `0 ≠ u = e * u = u * e` we
have `u ∈ e * R ⊆ A`, so `u * R = A ∋ e`, giving `w` with `u * w = e`. -/
theorem T248_exists_idem (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (A : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) (hA : IsAtom A) :
    ∃ e : R, e * e = e ∧ e ≠ 0 ∧
      ∀ u : R, u ≠ 0 → e * u = u → u * e = u → ∃ w : R, u * w = e := by
  -- `A` is a right ideal: closed under right multiplication.
  have hmem_mul : ∀ x r : R, op x ∈ A → op (x * r) ∈ A := by
    intro x r hx
    have := A.smul_mem (op r) hx
    simpa [smul_eq_mul, ← MulOpposite.op_mul] using this
  -- Minimality: every nonzero element of `A` generates `A` as a right ideal.
  have hspan : ∀ x : R, op x ∈ A → x ≠ 0 →
      (Submodule.span Rᵐᵒᵖ {op x} : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) = A := by
    intro x hx hx0
    have hle : (Submodule.span Rᵐᵒᵖ {op x} : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) ≤ A :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hx
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hA.2 _ hlt) (by simpa [Submodule.span_singleton_eq_bot] using hx0)
    · exact heq
  -- Pick a nonzero element `a` of `A`.
  obtain ⟨X, hXA, hX0⟩ := (Submodule.ne_bot_iff A).mp hA.1
  obtain ⟨a, rfl⟩ : ∃ a : R, op a = X := ⟨X.unop, rfl⟩
  have ha0 : a ≠ 0 := by simpa using hX0
  -- Semiprimeness: `a * r * a ≠ 0` for some `r`.
  have hex : ¬ ∀ r : R, a * r * a = 0 := fun hc ↦ ha0 (hsemi a hc)
  push Not at hex
  obtain ⟨r, hr⟩ := hex
  -- `b := a * r` lies in `A` and satisfies `b * a ≠ 0`.
  have hbA : op (a * r) ∈ A := hmem_mul a r hXA
  have hba : (a * r) * a ≠ 0 := hr
  have hb0 : a * r ≠ 0 := by
    intro h; exact hba (by rw [h, zero_mul])
  have hbaA : op ((a * r) * a) ∈ A := by
    have := hmem_mul a (r * a) hXA
    rwa [← mul_assoc] at this
  -- Minimality applied to `b * a`: it generates `A`, which contains `b`.
  obtain ⟨t, ht⟩ := (T248_mem_span_op _ _).mp
    (by rw [hspan _ hbaA hba]; exact hbA : op (a * r) ∈ Submodule.span Rᵐᵒᵖ {op ((a * r) * a)})
  -- `e := a * t` is a right identity for `b` and lies in `A`.
  have heA : op (a * t) ∈ A := hmem_mul a t hXA
  have hbe : (a * r) * (a * t) = a * r := by rw [← mul_assoc]; exact ht.symm
  have he0 : a * t ≠ 0 := by
    intro h; exact hb0 (by rw [← hbe, h, mul_zero])
  -- The right ideal `{x ∈ A | b * x = 0}` is proper in `A`, hence zero.
  set f := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op (a * r)) with hf
  have hfapp : ∀ x : R, f (op x) = op ((a * r) * x) := by
    intro x
    simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul, ← MulOpposite.op_mul]
  have hJlt : A ⊓ LinearMap.ker f < A := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hEq
    have hmem : op (a * t) ∈ A ⊓ LinearMap.ker f := by rw [hEq]; exact heA
    have hker := (Submodule.mem_inf.mp hmem).2
    rw [LinearMap.mem_ker, hfapp, hbe] at hker
    exact hb0 ((MulOpposite.op_eq_zero_iff _).mp hker)
  have hJbot : A ⊓ LinearMap.ker f = ⊥ := hA.2 _ hJlt
  -- `e * e - e` lies in that ideal, so `e` is idempotent.
  have hidem : (a * t) * (a * t) = a * t := by
    have hmem : op ((a * t) * (a * t) - a * t) ∈ A ⊓ LinearMap.ker f := by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · have h1 : op ((a * t) * (a * t)) ∈ A := hmem_mul _ (a * t) heA
        simpa [MulOpposite.op_sub] using A.sub_mem h1 heA
      · rw [LinearMap.mem_ker, hfapp]
        have : (a * r) * ((a * t) * (a * t) - a * t) = 0 := by
          rw [mul_sub, ← mul_assoc, hbe, hbe, sub_self]
        rw [this]; simp
    rw [hJbot] at hmem
    have : (a * t) * (a * t) - a * t = 0 :=
      (MulOpposite.op_eq_zero_iff _).mp ((Submodule.mem_bot _).mp hmem)
    exact sub_eq_zero.mp this
  refine ⟨a * t, hidem, he0, ?_⟩
  -- `e * R * e` is a division ring: a nonzero `u` in it generates `A`, which contains `e`.
  intro u hu0 heu hue
  have huA : op u ∈ A := by
    have := hmem_mul (a * t) u heA
    rwa [heu] at this
  obtain ⟨w, hw⟩ := (T248_mem_span_op _ _).mp
    (by rw [hspan _ huA hu0]; exact heA : op (a * t) ∈ Submodule.span Rᵐᵒᵖ {op u})
  exact ⟨w, hw.symm⟩

end T248Aux

variable {R : Type u} [Ring R]

open T248Aux in
/-- DART `LOG_000248`: a **semiprime** ring with nonzero **right** socle has nonzero **left**
socle. (Classically: in a semiprime ring the left and right socles coincide — Lam, *Lectures on
Modules and Rings*, §11.)

`P100` is a plain (non-symmetric) `RingProperty`, so the two sides really are different
predicates here: `P100.right R` is `P100.left Rᵐᵒᵖ`, i.e. `R` has a minimal right ideal, and
`P100.left R` says it has a minimal left ideal.

Proof: a nonzero socle means an atom `A` of the submodule lattice, i.e. a minimal right ideal.
Brauer's lemma (`T248_exists_idem`) turns it into a nonzero idempotent `e` with `A = e * R` and
`e * R * e` a division ring (every nonzero `u = e * u = u * e` has a right inverse relative to
`e`; the two-sided inverse follows formally). Then `R ∙ e = R * e` is a minimal *left* ideal: if
`0 ≠ x ∈ R * e` then `x * e = x`, semiprimeness gives `t` with `x * t * x ≠ 0`, so
`u := e * t * x` is a nonzero element of `e * R * e`, and `v * u = e` for some `v` exhibits
`e = (v * e * t) • x` — so any nonzero submodule of `R ∙ e` already contains `e`, hence is all of
`R ∙ e`. -/
@[dart_ring_theorem]
theorem T248 : P100.right R ∧ P11 R → P100.left R := by
  rintro ⟨hsoc, hsemi⟩
  dsimp [P100, P11, RingProperty.left, RingProperty.right] at hsoc hsemi ⊢
  -- A nonzero right socle gives a minimal right ideal `A`.
  rw [Ring.socle_def, sSup_eq_bot] at hsoc
  push Not at hsoc
  obtain ⟨A, hAsimple, hAne⟩ := hsoc
  have hAtom : IsAtom A := isSimpleModule_iff_isAtom.mp hAsimple
  obtain ⟨e, hidem, he0, hinv⟩ := T248_exists_idem hsemi A hAtom
  -- Upgrade the right inverse in `e * R * e` to a two-sided one.
  have hinv' : ∀ u : R, u ≠ 0 → e * u = u → u * e = u → ∃ v : R, v * u = e := by
    intro u hu0 heu hue
    obtain ⟨w, hw⟩ := hinv u hu0 heu hue
    have h1 : u * (e * w * e) = e := by
      simp only [← mul_assoc, hue]
      rw [hw, hidem]
    have hw0 : e * w * e ≠ 0 := fun h ↦ he0 (by rw [← h1, h, mul_zero])
    have hew : e * (e * w * e) = e * w * e := by
      simp only [← mul_assoc, hidem]
    have hwe : (e * w * e) * e = e * w * e := by
      rw [mul_assoc, hidem]
    obtain ⟨z, hz⟩ := hinv _ hw0 hew hwe
    refine ⟨e * w * e, ?_⟩
    have hu : u = e * z := by
      calc u = u * e := hue.symm
        _ = u * ((e * w * e) * z) := by rw [hz]
        _ = (u * (e * w * e)) * z := (mul_assoc _ _ _).symm
        _ = e * z := by rw [h1]
    calc (e * w * e) * u = (e * w * e) * (e * z) := by rw [← hu]
      _ = ((e * w * e) * e) * z := (mul_assoc _ _ _).symm
      _ = (e * w * e) * z := by rw [hwe]
      _ = e := hz
  -- `R ∙ e` is a minimal left ideal.
  have hatom : IsAtom (Submodule.span R {e} : Submodule R R) := by
    constructor
    · simpa [Submodule.span_singleton_eq_bot] using he0
    · intro b hb
      by_contra hbne
      obtain ⟨x, hxb, hx0⟩ := (Submodule.ne_bot_iff b).mp hbne
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hb.le hxb)
      have hxe : x * e = x := by
        rw [← hc]; simp [smul_eq_mul, mul_assoc, hidem]
      have hex : ¬ ∀ t : R, x * t * x = 0 := fun hcon ↦ hx0 (hsemi x hcon)
      push Not at hex
      obtain ⟨t, ht⟩ := hex
      have hu0 : e * t * x ≠ 0 := by
        intro h
        refine ht ?_
        calc x * t * x = (x * e) * t * x := by rw [hxe]
          _ = x * (e * t * x) := by simp [mul_assoc]
          _ = 0 := by rw [h, mul_zero]
      have heu : e * (e * t * x) = e * t * x := by
        simp only [← mul_assoc, hidem]
      have hue : (e * t * x) * e = e * t * x := by
        rw [mul_assoc, hxe]
      obtain ⟨v, hv⟩ := hinv' _ hu0 heu hue
      have hemem : e ∈ b := by
        have hrw : (v * (e * t)) • x = e := by
          rw [smul_eq_mul, mul_assoc]; exact hv
        exact hrw ▸ b.smul_mem _ hxb
      exact absurd (le_antisymm hb.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hemem)) hb.ne
  -- Hence the left socle is nonzero.
  intro hbot
  exact hatom.1 (le_bot_iff.mp (hbot ▸ TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)))

end DartLean
