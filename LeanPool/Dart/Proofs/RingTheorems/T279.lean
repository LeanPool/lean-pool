/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def

/-! # Database of Ring Theory logic entry 000279 -/

@[expose] public section

universe u

namespace DartLean

namespace T279Aux

variable {R : Type u} [Ring R]

/-- `R` is a division ring exactly when `⊤` is an atom of the lattice of left ideals, i.e. `R`
has no left ideals other than `0` and `R` (and is nontrivial).

The `→` direction goes through `IsDivisionRing.toDivisionRing`: over a `DivisionRing` the
submodule lattice of `R` is an `IsSimpleOrder` (`IsSimpleModule R R`), so `isAtom_top` applies.

The `←` direction uses the standard fact that a ring in which every nonzero element has a *left*
inverse is already a division ring: if `r * a = 1` then `r ≠ 0`, so `s * r = 1` for some `s`, and
`s = s * (r * a) = (s * r) * a = a`, whence `a * r = 1`. -/
theorem T279_isDivisionRing_iff_isAtom_top :
    IsDivisionRing R ↔ IsAtom (⊤ : Submodule R R) := by
  constructor
  · intro h
    let _ := h.toDivisionRing
    exact isAtom_top
  · intro h
    have hnt : Nontrivial R := by
      rcases subsingleton_or_nontrivial R with _ | hn
      · exact absurd (Submodule.eq_bot_iff _ |>.mpr fun x _ => Subsingleton.elim x 0) h.1
      · exact hn
    -- Every nonzero element generates `⊤` as a left ideal, hence has a left inverse.
    have hleft : ∀ x : R, x ≠ 0 → ∃ r : R, r * x = 1 := by
      intro x hx
      have hspan : (Submodule.span R {x} : Submodule R R) = ⊤ := by
        by_contra hc
        have hbot := h.2 _ (lt_of_le_of_ne le_top hc)
        rw [Submodule.span_singleton_eq_bot] at hbot
        exact hx hbot
      have hone : (1 : R) ∈ Submodule.span R {x} := hspan ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hone
      exact ⟨r, by simpa [smul_eq_mul] using hr⟩
    refine ⟨hnt, fun a ha => ?_⟩
    obtain ⟨r, hr⟩ := hleft a ha
    have hr0 : r ≠ 0 := fun h0 => one_ne_zero (by rw [← hr, h0, zero_mul])
    obtain ⟨s, hs⟩ := hleft r hr0
    have hsa : s = a := by
      calc s = s * (r * a) := by rw [hr, mul_one]
        _ = (s * r) * a := (mul_assoc _ _ _).symm
        _ = a := by rw [hs, one_mul]
    exact ⟨⟨a, r, hsa ▸ hs, hr⟩, rfl⟩

/-- A **domain** with a nonzero left socle is a division ring.

A nonzero socle supplies a minimal left ideal `p` (an atom of `Submodule R R`). Pick `0 ≠ a ∈ p`.
Since `R` is a domain, `a * a ≠ 0`, and `a * a ∈ p`, so minimality forces
`R ∙ (a * a) = p ∋ a`; writing `a = r * (a * a)` gives `(1 - r * a) * a = 0`, hence `r * a = 1`
by cancellation. So `a` has a left inverse, `R ∙ a = ⊤`, and `R ∙ a = p` by minimality again —
i.e. `p = ⊤` is itself an atom, which is exactly `IsDivisionRing R`. -/
theorem T279_isDivisionRing_of_socle [IsDomain R] (h : P100.left R) : IsDivisionRing R := by
  dsimp [P100, RingProperty.left] at h
  -- A nonzero socle means some simple (= minimal) left ideal `p` is nonzero.
  obtain ⟨p, hp, hpne⟩ : ∃ p : Submodule R R, IsSimpleModule R p ∧ p ≠ ⊥ := by
    by_contra hc
    push Not at hc
    exact h (by rw [Ring.socle_def]; exact sSup_eq_bot.mpr fun p hp => hc p hp)
  have hatom : IsAtom p := isSimpleModule_iff_isAtom.mp hp
  obtain ⟨a, hap, ha0⟩ : ∃ a ∈ p, a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hpne (le_bot_iff.mp fun x hx => hc x hx)
  -- Minimality: any nonzero element of `p` generates `p`.
  have hgen : ∀ x : R, x ∈ p → x ≠ 0 → (Submodule.span R {x} : Submodule R R) = p := by
    intro x hx hx0
    rcases lt_or_eq_of_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) with hlt | heq
    · exact absurd (hatom.2 _ hlt) (by simpa [Submodule.span_singleton_eq_bot] using hx0)
    · exact heq
  -- `a * a` is a nonzero element of `p`, so it generates `p`, which contains `a`.
  have haa : a * a ∈ p := by simpa [smul_eq_mul] using p.smul_mem a hap
  have haa0 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  have hamem : a ∈ Submodule.span R {a * a} := (hgen _ haa haa0) ▸ hap
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hamem
  -- `(r * a - 1) * a = 0`, so `r * a = 1` by cancellation in a domain.
  have hra : r * a = 1 := by
    have hcancel : (r * a - 1) * a = 0 := by
      rw [sub_mul, one_mul, mul_assoc]
      simpa [smul_eq_mul] using sub_eq_zero.mpr hr
    have := (mul_eq_zero.mp hcancel).resolve_right ha0
    exact sub_eq_zero.mp this
  -- Hence `R ∙ a = ⊤`, and `R ∙ a = p`, so `p = ⊤` is an atom.
  have htop : (Submodule.span R {a} : Submodule R R) = ⊤ := by
    refine top_le_iff.mp fun y _ => ?_
    have : (y * r) • a ∈ Submodule.span R {a} :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
    simpa [smul_eq_mul, mul_assoc, hra] using this
  exact T279_isDivisionRing_iff_isAtom_top.mpr (((hgen a hap ha0).symm.trans htop) ▸ hatom)

/-- Conversely, a division ring has nonzero left socle: `⊤` is a minimal left ideal. -/
theorem T279_socle_of_isDivisionRing (h : IsDivisionRing R) : P100.left R := by
  dsimp [P100, RingProperty.left]
  have hatom : IsAtom (⊤ : Submodule R R) := T279_isDivisionRing_iff_isAtom_top.mp h
  intro hbot
  exact hatom.1 (le_bot_iff.mp (hbot ▸ TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)))

/-- A division ring is a domain. -/
theorem T279_isDomain_of_isDivisionRing (h : IsDivisionRing R) : IsDomain R := by
  have : Nontrivial R := h.nontrivial
  have : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    · obtain ⟨u, hu⟩ := h.forall_isUnit a ha
      refine Or.inr ?_
      have : (↑u⁻¹ : R) * (a * b) = b := by
        rw [← mul_assoc, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [← this, hab, mul_zero]
  exact NoZeroDivisors.to_isDomain R

end T279Aux

variable {R : Type u} [Ring R]

open T279Aux in
/-- DART `LOG_000279`: *"ring is division ring `<==>` ring is domain AND ring is nonzero socle on
the left or right"*.

`PROP_000002` (division ring) and `PROP_000008` (domain) are symmetric, so `P2 R` / `P8 R` are
unambiguous.  `PROP_000100` ("nonzero socle") is *not* symmetric in DART and is recorded here at
side code `4` = "on the left **or** right", so the right-hand conjunct is the genuine disjunction
`P100.left R ∨ P100.right R` (`P100.right R` is by definition `P100.left Rᵐᵒᵖ`).

`→`: a division ring is a domain, and `⊤` is a minimal left ideal, so the left socle is `⊤ ≠ ⊥`.

`←`: a nonzero socle gives a minimal one-sided ideal `p`; taking `0 ≠ a ∈ p`, the domain
hypothesis makes `a * a ≠ 0`, so minimality gives `R ∙ (a * a) = p ∋ a` and therefore
`a = r * a * a`; cancelling `a` yields `r * a = 1`.  A left inverse in a ring where *every*
nonzero element has one is a two-sided inverse, so `a` is a unit, `p = R ∙ a = ⊤`, and `⊤` being
an atom is exactly "division ring".  The `.right` branch is handled by running the same argument
over `Rᵐᵒᵖ` (a domain, since `P8` is symmetric) and transporting back with `P2`'s symmetry.

`Nontrivial R` comes from `IsDomain` on the `←` side and from `IsDivisionRing` on the `→`
side.  (The rule really does need the socle: `ℤ` is a domain with zero socle and is not a
division ring, and the domain hypothesis is likewise essential — a matrix ring `Mₙ(k)` has
nonzero socle without being a domain.) -/
@[dart_ring_theorem]
theorem T279 : P2 R ↔ P8 R ∧ (P100.left R ∨ P100.right R) := by
  dsimp [P2, P8]
  constructor
  · intro h
    exact ⟨T279_isDomain_of_isDivisionRing h, Or.inl (T279_socle_of_isDivisionRing h)⟩
  · rintro ⟨hdom, (hs | hs)⟩
    · have : IsDomain R := hdom
      exact T279_isDivisionRing_of_socle hs
    · have : IsDomain Rᵐᵒᵖ := P8.symmetric hdom
      exact (P2.symmetric_iff R).mpr (T279_isDivisionRing_of_socle (R := Rᵐᵒᵖ) hs)

end DartLean
