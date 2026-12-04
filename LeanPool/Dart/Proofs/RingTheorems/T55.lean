/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P69.Def
public import LeanPool.Dart.Proofs.RingProperties.P106.Def

/-! ### A note on sidedness

DART's `LOG_000055` reads *"ring is Ore domain on the right ⟹ ring is Ikeda-Nakayama on the
right"*.  Both properties involved follow this repo's left-handed convention, so the rule
relabels mechanically to `.left` on both and the statement below is the exact mirror of DART's:

* `P69` (Ore domain) is `IsDomain R ∧ Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`,
  and Mathlib's `OreSet` is the **left** Ore condition (`oreDenom r s * r = oreNum r s * s`,
  i.e. `u * r = v * s` with `u ∈ S`).  So `P69.left R` = "`R` is a *left* Ore domain".
* `P106` (Ikeda-Nakayama) is the **left** IN-ring condition: the right annihilator of an
  intersection of two *left* ideals is the sum of their right annihilators.

The sides genuinely matter: for a domain, `P106.left R` is equivalent to `R` being left uniform
(any two nonzero left ideals meet), i.e. to `R` being a *left* Ore domain, and there are domains
that are left Ore but not right Ore (Lam, *Lectures on Modules and Rings*, §10; e.g.
Jategaonkar's examples).  So a cross-sided `P69.right R → P106.left R` would be false; DART's own
right-handed reading is `T55_right`, obtained by instantiating at `Rᵐᵒᵖ`.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]



/-- DART `LOG_000055`: a left Ore domain is a left Ikeda-Nakayama ring.  See the sidedness note
above.

The proof is a three-way case split on the pair of left ideals `B, C`:

* if `B = 0` then every `a` splits as `a + 0` (with `a` annihilated by `B` vacuously and `0`
  annihilated by `C`), and both sides of the `↔` hold for every `a`; likewise if `C = 0`;
* if `B` and `C` are both nonzero, the left Ore condition produces a **nonzero** element
  `u * x = v * y` of `B ⊓ C` (with `u` a nonzero divisor), so the left-hand side forces
  `a = 0` since `R` is a domain, and the right-hand side also forces `a = 0` because the only
  right annihilator of a nonzero left ideal in a domain is `0`. -/
@[dart_ring_theorem]
theorem T55 : P69.left R → P106.left R := by
  dsimp [P69, P106, RingProperty.left]
  rintro ⟨hdom, ⟨hore⟩⟩
  have := hdom
  have := hore
  intro B C a
  constructor
  · intro hBC
    by_cases hB : ∀ x ∈ B, x = (0 : R)
    · exact ⟨a, 0, fun x hx => by rw [hB x hx, zero_mul], fun x _ => mul_zero x,
        (add_zero a).symm⟩
    by_cases hC : ∀ x ∈ C, x = (0 : R)
    · exact ⟨0, a, fun x _ => mul_zero x, fun x hx => by rw [hC x hx, zero_mul],
        (zero_add a).symm⟩
    push Not at hB hC
    obtain ⟨x, hxB, hx0⟩ := hB
    obtain ⟨y, hyC, hy0⟩ := hC
    have hy : y ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hy0
    have h := OreLocalization.ore_eq x ⟨y, hy⟩
    set u := OreLocalization.oreDenom x ⟨y, hy⟩ with hudef
    set v := OreLocalization.oreNum x ⟨y, hy⟩ with hvdef
    have hu0 : (u : R) ≠ 0 := nonZeroDivisors.coe_ne_zero u
    -- `u * x = v * y` is a common nonzero element of `B` and `C`.
    have hzB : (u : R) * x ∈ B := by
      have := B.smul_mem (u : R) hxB
      simpa using this
    have hzC : (u : R) * x ∈ C := by
      rw [h]
      have := C.smul_mem v hyC
      simpa using this
    have hz0 : (u : R) * x ≠ 0 := mul_ne_zero hu0 hx0
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp (hBC _ (Submodule.mem_inf.mpr ⟨hzB, hzC⟩)) with h1 | h1
      · exact absurd h1 hz0
      · exact h1
    exact ⟨0, 0, fun x _ => mul_zero x, fun x _ => mul_zero x, by rw [ha0, add_zero]⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- DART's own right-handed reading of `LOG_000055`: a right Ore domain is a right
Ikeda-Nakayama ring. It is `T55` instantiated at `R := Rᵐᵒᵖ`. -/
theorem T55_right : P69.right R → P106.right R := T55 (R := Rᵐᵒᵖ)

end DartLean
