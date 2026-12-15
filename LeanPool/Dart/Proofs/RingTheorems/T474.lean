/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P145.Def
public import Mathlib.RingTheory.Jacobson.Ideal

/-! # Database of Ring Theory logic entry 000474 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000474`: *"ring is Goldman domain AND ring is semiprimitive `===>` ring is
division ring."*

All three properties are `SymmetricRingProperty`s, so no sidedness is involved. `P145`
(Goldman/G-domain) already carries commutativity and `IsDomain`, so the conclusion is really
"`R` is a field".

**Proof.** Write `K = FractionRing R`; `P145` gives `u ≠ 0` with `K = R[u⁻¹]`, i.e.
`IsLocalization.Away u K`, so every element of `K` has the shape `x / uⁿ`.

*Step 1 — `u` lies in every nonzero prime `P`.* Pick `0 ≠ b ∈ P`. Then `b` is invertible in `K`,
and writing `b⁻¹ = x / uⁿ` and clearing denominators gives `uⁿ = b * x` in `R` (using injectivity
of `R → K`). So `uⁿ ∈ P`, hence `u ∈ P` by primeness. (This is the standard characterization of a
G-domain: `u` is contained in every nonzero prime.)

*Step 2 — no maximal ideal is `⊥`.* Suppose `a ≠ 0` is a nonunit (this is the `by_contra`
assumption). If `⊥` were maximal, then `⊥ < span {a}` would force `span {a} = ⊤`, i.e. `a` a unit.

*Step 3.* By Steps 1+2 every maximal ideal contains `u`, so `u ∈ Ideal.jacobson ⊥ = Ring.jacobson
    R`,
which is `⊥` by `P6` (semiprimitive). Hence `u = 0`, contradicting `u ≠ 0`. So every nonzero `a`
is a unit.

`Nontrivial R` comes free from `IsDomain`. -/
@[dart_ring_theorem]
theorem T474 : P145 R ∧ P6 R → P2 R := by
  dsimp [P145, P6, P2]
  rintro ⟨⟨hcomm, hdom, u, hu, hloc⟩, hjac⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hdom
  refine ⟨inferInstance, ?_⟩
  intro a ha0
  by_contra hnu
  -- Every element of the fraction field is `x / uⁿ`.
  have hK : ∀ y : FractionRing R, ∃ (x : R) (n : ℕ),
      y * algebraMap R (FractionRing R) (u ^ n) = algebraMap R (FractionRing R) x := by
    intro y
    obtain ⟨⟨x, s, hs⟩, hxs⟩ := IsLocalization.surj (M := Submonoid.powers u) y
    obtain ⟨n, rfl⟩ := hs
    exact ⟨x, n, hxs⟩
  -- Every nonzero prime contains `u`: if `0 ≠ b ∈ P` then `1/b = x/uⁿ`, so `uⁿ = b * x ∈ P`.
  have hprime : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → u ∈ P := by
    intro P hP hP0
    obtain ⟨b, hbP, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have hbu : IsUnit (algebraMap R (FractionRing R) b) :=
      IsLocalization.map_units (M := nonZeroDivisors R) _
        ⟨b, mem_nonZeroDivisors_of_ne_zero hb0⟩
    set z : FractionRing R := ↑hbu.unit⁻¹ with hzdef
    have hzb : z * algebraMap R (FractionRing R) b = 1 := hbu.val_inv_mul
    obtain ⟨x, n, hx⟩ := hK z
    have key : algebraMap R (FractionRing R) (u ^ n)
        = algebraMap R (FractionRing R) (b * x) :=
      calc algebraMap R (FractionRing R) (u ^ n)
          = (z * algebraMap R (FractionRing R) b) * algebraMap R (FractionRing R) (u ^ n) := by
            rw [hzb, one_mul]
        _ = algebraMap R (FractionRing R) b * (z * algebraMap R (FractionRing R) (u ^ n)) := by
            ring
        _ = algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) x := by rw [hx]
        _ = algebraMap R (FractionRing R) (b * x) := (map_mul _ _ _).symm
    have hun : u ^ n = b * x := IsFractionRing.injective R (FractionRing R) key
    exact hP.mem_of_pow_mem n (hun ▸ Ideal.mul_mem_right x P hbP)
  -- Since `a` is a nonzero nonunit, no maximal ideal can be `⊥`, so all of them contain `u`.
  have hmne : ∀ m : Ideal R, m.IsMaximal → m ≠ ⊥ := by
    rintro m hm rfl
    exact hnu (Ideal.span_singleton_eq_top.mp
      (hm.out.2 (Ideal.span {a}) (bot_lt_iff_ne_bot.mpr
        (fun hc => ha0 (Ideal.span_singleton_eq_bot.mp hc)))))
  have hujac : u ∈ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro m ⟨-, hm⟩
    exact hprime m hm.isPrime (hmne m hm)
  rw [Ideal.jacobson_bot, hjac, Ideal.mem_bot] at hujac
  exact hu hujac

end DartLean
