/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Data.Matrix.Composition

/-!
# Invariant basis number for left Bezout domains, via the Ore localization

This file supplies the ingredient that `DartLean.T54` (DART `LOG_000054`, "a Bezout domain is
a semifir") needs: a left Bezout domain has invariant basis number.

## Relation to the open Mathlib TODO

`Mathlib/LinearAlgebra/Dimension/Localization.lean` proves
`nonempty_oreSet_of_strongRankCondition : [StrongRankCondition R] → Nonempty (OreSet R⁰)` for a
domain `R`, and carries the comment `-- TODO: Upgrade this to an iff. See [lam_1999] Exercise
10.21`.  The missing direction, `Nonempty (OreSet R⁰) → StrongRankCondition R`, is a *true*
statement (a left Ore domain satisfies the strong rank condition), not an open problem; it is
simply unwritten.  Proving it in full needs the base-change/rank transfer along the
*noncommutative* Ore localization; the `IsLocalizedModule`/`IsBaseChange` rank theory is
stated for `CommRing`.

`InvariantBasisNumber` is strictly weaker than `StrongRankCondition`, and — crucially — it needs
no base change at all, because IBN is a statement about *matrices*: an invertible pair of
rectangular matrices over `R` maps entrywise to an invertible pair over any ring `S` receiving a
ring hom from `R`.  That is `invariantBasisNumber_of_ringHom` below, and it turns the whole
problem into "embed `R` in a division ring", which the Ore localization already does in Mathlib.

So the SRC half of Lam's exercise remains open in Mathlib, but the IBN consequence — all that
DART's `PROP_000015` ("of unique rank") actually requires — is available today.
-/

@[expose] public section

open scoped nonZeroDivisors

namespace DartLean

/-- **Invariant basis number transfers backwards along an arbitrary ring homomorphism.**

If there is *any* ring hom `f : R →+* S` with `S` having IBN, then `R` has IBN.  No surjectivity,
injectivity, or commutativity is needed: `R` has IBN iff there is no pair of matrices
`A : n × m`, `B : m × n` over `R` with `A * B = 1` and `B * A = 1` and `n ≠ m`
(`invariantBasisNumber_iff_matrix`), and such a pair maps entrywise through `f` to a pair over `S`
satisfying the same two equations.
-/
theorem invariantBasisNumber_of_ringHom {R S : Type*} [Ring R] [Ring S]
    [InvariantBasisNumber S] (f : R →+* S) : InvariantBasisNumber R := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m A B hAB hBA
  refine (invariantBasisNumber_iff_matrix (R := S)).mp ‹_› n m (A.map f) (B.map f) ?_ ?_
  · rw [← Matrix.map_mul, hAB, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hBA, Matrix.map_one f (map_zero f) (map_one f)]

/-! ## Invariant basis number transfers to matrix rings (`MP2`, no Morita bridge)

DART's `PROP_000044` (invariant basis number) has no recorded `METAPROP_000001` (Morita
invariance), so `MP2_P44` needs a direct argument rather than the generic `MP2_of_MP1` bridge.
The nearby Mathlib API is `Matrix.square_of_invertible`, which *uses* `InvariantBasisNumber R`,
and the opposite-ring transfer `MulOpposite.invariantBasisNumber_iff`. The classical fact
(`Mₖ(R)` has IBN whenever `R` does, `k > 0`; see e.g. Lam, *Lectures on Modules and Rings*, or
Cohn, *Free Ideal Rings and Localization in General Rings*) is proved here via `Matrix.comp`
(`Mₙ(Mₖ(R)) ≃ M_{n×k}(R)`, entrywise "flattening" of block matrices), reducing invertible pairs of
matrices over `Mₖ(R)` to invertible pairs of matrices over `R`, then reading off `n = m` from
`Fintype.card (Fin n × Fin k) = Fintype.card (Fin m × Fin k)` by cancelling `k ≠ 0`. -/

/-- **`Matrix.comp` is compatible with matrix multiplication in the "outer-square" case.**
Missing from Mathlib: `Matrix.compRingEquiv` bundles this fact but only for square outer indices
(`I = J`); flattening an *invertible pair* `f : I → J`, `g : J → I` needs the rectangular
  version. -/
theorem Matrix.comp_mul {I J K : Type*} [Fintype J] [Fintype K] {R : Type*}
    [NonUnitalNonAssocSemiring R] (f : Matrix I J (Matrix K K R)) (g : Matrix J I (Matrix K K R)) :
    Matrix.comp I I K K R (f * g) = Matrix.comp I J K K R f * Matrix.comp J I K K R g := by
  ext ⟨i, a⟩ ⟨i', b⟩
  simp [Matrix.comp_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- **A matrix ring over an IBN ring has IBN.** No Morita machinery: an invertible pair of
matrices over `Mₖ(R)` flattens (`Matrix.comp_mul`, `comp_one`) to an invertible pair of matrices
over `R` indexed by `Fin n × Fin k` / `Fin m × Fin k`, and `Matrix.square_of_invertible` (using
`InvariantBasisNumber R`) gives `Fintype.card (Fin n × Fin k) = Fintype.card (Fin m × Fin k)`,
i.e. `n * k = m * k`; cancel `k ≠ 0`. -/
theorem invariantBasisNumber_matrix {R : Type*} [Ring R] [InvariantBasisNumber R]
    {k : ℕ} (hk : 0 < k) : InvariantBasisNumber (Matrix (Fin k) (Fin k) R) := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m f g hfg hgf
  set F := Matrix.comp (Fin n) (Fin m) (Fin k) (Fin k) R f
  set G := Matrix.comp (Fin m) (Fin n) (Fin k) (Fin k) R g
  have hFG : F * G = 1 := by
    change Matrix.comp (Fin n) (Fin m) (Fin k) (Fin k) R f *
      Matrix.comp (Fin m) (Fin n) (Fin k) (Fin k) R g = 1
    rw [← Matrix.comp_mul, hfg, Matrix.comp_one]
  have hGF : G * F = 1 := by
    change Matrix.comp (Fin m) (Fin n) (Fin k) (Fin k) R g *
      Matrix.comp (Fin n) (Fin m) (Fin k) (Fin k) R f = 1
    rw [← Matrix.comp_mul, hgf, Matrix.comp_one]
  have hcard := Matrix.square_of_invertible F G hFG hGF
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  exact Nat.eq_of_mul_eq_mul_right hk hcard

/-- **The left Ore condition for a left Bezout domain**, elementwise: any `r` and any `s ≠ 0`
have a common left multiple `u * r = v * s` with `u ≠ 0`.

Elementary, and it avoids the usual `R ≅ R ⊕ R ⇒ nontrivial idempotent` detour.  Bezout makes
the left ideal `Rr + Rs` principal, say `= Rd`, so `r = a * d`, `s = b * d` and
`d = u * r + v * s`.  Substituting gives `(u * a + v * b) * d = d`, and `d ≠ 0` in a domain
cancels to the Bezout identity `u * a + v * b = 1`.  Multiplying that identity *on the left* by
`b` gives `(b * u) * a = (1 - b * v) * b`, hence `(b * u) * r = (1 - b * v) * s`, which is the
left Ore condition provided `b * u ≠ 0`.  If instead `b * u = 0` then `u = 0` (as `b ≠ 0`), so
`d = v * s` and already `r = (a * v) * s`, and the condition holds with `u = 1`. -/
theorem exists_common_left_multiple_of_isBezout {R : Type*} [Ring R] [IsDomain R] [IsBezout R]
    (r s : R) (hs : s ≠ 0) : ∃ u v : R, u ≠ 0 ∧ u * r = v * s := by
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {r, s})
    (Submodule.fg_span (Set.toFinite _))).principal
  have hmem : ∀ x ∈ Ideal.span ({r, s} : Set R), ∃ c : R, c * d = x := by
    intro x hx
    rw [hd] at hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c, by simpa using hc⟩
  obtain ⟨a, ha⟩ := hmem r (Ideal.subset_span (by simp))
  obtain ⟨b, hb⟩ := hmem s (Ideal.subset_span (by simp))
  have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact hs hb.symm
  have hb0 : b ≠ 0 := by rintro rfl; rw [zero_mul] at hb; exact hs hb.symm
  obtain ⟨u, v, huv⟩ : ∃ u v : R, u • r + v • s = d := by
    apply Submodule.mem_span_pair.mp
    rw [Ideal.submodule_span_eq, hd]; exact Submodule.mem_span_singleton_self d
  simp only [smul_eq_mul] at huv
  have key : (u * a + v * b) * d = d := by
    rw [add_mul, mul_assoc, mul_assoc, ha, hb, huv]
  have hone : u * a + v * b = 1 := by
    have h2 : (1 - (u * a + v * b)) * d = 0 := by rw [sub_mul, one_mul, key, sub_self]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hd0)).symm
  have hkey : (b * u) * a = (1 - b * v) * b := by
    have h4 : b * (u * a + v * b) = b := by rw [hone, mul_one]
    rw [mul_add, ← mul_assoc, ← mul_assoc] at h4
    rw [sub_mul, one_mul, eq_sub_iff_add_eq]
    exact h4
  by_cases hbu : b * u = 0
  · have hu : u = 0 := (mul_eq_zero.mp hbu).resolve_left hb0
    refine ⟨1, a * v, one_ne_zero, ?_⟩
    rw [one_mul, ← ha, ← huv, hu, zero_mul, zero_add, mul_assoc]
  · exact ⟨b * u, 1 - b * v, hbu, by rw [← ha, ← hb, ← mul_assoc, hkey, mul_assoc]⟩

/-- **A left Bezout domain is a left Ore domain**, i.e. `R⁰` is a left Ore set.

This also witnesses `P69` (Ore domain) for any Bezout domain. -/
theorem nonempty_oreSet_of_isBezout {R : Type*} [Ring R] [IsDomain R] [IsBezout R] :
    Nonempty (OreLocalization.OreSet R⁰) := by
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  obtain ⟨u, v, hu, huv⟩ :=
    exists_common_left_multiple_of_isBezout r (s : R) (mem_nonZeroDivisors_iff_ne_zero.mp
      s.property)
  exact ⟨v, ⟨u, mem_nonZeroDivisors_iff_ne_zero.mpr hu⟩, huv⟩

/-- **A left Bezout domain has invariant basis number.**

By `nonempty_oreSet_of_isBezout` the set `R⁰` is a left Ore set, so `OreLocalization R⁰ R` is a
division ring (`OreLocalization.instDivisionRing`), which has IBN; `numeratorRingHom` is a ring
hom from `R` into it, and `invariantBasisNumber_of_ringHom` pulls IBN back.

Note the ring hom is not even required to be injective here — but it is, by
`OreLocalization.numeratorHom_inj`. -/
theorem invariantBasisNumber_of_isBezout_isDomain {R : Type*} [Ring R] [IsDomain R] [IsBezout R] :
    InvariantBasisNumber R := by
  obtain ⟨_⟩ := nonempty_oreSet_of_isBezout (R := R)
  exact invariantBasisNumber_of_ringHom
    (OreLocalization.numeratorRingHom (R := R) (S := R⁰))

/-! ## Failure of invariant basis number via an explicit split

The converse direction: exhibiting `T ≃ₗ[T] T × T` shows `T` fails IBN. Stated abstractly in
terms of four elements witnessing the splitting, so any concrete ring can instantiate it without
redoing the linear-algebra bookkeeping. -/

/-- In *any* ring `T`, four elements `a₁ a₂ b₁ b₂` with `bᵢ * aⱼ = δᵢⱼ` and `a₁ * b₁ + a₂ * b₂ = 1`
give `T ≃ₗ[T] T × T` (`x ↦ (x * a₁, x * a₂)`, with inverse `(g, h) ↦ g * b₁ + h * b₂`), hence a
failure of invariant basis number. -/
noncomputable def prodEquivOfSplit {T : Type*} [Ring T] {a₁ a₂ b₁ b₂ : T}
    (h₁₁ : b₁ * a₁ = 1) (h₁₂ : b₁ * a₂ = 0) (h₂₁ : b₂ * a₁ = 0) (h₂₂ : b₂ * a₂ = 1)
    (hsum : a₁ * b₁ + a₂ * b₂ = 1) : T ≃ₗ[T] T × T :=
  LinearEquiv.ofLinearMap ((LinearMap.mulRight T a₁).prod (LinearMap.mulRight T a₂))
    ((LinearMap.mulRight T b₁).coprod (LinearMap.mulRight T b₂))
    (by
      apply LinearMap.ext
      rintro ⟨g, h⟩
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply,
        LinearMap.mulRight_apply, Function.prod, LinearMap.id_apply]
      refine Prod.ext ?_ ?_
      · change (g * b₁ + h * b₂) * a₁ = g
        rw [add_mul, mul_assoc, mul_assoc, h₁₁, h₂₁, mul_one, mul_zero, add_zero]
      · change (g * b₁ + h * b₂) * a₂ = h
        rw [add_mul, mul_assoc, mul_assoc, h₁₂, h₂₂, mul_zero, mul_one, zero_add])
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply,
        LinearMap.mulRight_apply, Function.prod, LinearMap.id_apply]
      rw [mul_assoc, mul_assoc, ← mul_add, hsum, mul_one])

theorem not_invariantBasisNumber_of_split {T : Type*} [Ring T] {a₁ a₂ b₁ b₂ : T}
    (h₁₁ : b₁ * a₁ = 1) (h₁₂ : b₁ * a₂ = 0) (h₂₁ : b₂ * a₁ = 0) (h₂₂ : b₂ * a₂ = 1)
    (hsum : a₁ * b₁ + a₂ * b₂ = 1) : ¬ InvariantBasisNumber T := fun h =>
  absurd (h.eq_of_fin_equiv
      ((LinearEquiv.funUnique (Fin 1) T T).trans
        ((prodEquivOfSplit h₁₁ h₁₂ h₂₁ h₂₂ hsum).trans (LinearEquiv.finTwoArrow T T).symm)))
    (by decide)

end DartLean
