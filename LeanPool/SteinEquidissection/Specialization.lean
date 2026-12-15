/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Jacobson.Ring
public import LeanPool.SteinEquidissection.SideGraph

/-!
# Specialisation of real coordinates to a number field

The cancellation theorem needs a discrete valuation, and the real numbers carry no discrete
valuation extending the `2`-adic one. The paper reduces to algebraic coordinates by the
Tarski–Seidenberg principle (Proposition 10), or alternatively uses a Gauss valuation on the
finitely generated field of coordinates (the remark following it).

Here the reduction is by specialisation. Finitely many real numbers generate a finitely generated
`ℚ`-subalgebra `R ⊆ ℝ`; by Zariski's lemma the quotient of `R` by a maximal ideal is a number
field `F`, and a prime of `F` above `2` gives a discrete valuation with residue characteristic
`2` (`exists_specialization`). Every polynomial identity among the given real numbers survives
the ring homomorphism `R → F`, and so does the nonvanishing of any of them whose inverse was
included. This is all that the parity argument of `SteinEquidissection.SideGraph` uses
(`even_of_balanced_sides_real`).
-/

@[expose] public section

namespace SteinEquidissection

open IsDedekindDomain

/-- Every finite set of real numbers is contained in a subring `R ⊆ ℝ` with a ring homomorphism
to a field carrying a discrete valuation of residue characteristic `2` (a number field with the
adic valuation of a prime above `2`). -/
theorem exists_specialization {s : Set ℝ} (hs : s.Finite) :
    ∃ (R : Subalgebra ℚ ℝ) (F : Type) (_ : Field F)
      (val : Valuation F (WithZero (Multiplicative ℤ))) (π : F) (_ : R →+* F),
      s ⊆ R ∧ IsDiscreteAt val π ∧ val 2 < 1 := by
  classical
  set R : Subalgebra ℚ ℝ := Algebra.adjoin ℚ s with hR
  have hft : Algebra.FiniteType ℚ R := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hfin : Module.Finite ℚ (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ 𝔪)
  have hchar : CharZero (R ⧸ 𝔪) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (R ⧸ 𝔪)).injective
  have hnf : NumberField (R ⧸ 𝔪) :=
    { to_charZero := hchar
      to_finiteDimensional := by
        convert hfin
        exact Subsingleton.elim _ _ }
  -- a prime of the ring of integers above `2`
  have h2prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(2 : ℤ)})
    (⊥ : Ideal (NumberField.RingOfIntegers (R ⧸ 𝔪))) (by
      intro x hx
      have hx0 : algebraMap ℤ (NumberField.RingOfIntegers (R ⧸ 𝔪)) x = 0 := by
        simpa [Ideal.under, Ideal.mem_comap] using hx
      have : x = 0 :=
        (algebraMap ℤ (NumberField.RingOfIntegers (R ⧸ 𝔪))).injective_int (by simpa using hx0)
      rw [this]
      exact Ideal.zero_mem _)
  have h2Q : (2 : NumberField.RingOfIntegers (R ⧸ 𝔪)) ∈ Q := by
    have h1 : (2 : ℤ) ∈ Q.under ℤ := by
      rw [hQ]; exact Ideal.mem_span_singleton_self 2
    have h3 := Ideal.mem_comap.1 h1
    rwa [map_ofNat] at h3
  have hQbot : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at h2Q
    exact two_ne_zero h2Q
  let p : HeightOneSpectrum (NumberField.RingOfIntegers (R ⧸ 𝔪)) := ⟨Q, hQp, hQbot⟩
  obtain ⟨π, hπ⟩ := exists_isDiscreteAt_adic (K := R ⧸ 𝔪) p
  have h2 : p.valuation (R ⧸ 𝔪) 2 < 1 := by
    have := (p.valuation_lt_one_iff_mem (K := R ⧸ 𝔪) 2).2 h2Q
    exact_mod_cast this
  exact ⟨R, R ⧸ 𝔪, inferInstance, p.valuation (R ⧸ 𝔪), π, Ideal.Quotient.mk 𝔪,
    Algebra.subset_adjoin, hπ, h2⟩

/-- **Parity from balanced sides, over the reals.** Let `W (i, 0), W (i, 1), W (i, 2)` be the
side vectors of `n` plane triangles, all with `ω(W (i, 0), W (i, 1)) = D ≠ 0`, and suppose the
sides are divided into classes of pairwise parallel vectors, each class having sum zero. Then `n`
is even. -/
theorem even_of_balanced_sides_real {n : ℕ} {C : Type*} [Finite C] [DecidableEq C]
    (W : Fin n × Fin 3 → ℝ × ℝ) (cls : Fin n × Fin 3 → C) (D : ℝ) (hD : D ≠ 0)
    (hsum : ∀ i, W (i, 0) + W (i, 1) + W (i, 2) = 0)
    (harea : ∀ i, areaForm (W (i, 0)) (W (i, 1)) = D)
    (hpar : ∀ e e', cls e = cls e' → areaForm (W e) (W e') = 0)
    (hbal : ∀ c, ∑ e with cls e = c, W e = 0) : Even n := by
  classical
  set s : Set ℝ :=
    (Set.range fun e => (W e).1) ∪ (Set.range fun e => (W e).2) ∪ {D, D⁻¹} with hs
  have hsfin : s.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.toFinite _)
  obtain ⟨R, F, _, val, π, φ, hsR, hπ, h2⟩ := exists_specialization hsfin
  have h1 : ∀ e, (W e).1 ∈ R := fun e => hsR (Or.inl (Or.inl ⟨e, rfl⟩))
  have h1' : ∀ e, (W e).2 ∈ R := fun e => hsR (Or.inl (Or.inr ⟨e, rfl⟩))
  have hDR : D ∈ R := hsR (Or.inr (Or.inl rfl))
  have hDinv : D⁻¹ ∈ R := hsR (Or.inr (Or.inr rfl))
  let WR : Fin n × Fin 3 → R × R := fun e => (⟨(W e).1, h1 e⟩, ⟨(W e).2, h1' e⟩)
  let ι : R × R →+* ℝ × ℝ := RingHom.prodMap (algebraMap R ℝ) (algebraMap R ℝ)
  have hι : Function.Injective ι := by
    rw [RingHom.coe_prodMap]
    exact Function.Injective.prodMap Subtype.val_injective Subtype.val_injective
  have hιW : ∀ e, ι (WR e) = W e := fun e => rfl
  let Φ : R × R →+* F × F := RingHom.prodMap φ φ
  have t1 : ∀ a b : R × R, areaForm (Φ a) (Φ b) = φ (areaForm a b) := by
    intro a b
    simp [areaForm, Φ]
  have t2 : ∀ a b : R × R, ((areaForm a b : R) : ℝ) = areaForm (ι a) (ι b) := by
    intro a b
    simp [areaForm, ι]
  have hareaR : ∀ i, areaForm (WR (i, 0)) (WR (i, 1)) = (⟨D, hDR⟩ : R) := by
    intro i
    apply Subtype.ext
    rw [t2, hιW, hιW]
    exact harea i
  have hunit : φ ⟨D, hDR⟩ * φ ⟨D⁻¹, hDinv⟩ = 1 := by
    rw [← map_mul]
    have : (⟨D, hDR⟩ : R) * ⟨D⁻¹, hDinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hD)
    rw [this, map_one]
  refine even_of_balanced_sides hπ h2 (fun e => Φ (WR e)) cls (φ ⟨D, hDR⟩) ?_ ?_ ?_ ?_ ?_
  · intro h0
    rw [h0, zero_mul] at hunit
    exact zero_ne_one hunit
  · intro i
    rw [← map_add, ← map_add]
    have : WR (i, 0) + WR (i, 1) + WR (i, 2) = 0 := by
      apply hι
      rw [map_add, map_add, hιW, hιW, hιW, map_zero]
      exact hsum i
    rw [this, map_zero]
  · intro i
    rw [t1, hareaR]
  · intro e e' hee'
    rw [t1]
    have : areaForm (WR e) (WR e') = 0 := by
      apply Subtype.ext
      rw [t2, hιW, hιW]
      exact hpar e e' hee'
    rw [this, map_zero]
  · intro c
    rw [← map_sum]
    have : ∑ e with cls e = c, WR e = 0 := by
      apply hι
      rw [map_sum, map_zero]
      exact hbal c
    rw [this, map_zero]

end SteinEquidissection
