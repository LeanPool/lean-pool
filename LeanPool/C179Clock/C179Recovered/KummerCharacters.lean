/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.RadicalCell
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Elementary multi-Kummer duality via Dedekind independence of characters.
Over the radical ground field, assume *distinct exponent classes modulo q*,
not a preexisting set of rotations or a basis of radical monomials. -/

@[expose] public section


namespace A62U5.RoundTwo
open scoped BigOperators
variable {J B K : Type*} [Fintype J] [Field B] [Field K] [Algebra B K]

/-- Representatives of all exponent vectors modulo q give distinct classes in
Bˣ/(Bˣ)^q (stated without quotient-group coercions). -/
def DistinctClasses (q : ℕ) (X : J → B) : Prop :=
  ∀ (e f : J → Fin q) (b : B),
    (∏ j, X j ^ (e j : ℕ)) = b ^ q * ∏ j, X j ^ (f j : ℕ) → e = f

/-- The qth roots of a finite multiplicatively independent family can all be
rotated independently, for prime OR composite q. We work in their finite
Galois field, with all qth roots of unity in the base. -/
theorem all_cell_rotations [Algebra.IsSeparable B K] [Normal B K]
    {q : ℕ} [NeZero q] (X : J → B) (W : J → K) (wn : ∀ j, W j ≠ 0)
    (wp : ∀ j, (W j) ^ q = algebraMap B K (X j))
    (z : B) (zp : IsPrimitiveRoot (algebraMap B K z) q)
    (gen : Algebra.adjoin B (Set.range W) = ⊤) (ind : DistinctClasses q X)
    (v : J → Fin q) :
    ∃ σ : K ≃ₐ[B] K, ∀ j, σ (W j) = (algebraMap B K z)^(v j : ℕ)* W j := by
  classical
  let G := K ≃ₐ[B] K
  let Z := algebraMap B K z
  have phase (σ : G) (j : J) : ∃ r : Fin q, σ (W j) = Z^(r : ℕ) * W j := by
    have h : (σ (W j) / W j)^q = 1 := by
      rw [div_pow, ← map_pow, wp, σ.commutes, div_self]
      rw [← wp]
      exact pow_ne_zero _ (wn j)
    obtain ⟨r,hr,he⟩ := zp.eq_pow_of_pow_eq_one h
    exact ⟨⟨r,hr⟩, (div_eq_iff (wn j)).mp he.symm⟩
  choose code act using phase
  have codeinj : Function.Injective code := by
    intro σ τ eq
    have ag : σ.toAlgHom = τ.toAlgHom := AlgHom.ext_of_adjoin_eq_top gen (by
      rintro _ ⟨j,rfl⟩
      change σ (W j) = τ (W j)
      rw [act σ, act τ, eq])
    exact AlgEquiv.ext fun x => DFunLike.congr_fun ag x
  let val (e : J → Fin q) := ∏ j, W j ^ (e j : ℕ)
  let coeff (e : J → Fin q) (σ : G) := ∏ j, (Z ^ (code σ j : ℕ)) ^ (e j : ℕ)
  have vn (e) : val e ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (wn j))
  have cn (e σ) : coeff e σ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (pow_ne_zero _ (zp.ne_zero (NeZero.ne
      q))))
  have cf (e σ) (τ : G) : τ (coeff e σ) = coeff e σ := by
    simp only [coeff, Z, map_prod, map_pow, τ.commutes]
  have weight (e) (σ : G) : σ (val e) = coeff e σ * val e := by
    simp only [val, coeff, map_prod, map_pow, act σ, mul_pow, Finset.prod_mul_distrib]
  let chi (e : J → Fin q) : G →* K :=
    { toFun := coeff e
      map_one' := by
        apply mul_right_cancel₀ (vn e)
        exact (weight e 1).symm.trans (one_mul _).symm
      map_mul' := by
        intro σ τ
        apply mul_right_cancel₀ (vn e)
        rw [← weight]
        change σ (τ (val e)) = _
        rw [weight, map_mul, cf, weight]
        ring }
  have cinj : Function.Injective chi := by
    intro e f he
    have fix (σ : G) : σ (val e / val f) = val e / val f := by
      have hc : coeff e σ = coeff f σ := DFunLike.congr_fun he σ
      rw [map_div₀, weight, weight, hc, mul_div_mul_left _ _ (cn f σ)]
    have inB : (val e / val f) ∈ (⊥ : Subalgebra B K) := by
      by_contra outside
      let x := val e / val f
      obtain ⟨y,ne,conj⟩ := (notMem_iff_exists_ne_and_isConjRoot
        (Algebra.IsSeparable.isSeparable B x) ((inferInstance : Normal B K).splits x)).1 outside
      obtain ⟨τ,ht⟩ := conj.symm.exists_algEquiv
      exact ne ((fix τ).symm.trans ht)
    obtain ⟨b,hb⟩ := Algebra.mem_bot.mp inB
    apply ind e f b
    apply (algebraMap B K).injective
    have pw (g : J → Fin q) : val g ^ q = algebraMap B K (∏ j, X j ^ (g j : ℕ)) := by
      simp only [val, ← Finset.prod_pow, map_prod, map_pow]
      exact Finset.prod_congr rfl (fun j _ => by rw [← pow_mul, Nat.mul_comm, pow_mul, wp])
    rw [map_mul, map_pow, ← pw, ← pw, hb]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (vn f))]
  have lc := (linearIndependent_monoidHom G K).comp chi cinj
  have : Finite G := Finite.of_injective code codeinj
  let : Fintype G := Fintype.ofFinite G
  have lo : Fintype.card (J → Fin q) ≤ Fintype.card G := by
    simpa only [Module.finrank_pi] using lc.fintype_card_le_finrank
  have bij := (Fintype.bijective_iff_injective_and_card code).mpr
    ⟨codeinj, le_antisymm (Fintype.card_le_of_injective _ codeinj) lo⟩
  obtain ⟨σ, hσ⟩ := bij.surjective v
  exact ⟨σ, fun j => (act σ j).trans (by rw [hσ])⟩

end A62U5.RoundTwo
