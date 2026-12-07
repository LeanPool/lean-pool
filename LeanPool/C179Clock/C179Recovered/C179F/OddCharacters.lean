/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.RadicalTower

/-! # Odd Characters

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open A62U5.RoundTwo C179
noncomputable section
/-- Project a putative simultaneous odd-power relation onto one exponential
using its reciprocal conjugation. Detection is needed only for *one*
coordinate at a time, after the projection, not for a multivariate power. -/
theorem odd_by_reciprocals {K : Type} [Field K] (X : Cell → K) (ι : K →+* ℂ)
    (xn : ∀ k, X k ≠ 0) {p : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (flip : ∀ j, ∃ σ : K ≃+* K, σ (X j) = (X j)⁻¹ ∧ ∀ i, i ≠ j → σ (X i) = X i)
    (single : ∀ j, ∃ S : Subfield ℂ, (∀ b : K, ι b ∈ S) ∧ Rigid S (ι (X j)) p) :
    Detects X p := by
  classical
  intro v b h j
  obtain ⟨σ,pivot,fix⟩ := flip j
  obtain ⟨S,inc,rig⟩ := single j
  have rat (k) : X k / σ (X k) = if k=j then (X j)^2 else 1 := by
    by_cases e : k=j
    · subst k; simp [pivot,sq]
    · simp [fix k e,xn,e]
  have extEq : zmon (fun k => X k / σ (X k)) v=(b/σ b)^p := by
    simp only [zmon,div_zpow,Finset.prod_div_distrib,←map_zpow₀,←map_prod,div_pow,←map_pow]
    change zmon X v / σ (zmon X v) = b^p/σ (b^p)
    rw [h]
  have val : X j ^ ((2:ℤ)*v j)=(b/σ b)^p := by
    simpa [zmon,rat,apply_ite (fun x : K => x ^ _),zpow_mul] using extEq
  have image := congrArg ι val
  simp only [map_zpow₀,map_pow] at image
  have res := rig _ _ (inc _) image
  apply ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp res).resolve_left
  intro e
  have ee : p∣2 := by exact_mod_cast e
  exact odd (((Nat.dvd_prime Nat.prime_two).mp ee).resolve_left hp.ne_one)

/-- The actual half-angle field furnishes reciprocal rather than merely
additive sign conjugations; the physical half-angle norm equals exactly 1. -/
theorem half_reciprocals {B K : Type} [Field B] [CharZero B] [Field K] [Algebra B K]
    (D : HC → B) (L : HC → K) (dn : ∀ i, D i ≠ 0)
    (sq : ∀ i, L i ^ 2 = algebraMap B K (D i))
    (gen : Algebra.adjoin B (Set.range L) = ⊤) (detect : Detects D 2)
    (unit : ∀ k, D (.inl k) - D (.inr k) = 1) :
    ∀ j, ∃ σ : K ≃+* K,
      σ ((halfX D L j : K))=(halfX D L j : K)⁻¹ ∧
      ∀ i, i≠j → σ ((halfX D L i : K))=(halfX D L i : K) := by
  classical
  intro j
  let chi (k : HC) : Fin 2 := if k=.inr j then 1 else 0
  obtain ⟨σ,hσ⟩ := rotations_from_prime_tests (q:=2) (by decide) D L dn sq (-1)
    (IsPrimitiveRoot.neg_one 0 (by decide)) gen
    (fun q hq hd => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd ▸ detect) chi
  refine ⟨σ.toRingEquiv,?_,?_⟩
  · change σ _ = _
    rw [←halfX_sq D L sq]
    have un : L (.inl j)^2 - L (.inr j)^2=1 := by
      rw [sq,sq,←map_sub,unit,map_one]
    have mult : (L (.inl j)-L (.inr j))*(L (.inl j)+L (.inr j))=1 := by linear_combination un
    have inv : L (.inl j)-L (.inr j)=(L (.inl j)+L (.inr j))⁻¹ := eq_inv_of_mul_eq_one_left mult
    simp [map_pow,map_add,hσ,chi,←sub_eq_add_neg,inv]
  · intro i hi
    change σ _ = _
    rw [←halfX_sq D L sq]
    simp [map_pow,map_add,hσ,chi,hi]
end
end C179F
