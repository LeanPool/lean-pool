/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LinearForms.VonNeumann
public import LeanPool.OrdinaryChowla.Progressions.Geometry.MissingCoordinateProducts
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AffinePhaseBias

/-! # Localizing a Gowers moment by independent short translations

Move the base by the sum of the short translations, subtracting one
translation from each step. Every vertex except the base then misses
a variable. Each one-variable cutoff also misses a variable in orders
at least two. Cauchy–Schwarz on the short group detects the base.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 Finset
open scoped BigOperators

namespace Chowla.Paper.Lengths.Box

variable {G K : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
    {j : ℕ}

theorem boxBound {I : Type*} [Fintype I] (hj : 0 < j) (f : K → ℂ)
    (U : I → (Fin j → K) → ℂ) (hU : ∀ i t, ‖U i t‖ ≤ 1)
    (hind : ∀ i, ∃ k, ∀ t t', (∀ l, l ≠ k → t l = t' l) → U i t = U i t') :
    ‖𝔼 t, f (∑ i, t i) * ∏ i, U i t‖ ≤ gowersNorm j f := by
  obtain ⟨A, hA, hind', hprod⟩ := exists_missing_coordinate_product_factors U hU hind
  let T : Fin j → K →+ (Fin j → K) := fun i =>
    AddMonoidHom.mk' (fun (a : K) (k : Fin j) => if k = i then a else 0) (by
      intro a b
      funext k
      simp only [Pi.add_apply]
      split <;> simp)
  simp_rw [← hprod]
  refine LinearForms.invariant_bound (V := Fin j → K) hj (fun t => ∑ i, t i) f T A ?_ hA ?_
  · intro i t a
    simp [T, sum_add_distrib]
  · intro i t a
    exact hind' i _ _ (fun l h => by simp [T, h])

/-- Value at a mixed corner with conjugation determined by the vertex parity. -/
def corner (ρ : K → G) (f : G → ℂ) (x : G) (d : Fin j → G) (t : Fin j → K)
    (ω : Fin j → Bool) : ℂ :=
  conjugationPower (booleanWeight ω) (f (x + ∑ i, if ω i then d i else ρ (t i)))

omit [AddCommGroup K] [Fintype K] in
theorem move (ρ : K → G) (f : G → ℂ) (t : Fin j → K) :
    (𝔼 d, 𝔼 x, ∏ ω, corner ρ f x d t ω) = gowersMoment j f := by
  rw [← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
  apply Fintype.expect_equiv (Equiv.subRight (ρ ∘ t))
  intro d
  apply Fintype.expect_equiv (Equiv.addRight (∑ i, ρ (t i)))
  intro x
  apply prod_congr rfl
  intro ω _
  simp only [corner, Equiv.coe_addRight, show Equiv.subRight (ρ ∘ t) d = d - ρ ∘ t from rfl,
    cubeShift,
    Pi.sub_apply, Function.comp_apply, add_assoc, ← sum_add_distrib]
  congr 3
  apply sum_congr rfl
  intro i _
  cases ω i <;> simp

omit [Fintype G] in
theorem localBound (hj : 2 ≤ j) (ρ : K → G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (w : K → ℂ) (hw : ∀ y, ‖w y‖ ≤ 1) (x : G) (d : Fin j → G)
    (F : K → ℂ) (hF : ∀ t : Fin j → K, (∏ i, w (t i)) ≠ 0 →
      F (∑ i, t i) = f (x + ∑ i, ρ (t i))) :
    ‖𝔼 t, (∏ i, w (t i)) * ∏ ω, corner ρ f x d t ω‖ ≤ gowersNorm j F := by
  let z : Fin j → Bool := fun _ => false
  let U : ((Fin j → Bool) ⊕ Fin j) → (Fin j → K) → ℂ := Sum.elim
    (fun ω t => if ω = z then 1 else corner ρ f x d t ω) (fun i t => w (t i))
  have hU : ∀ i t, ‖U i t‖ ≤ 1 := by
    rintro (ω|i) t
    · simp only [U, Sum.elim_inl]
      split
      · simp
      · rw [corner, conjugationPower_norm]
        exact hf _
    · exact hw _
  have hind : ∀ i, ∃ k, ∀ t t', (∀ l, l ≠ k → t l = t' l) → U i t = U i t' := by
    rintro (ω|i)
    · by_cases hz : ω = z
      · exact ⟨⟨0, by omega⟩, fun t t' _ => by simp [U, hz]⟩
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
      refine ⟨k, ?_⟩
      intro t t' h
      simp only [U, Sum.elim_inl, hz, ↓reduceIte, corner]
      congr 3
      exact sum_congr rfl fun i _ => by
        by_cases e : i = k
        · subst i
          simp [show ω k = true by simpa [z] using hk]
        · rw [h i e]
    · obtain ⟨k, hk⟩ : ∃ k : Fin j, i ≠ k := by
        by_cases hi : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun e => by have he : i.val = 1 := congrArg Fin.val e; omega⟩
        · exact ⟨⟨0, by omega⟩, fun e => hi (congrArg Fin.val e)⟩
      exact ⟨k, fun t t' h => congrArg w (h i hk)⟩
  refine le_trans (le_of_eq (congrArg norm (expect_congr rfl ?_))) (boxBound (by omega) F U hU hind)
  intro t _
  rw [Fintype.prod_sum_type]
  simp only [U, Sum.elim_inl, Sum.elim_inr]
  rw [mul_comm (∏ i, w (t i)), ← mul_assoc]
  by_cases he : (∏ i, w (t i)) = 0
  · simp [he]
  rw [hF t he, ← mul_prod_erase _ (fun ω => corner ρ f x d t ω) (mem_univ z),
    ← mul_prod_erase _ (fun ω => if ω = z then 1 else corner ρ f x d t ω) (mem_univ z),
    ite_eq_left rfl, one_mul]
  have hz : corner ρ f x d t z = f (x + ∑ i, ρ (t i)) := by
    simp [corner, z, booleanWeight, conjugationPower]
  rw [hz]
  congr 2
  exact prod_congr rfl fun i hi => (ite_eq_right (mem_erase.mp hi).1).symm

end Chowla.Paper.Lengths.Box
