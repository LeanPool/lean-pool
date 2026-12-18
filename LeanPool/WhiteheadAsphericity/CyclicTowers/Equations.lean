/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Presentation
public import LeanPool.WhiteheadAsphericity.CyclicTowers.KervairePort

/-!
Comparison to the actual statement in OAI.GroupTheory.Kervaire.Main.
The one-relator input is used only in the one-equation theorem.
For commutative coefficients we construct a retraction for arbitrary systems.
-/
@[expose] public section

namespace CyclicTowers.Presentation
open Multiplicative OAI.Kervaire
noncomputable section

variable {G : Type*} [Group G] {A : Type*} [CommGroup A] {m : ℕ}

/-- An exact specialization of the conclusion proved in OAI.Kervaire.Main. -/
def OneRelatorInput (G : Type*) [Group G] :=
  ∀ w : WordGroup G, Unimodular w → Function.Injective (coefficientMap w)

/-- Sending the unique variable to the generator of the infinite cyclic group suffices.
No identification between the two models of the free group is assumed. -/
theorem one_equation (h : OneRelatorInput G) (w : Fin 1 → Equation G (Fin 1))
    (hw : exponent 0 (w 0) = ofAdd 1) : Function.Injective (solutionMap w) := by
  let f : Equation G (Fin 1) →* WordGroup G :=
    Monoid.Coprod.map (MonoidHom.id G) (weight fun i : Fin 1 => if i = 0 then 1 else 0)
  have he : Monoid.Coprod.snd.comp f = exponent 0 := by
    apply Monoid.Coprod.hom_ext
    · ext g
      simp [f,exponent]
    · apply MonoidHom.ext
      intro x
      simp [f,exponent]
  have hu : Unimodular (f (w 0)) := by
    left
    change toAdd ((Monoid.Coprod.snd.comp f) (w 0)) = 1
    rw [he,hw]
    rfl
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro g hg
  rw [Subgroup.mem_bot]
  apply (coefficient_injective_iff _).mp (h _ hu)
  have hm := normal_apply f w ((solutionMap_eq_one w g).mp hg)
  have hs : Set.range (f ∘ w) ⊆ {f (w 0)} := by
    rintro _ ⟨i,rfl⟩
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact Set.mem_singleton _
  exact Subgroup.normalClosure_mono hs hm

/-- A homomorphism to a commutative group extends across a system whose
exponent matrix is the identity. -/
def corrected (χ : G →* A) (w : Fin m → Equation G (Fin m)) : Equation G (Fin m) →* A where
  toFun x := χ (Monoid.Coprod.fst x) /
    ∏ j, (χ (Monoid.Coprod.fst (w j))) ^ (toAdd (exponent j x))
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, toAdd_mul, zpow_add, Finset.prod_mul_distrib]
    exact mul_div_mul_comm _ _ _ _

theorem corrected_rel (χ : G →* A) (w : Fin m → Equation G (Fin m))
    (h : ∀ i j, exponent j (w i) = ofAdd (if i = j then 1 else 0)) (i : Fin m) :
    corrected χ w (w i) = 1 := by
  simp only [corrected, MonoidHom.coe_mk, OneHom.coe_mk, h, toAdd_ofAdd]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem extends_character (χ : G →* A) (w : Fin m → Equation G (Fin m))
    (h : ∀ i j, exponent j (w i) = ofAdd (if i = j then 1 else 0)) :
    ∃ ψ : (Equation G (Fin m) ⧸ Subgroup.normalClosure (Set.range w)) →* A,
      ∀ g, ψ (solutionMap w g) = χ g := by
  have hn : Subgroup.normalClosure (Set.range w) ≤ (corrected χ w).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact corrected_rel χ w h i
  refine ⟨QuotientGroup.lift _ (corrected χ w) hn,?_⟩
  intro g
  change corrected χ w (Monoid.Coprod.inl g) = χ g
  simp [corrected,exponent]

/-- Coefficient injectivity for finite identity-matrix systems over a
commutative group, via extension of the identity homomorphism. -/
theorem abelian_identity (A : Type*) [CommGroup A] : IdentityInjectivity A := by
  intro m _ w h
  obtain ⟨ψ,hψ⟩ := extends_character (MonoidHom.id A) w h
  exact Function.LeftInverse.injective (show Function.LeftInverse ψ (solutionMap w) from hψ)

end
end CyclicTowers.Presentation
