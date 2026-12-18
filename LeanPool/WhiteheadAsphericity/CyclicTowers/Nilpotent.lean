/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Presentation

/-!
# Identity exponent matrices and central extensions

A homomorphism of coefficients into a group extends to a solution if its
reduction modulo the center does. Solutions are lifted by correcting the
central errors, using the exponent matrix exactly once in the correction.
-/

@[expose] public section

namespace CyclicTowers.Presentation

open Multiplicative
open scoped IsMulCommutative
noncomputable section

variable {G H : Type*} [Group G] [Group H] {m : ℕ}

/-- A solution in H of equations over G, with a prescribed coefficient map. -/
def SolvableAt (w : Fin m → Equation G (Fin m)) (χ : G →* H) : Prop :=
  ∃ e : Equation G (Fin m) →* H, e.comp Monoid.Coprod.inl = χ ∧ ∀ i, e (w i) = 1

/-- A homomorphism taking values in the center extends from a list of central
values on the variables. All coefficients are sent to the identity. -/
def centralFactor (G : Type*) [Group G] (c : Fin m → Subgroup.center H) :
    Equation G (Fin m) →* Subgroup.center H where
  toFun x := ∏ j, c j ^ (exponent j x).toAdd
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, toAdd_mul, zpow_add, Finset.prod_mul_distrib]

@[simp] theorem centralFactor_inl (c : Fin m → Subgroup.center H) (g : G) :
    centralFactor G c (Monoid.Coprod.inl g) = 1 := by
  simp [centralFactor, exponent]

theorem centralFactor_rel (w : Fin m → Equation G (Fin m))
    (hw : ∀ i j, exponent j (w i) = ofAdd (if i = j then 1 else 0))
    (c : Fin m → Subgroup.center H) (i : Fin m) :
    centralFactor G c (w i) = c i := by
  change (∏ j, c j ^ (exponent j (w i)).toAdd) = c i
  rw [Finset.prod_eq_single i]
  · simp [hw]
  · intro j _ hj
    simp [hw, Ne.symm hj]
  · simp

/-- Multiply an arbitrary evaluation by a central correction. -/
def centralCorrection (e : Equation G (Fin m) →* H) (c : Fin m → Subgroup.center H) :
    Equation G (Fin m) →* H where
  toFun x := e x * (centralFactor G c x).val
  map_one' := by simp
  map_mul' x y := by
    have hc : Commute (e y) (centralFactor G c x).val :=
      Subgroup.mem_center_iff.mp (centralFactor G c x).property (e y)
    rw [map_mul, map_mul, Subgroup.coe_mul]
    exact hc.mul_mul_mul_comm _ _

/-- Solve modulo the center, lift arbitrary values of the variables, then
remove each of the central errors without affecting the other equations. -/
theorem solve_mod_center (w : Fin m → Equation G (Fin m))
    (hw : ∀ i j, exponent j (w i) = ofAdd (if i = j then 1 else 0))
    (χ : G →* H)
    (ih : SolvableAt w ((QuotientGroup.mk' (Subgroup.center H)).comp χ)) :
    SolvableAt w χ := by
  let q := QuotientGroup.mk' (Subgroup.center H)
  obtain ⟨e, he, hw0⟩ := ih
  have hchoose (i : Fin m) :
      ∃ a : H, q a = e (Monoid.Coprod.inr (FreeGroup.of i)) :=
    QuotientGroup.mk'_surjective _ _
  choose a ha using hchoose
  let E := Monoid.Coprod.lift χ (FreeGroup.lift a)
  have heq : q.comp E = e := by
    apply Monoid.Coprod.hom_ext
    · exact he.symm
    · refine FreeGroup.ext_hom _ _ fun i => ?_
      simpa only [E, MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inr,
        FreeGroup.lift_apply_of] using ha i
  have hcen (i : Fin m) : E (w i) ∈ Subgroup.center H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (q.comp E) (w i) = 1
    rw [heq, hw0]
  let c : Fin m → Subgroup.center H := fun i =>
    ⟨(E (w i))⁻¹, Subgroup.inv_mem _ (hcen i)⟩
  refine ⟨centralCorrection E c, ?_, fun i => ?_⟩
  · apply MonoidHom.ext
    intro g
    simp [centralCorrection, E]
  · change E (w i) * (centralFactor G c (w i)).val = 1
    rw [centralFactor_rel w hw c i]
    exact mul_inv_cancel _

/-- Every solution annihilates the kernel of the map on coefficients. -/
theorem character_kills_obstruction (w : Fin m → Equation G (Fin m))
    {χ : G →* H} (he : SolvableAt w χ) {g : G} (hg : solutionMap w g = 1) :
    χ g = 1 := by
  obtain ⟨e, hχ, hw⟩ := he
  have hle : Subgroup.normalClosure (Set.range w) ≤ e.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact MonoidHom.mem_ker.mpr (hw i)
  rw [← hχ]
  exact MonoidHom.mem_ker.mp (hle ((solutionMap_eq_one w g).mp hg))

/-- Any coefficient map into a nilpotent group admits a simultaneous solution
of all the equations with identity exponent matrix. -/
theorem solve_nilpotent (w : Fin m → Equation G (Fin m))
    (hw : ∀ i j, exponent j (w i) = ofAdd (if i = j then 1 else 0))
    [Group.IsNilpotent H] (χ : G →* H) : SolvableAt w χ := by
  revert χ
  refine Group.nilpotent_center_quotient_ind
    (P := fun K _ _ => ∀ χ : G →* K, SolvableAt w χ) H ?_ ?_
  · intro K _ _ χ
    exact ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  · intro K _ _ ih χ
    exact solve_mod_center w hw χ (ih _)

/-- Every finite identity-matrix system preserves the nilpotent coefficient group. -/
theorem nilpotent_identity (G : Type*) [Group G] [Group.IsNilpotent G] :
    IdentityInjectivity G := by
  intro m _ w hw
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro g hg
  rw [Subgroup.mem_bot]
  exact character_kills_obstruction w (solve_nilpotent w hw (MonoidHom.id G))
    (MonoidHom.mem_ker.mp hg)

/-- The quotient by a term of the lower central series is nilpotent. -/
theorem quotient_lower_nilpotent (G : Type*) [Group G] (n : ℕ) :
    Group.IsNilpotent (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n) := by
  let L := (⊤ : Subgroup G).lowerCentralSeries n
  let q := QuotientGroup.mk' L
  have ht : Subgroup.map q ⊤ = ⊤ :=
    (MonoidHom.range_eq_map q).symm.trans
      (MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective L))
  have hz : L.map q = ⊥ := by
    apply (Subgroup.map_eq_bot_iff _).mpr
    exact (QuotientGroup.ker_mk' L).symm.le
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  use n
  unfold L at hz
  rw [Subgroup.map_lowerCentralSeries, ht] at hz
  exact hz

/-- For *every* group, any coefficient killed by such a system lies in
every term of the lower central series. -/
theorem obstruction_in_lower_central (w : Fin m → Equation G (Fin m))
    (hw : ∀ i j, exponent j (w i) = ofAdd (if i = j then 1 else 0)) :
    (solutionMap w).ker ≤ ⨅ n, (⊤ : Subgroup G).lowerCentralSeries n := by
  intro g hg
  apply Subgroup.mem_iInf.mpr
  intro n
  let := quotient_lower_nilpotent G n
  apply (QuotientGroup.eq_one_iff _).mp
  exact character_kills_obstruction w
    (solve_nilpotent w hw (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries n)))
      (MonoidHom.mem_ker.mp hg)

/-- Identity-matrix coefficient injectivity for residually nilpotent groups,
expressed using the intersection of Mathlib’s lower central series. -/
theorem residually_nilpotent_identity
    (h : (⨅ n, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥) :
    IdentityInjectivity G := by
  intro m _ w hw
  apply (MonoidHom.ker_eq_bot_iff _).mp
  exact le_bot_iff.mp ((obstruction_in_lower_central w hw).trans h.le)

/-- Residual nilpotence supplies coefficient injectivity in the triviality
and homology criterion for the old presentation. -/
theorem proposition_1_3_residual {A O I X : Type*}
    (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X))
    (hsep : (⨅ n, (⊤ : Subgroup (Old r)).lowerCentralSeries n) = ⊥)
    (hD : Function.Surjective (boundary ℚ r))
    (hL : Function.Injective (boundary ℤ (combined r w)))
    (hambient : Subsingleton (PresentedGroup (Set.range (combined r w)))) :
    Subsingleton (Old r) ∧ Function.Bijective (boundary ℤ r) :=
  proposition_1_3 r w (residually_nilpotent_identity hsep) hD hL hambient

end

end CyclicTowers.Presentation
