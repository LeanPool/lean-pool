/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapCharacter
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Powers of conjugation on the part of the abelianization invisible
to all integral characters. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Function

open Classical in
theorem finite_orbit_fixed {X : Type} {T : X → X} (ti : Injective T) {x : X}
    (F : Finset X) (orbit : ∀ i : ℕ, T ^[i] x ∈ F) :
    T ^[F.card.factorial] x = x := by
  let f := fun i : Fin (F.card + 1) => (⟨T ^[i.val] x, orbit _⟩ : ↥F)
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have periodic {a b : ℕ} (lt : a < b) (le : b ≤ F.card) (e : T ^[a] x = T ^[b] x) :
      T ^[F.card.factorial] x = x := by
    have t : IsPeriodicPt T (b - a) x := by
      change T ^[b - a] x = x
      apply ti.iterate a
      rw [← iterate_add_apply, Nat.add_sub_of_le lt.le, e]
    exact t.trans_dvd (Nat.dvd_factorial (by omega) (by omega))
  rcases ne.lt_or_gt with ij|ji
  · exact periodic ij (Nat.le_of_lt_succ j.isLt) (congrArg Subtype.val e)
  exact periodic ji (Nat.le_of_lt_succ i.isLt) (congrArg Subtype.val e.symm)

namespace Characters
variable {K : Type} [Group K] [Group.FG K]

open Classical in
theorem finite_invisible (K : Type) [Group K] [Group.FG K] :
    ∃ F : Finset (Group.Abelianization K), ∀ x : K, (∀ f : Characters K, val f x = 0) →
      Group.Abelianization.of x ∈ F := by
  have : Group.FG (Group.Abelianization K) :=
    Group.fg_of_surjective (f := Group.Abelianization.of) (QuotientGroup.mk_surjective (s :=
        commutator K))
  obtain ⟨ι, j, _, _, p, hp, e, ⟨q⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod
    (Group.Abelianization K)
  let A := j → Multiplicative ℤ
  let B := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let t : K →* A := (MonoidHom.fst A B).comp (q.toMonoidHom.comp Group.Abelianization.of)
  refine ⟨univ.image (fun z : B => q.symm (1, z)),?_⟩
  intro x hx
  have vanish : (q (Group.Abelianization.of x)).1 = 1 := by
    funext a
    let l := (Pi.evalMonoidHom (fun _ : j => Multiplicative ℤ) a).comp t
    exact hx (MonoidHom.toAdditiveLeft l)
  exact mem_image.mpr ⟨(q (Group.Abelianization.of x)).2, mem_univ _, q.injective (by
    rw [q.apply_symm_apply, ← vanish])⟩

open Classical in
theorem torsion_power (σ : MulAut K) :
    ∃ p : ℕ, 0 < p ∧ ∀ x : K, (∀ f : Characters K, val f x = 0) →
      (σ ^ p) x * x⁻¹ ∈ commutator K := by
  obtain ⟨F, t⟩ := finite_invisible K
  refine ⟨F.card.factorial, Nat.factorial_pos _,?_⟩
  intro x hx
  let τ := MulEquiv.abelianizationCongr (σ : K ≃* K)
  have it (i : ℕ) : (⇑τ) ^[i] (Group.Abelianization.of x) = Group.Abelianization.of ((σ ^ i) x) :=
      by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih, pow_succ', MulAut.mul_apply]
      exact Group.abelianizationCongr_of _ _
  have mem (i : ℕ) : (⇑τ) ^[i] (Group.Abelianization.of x) ∈ F := by
    rw [it]
    exact t _ fun f => hx (action (σ ^ i) f)
  have a := finite_orbit_fixed τ.injective F mem
  rw [it] at a
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, a, mul_inv_cancel]

end Characters
end BGT.Gap
