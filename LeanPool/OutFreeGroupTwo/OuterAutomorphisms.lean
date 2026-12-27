/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.OutFreeGroupTwo.ExponentMatrix
public import LeanPool.OutFreeGroupTwo.Generators
import LeanPool.OutFreeGroupTwo.ModularPresentation
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# The outer automorphisms of the free group of rank two

The outer automorphism group of the free group on two generators is `GL(2, ℤ)`, by the action on the
abelianisation. This is a theorem of J. Nielsen (1917).

The surjectivity comes from the generation of `SL(2, ℤ)` by `S` and `T`. For the injectivity, let
`σ : x ↦ y, y ↦ x⁻¹` and `ρ : x ↦ yx, y ↦ x⁻¹`. Their classes satisfy the relations `ρ³ = σ²`,
`ρ⁶ = 1` of the presentation of `SL(2, ℤ)`, and by the theorem of generation every outer
automorphism is a product of these classes, times the exchange of `x` and `y` if the determinant
is `-1`.

## Main results

* `toGL_surjective`: every matrix of `GL(2, ℤ)` comes from an automorphism;
* `ker_toGL`: the automorphisms which act trivially on the abelianisation are the inner ones;
* `outEquiv`: `Out(FreeGroup (Fin 2)) ≃ GL(2, ℤ)`.

## References

* J. Nielsen, *Die Isomorphismen der allgemeinen, unendlichen Gruppe mit zwei Erzeugenden*,
  Math. Ann. 78 (1917), 385–397.
-/

@[expose] public section

namespace LeanPool.OutFreeGroupTwo

open FreeGroup (of)
open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped MatrixGroups

/-- The group of the inner automorphisms is normal. -/
instance normal_range_conj {G : Type*} [Group G] : (MulAut.conj (G := G)).range.Normal := ⟨by
  rintro _ ⟨a, rfl⟩ φ
  exact ⟨φ a, by
    ext1 w
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]⟩⟩

/-- The outer automorphism group of the free group on two generators. -/
abbrev OutF₂ : Type := AutF₂ ⧸ (MulAut.conj (G := FreeGroup (Fin 2))).range

/-! ## The matrices of the moves -/

lemma coe_toGL_swap : (toGL swap : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] := by
  ext i j
  rw [toGL_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma coe_toGL_invFirst : (toGL invFirst : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] := by
  ext i j
  rw [toGL_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma coe_toGL_move : (toGL move : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
  ext i j
  rw [toGL_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma det_toGL_swap : (toGL swap).det = -1 := by
  ext
  rw [GeneralLinearGroup.val_det_apply, coe_toGL_swap, Matrix.det_fin_two_of]
  norm_num

lemma det_toGL_invFirst : (toGL invFirst).det = -1 := by
  ext
  rw [GeneralLinearGroup.val_det_apply, coe_toGL_invFirst, Matrix.det_fin_two_of]
  norm_num

lemma det_toGL_move : (toGL move).det = 1 := by
  ext
  rw [GeneralLinearGroup.val_det_apply, coe_toGL_move, Matrix.det_fin_two_of]
  norm_num

private lemma toGL_S : toGL (invFirst * swap) = SpecialLinearGroup.toGL ModularGroup.S := by
  refine Units.ext ?_
  rw [map_mul, Units.val_mul, coe_toGL_invFirst, coe_toGL_swap]
  decide

private lemma toGL_T : toGL move = SpecialLinearGroup.toGL ModularGroup.T :=
  Units.ext (coe_toGL_move.trans (by decide))

private lemma mem_range_of_sl (u : SL(2, ℤ)) :
    SpecialLinearGroup.toGL u ∈ (toGL (α := Fin 2)).range := by
  have h : (⊤ : Subgroup SL(2, ℤ)) ≤ (toGL (α := Fin 2)).range.comap SpecialLinearGroup.toGL := by
    rw [← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨_, toGL_S⟩
    · exact ⟨_, toGL_T⟩
  exact h (Subgroup.mem_top u)

/-- Every matrix of `GL(2, ℤ)` is the action on `ℤ²` of an automorphism of the free group. -/
theorem toGL_surjective : Function.Surjective (toGL (α := Fin 2)) := by
  have h1 : ∀ u : GL (Fin 2) ℤ, u.det = 1 → u ∈ (toGL (α := Fin 2)).range := by
    intro u hu
    have h : SpecialLinearGroup.toGL (⟨u, congrArg Units.val hu⟩ : SL(2, ℤ)) = u :=
      Units.ext rfl
    exact h ▸ mem_range_of_sl _
  intro u
  rcases Int.units_eq_one_or u.det with hu | hu
  · exact h1 u hu
  · have h2 := h1 (u * toGL swap) (by rw [map_mul, hu, det_toGL_swap]; rfl)
    exact ((Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨swap, rfl⟩)).1 h2)

/-! ## The relations in the outer automorphism group -/

private noncomputable def σ : AutF₂ := invFirst * swap

private noncomputable def ρ : AutF₂ := move * σ

private lemma σ_zero : σ (of 0) = of 1 := by simp [σ]

private lemma σ_one : σ (of 1) = (of 0)⁻¹ := by simp [σ]

private lemma ρ_zero : ρ (of 0) = of 1 * of 0 := by
  rw [ρ, MulAut.mul_apply, σ_zero, move_one]

private lemma ρ_one : ρ (of 1) = (of 0)⁻¹ := by
  rw [ρ, MulAut.mul_apply, σ_one, map_inv, move_zero]

private lemma swap_sq : swap * swap = 1 := aut_ext (by simp) (by simp)

private lemma σ_pow_four : σ ^ 4 = 1 := by
  rw [show σ ^ 4 = σ * (σ * (σ * σ)) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
  refine aut_ext ?_ ?_ <;>
    simp only [MulAut.mul_apply, map_inv, σ_zero, σ_one, inv_inv, MulAut.one_apply]

private lemma ρ_pow_three : ρ ^ 3 = MulAut.conj (of 1 * of 0)⁻¹ * σ ^ 2 := by
  rw [show ρ ^ 3 = ρ * (ρ * ρ) by simp only [pow_succ, pow_zero, one_mul, mul_assoc], sq]
  refine aut_ext ?_ ?_ <;> rw [MulAut.mul_apply _ (MulAut.conj _), MulAut.conj_apply] <;>
    simp only [MulAut.mul_apply, map_mul, map_inv, ρ_zero, ρ_one, σ_zero, σ_one] <;>
    group

private lemma swap_σ : swap * σ * swap = σ⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  refine aut_ext ?_ ?_ <;> simp [σ_zero, σ_one]

private lemma swap_ρ : swap * ρ * swap = ρ⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  refine aut_ext ?_ ?_ <;> simp [ρ_zero, ρ_one]

/-- The class of an automorphism. -/
private def cl : AutF₂ →* OutF₂ := QuotientGroup.mk' _

private lemma cl_conj (w : FreeGroup (Fin 2)) : cl (MulAut.conj w) = 1 :=
  (QuotientGroup.eq_one_iff _).2 ⟨w, rfl⟩

private lemma cl_relations : cl ρ ^ 3 = cl σ ^ 2 ∧ cl ρ ^ 6 = 1 := by
  have h : cl ρ ^ 3 = cl σ ^ 2 := by
    rw [← map_pow, ρ_pow_three, map_mul, cl_conj, one_mul, map_pow]
  refine ⟨h, ?_⟩
  rw [show 6 = 3 * 2 from rfl, pow_mul, h, ← pow_mul, ← map_pow, σ_pow_four, map_one]

/-- The group generated by the classes of `ρ` and `σ`. -/
private noncomputable def K : Subgroup OutF₂ := Subgroup.closure {cl ρ, cl σ}

private lemma ρ_mem : cl ρ ∈ K := Subgroup.subset_closure (.inl rfl)

private lemma σ_mem : cl σ ∈ K := Subgroup.subset_closure (.inr rfl)

private lemma swap_K {k : OutF₂} (hk : k ∈ K) : cl swap * k * cl swap ∈ K := by
  have h1 : cl swap * cl swap = 1 := by rw [← map_mul, swap_sq, map_one]
  have h2 : (cl swap)⁻¹ = cl swap := inv_eq_of_mul_eq_one_right h1
  have h : K ≤ K.comap (MulAut.conj (cl swap)).toMonoidHom := by
    conv_lhs => rw [K]
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · change cl swap * cl ρ * (cl swap)⁻¹ ∈ K
      rw [h2, ← map_mul, ← map_mul, swap_ρ, map_inv]
      exact inv_mem ρ_mem
    · change cl swap * cl σ * (cl swap)⁻¹ ∈ K
      rw [h2, ← map_mul, ← map_mul, swap_σ, map_inv]
      exact inv_mem σ_mem
  have h3 := h hk
  change cl swap * k * (cl swap)⁻¹ ∈ K at h3
  rwa [h2] at h3

private lemma mem_or (φ : AutF₂) : cl φ ∈ K ∨ cl φ * cl swap ∈ K := by
  have h1 : cl swap * cl swap = 1 := by rw [← map_mul, swap_sq, map_one]
  have hT : cl move ∈ K := by
    rw [show move = ρ * σ⁻¹ by rw [ρ, mul_inv_cancel_right], map_mul, map_inv]
    exact mul_mem ρ_mem (inv_mem σ_mem)
  have hs : ∀ q : OutF₂, q ∈ K ∨ q * cl swap ∈ K →
      cl swap * q ∈ K ∨ cl swap * q * cl swap ∈ K := by
    rintro q (h | h)
    · exact .inr (swap_K h)
    · refine .inl ?_
      have := swap_K h
      rwa [mul_assoc, mul_assoc, h1, mul_one] at this
  have hk : ∀ k ∈ K, ∀ q : OutF₂, q ∈ K ∨ q * cl swap ∈ K → k * q ∈ K ∨ k * q * cl swap ∈ K := by
    intro k hk q h
    exact h.imp (mul_mem hk) fun h => mul_assoc k q _ ▸ mul_mem hk h
  have hi : invFirst = σ * swap := by rw [σ, mul_assoc, swap_sq, mul_one]
  have hφ : φ ∈ Subgroup.closure {swap, invFirst, move} := closure_moves ▸ Subgroup.mem_top φ
  induction hφ using Subgroup.closure_induction_left with
  | one => exact .inl (one_mem K)
  | mul_left x hx y _ ih =>
    rw [map_mul]
    rcases hx with rfl | rfl | rfl
    · exact hs _ ih
    · rw [hi, map_mul, mul_assoc]
      exact hk _ σ_mem _ (hs _ ih)
    · exact hk _ hT _ ih
  | inv_mul_cancel x hx y _ ih =>
    rw [map_mul]
    rcases hx with rfl | rfl | rfl
    · rw [inv_eq_of_mul_eq_one_right swap_sq]
      exact hs _ ih
    · rw [hi, mul_inv_rev, inv_eq_of_mul_eq_one_right swap_sq, map_mul, mul_assoc, map_inv]
      exact hs _ (hk _ (inv_mem σ_mem) _ ih)
    · rw [map_inv]
      exact hk _ (inv_mem hT) _ ih

/-! ## The theorem -/

/-- The action of the outer automorphisms on the abelianisation `ℤ²`. -/
def outToGL : OutF₂ →* GL (Fin 2) ℤ :=
  QuotientGroup.lift _ toGL <| by
    rintro _ ⟨w, rfl⟩
    exact toGL_conj w

lemma outToGL_mk (φ : AutF₂) : outToGL (QuotientGroup.mk φ) = toGL φ := rfl

private lemma outToGL_ρ : ((outToGL (cl ρ) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
    rMatrix := by
  change (toGL (move * (invFirst * swap)) : Matrix (Fin 2) (Fin 2) ℤ) = _
  rw [map_mul, toGL_S, toGL_T]
  decide

private lemma outToGL_σ : ((outToGL (cl σ) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
    sMatrix := by
  change (toGL (invFirst * swap) : Matrix (Fin 2) (Fin 2) ℤ) = _
  rw [toGL_S]
  decide

private lemma det_of_mem {k : OutF₂} (hk : k ∈ K) : (outToGL k).det = 1 := by
  have h : K ≤ (GeneralLinearGroup.det.comp outToGL).ker := by
    rw [K, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · ext
      change ((outToGL (cl ρ)).det : ℤ) = _
      rw [GeneralLinearGroup.val_det_apply, outToGL_ρ]
      decide
    · ext
      change ((outToGL (cl σ)).det : ℤ) = _
      rw [GeneralLinearGroup.val_det_apply, outToGL_σ]
      decide
  exact h hk

private lemma eq_one_of_mem {k : OutF₂} (hk : k ∈ K) (h : outToGL k = 1) : k = 1 := by
  have h1 := injective_of_relations (G := K) (r := ⟨cl ρ, ρ_mem⟩) (s := ⟨cl σ, σ_mem⟩)
    (Subtype.ext cl_relations.1) (Subtype.ext cl_relations.2)
    (by
      refine top_le_iff.1 ((Subgroup.closure_closure_coe_preimage (k := {cl ρ, cl σ})).ge.trans
        (Subgroup.closure_mono ?_))
      rintro ⟨x, hx⟩ (h | h)
      · exact .inl (Subtype.ext h)
      · exact .inr (Subtype.ext h))
    ((Units.coeHom _).comp (outToGL.comp K.subtype)) outToGL_ρ outToGL_σ
  exact congrArg Subtype.val
    (h1 (a₁ := ⟨k, hk⟩) (a₂ := 1) (by rw [map_one]; exact congrArg Units.val h))

lemma outToGL_bijective : Function.Bijective outToGL := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
    rcases mem_or φ with h | h
    · exact eq_one_of_mem h hq
    · have h1 := det_of_mem h
      rw [map_mul, show outToGL (cl φ) = 1 from hq, one_mul] at h1
      exact absurd (det_toGL_swap.symm.trans h1) (by decide)
  · intro u
    obtain ⟨φ, rfl⟩ := toGL_surjective u
    exact ⟨QuotientGroup.mk φ, rfl⟩

/-- **Nielsen's theorem** (1917): the outer automorphism group of the free group on two generators
is `GL(2, ℤ)`, by the action on the abelianisation. -/
noncomputable def outEquiv : OutF₂ ≃* GL (Fin 2) ℤ := MulEquiv.ofBijective outToGL outToGL_bijective

theorem outEquiv_mk (φ : AutF₂) : outEquiv (QuotientGroup.mk φ) = toGL φ := rfl

/-- The automorphisms of the free group on two generators which act trivially on the abelianisation
are the inner automorphisms. -/
theorem ker_toGL :
    (toGL (α := Fin 2)).ker = (MulAut.conj (G := FreeGroup (Fin 2))).range := by
  ext φ
  rw [MonoidHom.mem_ker, ← outToGL_mk, map_eq_one_iff _ outToGL_bijective.1,
    QuotientGroup.eq_one_iff]

end LeanPool.OutFreeGroupTwo
