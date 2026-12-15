/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LatticeMotion
public import Mathlib.Tactic.Ring

/-! A coordinate permutation in a finite-by-nilpotent subgroup must
fix every translation in that subgroup. There is no bound on the
size of the finite kernel or on the nilpotency class here. -/

@[expose] public noncomputable section
namespace BGT.Lattice
open scoped commutatorElement
open Equiv Finset

variable {n : ℕ} {a : Motion n} {v : Fin n → ℤ}
  {H : Subgroup (Motion n)} {I : Subgroup H}

theorem diff_zero (p : Perm (Fin n)) (h : diff p (diff p v) = 0) : diff p v = 0 := by
  let q := p.symm
  have inv (i) : diff p v (q i) = diff p v i := sub_eq_zero.mp (congrFun h i)
  have e (i) (k : ℕ) : v ((q ^ k) i) = v i + (k : ℤ) * diff p v i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Perm.mul_apply, ih, inv]
      change v (p.symm i) + _ = _
      rw [diff]
      push_cast
      ring
  funext i
  have d := e i (orderOf q)
  rw [pow_orderOf_eq_one, Perm.one_apply] at d
  have m := (add_eq_left.mp d.symm)
  exact (mul_eq_zero.mp m).resolve_left (Int.natCast_ne_zero.mpr (orderOf_pos q).ne')

theorem kernel_translation [Finite I] (hv : trans v ∈ H) (h : (⟨trans v, hv⟩ : H) ∈ I) :
    v = 0 := by
  let u : I := ⟨_, h⟩
  let f := H.subtype.comp I.subtype
  have eq := congrArg f (pow_orderOf_eq_one u)
  rw [map_pow, map_one] at eq
  change (trans v) ^ orderOf u = 1 at eq
  funext i
  have z := trans_pow v (orderOf u) i
  rw [eq, vec_one] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (Int.natCast_ne_zero.mpr (orderOf_pos u).ne')

theorem fixed_at [I.Normal] [Finite I] (ha : a ∈ H) (hv : trans v ∈ H) (j : ℕ)
    (level : QuotientGroup.mk' I ⟨trans v, hv⟩ ∈ Subgroup.upperCentralSeries (H ⧸ I) j) :
    diff a.rot v = 0 := by
  induction j generalizing v with
  | zero =>
    have eq : QuotientGroup.mk' I ⟨trans v, hv⟩ = 1 := level
    have e := kernel_translation hv ((QuotientGroup.eq_one_iff _).mp eq)
    rw [e]
    funext i
    simp [diff]
  | succ j ih =>
    let x : H := ⟨a, ha⟩
    let b : H := ⟨trans v, hv⟩
    have val : (⁅x, b⁆ : H).val = trans (diff a.rot v) := comm_trans a v
    have next : trans (diff a.rot v) ∈ H := val ▸ (⁅x, b⁆ : H).property
    apply diff_zero
    apply ih next
    rw [show (⟨trans (diff a.rot v), next⟩ : H) = ⁅x, b⁆ from Subtype.ext val.symm,
      map_commutatorElement, ← commutatorElement_inv]
    exact (Subgroup.upperCentralSeries (H ⧸ I) j).inv_mem
      (Subgroup.mem_upperCentralSeries_succ_iff.mp level (QuotientGroup.mk' I x))

theorem fixed (I : Subgroup H) [I.Normal] [Finite I] [Group.IsNilpotent (H ⧸ I)]
    (ha : a ∈ H) (hv : trans v ∈ H) : diff a.rot v = 0 :=
  fixed_at (I := I) ha hv (Group.nilpotencyClass (H ⧸ I))
    (by rw [Subgroup.upperCentralSeries_nilpotencyClass]; trivial)

end BGT.Lattice
