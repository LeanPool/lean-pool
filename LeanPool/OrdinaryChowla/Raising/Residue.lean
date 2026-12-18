/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Grid

/-! # Exact joint residue law on a full period of aligned blocks -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Entropy Entropy.Row

/-- Adjoint single-prime row in harmonic weights. -/
def lifted (p : ℕ) (a : Word) : Word :=
  fun n => if p ∣ n then -(p : ℂ) * a (n / p) else 0

namespace Stage.Valid

variable {S : Stage} {r : ℝ} (h : S.Valid)

/-- Residue making the shifted coordinate divisible by `p`. -/
def residue (p : S.P) (x : S.Sample r) : Fin p.val :=
  ⟨(p.val - S.start x % p.val) % p.val, Nat.mod_lt _ (h.prime _ p.property).pos⟩

/-- Quotient by `p` of the first marked position in the sampled block. -/
def offset (p : S.P) (x : S.Sample r) : ℕ := (S.start x + (h.residue p x).val) / p.val

/-- Negated word starting at the quotient offset. -/
def raw (a : Word) (p : S.P) (x : S.Sample r) : Word :=
  fun t => -a (h.offset p x + t)

lemma divisible (p : S.P) (x : S.Sample r) :
    p.val ∣ S.start x + (h.residue p x).val := by
  have he : S.start x + (h.residue p x).val ≡
      S.start x % p.val + (p.val - S.start x % p.val) [MOD p.val] :=
    (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
  rw [Nat.add_sub_of_le (Nat.mod_lt _ (h.prime _ p.property).pos).le] at he
  exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

lemma offset_pos (p : S.P) (x : S.Sample r) : 0 < h.offset p x :=
  Nat.div_pos (Nat.le_of_dvd (by unfold start; omega) (h.divisible p x))
    (h.prime _ p.property).pos

lemma residue_iff (p : S.P) (x : S.Sample r) (v : Fin S.N) :
    p.val ∣ S.point x v ↔ v.val % p.val = (h.residue p x).val := by
  have hd := Nat.modEq_zero_iff_dvd.mpr (h.divisible p x)
  have he : p.val ∣ S.point x v ↔ v.val ≡ (h.residue p x).val [MOD p.val] := by
    constructor
    · intro hv
      exact Nat.ModEq.add_left_cancel' (S.start x) ((Nat.modEq_zero_iff_dvd.mpr hv).trans hd.symm)
    · intro hv
      exact Nat.modEq_zero_iff_dvd.mp ((hv.add_left _).trans hd)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (h.residue p x).isLt] at he

lemma div_point (p : S.P) (x : S.Sample r) (v : Fin S.N)
    (hv : p.val ∣ S.point x v) :
    S.point x v / p.val = h.offset p x + v.val / p.val := by
  have he : S.point x v = p.val * (h.offset p x + v.val / p.val) := by
    rw [Nat.mul_add, offset, Nat.mul_div_cancel' (h.divisible p x),
      ← (h.residue_iff p x v).mp hv, Nat.add_assoc, Nat.mod_add_div]
    rfl
  rw [he, Nat.mul_div_cancel_left _ (h.prime _ p.property).pos]

lemma response_raw (p : S.P) (x : S.Sample r) (v : Fin S.N) (a : Word) :
    response (h.residue p) (h.raw a p) x v = lifted p.val a (S.point x v) := by
  by_cases hv : p.val ∣ S.point x v
  · simp [response, raw, lifted, spike, hv, (h.residue_iff p x v).mp hv, h.div_point p x v hv]
  · simp [response, lifted, spike, hv, mt (h.residue_iff p x v).mpr hv]

include h in
lemma index_lt (p : S.P) (v : Fin S.N) : v.val / p.val < S.h := by
  rw [Nat.div_lt_iff_lt_mul (h.prime _ p.property).pos, Nat.mul_comm]
  exact v.isLt.trans_le (Nat.mul_le_mul_right _ (h.lower _ p.property))

lemma residue_bijective (i : S.cells r) :
    Function.Bijective (fun j : Fin S.Q => fun p : S.P => h.residue p (i, j)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, Fintype.card_congr (Equiv.ofBijective _ (Erase.residues_bijective h.prime))⟩
  intro u v he
  apply (Erase.residues_bijective h.prime).injective
  funext p
  apply Fin.ext
  have hu := Nat.modEq_zero_iff_dvd.mpr (h.divisible p (i, u))
  have hv := Nat.modEq_zero_iff_dvd.mpr (h.divisible p (i, v))
  have he' : h.residue p (i, u) = h.residue p (i, v) := congrFun he p
  rw [he'] at hu
  have h₁ := Nat.ModEq.add_right_cancel' _ (hu.trans hv.symm)
  have h₂ := Nat.ModEq.add_right_cancel' 1 h₁
  have h₃ := Nat.ModEq.cancel_right_of_coprime (h.coprime _ p.property) h₂
  exact Nat.ModEq.add_left_cancel' (i.val * S.Q) h₃

end Stage.Valid

namespace Stage.Frame

variable {S : Stage} {r : ℝ}

/-- Every residue vector has exactly the independent uniform probability. -/
lemma residue_atom (f : S.Frame r) (b : ∀ p : S.P, Fin p.val) :
    atom (S.prob r) (fun x p => f.residue p x) b =
      1 / Fintype.card (∀ p : S.P, Fin p.val) := by
  have hc : Fintype.card (Fin S.Q) = Fintype.card (∀ p : S.P, Fin p.val) :=
    Fintype.card_congr (Equiv.ofBijective _ (Erase.residues_bijective f.prime))
  rw [atom, Fintype.sum_prod_type]
  calc
    _ = ∑ i : S.cells r, (1 / (i.val : ℝ)) / S.total r * (Fintype.card (Fin S.Q) : ℝ)⁻¹ := by
      refine sum_congr rfl fun i _ => ?_
      let g := fun j : Fin S.Q => fun p : S.P => f.residue p (i, j)
      have hg : Function.Bijective g := f.residue_bijective i
      obtain ⟨j, rfl⟩ := hg.surjective b
      change (∑ u, if g u = g j then S.prob r (i, u) else 0) = _
      simp only [hg.injective.eq_iff, sum_ite_eq', mem_univ, ite_true]
      rfl
    _ = _ := by
      rw [← sum_mul, ← sum_div, sum_coe_sort (S.cells r) (fun i => 1 / (i : ℝ)), hc]
      change S.total r / S.total r * _ = _
      rw [div_self f.total_pos.ne', one_mul, one_div]

end Stage.Frame
end Chowla.Raise
