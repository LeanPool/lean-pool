/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetIntrinsic

/-! Exact farthest coset count for an arbitrary set of simplex punctures. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {r : ℕ} {T : Finset V}

/-- Fewer than half the vectors missing guarantees that the columns
span the whole ambient space, independently of any rank assumption. -/
theorem full_of_few (few : 2 * (missing g).card < Fintype.card V) : full g := by
  intro a vac
  by_contra nonzero
  have cov : univ.filter (fun x => a x ≠ 0) ⊆ missing g := by
    intro x hx
    have out := (mem_filter.mp hx).2
    rw [missing_iff]
    refine ⟨fun e => out (by rw [e, map_zero]), fun i e => out ?_⟩
    rw [← e, vac]
  have bound := card_le_card cov
  have e := spin_sum a nonzero
  have step (x : V) : spin (a x) = 1 - 2 * (if a x ≠ 0 then 1 else 0) :=
    (by decide : ∀ u, spin u = 1 - 2 * (if u ≠ 0 then 1 else 0)) _
  simp_rw [step] at e
  rw [sum_sub_distrib, ← mul_sum, sum_boole] at e
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at e
  omega

open Classical in
/-- The punctured coordinate set and its canonical labelling. -/
def retained (T : Finset V) : Finset V := univ \ insert 0 T

/-- The column map on the nonzero points left after deleting T. -/
def puncture (T : Finset V) : retained T → V := Subtype.val

omit [Module (ZMod 2) V] in
theorem mem_retained {v : V} : v ∈ retained T ↔ v ≠ 0 ∧ v ∉ T := by
  simp [retained, not_or]

omit [Module (ZMod 2) V] in
theorem missing_puncture (valid : 0 ∉ T) : missing (puncture T) = T := by
  ext v
  rw [missing_iff]
  constructor
  · rintro ⟨nz, absent⟩
    by_contra h
    exact absent ⟨v, mem_retained.mpr ⟨nz, h⟩⟩ rfl
  · intro hv
    refine ⟨fun h => valid (h ▸ hv), fun i e => (mem_retained.mp i.property).2 ?_⟩
    change i.val = v at e
    exact e.symm ▸ hv

theorem projective_puncture (valid : 0 ∉ T) (few : 2 * T.card < Fintype.card V) :
    projective (puncture T) := by
  rw [← missing_puncture valid] at few
  exact ⟨⟨full_of_few few, fun i => (mem_retained.mp i.property).1⟩, Subtype.val_injective⟩

/-- No spanning, distance or independence condition is imposed on T.
The output includes length, dimension, covering radius, distinct
farthest cosets and all farthest vectors. -/
theorem punctured_counts (rank : Module.finrank (ZMod 2) V = r)
    (hr : 15 ≤ r) (valid : 0 ∉ T) (omitted : T.card = r - 1) :
    let C := code (puncture T)
    let N := 2 ^ r
    let q := N / 2 - r
    let m := formula T r N
    Fintype.card (retained T) = N - r ∧
    Module.finrank (ZMod 2) C = r ∧
    covering C q ∧ (farCosets C q).card = m ∧ (farWords C q).card = N * m := by
  have size : Fintype.card V = 2 ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, rank]
  have few : 2 * T.card < Fintype.card V := by
    have half : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
    have e : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
    omega
  have pg := projective_puncture valid few
  have om := congrArg Finset.card (missing_puncture valid)
  have length := missing_count pg
  have eq := code_counts pg rank hr (om.trans omitted)
  rw [missing_puncture valid] at eq
  exact ⟨by omega, (code_rank pg.1.1).trans rank, eq⟩

end
end ThreeWeight.General.IntegralWalsh.Farthest
