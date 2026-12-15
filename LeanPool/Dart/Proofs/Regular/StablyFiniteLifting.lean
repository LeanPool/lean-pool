/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Radicals.MatrixJacobson
public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.Proofs.RingTheorems.T100013
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.Tactic.NoncommRing

/-! # Lifting stable finiteness from quotients by ideals inside maximal left ideals

`isStablyFiniteRing_of_forall_isMaximal`: if every maximal left ideal `M` of `R` contains a
two-sided ideal `I` with `R ⧸ I` stably finite, then `R` is stably finite.  For `A * B = 1` in
`Mₙ(R)`, reducing mod each such `I` gives `B * A - 1 ∈ Mₙ(I) ⊆ Mₙ(M)`, so every entry of
`B * A - 1` lies in `J(R)`; hence `B * A - 1 ∈ J(Mₙ(R))`, so `B * A` has a left inverse, and it is
idempotent (`(BA)(BA) = B(AB)A = BA`), so `B * A = 1`.  This is the "stable finiteness lifts
modulo `J`" step of Lam, *Exercises in Classical Ring Theory*, comment to Ex. 20.9. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- An idempotent whose difference from `1` lies in the Jacobson radical is `1`. -/
theorem eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson {e : R} (he : IsIdempotentElem e)
    (hJ : e - 1 ∈ Ring.jacobson R) : e = 1 := by
  rw [← Ideal.jacobson_bot] at hJ
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 hJ 1
  rw [Ideal.mem_bot] at hz
  have hze : z * e = 1 := by
    have : z * 1 * (e - 1) + z - 1 = z * e - 1 := by noncomm_ring
    rw [this, sub_eq_zero] at hz
    exact hz
  calc e = (z * e) * e := by rw [hze, one_mul]
    _ = z * (e * e) := mul_assoc _ _ _
    _ = 1 := by rw [he.eq, hze]

/-- **Stable finiteness lifts from quotients inside maximal left ideals.** -/
theorem isStablyFiniteRing_of_forall_isMaximal
    (h : ∀ M : Ideal R, M.IsMaximal →
      ∃ (I : Ideal R) (_ : I.IsTwoSided), I ≤ M ∧ IsStablyFiniteRing (R ⧸ I)) :
    IsStablyFiniteRing R := by
  refine ⟨fun n => ⟨fun {A B} hAB => ?_⟩⟩
  have hmem : B * A - 1 ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R) := by
    rw [ring_jacobson_matrix, Ideal.mem_matrix]
    intro i j
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro M hM
    obtain ⟨I, _, hIM, hI⟩ := h M hM
    let f := (Ideal.Quotient.mk I).mapMatrix (m := Fin n)
    have h1 : f A * f B = 1 := by rw [← map_mul, hAB, map_one]
    have h2 : f (B * A - 1) = 0 := by
      rw [map_sub, map_mul, map_one, mul_eq_one_comm.mp h1, sub_self]
    have h3 := congrFun (congrFun h2 i) j
    simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at h3
    exact hIM (Ideal.Quotient.eq_zero_iff_mem.mp h3)
  refine eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson ?_ hmem
  change B * A * (B * A) = B * A
  rw [mul_assoc, ← mul_assoc A, hAB, one_mul]

/-- A division ring (in the `IsDivisionRing` sense) is stably finite. -/
theorem isStablyFiniteRing_of_isDivisionRing (h : IsDivisionRing R) : IsStablyFiniteRing R := by
  let := h.toDivisionRing
  infer_instance

/-- If `M` is a maximal left ideal that is two-sided, then `R ⧸ M` is a division ring. -/
theorem isDivisionRing_quotient_of_isMaximal (M : Ideal R) [M.IsTwoSided] (hM : M.IsMaximal) :
    IsDivisionRing (R ⧸ M) := by
  have : Nontrivial (R ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hM.ne_top
  refine isDivisionRing_of_bot_isMaximal ⟨⟨bot_ne_top, fun K hK => ?_⟩⟩
  -- pull `K` back to a left ideal of `R` strictly containing `M`
  have hlt : M < K.comap (Ideal.Quotient.mk M) := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun heq => hK.ne ?_
    · simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    · refine le_antisymm bot_le fun y hy => ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have : x ∈ M := heq ▸ (show x ∈ K.comap (Ideal.Quotient.mk M) from hy)
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr this]
  have htop := hM.out.2 _ hlt
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (show x ∈ K.comap (Ideal.Quotient.mk M) from htop ▸ Submodule.mem_top)

end DartLean
