/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.StablyFiniteLifting
public import LeanPool.Dart.Proofs.RingTheorems.T100015
public import LeanPool.Dart.RingProperties.P42.Def
public import Mathlib.RingTheory.HopkinsLevitzki

/-! # `T100180` — a PI ring is stably finite (hence Dedekind finite)

**Citation** (`T100180/CITE.yaml`): L. H. Rowen, *Polynomial Identities in Ring Theory*,
Academic Press (1980), Proposition 1.6.5, p. 42: a PI ring is Dedekind finite.

**Generalization over the entry.**  T100180 states *PI ⟹ Dedekind finite*.  The theorem proves the
stronger *PI ⟹ stably finite* (`P42`, which implies `P41`); this part goes beyond Rowen 1.6.5.
Proof: for a maximal left ideal `M`, `P = ann_R(R ⧸ M)` is a two-sided ideal inside `M`, and
`R ⧸ P` is left primitive and PI, hence simple Artinian by Kaplansky's theorem
(`Kaplansky.P4_of_P74_of_P51`), hence Noetherian and so stably finite.  Stable finiteness then
lifts to `R` (`isStablyFiniteRing_of_forall_isMaximal`). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- A polynomial identity passes to surjective images. -/
theorem P51_of_surjective {S : Type*} [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    (h : P51 R) : P51 S := by
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun s => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r : Fin n → R, (fun i => f (r i)) = s :=
    ⟨fun i => Function.surjInv hf (s i), funext fun i => Function.surjInv_eq hf (s i)⟩
  rw [← P51.evalPI_map, hid, map_zero]

/-- **T100180** (DaRT side codes `0 ⟹ 0`): a PI ring is stably finite. -/
@[dart_ring_theorem]
theorem T100180 : P51 R → P42 R := by
  intro h
  refine isStablyFiniteRing_of_forall_isMaximal fun M hM => ?_
  refine ⟨Module.annihilator R (R ⧸ M), inferInstance, fun x hx => ?_, ?_⟩
  · have := Module.mem_annihilator.mp hx (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this
    exact this
  · let A := R ⧸ Module.annihilator R (R ⧸ M)
    let _ : Module A (R ⧸ M) := Module.quotientAnnihilator
    have hsR : IsSimpleModule R (R ⧸ M) := (isSimpleModule_iff_isCoatom).mpr hM.out
    have hs : IsSimpleModule A (R ⧸ M) := by
      have : RingHomSurjective (Ideal.Quotient.mk (Module.annihilator R (R ⧸ M))) :=
        ⟨Ideal.Quotient.mk_surjective⟩
      exact (LinearMap.isSimpleModule_iff_of_bijective
        (Module.isTorsionBySet_annihilator R (R ⧸ M)).semilinearMap Function.bijective_id).mp hsR
    have hfaith : FaithfulSMul A (R ⧸ M) := by
      refine ⟨fun {a b} hab => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
      have := hab m
      change a • m = b • m at this
      rw [sub_smul, this, sub_self]
    have h74 : P74.left A := ⟨R ⧸ M, inferInstance, inferInstance, hs, hfaith⟩
    have h51 : P51 A := P51_of_surjective _ Ideal.Quotient.mk_surjective h
    obtain ⟨-, hart⟩ := Kaplansky.P4_of_P74_of_P51 h74 h51
    infer_instance

end DartLean
