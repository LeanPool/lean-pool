/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MarkovMaxPICenter
public import LeanPool.Dart.Proofs.PI.PITNilpotent
public import LeanPool.Dart.Proofs.RingTheorems.T100180
public import LeanPool.Dart.Proofs.RingTheorems.T125
public import LeanPool.Dart.Proofs.RingProperties.P51.Def

/-! # Markov 1981: T640 / T100101 / T100165 reduced to the central-polynomial core

V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math. **31** (1985) 3238–3242.

Everything in Markov's Theorem 1.5 and Corollary 1.8 that does **not** need a Kaplansky (central)
polynomial is proved in `MarkovMaxPI.lean` / `MarkovMaxPICenter.lean`.  What remains is a single
"core" pair of statements, Markov's Lemmas 2.3–2.5 and 2.7 (induction on PI degree, Kaplansky
polynomial, Azumaya algebras, localization of the regular centre):

* `CoreMax`  — a semiprime PI ring satisfying condition (4) is a **left** max ring (Lemma 2.5);
* `CoreSPR`  — a semiprime PI ring satisfying condition (4) is strongly π-regular
  (Lemma 2.7, (4) ⟹ (6)).

This file proves that these two statements imply the DaRT entries:

* `P148_right_iff_P45_of_core`  — **T640** (semiprime PI: right max ↔ strongly π-regular);
* `P148_right_iff_P46_of_core`  — **T100101** (semiprime PI: right max ↔ π-regular);
* `P148_right_iff_left_of_core`  — **T100165** (PI: right max ↔ left max, Markov Cor. 1.8), which
  needs only `CoreMax`; its non-semiprime part is Thm 1.4 (`MarkovMaxPI.P148_left_iff`) plus
  Prop. 1.7 (`P97_right_iff_left_of_P51`).

Once `CoreMax`/`CoreSPR` are proved, the `T_` files are one-liners. -/

@[expose] public section

universe u

namespace DartLean



namespace MarkovMaxPI

/-- **The remaining core, part 1** (Markov Lemma 2.5): semiprime PI + condition (4) ⟹ left max. -/
def CoreMax : Prop :=
  ∀ (R : Type u) [Ring R], P11 R → P51 R → CenterRegularQuot R → P148.left R

/-- **The remaining core, part 2** (Markov Lemma 2.7, (4) ⟹ (6)): semiprime PI + condition (4) ⟹
strongly π-regular. -/
def CoreSPR : Prop :=
  ∀ (R : Type u) [Ring R], P11 R → P51 R → CenterRegularQuot R → P45 R

variable {R : Type u} [Ring R]

/-- Condition (4) transports along ring isomorphisms. -/
theorem CenterRegularQuot.of_ringEquiv {S : Type u} [Ring S] (e : R ≃+* S)
    (h : CenterRegularQuot R) : CenterRegularQuot S := fun A _ f hf hA =>
  h A (f.comp e.toRingHom) (hf.comp e.surjective) hA

/-- Condition (4) passes to `Rᵐᵒᵖ`. -/
theorem CenterRegularQuot.op (h : CenterRegularQuot R) : CenterRegularQuot Rᵐᵒᵖ :=
  CenterRegularQuot.of_op (R := Rᵐᵒᵖ) (h.of_ringEquiv (RingEquiv.opOp R))

/-- `CoreMax` gives right max rings too. -/
theorem P148_right_of_coreMax (core : CoreMax.{u}) (h11 : P11 R) (h51 : P51 R)
    (h4 : CenterRegularQuot R) : P148.right R :=
  core Rᵐᵒᵖ (P11.symmetric h11) (P51.symmetric h51) h4.op

/-- **Markov Thm 1.5 (1) ↔ (2) for semiprime PI rings, modulo `CoreMax`.** -/
theorem P148_right_iff_left_of_semiprime_of_core (core : CoreMax.{u}) (h11 : P11 R)
    (h51 : P51 R) : P148.right R ↔ P148.left R :=
  ⟨fun h => core R h11 h51 (centerRegularQuot_of_P148_right h),
    fun h => P148_right_of_coreMax core h11 h51 (centerRegularQuot_of_P148_left h)⟩

/-- **T640 modulo the core**: semiprime PI: right max ↔ strongly π-regular. -/
theorem P148_right_iff_P45_of_core (coreM : CoreMax.{u}) (coreS : CoreSPR.{u})
    (h11 : P11 R) (h51 : P51 R) : P148.right R ↔ P45 R :=
  ⟨fun h => coreS R h11 h51 (centerRegularQuot_of_P148_right h),
    fun h => P148_right_of_coreMax coreM h11 h51 (centerRegularQuot_of_P45 h)⟩

/-- **T100101 modulo the core**: semiprime PI: right max ↔ π-regular. -/
theorem P148_right_iff_P46_of_core (coreM : CoreMax.{u}) (coreS : CoreSPR.{u})
    (h11 : P11 R) (h51 : P51 R) : P148.right R ↔ P46 R :=
  ⟨fun h => T125 (coreS R h11 h51 (centerRegularQuot_of_P148_right h)),
    fun h => P148_right_of_coreMax coreM h11 h51 (centerRegularQuot_of_P46 h)⟩

/-- `R ⧸ J(R)` is semiprime (no PI needed): `ā RBar ā = 0` makes `RBar ā` a nil left ideal. -/
theorem P11_quotient_jacobson : P11 (R ⧸ Ring.jacobson R) := by
  intro a ha
  have hJ : Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := Ring.jacobson_quotient_jacobson R
  have hmem : a ∈ Ring.jacobson (R ⧸ Ring.jacobson R) := by
    refine DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := Ideal.span {a}) ?_
      (Ideal.subset_span rfl)
    intro y hy
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    exact ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc a, ha, mul_zero]⟩
  rw [hJ] at hmem
  exact (Submodule.mem_bot _).1 hmem

/-- **Markov Cor. 1.8, right ⟹ left, modulo `CoreMax`** (a PI right max ring is left max). -/
theorem P148_left_of_right_of_core (core : CoreMax.{u}) (h51 : P51 R)
    (h : P148.right R) : P148.left R := by
  have hq : P148.right (R ⧸ Ring.jacobson R) :=
    P148_right_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h
  have h51q : P51 (R ⧸ Ring.jacobson R) :=
    P51_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h51
  have hql : P148.left (R ⧸ Ring.jacobson R) :=
    core _ P11_quotient_jacobson h51q (centerRegularQuot_of_P148_right hq)
  have hT : P97.left R := (P97_right_iff_left_of_P51 h51).mp (T388 h)
  exact P148_left_of_quotient_jacobson hql hT

/-- **T100165 modulo `CoreMax`** (Markov Cor. 1.8): a PI ring is right max iff it is left max. -/
theorem P148_right_iff_left_of_core (core : CoreMax.{u}) (h51 : P51 R) :
    P148.right R ↔ P148.left R := by
  refine ⟨P148_left_of_right_of_core core h51, fun h => ?_⟩
  have h' : P148.right Rᵐᵒᵖ := P148.well_defined (RingEquiv.opOp R) h
  exact P148_left_of_right_of_core core (P51.symmetric h51) h'

end MarkovMaxPI

end DartLean
