/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.NCAdicCompletion.Engines
public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.Products.Center
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Tactic.Positivity.Finset
public import LeanPool.Dart.Proofs.Matrix.Corner

/-! # Meta -/

@[expose] public section

universe u

namespace DartLean

/-- **Matrix rings.** Direct, no Morita theory: Mathlib already has the instance
`IsSemisimpleRing (Matrix n n R)` for `[IsSemisimpleRing R]` (in
`Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean`, obtained from Wedderburn–Artin). -/
@[dart_metaproperty]
theorem MP2_P5 : MP2 P5 := by
  dsimp [MP2, P5, RingProperty.left]
  intro R _ n hn h
  infer_instance

@[dart_metaproperty]
theorem MP4_P5 : MP4 P5 := by
  dsimp [MP4, P5]
  intro R _ I _ h
  exact RingHom.isSemisimpleRing_of_surjective I.ringCon.mk' I.ringCon.mk'_surjective

@[dart_metaproperty]
theorem MP5_P5 : MP5 P5 := by
  dsimp [MP5, P5]
  intro ι _ _ R _ hi
  infer_instance

/-- **The corner `eRe` for an arbitrary idempotent.** No fullness hypothesis is needed: `eRe` is
anti-isomorphic to `End_R(Re)` (`Corner.equivEndOp`, which never uses fullness), the endomorphism
ring of a submodule of the semisimple module `R`, hence semisimple; and semisimplicity passes to
the opposite ring. The degenerate case `e = 0` is not an obstruction: `End_R(0)` is the zero ring,
which is semisimple.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000005`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP7_P5 : MP7 P5 := by
  dsimp [MP7, P5]
  intro R _ e idem h
  have : IsSemisimpleRing (Module.End R ↥(Ideal.span ({e} : Set R))) :=
    IsSemisimpleRing.moduleEnd R _
  have : IsSemisimpleRing (Module.End R ↥(Ideal.span ({e} : Set R)))ᵐᵒᵖ :=
    isSemisimpleRing_mulOpposite_iff.mpr this
  exact (Corner.equivEndOp idem).symm.isSemisimpleRing

@[dart_metaproperty]
theorem MP10_P5 : MP10 P5 := by
  dsimp [MP10, P5, RingProperty.left]
  intro R _ h
  obtain ⟨n, D, d, hD, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  have : ∀ i, IsSemisimpleRing ↥(Subring.center (Matrix (Fin (d i)) (Fin (d i)) (D i))) := by
    intro i
    let _ := hD i
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (hd i).out⟩⟩
    have : IsSimpleRing (Matrix (Fin (d i)) (Fin (d i)) (D i)) := IsSimpleRing.matrix _ _
    have hfield : IsField ↥(Subring.center (Matrix (Fin (d i)) (Fin (d i)) (D i))) :=
      IsSimpleRing.isField_center _
    let _ := hfield.toField
    infer_instance
  have : IsSemisimpleRing ↥(Subring.center (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))) :=
    (centerPiRingEquiv fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)).symm.isSemisimpleRing
  exact (Subring.centerCongr e).symm.isSemisimpleRing

/-! ### Localizations (`MP9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000005`).

A commutative semisimple ring is a finite product of fields, and every localization of it is the
sub-product supported on the factors not killed by `S` — in particular semisimple again.  The Lean
proof avoids the structure theorem entirely: semisimple ⟹ Artinian, and
`IsArtinianRing.localization_surjective` says the structure map `R → Localization S` is
**surjective** for an Artinian `R` (the chain `(s) ⊇ (s²) ⊇ ⋯` stabilizes, so `s⁻¹` is already
polynomial in `s`), after which `RingHom.isSemisimpleRing_of_surjective` finishes.  So this is
`MP4_P5` in disguise, exactly as for the regular family (`P12`/`P13`/`P14`).
Lam, *A First Course in Noncommutative Rings*, GTM 131, §3; Atiyah–Macdonald, Ch. 8. -/
@[dart_metaproperty]
theorem MP9_P5 : MP9 P5 := by
  dsimp [MP9, RingProperty.left]
  intro R _ S _ h
  have hss : IsSemisimpleRing R := h
  have : IsArtinianRing R := inferInstance
  exact RingHom.isSemisimpleRing_of_surjective (algebraMap R (Localization S))
    (IsArtinianRing.localization_surjective S (Localization S))

/-! ### `MP13` (adic completion) is **TRUE** for `P5` -/

/-- **`MP13` is TRUE for `P5` (semisimple).**  DART-unrecorded.  In a semisimple ring
`Rx = Re` for an idempotent `e`, so the ring is von Neumann regular, every two-sided ideal is
idempotent and the completion is `R ⧸ I` (`MP13_of_MP4_of_vnr`), again semisimple
(`MP4_P5`). -/
@[dart_metaproperty]
theorem MP13_P5 : MP13 P5 :=
  DartLean.MP13_of_MP4_of_vnr MP4_P5 fun {A} _ hA x => by
    have : IsSemisimpleRing A := hA
    obtain ⟨e, he, hxe⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
    have hx : x ∈ Ideal.span {e} := hxe ▸ Ideal.mem_span_singleton_self x
    have hex : e ∈ Ideal.span {x} := hxe ▸ Ideal.mem_span_singleton_self e
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hex
    refine ⟨b, ?_⟩
    calc x = a * e := ha.symm
      _ = a * (e * e) := by rw [he.eq]
      _ = x * b * x := by rw [← mul_assoc, ha, ← hb, ← mul_assoc]

end DartLean
