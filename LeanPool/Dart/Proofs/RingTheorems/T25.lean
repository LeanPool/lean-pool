/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P18.Def

/-! # Database of Ring Theory logic entry 000025 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000025`: "ring is semisimple ===> ring is Frobenius".

`P18` unfolds to `(IsNoetherianRing R ∧ Module.Injective R R) ∧
Nonempty (↥(soc R) ≃ₗ[R] R ⧸ J(R))`, and for a semisimple ring:

* Noetherian is automatic (a semisimple module that is finitely generated — here `R` over
  itself — has finite length, cf. `IsSemisimpleModule.finite_tfae`);
* self-injectivity follows from Baer's criterion, since every left ideal `I` is a direct
  summand, so any `g : I →ₗ[R] R` extends as `g ∘ (projection onto I)`;
* `soc R = ⊤` (`IsSemisimpleModule.sSup_simples_eq_top`) and `J(R) = ⊥`
  (`IsSemisimpleRing.jacobson_eq_bot`), so both sides of the socle isomorphism are just `R`. -/
@[dart_ring_theorem]
theorem T25 : P5 R → P18 R := by
  dsimp [P5, P18, P19, P64, P80]
  intro hss
  have : IsSemisimpleRing R := hss
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · -- Baer's criterion: every left ideal is a direct summand of `R`.
    refine Module.Baer.injective (fun I g ↦ ?_)
    obtain ⟨N, hN⟩ := exists_isCompl I
    refine ⟨g ∘ₗ I.projectionOnto N hN, fun x hx ↦ ?_⟩
    simp [Submodule.projectionOnto_apply_of_mem_left hN hx]
  · have hsoc : Ring.socle R = ⊤ := TauCeti.socle_eq_top
    have hjac : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
    exact ⟨(LinearEquiv.ofEq _ _ hsoc).trans
      (Submodule.topEquiv.trans (Submodule.quotEquivOfEqBot _ hjac).symm)⟩

end DartLean
