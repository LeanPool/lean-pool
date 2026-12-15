/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.Injectivity.PInjective

/-! ### `P18.symmetric`: Nakayama's theorem that "Frobenius" is a two-sided notion

`P18.symmetric` asks: if `R` is left quasi-Frobenius and `soc(_R R) ≅ R ⧸ J(R)` as left modules,
then `soc(R_R) ≅ R ⧸ J(R)` as right modules (Lam, *Lectures on Modules and Rings*, §16;
Nicholson–Yousif, *Quasi-Frobenius Rings*, §1.2/3.3).  The quasi-Frobenius conjunct is
`P19.symmetric` (`DartLean/Slop/RingProperties/P19/Def.lean`, via the Nakayama
permutation of `DartLean/Slop/Injectivity/NakayamaPermutation.lean`), so `R` may be used as a
    *two-sided*
quasi-Frobenius ring throughout: left and right Noetherian, left and right self-injective, and —
by Faith's theorem plus Hopkins–Levitzki — left and right Artinian, hence semiprimary on both
sides.

The proof below avoids the multiplicity bookkeeping of the textbook Nakayama-permutation argument
entirely.  A left-module isomorphism `R ⧸ J ≅ soc(_R R)` is the same thing as a **single element
`c`** with

* `R c = soc(_R R)` (surjectivity) and
* `l(c) = J` (injectivity),

and the claim is that the very same `c` works on the right: `c R = soc(R_R)` and `r(c) = J`.
Both halves are pure double-annihilator manipulations, and every ingredient is already available:

* `soc(_R R) = r(J)` (`socle_eq_rightAnnihilatorIdeal_jacobson`) and `soc(R_R) = l(J)`
  (`op_mem_socle_op_iff`, below), for any ring with `R ⧸ J` semisimple;
* the two socles coincide: `xJ = 0 ↔ Jx = 0`
  (`P19.jacobson_mul_eq_zero_of_mul_jacobson_eq_zero` applied to `R` and to `Rᵐᵒᵖ`);
* `r(l(a)) = aR` (`exists_eq_mul_of_leftAnn_le`, left P-injectivity — this gives `cR ⊇ l(J)`);
* `r(l(T)) = T` for every right ideal `T` of a left Artinian left self-injective ring
  (`exists_sum_of_leftAnn_le_of_isArtinianRing`), applied to the *two-sided* ideal `T = J`; since
  `l(J) = soc = Rc`, this is exactly `r(c) ⊆ J`.

See `nakayama_socle_op` for the packaged statement. -/

@[expose] public section

namespace DartLean

universe u

namespace P18

variable {R S : Type u} [Ring R] [Ring S]



/-- Semilocal-ness transports to the opposite ring: if `R ⧸ J(R)` is semisimple then so is
`Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)`. This is TauCeti's
`Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff`. It is what lets
`socle_eq_rightAnnihilatorIdeal_jacobson` apply to `Rᵐᵒᵖ` — i.e. to the *right* socle appearing
in the `P18.symmetric` goal — under the same one-sided hypothesis. -/
theorem isSemisimpleRing_quotient_jacobson_op (R : Type u) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
  (TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mpr ‹_›

/-- **`soc(R_R) = l(J(R))` on the opposite side**: under the same one-sided hypothesis
(`R ⧸ J(R)` semisimple), the *right* socle — `socle Rᵐᵒᵖ`, the one occurring in the
`P18.symmetric` goal — is the right-annihilator ideal of `J(Rᵐᵒᵖ)`. See `op_mem_socle_op_iff` for
the elementwise form `soc(R_R) = l(J(R))` back in `R`. -/
theorem socle_op_eq_rightAnnihilatorIdeal_jacobson_op (R : Type u) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    Ring.socle Rᵐᵒᵖ = rightAnnihilatorIdeal (Ring.jacobson Rᵐᵒᵖ) :=
  have := isSemisimpleRing_quotient_jacobson_op R
  socle_eq_rightAnnihilatorIdeal_jacobson Rᵐᵒᵖ

/-- Elementwise form of `socle_op_eq_rightAnnihilatorIdeal_jacobson_op`, phrased entirely in `R`:
when `R ⧸ J(R)` is semisimple, the right socle is the *left* annihilator of the Jacobson radical,
`soc(R_R) = l(J(R)) = {y | y·J(R) = 0}` (using the left-right symmetry of the radical,
`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`). Together with
    `socle_eq_rightAnnihilatorIdeal_jacobson`
(`soc(ᵣR) = r(J(R))`) this is the standard starting point of the Nakayama-permutation comparison
of the two socles. -/
theorem op_mem_socle_op_iff (R : Type u) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {y : R} :
    MulOpposite.op y ∈ Ring.socle Rᵐᵒᵖ ↔ ∀ j ∈ Ring.jacobson R, y * j = 0 := by
  rw [socle_op_eq_rightAnnihilatorIdeal_jacobson_op R, mem_rightAnnihilatorIdeal]
  constructor
  · intro h j hj
    simpa [← MulOpposite.op_mul] using h (MulOpposite.op j)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  · intro h j hj
    obtain ⟨i, rfl⟩ : ∃ i, MulOpposite.op i = j := ⟨MulOpposite.unop j, rfl⟩
    rw [TauCeti.Ring.op_mem_jacobson_mulOpposite_iff] at hj
    simpa [← MulOpposite.op_mul] using congrArg MulOpposite.op (h i hj)

section Nakayama

variable (R) in
/-- **The two socles of a quasi-Frobenius ring coincide** (elementwise, and on the nose as
subsets of `R`): `x·J(R) = 0` iff `J(R)·x = 0`.

The inclusion `soc(R_R) ⊆ soc(_R R)` is
`P19.jacobson_mul_eq_zero_of_mul_jacobson_eq_zero`; the reverse inclusion is the same statement
for `Rᵐᵒᵖ`, which is legitimate because a left quasi-Frobenius ring is right quasi-Frobenius
(`P19.symmetric`) and hence `Rᵐᵒᵖ` is again left Artinian and left self-injective. -/
theorem mul_jacobson_eq_zero_iff_jacobson_mul_eq_zero [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (inj : Module.Injective R R) (injop : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ) (x : R) :
    (∀ j ∈ Ring.jacobson R, x * j = 0) ↔ ∀ j ∈ Ring.jacobson R, j * x = 0 := by
  refine ⟨P19.jacobson_mul_eq_zero_of_mul_jacobson_eq_zero inj x, fun hx j hj => ?_⟩
  have hop : ∀ k ∈ Ring.jacobson Rᵐᵒᵖ, MulOpposite.op x * k = 0 := by
    intro k hk
    have hku : k.unop ∈ Ring.jacobson R := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hk
    have := hx k.unop hku
    rw [show MulOpposite.op x * k = MulOpposite.op (k.unop * x) by
      rw [MulOpposite.op_mul, MulOpposite.op_unop], this, MulOpposite.op_zero]
  have h := P19.jacobson_mul_eq_zero_of_mul_jacobson_eq_zero injop (MulOpposite.op x) hop
    (MulOpposite.op j) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  rw [show MulOpposite.op j * MulOpposite.op x = MulOpposite.op (x * j) by
    rw [MulOpposite.op_mul]] at h
  exact MulOpposite.op_injective h

/-- **Nakayama's theorem for Frobenius rings.**  If `R` is (two-sided) quasi-Frobenius and
`soc(_R R) ≅ R ⧸ J(R)` as left modules, then `soc(R_R) ≅ R ⧸ J(R)` as right modules.

Unfolding the hypothesis, the isomorphism `b⁻¹ : R ⧸ J → soc(_R R)` is `xBar ↦ x c` for the single
element `c = b⁻¹(1Bar)`, so that `R c = soc(_R R)` and `l(c) = J`.  The proof shows that the very
same `c` works on the right — `c R = soc(R_R)` and `r(c) = J` — via the map `u ↦ u · op c` of
right modules:

* `c J = 0`, because `J c = 0` (`c` is in the socle) and the two socles agree
  (`mul_jacobson_eq_zero_iff_jacobson_mul_eq_zero`); so `u ↦ u · op c` lands in `socle Rᵐᵒᵖ`;
* it is **surjective**: `y J = 0` gives `J y = 0`, so every `x` with `x c = 0` (i.e. `x ∈ J`) has
  `x y = 0`, and `r(l(c)) = cR` (`exists_eq_mul_of_leftAnn_le`, left P-injectivity) writes
  `y = c t`;
* its **kernel is `J`**: if `c y = 0` then every `x` with `x J = 0` lies in `soc(_R R) = R c`,
  hence has `x y = 0`; so `y ∈ r(l(J)) = J` by the double annihilator for right ideals
  (`exists_sum_of_leftAnn_le_of_isArtinianRing`, applied to the two-sided ideal `J`).

The first isomorphism theorem then gives `Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ) ≅ socle Rᵐᵒᵖ`. -/
theorem nakayama_socle_op [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (inj : Module.Injective R R) (injop : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ)
    (b : ↥(Ring.socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R)) :
    Nonempty (↥(Ring.socle Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := by
  classical
  set J := Ring.jacobson R with hJdef
  -- `c := b⁻¹(1Bar)`, the generator of the socle supplied by the left Frobenius hypothesis.
  set c : R := (b.symm (Submodule.Quotient.mk 1) : R) with hcdef
  have hcmem : c ∈ Ring.socle R := (b.symm (Submodule.Quotient.mk 1)).property
  have hmap : ∀ x : R, ((b.symm (Submodule.Quotient.mk x : R ⧸ J) : ↥(Ring.socle R)) : R) = x * c
    := by
    intro x
    have hx : (Submodule.Quotient.mk x : R ⧸ J) = x • (Submodule.Quotient.mk 1 : R ⧸ J) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hx, map_smul, Submodule.coe_smul, smul_eq_mul, hcdef]
  -- `R c = soc(_R R)`
  have hsurj : ∀ s ∈ Ring.socle R, ∃ x : R, s = x * c := by
    intro s hs
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (b ⟨s, hs⟩)
    refine ⟨x, ?_⟩
    have hbx : b.symm (Submodule.Quotient.mk x : R ⧸ J) = ⟨s, hs⟩ := by
      rw [hx, b.symm_apply_apply]
    rw [← hmap x, hbx]
  -- `l(c) = J`
  have hann : ∀ x : R, x * c = 0 ↔ x ∈ J := by
    intro x
    rw [← hmap x, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff,
      Submodule.Quotient.mk_eq_zero]
  -- the two socles agree
  have hsoc := mul_jacobson_eq_zero_iff_jacobson_mul_eq_zero R inj injop
  -- `c J = 0`
  have hcJ : ∀ j ∈ J, c * j = 0 :=
    (hsoc c).mpr fun j hj => jacobson_mul_socle_eq_zero hj hcmem
  -- `l(J) ⊆ c R`
  have hrange : ∀ y : R, (∀ j ∈ J, y * j = 0) → ∃ t : R, y = c * t := by
    intro y hy
    refine exists_eq_mul_of_leftAnn_le inj fun x hx => ?_
    exact (hsoc y).mp hy x ((hann x).mp hx)
  -- `r(c) ⊆ J`
  have hkerJ : ∀ y : R, c * y = 0 → y ∈ J := by
    intro y hy
    have hb : ∀ x : R, (∀ s ∈ (J : Set R), x * s = 0) → x * y = 0 := by
      intro x hx
      have hxs : x ∈ Ring.socle R := by
        rw [socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal]
        exact (hsoc x).mp fun j hj => hx j hj
      obtain ⟨z, rfl⟩ := hsurj x hxs
      rw [mul_assoc, hy, mul_zero]
    obtain ⟨n, a, d, haJ, hyd⟩ := exists_sum_of_leftAnn_le_of_isArtinianRing inj hb
    rw [hyd]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (haJ i)
  -- the right-module map `u ↦ u · op c`
  obtain ⟨f, hfapp⟩ :
      ∃ f : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ, ∀ u : Rᵐᵒᵖ, f u = MulOpposite.op (c * u.unop) := by
    refine ⟨LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op c), fun u => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, MulOpposite.op_mul, MulOpposite.op_unop]
  -- its range is the right socle: `c R = l(J)`
  have hrangef : LinearMap.range f = Ring.socle Rᵐᵒᵖ := by
    refine le_antisymm ?_ fun s hs => ?_
    · rintro _ ⟨u, rfl⟩
      rw [hfapp, op_mem_socle_op_iff]
      intro j hj
      rw [mul_assoc]
      exact hcJ _ (Ideal.mul_mem_left _ _ hj)
    · have hs' : ∀ j ∈ J, s.unop * j = 0 :=
        (op_mem_socle_op_iff R).mp (by rwa [MulOpposite.op_unop])
      obtain ⟨t, ht⟩ := hrange _ hs'
      exact ⟨MulOpposite.op t, by rw [hfapp, MulOpposite.unop_op, ← ht, MulOpposite.op_unop]⟩
  -- its kernel is the radical: `r(c) = J`
  have hkerf : LinearMap.ker f = Ring.jacobson Rᵐᵒᵖ := by
    ext u
    rw [LinearMap.mem_ker, hfapp, MulOpposite.op_eq_zero_iff]
    refine ⟨fun hu => ?_, fun hu => hcJ _ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by rwa
      [MulOpposite.op_unop]))⟩
    rw [← MulOpposite.op_unop u]
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hkerJ _ hu)
  exact ⟨(hkerf ▸ (LinearMap.quotKerEquivRange f).trans
    (LinearEquiv.ofEq _ _ hrangef)).symm⟩

end Nakayama

end P18

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- DART `PROP_000018`, "Frobenius": *"`R` is quasi-Frobenius and the right socle is isomorphic
to `R/J(R)`"*.

The two conjuncts are `P19` (quasi-Frobenius) and an isomorphism of *modules* — "the socle is
isomorphic to `R/J(R)`" compares `soc(R)`, a submodule of `R`, with the module `R ⧸ J(R)`, so the
isomorphism is `↥(socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R)` and not a ring isomorphism (the socle is
generally not a subring, and `R ⧸ J(R)` carries no compatible ring map from it).

Per this project's left-handed convention the socle is the *left* socle
(`socle R = sSup {p : Ideal R | IsSimpleModule R p}`, over Mathlib's left-ideal lattice).

**DART marks this `symmetric = true`**: Nakayama's classical theorem says a
ring is right Frobenius iff it is left Frobenius (Lam, *Lectures on Modules and Rings*, §16;
Nicholson–Yousif, *Quasi-Frobenius Rings*, §1.2). Both halves of that theorem are now formalized:
the quasi-Frobenius conjunct is `P19.symmetric`, and the socle conjunct is
`P18.nakayama_socle_op` — the socle isomorphism is generated by a single element `c` with
`Rc = soc(_R R)` and `l(c) = J`, and the double-annihilator theory of a quasi-Frobenius ring
shows the same `c` satisfies `cR = soc(R_R)` and `r(c) = J`. -/
@[dart_property]
def P18 : SymmetricRingProperty where
  toPred R := P19 R ∧
    Nonempty (↥(Ring.socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R))
  well_defined {R S} _ _ φ h := by
    obtain ⟨hqf, ⟨b⟩⟩ := h
    refine ⟨P19.well_defined φ hqf, ?_⟩
    have : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
    -- `φ` carries the socle to the socle and `J(R)` to `J(S)`.
    have hsoc : Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) (Ring.socle R)
        = Ring.socle S := (Ideal.map_eq_submodule_map (φ : R →+* S) (Ring.socle R)).symm.trans
          (socle_map φ)
    have hjac : Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) (Ring.jacobson R)
        = Ring.jacobson S := Module.map_jacobson_of_bijective φ.toSemilinearEquiv.bijective
    -- `a : socle R ≃ₛₗ[φ] socle S` and `c : (R ⧸ J R) ≃ₛₗ[φ] (S ⧸ J S)`.
    let a : ↥(Ring.socle R) ≃ₛₗ[(φ : R →+* S)] ↥(Ring.socle S) :=
      (φ.toSemilinearEquiv.submoduleMap (Ring.socle R)).trans (LinearEquiv.ofEq _ _ hsoc)
    let c : (R ⧸ Ring.jacobson R) ≃ₛₗ[(φ : R →+* S)] (S ⧸ Ring.jacobson S) :=
      Submodule.Quotient.equiv (Ring.jacobson R) (Ring.jacobson S) φ.toSemilinearEquiv hjac
    exact ⟨a.symm.trans (b.trans c)⟩
  symmetric {R} _ h := by
    obtain ⟨hqf, ⟨b⟩⟩ := h
    -- The quasi-Frobenius conjunct is exactly `P19.symmetric`; it also gives us the *right*
    -- Noetherian/self-injective hypotheses that make `Rᵐᵒᵖ` left Artinian below.
    obtain ⟨hnoeth, hinj⟩ := hqf
    obtain ⟨hnoethop, hinjop⟩ := P19.symmetric (R := R) ⟨hnoeth, hinj⟩
    refine ⟨⟨hnoethop, hinjop⟩, ?_⟩
    -- Faith's theorem + Hopkins–Levitzki on both sides.
    have hsemi : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hnoeth hinj
    have hart : IsArtinianRing R := P19.isArtinianRing_of_isSemiprimaryRing hnoeth
    have hsemiop : IsSemiprimaryRing Rᵐᵒᵖ := P19.isSemiprimaryRing_of_injective hnoethop hinjop
    have hartop : IsArtinianRing Rᵐᵒᵖ := P19.isArtinianRing_of_isSemiprimaryRing hnoethop
    -- Nakayama's theorem: the same generator works on the other side.
    exact P18.nakayama_socle_op hinj hinjop b

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private theorem P18.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : P19 R ∧ Nonempty (↥(Ring.socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R))) :
    P19 S ∧ Nonempty (↥(Ring.socle S) ≃ₗ[S] (S ⧸ Ring.jacobson S)) := by
  obtain ⟨hqf, ⟨b⟩⟩ := h
  refine ⟨P19.transfer φ hqf, ?_⟩
  have : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
  have hsoc : Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) (Ring.socle R)
      = Ring.socle S := (Ideal.map_eq_submodule_map (φ : R →+* S) (Ring.socle R)).symm.trans
        (socle_map φ)
  have hjac : Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) (Ring.jacobson R)
      = Ring.jacobson S := Module.map_jacobson_of_bijective φ.toSemilinearEquiv.bijective
  let a : ↥(Ring.socle R) ≃ₛₗ[(φ : R →+* S)] ↥(Ring.socle S) :=
    (φ.toSemilinearEquiv.submoduleMap (Ring.socle R)).trans (LinearEquiv.ofEq _ _ hsoc)
  let c : (R ⧸ Ring.jacobson R) ≃ₛₗ[(φ : R →+* S)] (S ⧸ Ring.jacobson S) :=
    Submodule.Quotient.equiv (Ring.jacobson R) (Ring.jacobson S) φ.toSemilinearEquiv hjac
  exact ⟨a.symm.trans (b.trans c)⟩

/-- `P18` ("Frobenius") is invariant under `ULift`. -/
theorem P18.ulift_iff : RingPropertyULifts.{v, w} P18 P18 := fun {R : Type v} [Ring R] =>
  ⟨P18.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P18.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
