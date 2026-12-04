/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.Socle
public import LeanPool.Dart.Proofs.RingProperties.P19.Basic

/-! # Frobenius rings: the socle of a quasi-Frobenius ring

DART's `PROP_000018` ("Frobenius") is `P19` (quasi-Frobenius) together with a module isomorphism
`soc(R) ≅ R ⧸ J(R)`.  This file supplies the socle side of that condition for the two cases in
which it is elementary:

* **local** quasi-Frobenius rings, where the socle is *simple*
  (`isSimpleModule_socle_of_isLocalRing` — this is DART's `PROP_000098`, "simple socle"), and
* **commutative** quasi-Frobenius rings, where the socle is *cyclic* and the isomorphism
  `soc(R) ≅ R ⧸ J(R)` holds (`nonempty_socle_linearEquiv_quotient_jacobson_of_comm`), which is
  the content of `T184` (`LOG_000184`).

The reference is Lam, *Lectures on Modules and Rings*, §16, Corollary (16.18):

> Suppose the QF ring `R` is such that `RBar ≅ M_{n₁}(D₁) × ⋯ × M_{nₛ}(Dₛ)` where the `Dᵢ` are
> division rings.  Then `R` is a Frobenius ring.  (In particular, this is the case if `R` is
> either a commutative ring or a simple ring.)

Lam's proof is multiplicity bookkeeping over the Nakayama permutation `π`: `R_R ≅ ⊕ᵢ nᵢ Uᵢ` with
the `Uᵢ = eᵢR` the principal indecomposables, `RBar ≅ ⊕ᵢ nᵢ Sᵢ` and `soc(R) ≅ ⊕ᵢ nᵢ S_{π(i)}`, so
the two agree as soon as all `nᵢ = 1`, *whatever* `π` is.  Commutativity forces `nᵢ = 1` because
`RBar` is then a finite product of fields.

The formalization never computes `π` and never forms a product ring.  It works directly with the
principal-indecomposable decomposition `1 = ∑ᵢ eᵢ` produced by
`DartLean/Slop/Injectivity/NakayamaPermutation.lean` and packages the isomorphism, exactly as
`P18.nakayama_socle_op` does on the opposite side, as a **single element** `c` with
`R c = soc(R)` and `ann(c) = J(R)`:

1. each `R eᵢ` is an injective indecomposable, hence uniform, hence has a *simple essential*
   socle `Sᵢ` (`exists_isSimpleModule_isEssentialIn`);
2. `soc(R) = ⨆ᵢ Sᵢ` (`socle_eq_iSup_of_completeOrthogonalIdempotents`) — this is where
   commutativity is used, to know that a simple ideal `T` meets some `R eᵢ`;
3. picking `0 ≠ cᵢ ∈ Sᵢ` and setting `c = ∑ᵢ cᵢ`, one has `c eᵢ = cᵢ`, so `R c = ⨆ᵢ Sᵢ = soc(R)`;
4. hence `ann(c) = ann(soc(R)) = l(r(J(R))) = J(R)`, the last step being the **dual ring**
   property `P91.left` of a quasi-Frobenius ring (`P91_left_of_P19`) — this replaces the local
   analysis of Lam's argument entirely;
5. `x ↦ x • c` is then an `R`-linear map with kernel `J(R)` and range `soc(R)`, so
   `LinearMap.quotKerEquivRange` gives `R ⧸ J(R) ≃ₗ soc(R)`.
-/

@[expose] public section

namespace DartLean

universe u



section Simple

variable {R : Type u} [Ring R]

/-- A simple left ideal `T` that meets a left ideal `D` nontrivially is contained in `D`:
`T ⊓ D` is a nonzero submodule of the atom `T`, hence all of `T`. -/
theorem le_of_isSimpleModule_of_inf_ne_bot {T D : Ideal R} (hT : IsSimpleModule R ↥T)
    (h : T ⊓ D ≠ ⊥) : T ≤ D := by
  have hatom : IsAtom T := isSimpleModule_iff_isAtom.mp hT
  have heq : T ⊓ D = T := by
    by_contra hne
    exact h (hatom.2 _ (lt_of_le_of_ne inf_le_left hne))
  exact le_trans (le_of_eq heq.symm) inf_le_right

/-- **A simple left ideal inside `D` lies inside any essential submodule of `D`.**  In particular
an essential-in-`D` ideal contains every simple ideal of `D`, so if it is itself simple it *is*
the socle of `D`. -/
theorem le_of_isSimpleModule_of_isEssentialIn {S D T : Ideal R}
    (hS : IsEssentialIn S D) (hT : IsSimpleModule R ↥T) (hTD : T ≤ D) : T ≤ S := by
  have h := hS.2 T hTD (isSimpleModule_iff_isAtom.mp hT).1
  refine le_of_isSimpleModule_of_inf_ne_bot hT ?_
  rwa [inf_comm]

/-- **The socle of a local quasi-Frobenius ring is simple** — i.e. `P98.left` holds for it.

`1` is a primitive idempotent of a local ring (`TauCeti.isPrimitiveIdempotent_one`), so `_R R`
itself is an injective indecomposable, hence uniform, and its socle is the simple essential
submodule produced by `exists_isSimpleModule_isEssentialIn`. -/
theorem isSimpleModule_socle_of_isLocalRing (R : Type u) [Ring R] [IsArtinianRing R]
    [IsLocalRing R] (inj : Module.Injective R R) : IsSimpleModule R ↥(Ring.socle R) := by
  obtain ⟨S, hSsimple, hSess⟩ :=
    exists_isSimpleModule_isEssentialIn (R := R) inj TauCeti.isPrimitiveIdempotent_one
  have hsoc : Ring.socle R = S := by
    rw [Ring.socle_def]
    refine le_antisymm (sSup_le fun T hT => ?_) (le_sSup hSsimple)
    refine le_of_isSimpleModule_of_isEssentialIn hSess hT ?_
    rw [Ideal.span_singleton_one]
    exact le_top
  rw [hsoc]
  exact hSsimple

end Simple

section Comm

variable {R : Type u} [CommRing R]

/-- **The socle of a commutative ring is the sum of the socles of its principal
indecomposables.**  Given a complete family of orthogonal idempotents `e` and, for each `i`, an
ideal `S i` that is simple and essential in `R (e i)`, the socle of `R` is `⨆ i, S i`.

The inclusion `⨆ i, S i ≤ soc(R)` is immediate.  Conversely, for a simple ideal `T` pick
`0 ≠ t ∈ T`; from `1 = ∑ e i` some `t * e i ≠ 0`, and `t * e i` lies in both `T` (this is where
commutativity is used — `T` is only a *left* ideal) and `R (e i)`, so `T` meets `R (e i)`, hence
`T ≤ R (e i)`, hence `T ≤ S i` by essentiality. -/
theorem socle_eq_iSup_of_completeOrthogonalIdempotents {n : ℕ} {e : Fin n → R}
    (he : CompleteOrthogonalIdempotents e) {S : Fin n → Ideal R}
    (hSsimple : ∀ i, IsSimpleModule R ↥(S i))
    (hSess : ∀ i, IsEssentialIn (S i) (Ideal.span {e i})) :
    Ring.socle R = ⨆ i, S i := by
  classical
  rw [Ring.socle_def]
  refine le_antisymm (sSup_le fun T hT => ?_) (iSup_le fun i => le_sSup (hSsimple i))
  obtain ⟨t, htT, ht0⟩ := Submodule.ne_bot_iff T |>.mp (isSimpleModule_iff_isAtom.mp hT).1
  have hex : ∃ i, t * e i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine ht0 ?_
    calc t = t * ∑ i, e i := by rw [he.complete, mul_one]
      _ = ∑ i, t * e i := Finset.mul_sum _ _ _
      _ = 0 := by simp [hcon]
  obtain ⟨i, hi⟩ := hex
  have hmemT : t * e i ∈ T := by
    rw [mul_comm]
    exact T.mul_mem_left _ htT
  have hmemE : t * e i ∈ (Ideal.span {e i} : Ideal R) :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mpr
      (by rw [mul_assoc, (he.idem i).eq])
  have hne : T ⊓ (Ideal.span {e i} : Ideal R) ≠ ⊥ := fun hc => by
    have hmem : t * e i ∈ (⊥ : Ideal R) := hc ▸ ⟨hmemT, hmemE⟩
    exact hi (Ideal.mem_bot.mp hmem)
  exact le_trans
    (le_of_isSimpleModule_of_isEssentialIn (hSess i) hT
      (le_of_isSimpleModule_of_inf_ne_bot hT hne))
    (le_iSup S i)

/-- **The socle of a commutative quasi-Frobenius ring is `R ⧸ J(R)`** — Lam,
*Lectures on Modules and Rings*, (16.18): a commutative quasi-Frobenius ring is Frobenius.

See the module docstring for the route.  The isomorphism is generated by the single element
`c = ∑ᵢ cᵢ`, where `cᵢ` is a nonzero element of the simple socle of the `i`-th principal
indecomposable. -/
theorem nonempty_socle_linearEquiv_quotient_jacobson_of_comm (R : Type u) [CommRing R]
    (hnoeth : IsNoetherianRing R) (inj : Module.Injective R R) :
    Nonempty (↥(Ring.socle R) ≃ₗ[R] R ⧸ Ring.jacobson R) := by
  classical
  have hsemi : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hnoeth inj
  have hart : IsArtinianRing R := P19.isArtinianRing_of_isSemiprimaryRing hnoeth
  -- The principal indecomposable decomposition `1 = ∑ᵢ eᵢ`, with each `R eᵢ` uniform injective.
  obtain ⟨n, e, hcomp, hmaxi⟩ := exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  have hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i) := fun i =>
    isPrimitiveIdempotent_of_isMaximal_topKernel (hcomp.idem i) (hmaxi i)
  choose S hSsimple hSess using fun i => exists_isSimpleModule_isEssentialIn inj (hprim i)
  -- A nonzero element `cᵢ` of each simple socle `Sᵢ`.
  have hpick : ∀ i, ∃ x : R, x ∈ S i ∧ x ≠ 0 := fun i =>
    Submodule.ne_bot_iff _ |>.mp (isSimpleModule_iff_isAtom.mp (hSsimple i)).1
  choose c hcmem hcne using hpick
  set C : R := ∑ i, c i with hCdef
  -- `cᵢ eᵢ = cᵢ` and `C eᵢ = cᵢ`.
  have hce : ∀ i, c i * e i = c i := fun i =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self (hcomp.idem i)).mp ((hSess i).le (hcmem i))
  have hCe : ∀ i, C * e i = c i := by
    intro i
    rw [hCdef, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => ?_)]
    · exact hce i
    · rw [← hce j, mul_assoc, hcomp.ortho hji, mul_zero]
    · exact absurd (Finset.mem_univ i) h
  -- `Sᵢ = R cᵢ`.
  have hSspan : ∀ i, (Ideal.span {c i} : Ideal R) = S i := by
    intro i
    have hle : (Ideal.span {c i} : Ideal R) ≤ S i :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem i))
    by_contra hne
    have hbot := (isSimpleModule_iff_isAtom.mp (hSsimple i)).2 _ (lt_of_le_of_ne hle hne)
    exact hcne i (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  -- `R c = ⨆ᵢ Sᵢ = soc(R)`.
  have hsocle : Ring.socle R = ⨆ i, S i :=
    socle_eq_iSup_of_completeOrthogonalIdempotents hcomp hSsimple hSess
  have hspanC : (Ideal.span {C} : Ideal R) = Ring.socle R := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff, hsocle, hCdef]
      exact Submodule.sum_mem _ fun i _ => (le_iSup S i) (hcmem i)
    · rw [hsocle]
      refine iSup_le fun i => ?_
      rw [← hSspan i, Ideal.span_le, Set.singleton_subset_iff, ← hCe i, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hCmem : C ∈ Ring.socle R := hspanC ▸ Ideal.subset_span rfl
  -- `ann(c) = l(r(J)) = J`, the dual-ring property of a quasi-Frobenius ring.
  have hann : ∀ x : R, x * C = 0 ↔ x ∈ Ring.jacobson R := by
    have hdual := P91_left_of_P19 (R := R) ⟨hnoeth, inj⟩ (Ring.jacobson R)
    intro x
    constructor
    · intro hx
      have hmem : x ∈ {x : R | ∀ y : R, (∀ b ∈ Ring.jacobson R, b * y = 0) → x * y = 0} := by
        intro y hy
        have hy' : y ∈ Ring.socle R := by
          rw [socle_eq_rightAnnihilatorIdeal_jacobson]
          exact hy
        rw [← hspanC] at hy'
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
        rw [← mul_assoc, mul_comm x r, mul_assoc, hx, mul_zero]
      rw [hdual] at hmem
      exact hmem
    · intro hx
      exact jacobson_mul_socle_eq_zero hx hCmem
  -- `x ↦ x • c` has kernel `J(R)` and range `soc(R)`.
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R C with hfdef
  have hker : LinearMap.ker f = Ring.jacobson R := by
    ext x
    rw [LinearMap.mem_ker, hfdef, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact hann x
  have hrange : LinearMap.range f = Ring.socle R := by
    rw [hfdef, LinearMap.range_toSpanSingleton]
    exact hspanC
  exact ⟨(hker ▸ (LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩

end Comm

end DartLean
