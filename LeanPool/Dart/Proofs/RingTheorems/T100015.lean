/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P4.Def
public import LeanPool.Dart.Proofs.RingProperties.P51.Def
public import LeanPool.Dart.Proofs.RingProperties.P74.Def
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.SimpleRing.Matrix

/-! # Database of Ring Theory logic entry 100015 -/

@[expose] public section

universe u

namespace DartLean

namespace Kaplansky

open P51

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- **The counting argument, the actual content of Kaplansky's theorem.**

If `R` satisfies a *monic* polynomial identity `P` whose coefficient-`1` word `w` has maximal
length `d`, and `M` is a simple `R`-module, then `M` contains no `d + 1` elements that are
linearly independent over `D := Module.End R M`.

The proof is the classical "staircase" substitution, run *inside* `M` via the Jacobson density
theorem instead of inside a matrix ring.  Write `w = x_{a₀} x_{a₁} ⋯ x_{a_{d-1}}`.  Given
`D`-independent `u₀, …, u_d`, density supplies `rⱼ ∈ R` acting on the span of the `uₖ` by the
`D`-linear map

  `uₖ ↦ u_{k-1}` if `k ≥ 1` and `a_{k-1} = j`,  and `uₖ ↦ 0` otherwise.

A word `v` then satisfies `v(r) • u_d = u_{d - |v|}` when `v` is a *suffix* of `w`, and
`v(r) • u_d = 0` otherwise.  Applying a `D`-linear functional that kills `u₁, …, u_d` and
    sends
`u₀ ↦ 1` to the identity `P(r) • u_d = 0` therefore leaves exactly the coefficient of `w`
    — the
only suffix of `w` of full length `d` — giving `1 = 0` in `D`.

This is the bound `dim_D M ≤ d`.  (The sharp bound is `dim_D M ≤ d / 2`, which needs
multilinearization; the crude bound is all that "finite-dimensional" requires, so it is not
proved here.) -/
theorem not_linearIndependent_succ [IsSimpleModule R M]
    {n : ℕ} {P : FreeIntAlgebra n} {w : FreeMonoid (Fin n)} {d : ℕ} (hdw :
      w.toList.length = d)
    (hw : P.coeff w = 1) (hmax : ∀ v ∈ P.coeff.support, v.toList.length ≤ d)
    (hid : ∀ r : Fin n → R, evalPI r P = 0)
    (u : Fin (d + 1) → M) : ¬ LinearIndependent (Module.End R M) u := by
  classical
  intro hu
  have hnt : Nontrivial M := IsSimpleModule.nontrivial R M
  set L : List (Fin n) := FreeMonoid.toList w with hLdef
  have hLlen : L.length = d := hdw
  -- `u` re-indexed by `ℕ`, with junk outside the range.
  set u' : ℕ → M := fun k => if h : k < d + 1 then u ⟨k, h⟩ else 0 with hu'def
  have hu'_apply : ∀ (k : ℕ) (h : k < d + 1), u' k = u ⟨k, h⟩ := fun _ h => dite_eq_left h
  -- The prescribed "staircase" action of the `j`-th variable on the basis `u`.
  set tgt : Fin n → Fin (d + 1) → M := fun j i =>
    if 0 < (i : ℕ) ∧ L[(i : ℕ) - 1]? = some j then u' ((i : ℕ) - 1) else 0 with htgtdef
  -- The span of the `uₖ` and its basis.
  set b : Module.Basis (Fin (d + 1)) (Module.End R M) _ := Module.Basis.span hu with hbdef
  have hb : ∀ i, (b i : M) = u i := by
    intro i; rw [hbdef, Module.Basis.span_apply]
  -- Density: realize each prescribed map by an element of `R`.
  have hstep : ∀ j : Fin n, ∃ r : R, ∀ i : Fin (d + 1), r • u i = tgt j i := by
    intro j
    obtain ⟨g, hg⟩ := (b.constr ℕ (tgt j)).exists_extend
    obtain ⟨r, hr⟩ := jacobson_density g (Finset.image u Finset.univ)
    refine ⟨r, fun i => ?_⟩
    have h2 : g (u i) = r • u i := hr _ (by simp)
    have h1 : g (u i) = tgt j i := by
      have := congrArg (fun f : _ →ₗ[Module.End R M] M => f (b i)) hg
      simpa [hb i, Module.Basis.constr_basis] using this
    rw [← h2, h1]
  choose r hr using hstep
  -- The key computation: a word acts on `u_d` by walking down the staircase.
  have key : ∀ B : List (Fin n), B.length ≤ d →
      ((B.map r).prod) • u' d = if B <:+ L then u' (d - B.length) else 0 := by
    intro B
    induction B with
    | nil => intro _; simp
    | cons j B' ih =>
      intro hlen
      have hlen' : B'.length ≤ d := by simp at hlen; omega
      rw [List.map_cons, List.prod_cons, mul_smul, ih hlen']
      by_cases hsuf : B' <:+ L
      · rw [ite_eq_left hsuf]
        set k : ℕ := d - B'.length with hk
        have hBlen : B'.length < d := by simp at hlen; omega
        have hk1 : 0 < k := by omega
        have hkd : k < d + 1 := by omega
        have hdrop : B' = L.drop k := by
          have := List.suffix_iff_eq_drop.mp hsuf
          rwa [hLlen] at this
        have hk1d : k - 1 < L.length := by rw [hLlen]; omega
        have hsucc : k - 1 + 1 = k := by omega
        have hdrop' : L.drop (k - 1) = L[k - 1] :: B' := by
          rw [List.drop_eq_getElem_cons hk1d, hsucc, hdrop]
        have hiff : (j :: B' <:+ L) ↔ L[k - 1]? = some j := by
          constructor
          · intro h
            have h2 := List.suffix_iff_eq_drop.mp h
            rw [hLlen] at h2
            simp only [List.length_cons] at h2
            have : d - (B'.length + 1) = k - 1 := by omega
            rw [this, hdrop'] at h2
            have hj : j = L[k - 1] := by simpa using h2
            rw [List.getElem?_eq_getElem hk1d, hj]
          · intro h
            rw [List.getElem?_eq_getElem hk1d] at h
            have hj : L[k - 1] = j := by simpa using h
            have hdd : L.drop (k - 1) = j :: B' := by rw [hdrop', hj]
            rw [← hdd]
            exact List.drop_suffix _ _
        rw [hu'_apply k hkd, hr j ⟨k, hkd⟩, htgtdef]
        simp only [hk1, true_and]
        have hlenc : (j :: B').length = B'.length + 1 := rfl
        rw [hlenc]
        have hdk : d - (B'.length + 1) = k - 1 := by omega
        rw [hdk]
        by_cases hc : L[k - 1]? = some j
        · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mp h))]
      · rw [ite_eq_right hsuf, smul_zero, ite_eq_right]
        intro h
        exact hsuf (List.IsSuffix.trans (List.suffix_cons j B') h)
  -- A `D`-linear functional picking out the `u₀`-coordinate.
  obtain ⟨pi, hpi⟩ :=
    (b.constr ℕ (fun i : Fin (d + 1) =>
      if (i : ℕ) = 0 then (1 : Module.End R M) else 0)).exists_extend
  have hpi_apply : ∀ (k : ℕ) (h : k < d + 1),
      pi (u' k) = if k = 0 then (1 : Module.End R M) else 0 := by
    intro k h
    rw [hu'_apply k h]
    have := DFunLike.congr_fun hpi (b ⟨k, h⟩)
    simpa [hb ⟨k, h⟩, Module.Basis.constr_basis] using this
  -- Evaluate the identity at `r` and apply `pi`.
  have hsupp : w ∈ P.coeff.support := by
    simp only [Finsupp.mem_support_iff, hw]; exact one_ne_zero
  have hterm : ∀ v ∈ P.coeff.support,
      pi ((P.coeff v • FreeMonoid.lift r v) • u' d) =
        if v = w then (1 : Module.End R M) else 0 := by
    intro v hv
    have hvlen : v.toList.length ≤ d := hmax v hv
    have hlift : (FreeMonoid.lift r v : R) = ((FreeMonoid.toList v).map r).prod :=
      FreeMonoid.lift_apply r v
    have hact := key (FreeMonoid.toList v) hvlen
    rw [smul_assoc, hlift, hact, map_zsmul]
    by_cases hvw : v = w
    · subst hvw
      have hsf : (FreeMonoid.toList v) <:+ L := by rw [hLdef]
      rw [ite_eq_left hsf]
      have hz : d - (FreeMonoid.toList v).length = 0 := by
        have : (FreeMonoid.toList v).length = d := hdw
        omega
      rw [hz, hpi_apply 0 (by omega), ite_eq_left rfl, hw, ite_eq_left rfl, one_zsmul]
    · rw [ite_eq_right hvw]
      by_cases hsf : (FreeMonoid.toList v) <:+ L
      · rw [ite_eq_left hsf]
        have hvlt : (FreeMonoid.toList v).length < d := by
          rcases lt_or_eq_of_le hvlen with h | h
          · exact h
          · exact absurd (hsf.eq_of_length (by rw [hLlen, ← h])) (fun h => hvw
            (FreeMonoid.ext h))
        rw [hpi_apply _ (by omega), ite_eq_right (by omega : ¬ (d - (FreeMonoid.toList
          v).length =
          0)),
          smul_zero]
      · rw [ite_eq_right hsf, map_zero, smul_zero]
  have hzero : pi ((evalPI r P) • u' d) = 0 := by rw [hid r]; simp
  rw [evalPI_apply] at hzero
  rw [Finsupp.sum, Finset.sum_smul, map_sum,
    Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.coeff.support w,
    ite_eq_left hsupp] at hzero
  exact one_ne_zero hzero

/-- `M` is finite-dimensional over `D = Module.End R M`, with dimension at most the degree of
the monic identity. -/
theorem module_finite_end [IsSimpleModule R M]
    {n : ℕ} {P : FreeIntAlgebra n} {w : FreeMonoid (Fin n)}
    (hw : P.coeff w = 1) (hmax : ∀ v ∈ P.coeff.support, v.toList.length ≤ w.toList.length)
    (hid : ∀ r : Fin n → R, evalPI r P = 0) :
    Module.Finite (Module.End R M) M := by
  classical
  have hrank : Module.rank (Module.End R M) M ≤ (w.toList.length : Cardinal) := by
    apply rank_le
    intro s hs
    by_contra hcard
    rw [Nat.not_le] at hcard
    have hcard' : Fintype.card (Fin (w.toList.length + 1)) ≤ Fintype.card s := by
      simpa using hcard
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
    refine not_linearIndependent_succ rfl hw hmax hid (fun i => ((e i : s) : M)) ?_
    exact hs.comp e e.injective
  exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)

/-- **Kaplansky's theorem** (left-handed form): a left primitive ring satisfying a monic
polynomial identity is simple Artinian. -/
theorem P4_of_P74_of_P51 (h74 : P74.left R) (h51 : P51 R) : P4 R := by
  classical
  obtain ⟨M, _, _, hsimple, hfaith⟩ := h74
  obtain ⟨n, P, ⟨w, hw, hmax⟩, hid⟩ := h51
  have hnt : Nontrivial M := IsSimpleModule.nontrivial R M
  have hfin : Module.Finite (Module.End R M) M := module_finite_end hw hmax hid
  -- Density + finite dimension: `R ≅ End_D M`.
  have hsurj := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := M)
  have hinj : Function.Injective (Module.toModuleEnd (Module.End R M) (S := R) M) := by
    intro a c hac
    refine eq_of_smul_eq_smul (α := M) (fun m => ?_)
    exact congrArg (fun f : Module.End (Module.End R M) M => f m) hac
  let eR : R ≃+* Module.End (Module.End R M) M := RingEquiv.ofBijective _ ⟨hinj, hsurj⟩
  -- `End_D M ≅ Mₖ(Dᵐᵒᵖ)` with `D` a division ring: simple Artinian.
  set k : ℕ := Module.finrank (Module.End R M) M with hk
  have hkpos : 0 < k := Module.finrank_pos
  have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  let bM : Module.Basis (Fin k) (Module.End R M) M := Module.finBasis _ _
  let e2 : Module.End (Module.End R M) M ≃+*
      Module.End (Module.End R M) (Fin k → Module.End R M) := bM.equivFun.conjRingEquiv
  let e3 : Module.End (Module.End R M) (Fin k → Module.End R M) ≃+*
      Matrix (Fin k) (Fin k) (Module.End (Module.End R M) (Module.End R M)) :=
    endVecRingEquivMatrixEnd ..
  let e4 : Module.End (Module.End R M) (Module.End R M) ≃+* (Module.End R M)ᵐᵒᵖ :=
    (RingEquiv.moduleEndSelf (Module.End R M)).symm
  let eFin : R ≃+* Matrix (Fin k) (Fin k) (Module.End R M)ᵐᵒᵖ :=
    (((eR.trans e2).trans e3).trans (RingEquiv.mapMatrix e4))
  exact ⟨IsSimpleRing.of_ringEquiv eFin.symm inferInstance,
    RingEquiv.isArtinianRing eFin.symm⟩

end Kaplansky

/-- *"ring is primitive on the left or right AND ring is polynomial identity `===>`
ring is simple Artinian."*

**This is Kaplansky's theorem on PI algebras.** DaRT already holds it in its *theorem*
    table as
`THM_000079` ("A primitive algebra satisfying a polynomial identity must be finite dimensional
over its center"), cited to `CITE_000342` → `PUB_000111`, but it appears in no logic rule, so
none of its consequences are derived by the engine.

**Citation.** Irving Kaplansky, *Rings with a polynomial identity*, Bull. Amer. Math.
    Soc. **54**
(1948), 575–580, **Theorem 1, p. 577**. (DaRT's `CITE_000342` records "p. 557", which is outside
the article; the correct page is 577.) A modern textbook account is Lam, *A First Course in
Noncommutative Rings*, 2nd ed. (GTM 131), §13.

**The monic/degree caveat.** Kaplansky's theorem needs the identity to be *proper*, i.e.
    **monic**
— coefficient `1` on a word of maximal degree. DaRT's recorded prose for `PROP_000051`
    only asks
for "at least one coefficient `1`", with no degree clause, so under DaRT's literal wording the
rule below is *not* the cited theorem. This repo's `P51` already uses the corrected
    monic wording
(see `DartLean/Slop/RingProperties/P51/Def.lean`), and the
proof below genuinely uses maximality of the coefficient-`1` word, so the caveat is inherited
rather than re-litigated here: adding the rule to DaRT is a second, independent reason to fix
`PROP_000051`'s definition text.

**Sides.** `PROP_000074` (primitive) is not symmetric, and the rule's hypothesis carries
    DaRT side
code `4`, "on the left or right"; per this project's convention that is
`P74.left R ∨ P74.right R`.
It transports cleanly because both the other hypothesis (`P51`) and the conclusion
    (`P4`) are
symmetric: the right-hand case is the left-hand case applied to `Rᵐᵒᵖ`.

**Strengthening.** Two, both free from the proof and both stated separately above rather than
buried. (i) `Kaplansky.not_linearIndependent_succ` / `Kaplansky.module_finite_end` need only
`IsSimpleModule R M` — *not* faithfulness, hence not primitivity of `R`: **every** simple
    module
over a PI ring is finite-dimensional over its endomorphism ring, with `dim_D M ≤ deg P`.
    (Applied
to a faithful simple module that is Kaplansky's theorem; applied to an arbitrary one it
    says every
`R ⧸ ann M` is simple Artinian.) (ii) Consequently `R ≅ Mₖ(Dᵐᵒᵖ)` with `k = dim_D M ≤ deg
    P`, which
is more than `PROP_000004` records. The sharp bound `k ≤ deg P / 2` would need
    multilinearization
    of the identity and
is *not* proved, because nothing in the target conclusion needs it. The second half of DaRT's
`THM_000079` statement — that the division ring `D` is itself finite-dimensional over its
    centre
— is likewise not proved: `PROP_000004` is `IsSimpleRing ∧ IsArtinianRing`, which the
    Wedderburn
decomposition `R ≅ Mₖ(Dᵐᵒᵖ)` already supplies. -/
@[dart_ring_theorem]
theorem T100015 {R : Type u} [Ring R] :
    (P74.left R ∨ P74.right R) ∧ P51 R → P4 R :=
  fun ⟨h74, h51⟩ => by
  rcases h74 with h | h
  · exact Kaplansky.P4_of_P74_of_P51 h h51
  · exact (P4.symmetric_iff R).mpr
      (Kaplansky.P4_of_P74_of_P51 h ((P51.symmetric_iff R).mp h51))

end DartLean
