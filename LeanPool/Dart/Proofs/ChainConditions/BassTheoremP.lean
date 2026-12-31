/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.PiRegular
public import LeanPool.Dart.Proofs.Annihilators.Rickart
public import LeanPool.Dart.Proofs.ChainConditions.Semiperfect
public import LeanPool.Dart.Proofs.Modules.ProjectiveCover

/-! # Bass's Theorem P

**Bass's Theorem P** (H. Bass, *Finitistic dimension and a homological generalization of
semi-primary rings*, Trans. AMS 95 (1960); Lam, *A First Course in Noncommutative Rings* (2nd ed.,
GTM 131), (23.20) and (24.25)) characterises left perfect rings.  Lam works with right perfect
rings. The list below uses the left-handed versions and local numbering for this file.
Items (1), (3), (4) and (5) below are conditions (1), (6), (2) and (7) in Bass's Theorem P,
respectively. Bass defines left perfectness by projective covers of all left modules, and
Lean defines it by the equivalent condition (1).

1. `IsLeftPerfectRing R` — `R ⧸ J(R)` semisimple and `J(R)` left T-nilpotent (DART's `P82.left`);
2. every flat left `R`-module is projective;
3. `R` satisfies DCC on principal **right** ideals (`IsDCCPrincipalRight`);
4. every left `R`-module has a projective cover (`HasEnoughProjectiveCovers`);
5. `R` has no infinite orthogonal set of idempotents and every nonzero right module has nonzero
   socle.

What this file proves:

* **(1) ⟹ (4)**: `IsLeftPerfectRing.exists_isProjectiveCover_dfinsupp` /
  `.exists_isProjectiveCover` / `.hasEnoughProjectiveCovers` (Lam (24.12), second half), with the
  cover exhibited as a direct sum `⨁ᵢ R eᵢ` of corner modules and with `ker ≤ J • P`;
* the finitely generated companion **Lam (24.12), first half**:
  `IsSemiperfectRing.exists_isProjectiveCover_of_finite`;
* **(4) ⟹ (1)**, hence the equivalence `isLeftPerfectRing_iff_hasEnoughProjectiveCovers`
  (Lam (24.18)).  Its two halves are
  `isLeftTNilpotent_jacobson_of_hasEnoughProjectiveCovers` and
  `isSemisimpleRing_quotient_jacobson_of_hasEnoughProjectiveCovers`;
* **(1) ⟹ (3)**: `IsLeftPerfectRing.isDCCPrincipalRight`, and its powers-chain corollary
  `IsLeftPerfectRing.exists_pow_eq_pow_succ_mul` (strong π-regularity, DART's `P45`).
  Lam's versions of the DCC implication are (1) ⟹ (2) in both (23.20) and (24.25);
* the easy half of **(3) ⟹ (1)**: `isLeftTNilpotent_jacobson_of_isDCCPrincipalRight`.

Supporting material developed here: Lam (24.7) — for a projective module
`rad P = J(R) • P` and `J(R) • P ≠ P` when `P ≠ 0`
(`jacobson_eq_jacobson_smul_top_of_projective`, `jacobson_smul_top_ne_top_of_projective`,
`exists_isCoatom_of_projective`) — and the converse half of Nakayama for T-nilpotent ideals,
Lam (23.16)(2) ⟹ (1) (`isLeftTNilpotent_of_forall_smul_top_ne_top`).

**Condition (2) is not stated.**  Mathlib's `Module.Flat` (and `TensorProduct` itself) requires a
*commutative* base ring — `Mathlib/RingTheory/Flat/Basic.lean` carries the explicit TODO
"Generalize flatness to noncommutative semirings" — so "flat left `R`-module" cannot even be
written down for a general ring without first building noncommutative flatness.  Lam routes
(1) ⟹ (3) through (2); the proof of `IsLeftPerfectRing.isDCCPrincipalRight` below therefore
replaces the flatness input of (24.24)/(24.25) by the elementary `mem_smul_bassKer`
(`K ∩ J·F = J·K` for Bass's relation submodule, proved by reading coordinates off in increasing
order), which is all that Lam's argument actually uses.
-/

@[expose] public section

namespace DartLean

universe u v v' w



section Dfinsupp

variable {R : Type u} [Ring R] {ι : Type w}
variable {P : ι → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : ι → Type v'} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- Membership in `J • ⊤` for a direct sum is checked componentwise. -/
theorem dfinsupp_mem_smul_top {J : Ideal R} (x : Π₀ i, P i)
    (hx : ∀ i, x i ∈ J • (⊤ : Submodule R (P i))) :
    x ∈ J • (⊤ : Submodule R (Π₀ i, P i)) := by
  classical
  rw [← DFinsupp.sum_single (f := x)]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : DFinsupp.lsingle (R := R) i (x i) ∈
      Submodule.map (DFinsupp.lsingle (R := R) i) (J • (⊤ : Submodule R (P i))) :=
    Submodule.mem_map_of_mem (hx i)
  rw [Submodule.map_smul''] at hmem
  exact Submodule.smul_mono le_rfl le_top hmem

theorem dfinsupp_mapRange_apply (f : ∀ i, P i →ₗ[R] N i) (x : Π₀ i, P i) (i : ι) :
    DFinsupp.mapRange.linearMap f x i = f i (x i) := rfl

/-- The direct sum of surjections is surjective. -/
theorem dfinsupp_mapRange_surjective (f : ∀ i, P i →ₗ[R] N i)
    (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (DFinsupp.mapRange.linearMap f) := by
  classical
  have h : Function.Surjective
      (DFinsupp.mapRange (fun i (x : P i) => f i x) (fun i => (f i).map_zero)) :=
    (DFinsupp.mapRange_surjective _ _).mpr hf
  exact h

/-- If every `ker (f i)` sits inside `J • P i`, then the kernel of the direct sum of the `f i`
sits inside `J • (⨁ i, P i)`. -/
theorem ker_dfinsupp_mapRange_le_smul_top {J : Ideal R} (f : ∀ i, P i →ₗ[R] N i)
    (hker : ∀ i, LinearMap.ker (f i) ≤ J • (⊤ : Submodule R (P i))) :
    LinearMap.ker (DFinsupp.mapRange.linearMap f) ≤ J • (⊤ : Submodule R (Π₀ i, P i)) := by
  intro x hx
  refine dfinsupp_mem_smul_top x fun i => hker i ?_
  have hx0 : DFinsupp.mapRange.linearMap f x = 0 := LinearMap.mem_ker.mp hx
  have := congrArg (fun y : Π₀ i, N i => y i) hx0
  simpa [dfinsupp_mapRange_apply] using this

end Dfinsupp


section Assemble

variable {R : Type u} [Ring R]

/-- If `R ⧸ J(R)` is semisimple then `M ⧸ J(R) • M` is a semisimple `R`-module, for **every**
left module `M`.  (Lam, *FCNR*, (24.4)(2) and the discussion after it.) -/
theorem isSemisimpleModule_quotient_jacobson_smul_top
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R)) (M : Type v) [AddCommGroup M] [Module R M] :
    IsSemisimpleModule R (M ⧸ (Ring.jacobson R • (⊤ : Submodule R M))) := by
  have htors : Module.IsTorsionBySet R (M ⧸ (Ring.jacobson R • (⊤ : Submodule R M)))
      ((Ring.jacobson R : Ideal R) : Set R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    intro y r hr
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ := htors.module
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hss
  exact htors.isSemisimpleModule_iff.mp IsSemisimpleRing.isSemisimpleModule

/-- A family of projective covers `R eᵢ ↠ Sᵢ` of simple modules over a semiperfect ring, with the
kernels controlled by `J(R)`.  This is the input to Lam's construction in (24.12). -/
theorem IsSemiperfectRing.exists_cover_family (hR : IsSemiperfectRing R) {ι : Type w}
    (S : ι → Type v) [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    [∀ i, IsSimpleModule R (S i)] :
    ∃ (e : ι → R) (_ : ∀ i, IsIdempotentElem (e i))
      (f : ∀ i, ↥(Submodule.span R ({e i} : Set R)) →ₗ[R] S i),
      (∀ i, Function.Surjective (f i)) ∧
        (∀ i, LinearMap.ker (f i) ≤
          Ring.jacobson R • (⊤ : Submodule R ↥(Submodule.span R ({e i} : Set R)))) := by
  choose e he f hcov hker using fun i => hR.exists_isProjectiveCover_of_isSimpleModule (S i)
  exact ⟨e, he, f, fun i => (hcov i).surjective, hker⟩

/-- **The core of Lam's (24.12).**  Over a semiperfect ring, a module `V` presented as a direct
sum of simple modules receives a surjection from a direct sum `⨁ᵢ R eᵢ` of projective corner
modules whose kernel is contained in `J(R) • (⨁ᵢ R eᵢ)`.

No superfluity is claimed yet: that is where the two branches of Bass's theorem (finitely
generated over a semiperfect ring, arbitrary over a left perfect ring) diverge. -/
theorem IsSemiperfectRing.exists_surjective_of_linearEquiv_dfinsupp (hR : IsSemiperfectRing R)
    {V : Type v} [AddCommGroup V] [Module R V] {ι : Type w} (S : ι → Type v')
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, IsSimpleModule R (S i)]
    (eqv : V ≃ₗ[R] Π₀ i, S i) :
    ∃ (e : ι → R) (_ : ∀ i, IsIdempotentElem (e i))
      (g : (Π₀ i, ↥(Submodule.span R ({e i} : Set R))) →ₗ[R] V),
      Module.Projective R (Π₀ i, ↥(Submodule.span R ({e i} : Set R))) ∧
      Function.Surjective g ∧
      LinearMap.ker g ≤ Ring.jacobson R •
        (⊤ : Submodule R (Π₀ i, ↥(Submodule.span R ({e i} : Set R)))) := by
  obtain ⟨e, he, f, hsurj, hker⟩ := hR.exists_cover_family S
  have hproj : ∀ i, Module.Projective R ↥(Submodule.span R ({e i} : Set R)) :=
    fun i => projective_span_singleton_of_isIdempotentElem (he i)
  refine ⟨e, he, (eqv.symm : (Π₀ i, S i) →ₗ[R] V) ∘ₗ DFinsupp.mapRange.linearMap f,
    inferInstance, eqv.symm.surjective.comp (dfinsupp_mapRange_surjective f hsurj), ?_⟩
  refine le_trans (le_of_eq ?_) (ker_dfinsupp_mapRange_le_smul_top f hker)
  ext x
  simp [LinearMap.mem_ker]

end Assemble


section MainCovers

variable {R : Type u} [Ring R]

/-- **Conditions (1) ⟹ (4) above.** Every left module over a left perfect ring has a
projective cover.

Lam, *A First Course in Noncommutative Rings* (2nd ed.), (24.12), second half, mirrored to left
modules.  The cover is explicit: it is a direct sum `⨁ᵢ R eᵢ` of corner modules of idempotents,
mapping onto `M`, and its kernel even lies inside `J(R) • (⨁ᵢ R eᵢ)`.

The proof is Bass's: `M ⧸ J M` is semisimple, hence a direct sum of simple modules; each simple
has a projective cover `R eᵢ ↠ Sᵢ` because `R` is semiperfect
(`IsSemiperfectRing.exists_isProjectiveCover_of_isSimpleModule`); the direct sum of those covers
covers `M ⧸ J M` with kernel inside `J • P`, which is superfluous because `J(R)` is left
T-nilpotent (`isSuperfluous_smul_top_of_isLeftTNilpotent` — this is where no finite generation is
needed); finally `J M` is superfluous in `M` for the same reason, so the cover of `M ⧸ J M` lifts
to a cover of `M` (`exists_isProjectiveCover_lift`). -/
theorem IsLeftPerfectRing.exists_isProjectiveCover_dfinsupp (h : IsLeftPerfectRing R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (ι : Type v) (e : ι → R) (_ : ∀ i, IsIdempotentElem (e i))
      (f : (Π₀ i, ↥(Submodule.span R ({e i} : Set R))) →ₗ[R] M),
      TauCeti.IsProjectiveCover f ∧
        LinearMap.ker f ≤ Ring.jacobson R •
          (⊤ : Submodule R (Π₀ i, ↥(Submodule.span R ({e i} : Set R)))) := by
  set N : Submodule R M := Ring.jacobson R • (⊤ : Submodule R M) with hN
  have : IsSemisimpleModule R (M ⧸ N) := isSemisimpleModule_quotient_jacobson_smul_top h.1 M
  obtain ⟨s, eqv, -, hsimple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R (M ⧸ N)
  have : ∀ m : s, IsSimpleModule R ↥(m : Submodule R (M ⧸ N)) := hsimple
  obtain ⟨e, he, g, hprojP, hgsurj, hgker⟩ :=
    h.isSemiperfectRing.exists_surjective_of_linearEquiv_dfinsupp
      (fun m : s => ↥(m : Submodule R (M ⧸ N))) eqv
  have hcover : TauCeti.IsProjectiveCover g :=
    ⟨hprojP, hgsurj, (isSuperfluous_smul_top_of_isLeftTNilpotent h.2).mono hgker⟩
  obtain ⟨f, hf, hfker⟩ :=
    exists_isProjectiveCover_lift (isSuperfluous_smul_top_of_isLeftTNilpotent (M := M) h.2) hcover
  exact ⟨s, e, he, f, hf, hfker.trans hgker⟩

/-- **Conditions (1) ⟹ (4) above.** Every left module over a left perfect ring has a
projective cover. -/
theorem IsLeftPerfectRing.exists_isProjectiveCover (h : IsLeftPerfectRing R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f := by
  obtain ⟨ι, e, -, f, hf, -⟩ := h.exists_isProjectiveCover_dfinsupp M
  exact ⟨_, _, _, f, hf⟩

/-- **Lam (24.12), first half: over a semiperfect ring every finitely generated left module has a
projective cover**, again by an explicit finite direct sum `⨁ᵢ₌₁ⁿ R eᵢ` of corner modules.

The only difference with the perfect case is the source of superfluity: here `M ⧸ J M` is finitely
generated, so the indexing set of simples is finite, and both `J • P` and `J • M` are superfluous
by ordinary Nakayama (`isSuperfluous_jacobson_smul_top`) rather than by T-nilpotence. -/
theorem IsSemiperfectRing.exists_isProjectiveCover_of_finite (hR : IsSemiperfectRing R)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ) (e : Fin n → R) (_ : ∀ i, IsIdempotentElem (e i))
      (f : (Π₀ i : Fin n, ↥(Submodule.span R ({e i} : Set R))) →ₗ[R] M),
      TauCeti.IsProjectiveCover f ∧
        LinearMap.ker f ≤ Ring.jacobson R •
          (⊤ : Submodule R (Π₀ i : Fin n, ↥(Submodule.span R ({e i} : Set R)))) := by
  set N : Submodule R M := Ring.jacobson R • (⊤ : Submodule R M) with hN
  have : IsSemisimpleModule R (M ⧸ N) := isSemisimpleModule_quotient_jacobson_smul_top hR.1 M
  obtain ⟨n, S, eqv, hsimple⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R (M ⧸ N)
  have : ∀ i : Fin n, IsSimpleModule R ↥(S i) := hsimple
  obtain ⟨e, he, g, hprojP, hgsurj, hgker⟩ :=
    hR.exists_surjective_of_linearEquiv_dfinsupp (fun i : Fin n => ↥(S i)) eqv
  have hfin : Module.Finite R (Π₀ i : Fin n, ↥(Submodule.span R ({e i} : Set R))) :=
    Module.Finite.equiv (DFinsupp.linearEquivFunOnFintype (R := R) (ι := Fin n)
      (M := fun i => ↥(Submodule.span R ({e i} : Set R)))).symm
  have hcover : TauCeti.IsProjectiveCover g :=
    ⟨hprojP, hgsurj, isSuperfluous_jacobson_smul_top.mono hgker⟩
  obtain ⟨f, hf, hfker⟩ := exists_isProjectiveCover_lift (isSuperfluous_jacobson_smul_top (M :=
    M)) hcover
  exact ⟨n, e, he, f, hf, hfker.trans hgker⟩

end MainCovers


section ProjectiveRadical

variable {R : Type u} [Ring R]

open MulOpposite in
/-- **Nakayama's lemma on the right**, in coordinate form: a finite family `(r j)` of elements of
`R` satisfying `r j = ∑ i, r i * a i j` with every `a i j ∈ J(R)` is identically zero.

This is the linear-algebra core of Lam, *FCNR*, (24.7) (there phrased as invertibility of a matrix
in `1 + Mₙ(rad R)`).  The repo's Nakayama is left-handed, so the proof passes to `Rᵐᵒᵖ`, where the
right ideal generated by the `r j` becomes a finitely generated left ideal `L` with
`L ≤ J(Rᵐᵒᵖ) • L`; Mathlib's noncommutative Nakayama
(`Submodule.FG.eq_bot_of_le_jacobson_smul`) then forces `L = ⊥`.  The left/right symmetry of the
Jacobson radical is Tau Ceti's `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`. -/
theorem eq_zero_of_eq_sum_mul_jacobson {ι : Type w} (t : Finset ι) (r : ι → R) (a : ι → ι → R)
    (ha : ∀ i j, a i j ∈ Ring.jacobson R)
    (hr : ∀ j ∈ t, r j = ∑ i ∈ t, r i * a i j) : ∀ j ∈ t, r j = 0 := by
  classical
  set L : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ ((fun i => op (r i)) '' t) with hL
  have hfg : L.FG := Submodule.fg_span (t.finite_toSet.image _)
  have hle : L ≤ Ring.jacobson Rᵐᵒᵖ • L := by
    rw [hL, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hop : op (r j) = ∑ i ∈ t, op (a i j) • op (r i) := by
      rw [hr j hj]
      rw [show ((op (∑ i ∈ t, r i * a i j)) : Rᵐᵒᵖ) = ∑ i ∈ t, op (r i * a i j) from
        map_sum (opAddEquiv : R ≃+ Rᵐᵒᵖ) _ t]
      exact Finset.sum_congr rfl fun i _ => by rw [op_mul]; rfl
    change op (r j) ∈ Ring.jacobson Rᵐᵒᵖ • L
    rw [hop]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem_smul (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (ha i j))
        (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hbot := hfg.eq_bot_of_le_jacobson_smul hle
  intro j hj
  have hmem : op (r j) ∈ L := Submodule.subset_span ⟨j, hj, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact op_injective hmem

/-- **Lam (24.7), first half**: the radical of a projective module is `J(R) • P`.

The inclusion `J(R) • P ≤ rad P` holds for every module (`Ring.jacobson_smul_top_le`); the point
is the converse, which uses the dual basis of `P`: each coordinate function `P →ₗ[R] R` carries
`rad P` into `rad R = J(R)`, and `p` is the (finite) combination of its own coordinates. -/
theorem jacobson_eq_jacobson_smul_top_of_projective (P : Type v) [AddCommGroup P] [Module R P]
    [Module.Projective R P] :
    Module.jacobson R P = Ring.jacobson R • (⊤ : Submodule R P) := by
  refine le_antisymm ?_ (Ring.jacobson_smul_top_le R P)
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  intro p hp
  have hcoord : ∀ q : P, (s p) q ∈ Ring.jacobson R := fun q =>
    Module.le_comap_jacobson ((FunLike.evalLinearMap R (P →₀ R) q).comp s) hp
  have hpc : ∑ q ∈ (s p).support, (s p) q • q = p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hs p
  rw [← hpc]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem_smul (hcoord q) Submodule.mem_top

/-- **Lam (24.7), second half**: `J(R) • P ≠ P` for every nonzero projective module `P` — with no
finite generation hypothesis, which is exactly what makes the statement non-formal.

Equivalently (with the first half): every nonzero projective module has a maximal submodule. -/
theorem jacobson_smul_top_ne_top_of_projective (P : Type v) [AddCommGroup P] [Module R P]
    [Module.Projective R P] [Nontrivial P] :
    Ring.jacobson R • (⊤ : Submodule R P) ≠ ⊤ := by
  classical
  intro h
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  -- Every coordinate of every element lies in `J(R)`, because `P = J(R) • P`.
  have key : ∀ q : P, Ring.jacobson R • (⊤ : Submodule R P) ≤
      Submodule.comap ((FunLike.evalLinearMap R (P →₀ R) q).comp s) (Ring.jacobson R) := by
    intro q
    refine Submodule.smul_le.mpr fun b hb x _ => ?_
    have : ((FunLike.evalLinearMap R (P →₀ R) q).comp s) (b • x) =
        b * ((FunLike.evalLinearMap R (P →₀ R) q).comp s) x := by
      rw [map_smul]; rfl
    rw [Submodule.mem_comap, this]
    exact Ideal.mul_mem_right _ _ hb
  have hcoord : ∀ x q : P, (s x) q ∈ Ring.jacobson R := fun x q =>
    key q (show x ∈ Ring.jacobson R • (⊤ : Submodule R P) by rw [h]; trivial)
  obtain ⟨p, hp⟩ := exists_ne (0 : P)
  have hpc : ∑ q ∈ (s p).support, (s p) q • q = p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hs p
  have hrel : ∀ j ∈ (s p).support, (s p) j = ∑ i ∈ (s p).support, (s p) i * (s i) j := by
    intro j _
    have := congrArg (fun x => ((FunLike.evalLinearMap R (P →₀ R) j).comp s) x) hpc
    simp only [map_sum, LinearMap.comp_apply, map_smul, FunLike.evalLinearMap_apply,
      smul_eq_mul] at this
    exact this.symm
  have hzero := eq_zero_of_eq_sum_mul_jacobson (s p).support (fun i => (s p) i)
    (fun i j => (s i) j) (fun i j => hcoord i j) hrel
  refine hp ?_
  rw [← hpc]
  exact Finset.sum_eq_zero fun q hq => by rw [hzero q hq, zero_smul]

/-- Every nonzero projective module has a maximal submodule (Lam, *FCNR*, (24.7)). -/
theorem exists_isCoatom_of_projective (P : Type v) [AddCommGroup P] [Module R P]
    [Module.Projective R P] [Nontrivial P] : ∃ N : Submodule R P, IsCoatom N := by
  by_contra hcon
  have : Module.jacobson R P = ⊤ := by
    simp only [Module.jacobson]
    exact sInf_eq_top.mpr fun N hN => absurd ⟨N, hN⟩ hcon
  exact jacobson_smul_top_ne_top_of_projective P
    ((jacobson_eq_jacobson_smul_top_of_projective P).symm.trans this)

end ProjectiveRadical


section TNilpotentConverse

variable {R : Type u} [Ring R]

/-- **The converse half of Nakayama for left T-nilpotent ideals**: Lam, *FCNR*, (23.16),
(2) ⟹ (1), mirrored to left modules.  Together with
`smul_top_ne_top_of_isLeftTNilpotent` (the (1) ⟹ (2) half, in
`DartLean/Slop/Radicals/TNilpotent.lean`) this makes left T-nilpotence of `J` *equivalent* to the
    Nakayama
conclusion `J • M ≠ M` for all nonzero `M`.

Bass's witness module is `F ⧸ S` where `F = ⨁_{i ∈ ℕ} R eᵢ` and `S` is generated by the
`eᵢ - aᵢ • eᵢ₊₁`: in the quotient every generator lies in `J • (F ⧸ S)`, so the hypothesis forces
`S = F`.  Writing `e₀` as a *finite* combination of the relations and applying the `R`-linear
functional `eₖ ↦ aₖ aₖ₊₁ ⋯ a_N` (which kills every relation with index `≤ N`) yields
`a₀ a₁ ⋯ a_N = 0`. -/
theorem isLeftTNilpotent_of_forall_smul_top_ne_top {J : Ideal R}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M], Nontrivial M →
      J • (⊤ : Submodule R M) ≠ ⊤) :
    IsLeftTNilpotent J := by
  classical
  intro a ha
  set v : ℕ → (ℕ →₀ R) :=
    fun i => Finsupp.single i 1 - a i • Finsupp.single (i + 1) 1 with hv
  set S : Submodule R (ℕ →₀ R) := Submodule.span R (Set.range v) with hS
  have hvmem : ∀ i, S.mkQ (v i) = 0 := fun i =>
    (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨i, rfl⟩)
  have hstep : ∀ i, S.mkQ (Finsupp.single i (1 : R)) =
      a i • S.mkQ (Finsupp.single (i + 1) (1 : R)) := by
    intro i
    have := hvmem i
    rw [hv] at this
    simp only [map_sub, map_smul, sub_eq_zero] at this
    exact this
  -- every element of `F ⧸ S` lies in `J • (F ⧸ S)`
  have hJM : J • (⊤ : Submodule R ((ℕ →₀ R) ⧸ S)) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨x, rfl⟩ := S.mkQ_surjective y
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Finsupp.smul_single_one i (x i), map_smul, hstep i]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul (ha i) Submodule.mem_top)
  have hStop : S = ⊤ := by
    by_contra hne
    exact h ((ℕ →₀ R) ⧸ S) (Submodule.Quotient.nontrivial_iff.mpr hne) hJM
  -- write `e₀` as a finite combination of the relations
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hStop ▸ Submodule.mem_top : (Finsupp.single 0 1 : ℕ →₀ R) ∈ S)
  set N : ℕ := c.support.sup id with hN
  -- the suffix products `d k = aₖ aₖ₊₁ ⋯ a_N`
  set d : ℕ → R := fun k => (List.ofFn fun j : Fin (N + 1 - k) => a (k + j)).prod with hd
  have hdstep : ∀ k, k ≤ N → d k = a k * d (k + 1) := by
    intro k hk
    have h1 : N + 1 - k = (N - k) + 1 := by omega
    have h2 : N + 1 - (k + 1) = N - k := by omega
    have h3 : ∀ j : Fin (N - k), a (k + (↑j + 1)) = a (k + 1 + ↑j) := fun j => by
      congr 1
      omega
    simp only [hd, h1, h2, List.ofFn_succ, List.prod_cons, Fin.val_cast, Fin.val_succ,
      Fin.val_zero, add_zero, h3]
  -- the functional `eₖ ↦ d k` kills every relation with index `≤ N`
  have hpsi : ∀ i ≤ N, Finsupp.linearCombination R d (v i) = 0 := by
    intro i hi
    rw [hv]
    simp only [map_sub, map_smul, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    rw [hdstep i hi, sub_self]
  refine ⟨N, ?_⟩
  have hzero : Finsupp.linearCombination R d (Finsupp.single 0 (1 : R)) = 0 := by
    rw [← hc, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, hpsi i (Finset.le_sup (f := id) hi), smul_zero]
  rw [Finsupp.linearCombination_single, one_smul] at hzero
  rw [← hzero, hd]
  simp

end TNilpotentConverse


section EnoughCovers

variable (R : Type u) [Ring R]

/-- **Condition (4) above**: every left `R`-module has a projective cover.

The covering module is required to live in the same universe as `R`; by
`IsLeftPerfectRing.exists_isProjectiveCover_dfinsupp` that costs nothing, since the cover produced
there is a direct sum of corner modules `R e`, indexed by a set of submodules of `M ⧸ J M`. -/
def HasEnoughProjectiveCovers : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f

variable {R}

/-- **Conditions (1) ⟹ (4) above**. -/
theorem IsLeftPerfectRing.hasEnoughProjectiveCovers (h : IsLeftPerfectRing R) :
    HasEnoughProjectiveCovers R := fun M _ _ => h.exists_isProjectiveCover M

/-- **Condition (4) above ⟹ the T-nilpotency half of (1)**: if every left `R`-module has a
projective cover then `J(R)` is left T-nilpotent.  Lam, *FCNR*, (24.18).

Given `M ≠ 0` with `J • M = M`, a projective cover `f : P ↠ M` has `J • P + ker f = P`, hence
`J • P = P` because `ker f` is superfluous; but `P ≠ 0` is projective, so
`jacobson_smul_top_ne_top_of_projective` (Lam (24.7)) forbids that.  The Nakayama conclusion
`J • M ≠ M` for all `M ≠ 0` is equivalent to left T-nilpotence by
`isLeftTNilpotent_of_forall_smul_top_ne_top`. -/
theorem isLeftTNilpotent_jacobson_of_hasEnoughProjectiveCovers
    (h : HasEnoughProjectiveCovers R) : IsLeftTNilpotent (Ring.jacobson R) := by
  refine isLeftTNilpotent_of_forall_smul_top_ne_top fun M _ _ hnt hJM => ?_
  obtain ⟨P, _, _, f, hf⟩ := h M
  have := hf.projective
  have hPnt : Nontrivial P := hf.surjective.nontrivial
  refine jacobson_smul_top_ne_top_of_projective P (hf.isSuperfluous_ker.eq_top_of_sup_eq_top ?_)
  refine eq_top_iff.mpr fun p _ => ?_
  have hmap : Submodule.map f (Ring.jacobson R • (⊤ : Submodule R P)) = ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf.surjective, hJM]
  obtain ⟨q, hq, hfq⟩ : f p ∈ Submodule.map f (Ring.jacobson R • (⊤ : Submodule R P)) := by
    rw [hmap]; trivial
  have : p - q ∈ LinearMap.ker f := by
    simp only [LinearMap.mem_ker, map_sub, hfq, sub_self]
  simpa using Submodule.add_mem_sup this hq

end EnoughCovers

section DCC

variable (R : Type u) [Ring R]

/-- **Condition (3) above**: the descending chain condition on principal **right**
ideals of `R`.

A descending chain of principal right ideals can always be written `b₀R ⊇ b₁R ⊇ ⋯` with
`bₙ₊₁ = bₙ * rₙ`, and stabilisation of the chain at `n` says `bₙ ∈ bₘR` for all `m ≥ n`; that is
the form the predicate takes, so that no `Rᵐᵒᵖ` bookkeeping is needed to use it.  (Compare Lam,
*FCNR*, (23.20)(2), which is the mirror image of this because Lam's perfect rings are right
perfect.) -/
def IsDCCPrincipalRight : Prop :=
  ∀ b : ℕ → R, (∀ n, ∃ r : R, b (n + 1) = b n * r) →
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∃ r : R, b n = b m * r

variable {R}

/-- **Condition (3) above ⟹ the T-nilpotency half of (1)**: DCC on principal right ideals makes
`J(R)` left T-nilpotent.  Lam, *FCNR*, (24.25), (2) ⟹ (1), first half, mirrored.

The chain `a₀R ⊇ a₀a₁R ⊇ ⋯` stabilises, so `a₀⋯aₙ = a₀⋯aₙ₊₁ r = a₀⋯aₙ (aₙ₊₁ r)`, and
`1 - aₙ₊₁r` is a unit because `aₙ₊₁ ∈ J(R)`. -/
theorem isLeftTNilpotent_jacobson_of_isDCCPrincipalRight (h : IsDCCPrincipalRight R) :
    IsLeftTNilpotent (Ring.jacobson R) := by
  intro a ha
  set b : ℕ → R := fun n => (List.ofFn fun i : Fin n => a i).prod with hb
  have hstep : ∀ n, b (n + 1) = b n * a n := by
    intro n
    simp only [hb, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp
  obtain ⟨n, hn⟩ := h b fun n => ⟨a n, hstep n⟩
  obtain ⟨r, hr⟩ := hn (n + 1) (Nat.le_succ n)
  have hzero : b n * (1 + a n * (-r)) = 0 := by
    rw [mul_add, mul_one, ← mul_assoc, ← hstep n, mul_neg, ← hr, add_neg_cancel]
  have hunit : IsUnit (1 + a n * (-r)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp (ha n) (-r)
  refine ⟨n, ?_⟩
  have hbn : b n = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have h2 := congrArg (fun x : R => x * ((u⁻¹ : Rˣ) : R)) hzero
    simp only [zero_mul, mul_assoc, ← hu] at h2
    simpa using h2
  rw [show (List.ofFn fun i : Fin (n + 1) => a i).prod = b (n + 1) from rfl, hstep n, hbn, zero_mul]

end DCC


section SemisimpleFromCovers

variable {R : Type u} [Ring R]

/-- The semisimplicity step of (4) ⟹ (1) in the list above. If every left `R`-module has a
projective cover, every left ideal `I ⊇ J(R)` has a complement modulo `J(R)`.

Let `θ : P ↠ R ⧸ I` be a projective cover.  Its kernel is superfluous, hence inside
`rad P = J • P` (Lam (24.7), `jacobson_eq_jacobson_smul_top_of_projective`); conversely `J` kills
`R ⧸ I` because `J ≤ I` and `J` is two-sided, so `ker θ = J • P`.  Lifting `R ↠ R ⧸ I` through
`θ` gives `α : R → P`, onto because `ker θ` is superfluous, and `α` splits since `P` is
projective; the image `K` of a splitting is the required complement. -/
theorem exists_sup_eq_top_inf_le_jacobson_of_hasEnoughProjectiveCovers
    (h : HasEnoughProjectiveCovers R) {I : Ideal R} (hJI : Ring.jacobson R ≤ I) :
    ∃ K : Ideal R, I ⊔ K = ⊤ ∧ I ⊓ K ≤ Ring.jacobson R := by
  obtain ⟨P, _, _, θ, hθ⟩ := h (R ⧸ I)
  have := hθ.projective
  -- `J` annihilates `R ⧸ I`, so `J • P ≤ ker θ`.
  have hJP_le : Ring.jacobson R • (⊤ : Submodule R P) ≤ LinearMap.ker θ := by
    refine Submodule.smul_le.mpr fun a ha p _ => ?_
    rw [LinearMap.mem_ker, map_smul]
    obtain ⟨y, hy⟩ := I.mkQ_surjective (θ p)
    rw [← hy, ← map_smul, smul_eq_mul, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (hJI (Ideal.mul_mem_right _ _ ha))
  -- and `ker θ` is superfluous, hence inside `rad P = J • P`.
  have hker : LinearMap.ker θ = Ring.jacobson R • (⊤ : Submodule R P) :=
    le_antisymm (by
      refine (hθ.isSuperfluous_ker.le_jacobson).trans ?_
      exact (jacobson_eq_jacobson_smul_top_of_projective P).le) hJP_le
  -- lift `R ↠ R ⧸ I` through the cover
  obtain ⟨α, hα⟩ := Module.projective_lifting_property θ I.mkQ hθ.surjective
  have hαapp : ∀ x : R, θ (α x) = I.mkQ x := fun x => congrFun (congrArg DFunLike.coe hα) x
  have hαsurj : Function.Surjective α := by
    refine LinearMap.range_eq_top.mp (hθ.isSuperfluous_ker.eq_top_of_sup_eq_top (eq_top_iff.mpr
      fun p _ => ?_))
    obtain ⟨x, hx⟩ := I.mkQ_surjective (θ p)
    have hmem : p - α x ∈ LinearMap.ker θ := by
      simp only [LinearMap.mem_ker, map_sub, hαapp x, hx, sub_self]
    simpa using Submodule.add_mem_sup hmem (LinearMap.mem_range_self α x)
  obtain ⟨β, hβ⟩ := α.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hαsurj)
  have hβapp : ∀ p, α (β p) = p := fun p => congrFun (congrArg DFunLike.coe hβ) p
  refine ⟨LinearMap.range β, ?_, ?_⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    have hmem : x - β (α x) ∈ I := by
      have : θ (α (x - β (α x))) = 0 := by
        rw [map_sub, hβapp, sub_self, map_zero]
      have := hαapp (x - β (α x))
      rw [‹θ (α (x - β (α x))) = 0›] at this
      exact (Submodule.Quotient.mk_eq_zero I).mp this.symm
    simpa using Submodule.add_mem_sup hmem (LinearMap.mem_range_self β (α x))
  · rintro x ⟨hxI, p, rfl⟩
    have hθp : θ p = 0 := by
      have := hαapp (β p)
      rw [hβapp] at this
      rw [this]
      exact (Submodule.Quotient.mk_eq_zero I).mpr hxI
    have hp : p ∈ Ring.jacobson R • (⊤ : Submodule R P) := hker ▸ LinearMap.mem_ker.mpr hθp
    have : β p ∈ Submodule.map β (Ring.jacobson R • (⊤ : Submodule R P)) :=
      Submodule.mem_map_of_mem hp
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_le.mpr (fun a ha y _ => Ideal.mul_mem_right _ _ ha) this

/-- **Condition (4) above ⟹ the semisimplicity half of (1)**: if every left `R`-module has a
projective cover then `R ⧸ J(R)` is semisimple.  Lam, *FCNR*, (24.16) (1) ← (3), in the form
needed for (24.18). -/
theorem isSemisimpleRing_quotient_jacobson_of_hasEnoughProjectiveCovers
    (h : HasEnoughProjectiveCovers R) : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have hmod : IsSemisimpleModule R (R ⧸ Ring.jacobson R) := by
    refine (isSemisimpleModule_iff R _).mpr ⟨fun N => ?_⟩
    set I : Ideal R := Submodule.comap (Ring.jacobson R).mkQ N with hI
    have hJI : Ring.jacobson R ≤ I := fun x hx => by
      simp only [hI, Submodule.mem_comap, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact N.zero_mem
    obtain ⟨K, hsup, hinf⟩ := exists_sup_eq_top_inf_le_jacobson_of_hasEnoughProjectiveCovers h hJI
    have hmapI : Submodule.map (Ring.jacobson R).mkQ I = N :=
      Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
    refine ⟨Submodule.map (Ring.jacobson R).mkQ K, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      rintro x ⟨hxN, k, hkK, rfl⟩
      have hkI : k ∈ I := by
        rw [hI, Submodule.mem_comap]
        exact hxN
      have := hinf ⟨hkI, hkK⟩
      simp only [Submodule.mkQ_apply, Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero _).mpr this
    · rw [codisjoint_iff, ← hmapI, ← Submodule.map_sup, hsup, Submodule.map_top,
        Submodule.range_mkQ]
  let f : (R ⧸ Ring.jacobson R) →ₛₗ[Ideal.Quotient.mk (Ring.jacobson R)] (R ⧸ Ring.jacobson R) :=
    ⟨AddHom.id _, fun _ _ => rfl⟩
  exact (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).mp hmod

/-- **Conditions (1) ↔ (4) above** (Lam, *FCNR*, (24.18), mirrored to left modules):
a ring is left perfect **iff** every left module has a projective cover. -/
theorem isLeftPerfectRing_iff_hasEnoughProjectiveCovers :
    IsLeftPerfectRing R ↔ HasEnoughProjectiveCovers R :=
  ⟨IsLeftPerfectRing.hasEnoughProjectiveCovers, fun h =>
    ⟨isSemisimpleRing_quotient_jacobson_of_hasEnoughProjectiveCovers h,
      isLeftTNilpotent_jacobson_of_hasEnoughProjectiveCovers h⟩⟩

end SemisimpleFromCovers


section DCCFromPerfect

variable {R : Type u} [Ring R]

/-- Bass's relation family: inside the free module `F = ⨁_{i ∈ ℕ} R eᵢ`, the elements
`v i = eᵢ - aᵢ • eᵢ₊₁`.  The quotient `F ⧸ span (range v)` is the direct limit of
`R →(·aᵢ)→ R`, the module Lam uses in *FCNR* (24.24). -/
noncomputable def bassRel (a : ℕ → R) (i : ℕ) : ℕ →₀ R :=
  Finsupp.single i 1 - a i • Finsupp.single (i + 1) 1

theorem bassRel_apply (a : ℕ → R) (i k : ℕ) :
    bassRel a i k = (if i = k then 1 else 0) - (if i + 1 = k then a i else 0) := by
  classical
  simp [bassRel, Finsupp.single_apply, eq_comm]

theorem bassCombination_apply_zero (a : ℕ → R) (c : ℕ →₀ R) :
    (Finsupp.linearCombination R (bassRel a) c) 0 = c 0 := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [smul_apply, bassRel_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Nat.succ_ne_zero, ite_false, sub_zero]
  rw [Finset.sum_ite_eq' c.support (0 : ℕ) (fun i => c i)]
  by_cases h : (0 : ℕ) ∈ c.support
  · simp [h]
  · simp [h, Finsupp.notMem_support_iff.mp h]

theorem bassCombination_apply_succ (a : ℕ → R) (c : ℕ →₀ R) (k : ℕ) :
    (Finsupp.linearCombination R (bassRel a) c) (k + 1) = c (k + 1) - c k * a k := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [smul_apply, bassRel_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
    Nat.succ_inj]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' c.support (k + 1) (fun i => c i),
    Finset.sum_ite_eq' c.support k (fun i => c i * a i)]
  by_cases h1 : (k + 1) ∈ c.support <;> by_cases h2 : k ∈ c.support <;>
    simp [Finsupp.notMem_support_iff.mp, *]

/-- The submodule of relations, `K = span {v i}`; `F ⧸ K` is Lam's module (24.24). -/
noncomputable def bassKer (a : ℕ → R) : Submodule R (ℕ →₀ R) :=
  Submodule.span R (Set.range (bassRel a))

theorem bassRel_mem_bassKer (a : ℕ → R) (i : ℕ) : bassRel a i ∈ bassKer a :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Coordinates of an element of `J • F` lie in `J`. -/
theorem apply_mem_of_mem_jacobson_smul_top {J : Ideal R} [J.IsTwoSided] {x : ℕ →₀ R}
    (hx : x ∈ J • (⊤ : Submodule R (ℕ →₀ R))) (k : ℕ) : x k ∈ J := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun y z hy hz => ?_)
  · rw [smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  · rw [add_apply]
    exact add_mem hy hz

/-- **`K ∩ J·F = J·K`** for Bass's relation submodule — the property that in Lam's proof of
(24.25) comes from flatness of `F ⧸ K`, but which here is an elementary induction on coordinates:
if `∑ cᵢ vᵢ` has all coordinates in `J` then every `cᵢ` lies in `J` (read the coordinates off in
increasing order). -/
theorem mem_smul_bassKer (a : ℕ → R) {J : Ideal R} [J.IsTwoSided] {x : ℕ →₀ R}
    (hxK : x ∈ bassKer a) (hxJ : ∀ k, x k ∈ J) : x ∈ J • bassKer a := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxK
  rw [← Finsupp.linearCombination_apply] at hc
  have hcJ : ∀ k, c k ∈ J := by
    intro k
    induction k with
    | zero =>
      have h0 := hxJ 0
      rw [← hc, bassCombination_apply_zero] at h0
      exact h0
    | succ n ih =>
      have hn := hxJ (n + 1)
      rw [← hc, bassCombination_apply_succ] at hn
      have : c (n + 1) = (c (n + 1) - c n * a n) + c n * a n := by abel
      rw [this]
      exact add_mem hn (Ideal.mul_mem_right _ _ ih)
  rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (hcJ i) (bassRel_mem_bassKer a i)

/-- The initial products `a₀ a₁ ⋯ aₙ₋₁`. -/
noncomputable def initProd (a : ℕ → R) (n : ℕ) : R := (List.ofFn fun i : Fin n => a i).prod

theorem initProd_succ (a : ℕ → R) (n : ℕ) : initProd a (n + 1) = initProd a n * a n := by
  simp only [initProd, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
  simp

/-- The suffix products `aₖ aₖ₊₁ ⋯ a_N` (equal to `1` once `k > N`). -/
noncomputable def suffixProd (a : ℕ → R) (N k : ℕ) : R :=
  (List.ofFn fun j : Fin (N + 1 - k) => a (k + j)).prod

theorem suffixProd_step (a : ℕ → R) {N k : ℕ} (hk : k ≤ N) :
    suffixProd a N k = a k * suffixProd a N (k + 1) := by
  have h1 : N + 1 - k = (N - k) + 1 := by omega
  have h2 : N + 1 - (k + 1) = N - k := by omega
  have h3 : ∀ j : Fin (N - k), a (k + (↑j + 1)) = a (k + 1 + ↑j) := fun j => by
    congr 1
    omega
  simp only [suffixProd, h1, h2, List.ofFn_succ, List.prod_cons, Fin.val_cast, Fin.val_succ,
    Fin.val_zero, add_zero, h3]

theorem suffixProd_zero (a : ℕ → R) (N : ℕ) : suffixProd a N 0 = initProd a (N + 1) := by
  simp [suffixProd, initProd]

/-- **Over a left perfect ring, Bass's module `F ⧸ K` is projective.**

In Lam's proof of *FCNR* (24.25) this is the implication (1) ⟹ (5) — every flat module is
projective — applied to the flat module of (24.24).  The argument avoids flatness over a
    noncommutative
ring and is run directly: the projective cover `θ : P ↠ F ⧸ K` supplied by
`IsLeftPerfectRing.exists_isProjectiveCover_dfinsupp` has `ker θ ≤ J • P`, and the elementary
`mem_smul_bassKer` (which replaces flatness) upgrades that to `ker θ ≤ J • ker θ`; left
T-nilpotence of `J` then forces `ker θ = 0`, so `F ⧸ K ≅ P`. -/
theorem projective_quotient_bassKer (h : IsLeftPerfectRing R) (a : ℕ → R) :
    Module.Projective R ((ℕ →₀ R) ⧸ bassKer a) := by
  obtain ⟨ι, e, he, θ, hθ, hθker⟩ :=
    h.exists_isProjectiveCover_dfinsupp ((ℕ →₀ R) ⧸ bassKer a)
  have := hθ.projective
  obtain ⟨α, hα⟩ := Module.projective_lifting_property θ (bassKer a).mkQ hθ.surjective
  have hαapp : ∀ x, θ (α x) = (bassKer a).mkQ x := fun x => congrFun (congrArg DFunLike.coe hα) x
  have hαsurj : Function.Surjective α := by
    refine LinearMap.range_eq_top.mp (hθ.isSuperfluous_ker.eq_top_of_sup_eq_top (eq_top_iff.mpr
      fun p _ => ?_))
    obtain ⟨x, hx⟩ := (bassKer a).mkQ_surjective (θ p)
    have hmem : p - α x ∈ LinearMap.ker θ := by
      simp only [LinearMap.mem_ker, map_sub, hαapp x, hx, sub_self]
    simpa using Submodule.add_mem_sup hmem (LinearMap.mem_range_self α x)
  have hkerα : LinearMap.ker α ≤ bassKer a := by
    intro x hx
    have := hαapp x
    rw [LinearMap.mem_ker.mp hx, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this.symm
  have hmapK : Submodule.map α (bassKer a) ≤ LinearMap.ker θ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker, hαapp w]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hw
  -- the key inclusion `ker θ ≤ J • ker θ`
  have hkey : LinearMap.ker θ ≤ Ring.jacobson R • LinearMap.ker θ := by
    intro y hy
    obtain ⟨x, rfl⟩ := hαsurj y
    have hxK : α x ∈ Submodule.map α (Ring.jacobson R • (⊤ : Submodule R (ℕ →₀ R))) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hαsurj]
      exact hθker hy
    obtain ⟨z, hz, hzy⟩ := hxK
    have hxmem : x ∈ bassKer a := by
      have := hαapp x
      rw [LinearMap.mem_ker.mp hy] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this.symm
    have hzK : z ∈ bassKer a := by
      have hdiff : x - z ∈ LinearMap.ker α := by
        simp only [LinearMap.mem_ker, map_sub, hzy, sub_self]
      simpa using (bassKer a).sub_mem hxmem (hkerα hdiff)
    have hzJK : z ∈ Ring.jacobson R • bassKer a :=
      mem_smul_bassKer a hzK fun k => apply_mem_of_mem_jacobson_smul_top hz k
    have hmap : α z ∈ Submodule.map α (Ring.jacobson R • bassKer a) :=
      Submodule.mem_map_of_mem hzJK
    rw [Submodule.map_smul''] at hmap
    rw [← hzy]
    exact Submodule.smul_mono le_rfl hmapK hmap
  -- T-nilpotence kills it
  have hbot : LinearMap.ker θ = ⊥ := by
    by_contra hne
    have hnt : Nontrivial ↥(LinearMap.ker θ) := Submodule.nontrivial_iff_ne_bot.mpr hne
    refine smul_top_ne_top_of_isLeftTNilpotent (M := ↥(LinearMap.ker θ)) h.2 ?_
    refine eq_top_iff.mpr fun w _ => ?_
    have hw : (LinearMap.ker θ).subtype w ∈ Submodule.map (LinearMap.ker θ).subtype
        (Ring.jacobson R • (⊤ : Submodule R ↥(LinearMap.ker θ))) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact hkey w.property
    obtain ⟨w', hw', hww⟩ := hw
    exact (Submodule.injective_subtype _ hww) ▸ hw'
  have hinj : Function.Injective θ := LinearMap.ker_eq_bot.mp hbot
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective θ ⟨hinj, hθ.surjective⟩)

/-- The truncated functional `ψ_N : eₖ ↦ aₖ aₖ₊₁ ⋯ a_N` kills the relation `v i` for `i ≤ N`. -/
theorem linearCombination_suffixProd_bassRel (a : ℕ → R) {N i : ℕ} (hi : i ≤ N) :
    Finsupp.linearCombination R (suffixProd a N) (bassRel a i) = 0 := by
  simp only [bassRel, map_sub, map_smul, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  rw [suffixProd_step a hi, sub_self]

/-- Every element of `K` is killed by `ψ_N` for all sufficiently large `N`. -/
theorem exists_bound_linearCombination_suffixProd_eq_zero (a : ℕ → R) {x : ℕ →₀ R}
    (hx : x ∈ bassKer a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Finsupp.linearCombination R (suffixProd a N) x = 0 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine ⟨c.support.sup id, fun N hN => ?_⟩
  rw [← hc, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hiN : i ≤ N := le_trans (Finset.le_sup (f := id) hi) hN
  rw [map_smul, linearCombination_suffixProd_bassRel a hiN, smul_zero]

/-- **Conditions (1) ⟹ (3) above, in the "products" form**: over a left perfect ring the
descending chain `a₀R ⊇ a₀a₁R ⊇ ⋯` is eventually stationary.

This is Lam, *FCNR*, (24.24)+(24.25), mirrored.  With `F ⧸ K` projective
(`projective_quotient_bassKer`) the presentation `F ↠ F ⧸ K` splits, say by `s`; put
`x = s(ē₀)`.  On one hand `ē₀ = (a₀⋯aₘ₋₁) ēₘ` in `F ⧸ K` for every `m`, so
`x = (a₀⋯aₘ₋₁) • s(ēₘ)`; on the other `x - e₀ ∈ K`, so the functional `ψ_N` of
`linearCombination_suffixProd_bassRel` sends `x` to `a₀a₁⋯a_N` for every large `N`.  Applying
`ψ_N` to `x = (a₀⋯a_{N+1}) • s(ē_{N+2})` exhibits `a₀⋯a_N ∈ (a₀⋯a_{N+1})R`. -/
theorem exists_initProd_mem_of_isLeftPerfectRing (h : IsLeftPerfectRing R) (a : ℕ → R) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ r : R, initProd a n = initProd a (n + 1) * r := by
  have := projective_quotient_bassKer h a
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (bassKer a).mkQ LinearMap.id
    (bassKer a).mkQ_surjective
  have hsapp : ∀ y, (bassKer a).mkQ (s y) = y := fun y => congrFun (congrArg DFunLike.coe hs) y
  set x : ℕ →₀ R := s ((bassKer a).mkQ (Finsupp.single 0 1)) with hxdef
  have hxe : x - Finsupp.single 0 1 ∈ bassKer a := by
    rw [← Submodule.Quotient.eq]
    exact hsapp _
  obtain ⟨N₀, hN₀⟩ := exists_bound_linearCombination_suffixProd_eq_zero a hxe
  -- `ē₀ = (a₀⋯aₘ₋₁) • ēₘ`
  have hchain : ∀ m : ℕ, (bassKer a).mkQ (Finsupp.single 0 1) =
      initProd a m • (bassKer a).mkQ (Finsupp.single m 1) := by
    intro m
    induction m with
    | zero => simp [initProd]
    | succ m ih =>
      have hrel : (bassKer a).mkQ (Finsupp.single m (1 : R)) =
          a m • (bassKer a).mkQ (Finsupp.single (m + 1) (1 : R)) := by
        have : (bassKer a).mkQ (bassRel a m) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (bassRel_mem_bassKer a m)
        rw [bassRel] at this
        simp only [map_sub, map_smul, sub_eq_zero] at this
        exact this
      rw [ih, hrel, smul_smul, ← initProd_succ]
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hNN₀ : N₀ ≤ N := by omega
  -- `ψ_N x = a₀ ⋯ a_N`
  have h1 : Finsupp.linearCombination R (suffixProd a N) x = initProd a (N + 1) := by
    have := hN₀ N hNN₀
    rw [map_sub, sub_eq_zero] at this
    rw [this, Finsupp.linearCombination_single, one_smul, suffixProd_zero]
  -- `x = (a₀ ⋯ a_{N+1}) • s(ē_{N+2})`
  have h2 : x = initProd a (N + 2) • s ((bassKer a).mkQ (Finsupp.single (N + 2) 1)) := by
    rw [hxdef, hchain (N + 2), map_smul]
  refine ⟨Finsupp.linearCombination R (suffixProd a N)
    (s ((bassKer a).mkQ (Finsupp.single (N + 2) 1))), ?_⟩
  rw [← h1, h2, map_smul, smul_eq_mul]

/-- **Conditions (1) ⟹ (3) above**: a left perfect ring satisfies the descending chain condition
on principal right ideals. -/
theorem IsLeftPerfectRing.isDCCPrincipalRight (h : IsLeftPerfectRing R) :
    IsDCCPrincipalRight R := by
  intro b hb
  choose r hr using hb
  let a : ℕ → R := fun i => Nat.rec (b 0) (fun j _ => r j) i
  have hab : ∀ n, initProd a (n + 1) = b n := by
    intro n
    induction n with
    | zero => simp [initProd, a]
    | succ n ih =>
      rw [initProd_succ, ih]
      exact (hr n).symm
  obtain ⟨N₀, hN₀⟩ := exists_initProd_mem_of_isLeftPerfectRing h a
  have hstep : ∀ k ≥ N₀, ∃ t : R, b k = b (k + 1) * t := by
    intro k hk
    obtain ⟨t, ht⟩ := hN₀ (k + 1) (by omega)
    exact ⟨t, by rw [← hab k, ← hab (k + 1), ht]⟩
  refine ⟨N₀, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, by rw [mul_one]⟩
  | succ m hm ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := hstep m hm
    exact ⟨t' * t, by rw [ht, ht', mul_assoc]⟩

/-- **A left perfect ring is strongly π-regular.** Apply the implication (1) ⟹ (6) of Bass's
Theorem P to the powers chain `xR ⊇ x²R ⊇ ⋯`. This supplies `PROP_000045` for `LOG_000104`. -/
theorem IsLeftPerfectRing.exists_pow_eq_pow_succ_mul (h : IsLeftPerfectRing R) (x : R) :
    ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y := by
  obtain ⟨n, hn⟩ := h.isDCCPrincipalRight (fun k => x ^ (k + 1))
    fun k => ⟨x, by rw [pow_succ]⟩
  obtain ⟨r, hr⟩ := hn (n + 1) (Nat.le_succ n)
  exact ⟨n + 1, r, Nat.succ_pos n, hr⟩

end DCCFromPerfect


section DCCSemisimple

variable {R : Type u} [Ring R]

/-- **DCC on principal right ideals ⟹ strongly π-regular.**  Apply the chain condition to
`xR ⊇ x²R ⊇ ⋯`, using condition (6) of Bass's Theorem P. -/
theorem IsDCCPrincipalRight.exists_pow_eq_pow_succ_mul (h : IsDCCPrincipalRight R) (x : R) :
    ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y := by
  obtain ⟨n, hn⟩ := h (fun k => x ^ (k + 1)) fun k => ⟨x, by rw [pow_succ]⟩
  obtain ⟨r, hr⟩ := hn (n + 1) (Nat.le_succ n)
  exact ⟨n + 1, r, Nat.succ_pos n, hr⟩

/-- **DCC on principal right ideals ⟹ orthogonally finite** (Lam, *FCNR*, (23.20),
the orthogonal-idempotent part of (2) ⟹ (4), mirrored).

For an orthogonal family `g₀, g₁, …` of idempotents put `fₙ = g₀ + ⋯ + gₙ₋₁`.  Then
`(1 - fₙ)(1 - fₙ₊₁) = 1 - fₙ₊₁`, so `(1-f₀)R ⊇ (1-f₁)R ⊇ ⋯` is a descending chain of principal
right ideals; and `gₙ (1 - fₙ) = gₙ` while `gₙ (1 - fₙ₊₁) = 0`, so the chain being stationary at
`n` forces `gₙ = 0`. -/
theorem IsDCCPrincipalRight.orthogonallyFinite (h : IsDCCPrincipalRight R) :
    OrthogonallyFinite R := by
  rintro ⟨g, hg, hne⟩
  classical
  set f : ℕ → R := fun n => ∑ i ∈ Finset.range n, g i with hf
  -- `gₙ * fₘ = gₙ` if `n < m`, and `= 0` if `m ≤ n`.
  have hmem : ∀ n m : ℕ, n < m → g n * f m = g n := fun n m hnm =>
    hg.mul_sum_of_mem (Finset.mem_range.mpr hnm)
  have hnotmem : ∀ n m : ℕ, m ≤ n → g n * f m = 0 := fun n m hnm =>
    hg.mul_sum_of_notMem (by simpa using Nat.not_lt.mpr hnm)
  have hstep : ∀ n : ℕ, (1 - f (n + 1)) = (1 - f n) * (1 - f (n + 1)) := by
    intro n
    have hfn : f n * f (n + 1) = f n := by
      rw [hf]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact hmem i (n + 1) (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    rw [sub_mul, one_mul, mul_sub, mul_one, hfn]
    abel
  obtain ⟨n, hn⟩ := h (fun k => 1 - f k) fun k => ⟨1 - f (k + 1), hstep k⟩
  obtain ⟨r, hr⟩ := hn (n + 1) (Nat.le_succ n)
  refine hne n ?_
  have h1 : g n * (1 - f n) = g n := by rw [mul_sub, mul_one, hnotmem n n le_rfl, sub_zero]
  have h2 : g n * (1 - f (n + 1)) = 0 := by
    rw [mul_sub, mul_one, hmem n (n + 1) (Nat.lt_succ_self n), sub_self]
  calc g n = g n * (1 - f n) := h1.symm
    _ = g n * (1 - f (n + 1)) * r := by rw [hr, mul_assoc]
    _ = 0 := by rw [h2, zero_mul]

/-- **Condition (3) above ⟹ the semisimplicity half of (1)**: DCC on principal right ideals
makes `R ⧸ J(R)` semisimple.

This was the one arrow of Theorem P missing from this file.  Rather than Lam's route through
(4), it is obtained from the two consequences of the chain condition proved just above —
strong π-regularity and orthogonal finiteness — via Tuganbaev's Proposition 23.4(5)
(`isSemisimpleRing_quotient_jacobson_of_isPiRegular` in `DartLean/Slop/Regular/PiRegular.lean`). -/
theorem IsDCCPrincipalRight.isSemisimpleRing_quotient_jacobson (h : IsDCCPrincipalRight R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  isSemisimpleRing_quotient_jacobson_of_isPiRegular
    (isPiRegular_of_exists_pow_eq_pow_succ_mul h.exists_pow_eq_pow_succ_mul)
    h.orthogonallyFinite

/-- **Conditions (3) ⟹ (1) above**: a ring with DCC on principal right ideals is left perfect.
With `IsLeftPerfectRing.isDCCPrincipalRight` this closes the loop (1) ↔ (3) ↔ (4). -/
theorem IsDCCPrincipalRight.isLeftPerfectRing (h : IsDCCPrincipalRight R) :
    IsLeftPerfectRing R :=
  ⟨h.isSemisimpleRing_quotient_jacobson, isLeftTNilpotent_jacobson_of_isDCCPrincipalRight h⟩

/-- DCC on principal right ideals plus a *nilpotent* (not merely T-nilpotent) radical is exactly
semiprimarity. -/
theorem IsDCCPrincipalRight.isSemiprimaryRing (h : IsDCCPrincipalRight R)
    (hnil : IsNilpotent (Ring.jacobson R)) : IsSemiprimaryRing R :=
  ⟨h.isSemisimpleRing_quotient_jacobson, hnil⟩

end DCCSemisimple

end DartLean
