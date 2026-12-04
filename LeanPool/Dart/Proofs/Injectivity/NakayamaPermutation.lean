/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.InjectiveHull
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent
public import Mathlib.Algebra.DirectSum.Idempotents
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-! # The Nakayama permutation: a semiprimary left self-injective ring is left Kasch

The main theorem here is `exists_ne_zero_forall_mul_eq_zero_of_injective`: in a **semiprimary**,
left self-injective ring every maximal left ideal `m` has a nonzero right annihilator (the **left
Kasch** condition, equivalently: every simple left module embeds into `_R R`).  This is the one
genuinely non-formal ingredient of the left-right symmetry of quasi-Frobenius rings
(`DartLean/Slop/RingProperties/P19/Def.lean`); Lam, *Lectures on Modules and Rings*, §15,
Nicholson–Yousif, *Quasi-Frobenius Rings*, §1.5.  It is *false* for general left Artinian rings —
for upper triangular `2 × 2` matrices over a field the "wrong" simple module does not embed — so
self-injectivity has to enter, and it enters through injective hulls.

A left Artinian ring is semiprimary, so this covers the classical statement; the point of asking
only for semiprimarity is `DartLean/Slop/Injectivity/FaithMixed.lean` (`T78`, the opposite-ring
form of Lam's Theorem 15.1, condition (2)),
    where a *right*
Noetherian left self-injective ring is shown semiprimary long before either chain condition on
the left is available.

## The argument

Write `J = Ring.jacobson R`, so `J` is nilpotent and `R ⧸ J` is semisimple.

1. **The principal indecomposable decomposition.**  A semisimple ring is a finite direct sum of
   simple left ideals `S ē`, which gives a complete family of orthogonal idempotents
   (`exists_completeOrthogonalIdempotents_isSimpleModule`, via
   `DirectSum.completeOrthogonalIdempotents_idempotent`); lifting it along the nilpotent `J`
   (`CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker`) produces
   `1 = ∑ e i` in `R` with each **top** `R ⧸ topKernel R (e i)` simple
   (`exists_completeOrthogonalIdempotents_isMaximal_topKernel`), where
   `topKernel R e = {x | x e ∈ J}` is the kernel of `R → Re/Je`.  A simple top forces the
   idempotent to be primitive (`isPrimitiveIdempotent_of_isMaximal_topKernel`), so each `R (e i)`
   is an indecomposable module (TauCeti's `IsPrimitiveIdempotent.isIndecomposableModule`).
2. **Simple essential socles.**  `R (e i)` is a direct summand of `_R R` (`R = Re ⊕ R(1-e)`,
   `DartLean.isCompl_span_singleton_idempotent`), hence injective; indecomposable + injective ⟹
     uniform
   (`DartLean.isUniformModule_of_isIndecomposableModule`), and a nonzero module over a semiprimary
   ring contains a simple submodule (`exists_isSimpleModule_le_of_isSemiprimaryRing`), which
   uniformity makes essential
   (`exists_isSimpleModule_isEssentialIn`).  So `R (e i)` is an injective hull of a simple module
   `S i ≤ R`.
3. **Every simple module is a top** (`exists_linearEquiv_quotient_topKernel`): `J` annihilates a
   simple module `M`, and some `e i` does not, so `x ↦ x • (e i • s)` is a surjection
   `R ⧸ topKernel R (e i) → M` between simple modules.
4. **Counting.**  Let `φ i` be an index with `S i ≅ R ⧸ topKernel R (e (φ i))` (step 3 applied to
   the simple module `S i`).  If the tops of `φ i` and `φ j` agree then `S i ≅ S j`, so
   `R (e i)` and `R (e j)` are injective hulls of isomorphic modules, hence isomorphic
   (Eckmann–Schopf, `DartLean.IsInjectiveHull.linearEquiv`), hence have isomorphic tops.  So `φ`
   is injective on isomorphism classes of tops, and the index set is finite, so it is surjective
   (`exists_rel_of_finite`): **every** simple module — every top — is isomorphic to some socle
   `S i ≤ R`, which is the Kasch condition.  Steps 1–4 up to the counting are packaged as
   `exists_nakayama_data`.

## Relation to the rest of the `Slop/` layer

The injective-hull input (existence inside an injective module, Eckmann–Schopf uniqueness,
indecomposable injective ⟹ uniform) is `DartLean/Slop/Injectivity/InjectiveHull.lean`; the
    essentiality
vocabulary is `DartLean/Slop/Injectivity/Essential.lean`; the idempotent/indecomposable dictionary
    is
TauCeti's `RingTheory/Semisimple/PrimitiveIdempotent.lean`.  Semiperfect rings and
projective covers are not needed: the top side is handled by lifting idempotents out of
`R ⧸ J` rather than by projective covers, which is what keeps the counting argument (step 4)
one-directional.
-/

@[expose] public section

namespace DartLean

universe u



section Counting

/-- **A finite injective self-map is surjective, up to an equivalence relation.**

If `φ : ι → ι` on a finite type only identifies `r`-classes that were already equal
(`r (φ i) (φ j) → r i j`), then every `r`-class is hit by `φ`.

The proof is a counting argument on the quotient `Q = ι/r`: the hypothesis says that a class of
`ι` is determined by the class of its image, so the partial map `⟦φ i⟧ ↦ ⟦i⟧` is well defined on
the image of `ψ : i ↦ ⟦φ i⟧` and is surjective onto `Q` (because `i ↦ ⟦i⟧` is); hence
`|Q| ≤ |range ψ| ≤ |Q|` and `ψ` is surjective. -/
theorem exists_rel_of_finite {ι : Type*} [Finite ι] {r : ι → ι → Prop} (hr : Equivalence r)
    (φ : ι → ι) (h : ∀ i j, r (φ i) (φ j) → r i j) (k : ι) : ∃ i, r (φ i) k := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Setoid ι := ⟨r, hr⟩
  let _ : Fintype (Quotient s) := Fintype.ofFinite _
  set ψ : ι → Quotient s := fun i => ⟦φ i⟧ with hψ
  have hkey : ∀ i j : ι, ψ i = ψ j → (⟦i⟧ : Quotient s) = ⟦j⟧ := fun i j hij =>
    Quotient.sound (h i j (Quotient.exact hij))
  set F : Quotient s → Quotient s := fun q => if hq : ∃ i, ψ i = q then ⟦hq.choose⟧ else q with hF
  have hFψ : ∀ i, F (ψ i) = ⟦i⟧ := by
    intro i
    have hq : ∃ j, ψ j = ψ i := ⟨i, rfl⟩
    rw [hF]
    simp only [hq, ↓reduceDIte]
    exact hkey _ _ hq.choose_spec
  set T : Finset (Quotient s) := Finset.image ψ Finset.univ with hT
  have himg : T.image F = Finset.univ := by
    refine Finset.eq_univ_of_forall fun q => ?_
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact Finset.mem_image.mpr
      ⟨ψ i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hFψ i⟩
  have hcard : (Finset.univ : Finset (Quotient s)).card ≤ T.card := by
    rw [← himg]; exact Finset.card_image_le
  have hTuniv : T = Finset.univ :=
    Finset.eq_univ_of_card T (le_antisymm (Finset.card_le_univ T) hcard)
  have hmem : (⟦k⟧ : Quotient s) ∈ T := hTuniv ▸ Finset.mem_univ _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, Quotient.exact hi⟩

end Counting

section Idempotents

variable {R : Type u} [Ring R]

/-- **A semisimple ring is a finite direct sum of simple left ideals `Se`.**  Concretely: it
carries a complete family of orthogonal idempotents `e i` with each `S (e i)` a simple module.

Mathlib's `IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top` decomposes `S` into an
independent family of simple left ideals; that family is finite (`WellFoundedGT`), so it is an
internal direct sum, and `DirectSum.completeOrthogonalIdempotents_idempotent` reads off the
idempotents. -/
theorem exists_completeOrthogonalIdempotents_isSimpleModule (S : Type u) [Ring S]
    [IsSemisimpleRing S] [IsNoetherianRing S] :
    ∃ (n : ℕ) (e : Fin n → S), CompleteOrthogonalIdempotents e ∧
      ∀ i, IsSimpleModule S ↥(Ideal.span {e i} : Ideal S) := by
  classical
  obtain ⟨s, hind, hsup, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top S S
  have hfin : s.Finite := WellFoundedGT.finite_of_sSupIndep hind
  let _ : Fintype ↥s := hfin.fintype
  set V : ↥s → Ideal S := fun x => (x : Ideal S) with hV
  have hVind : iSupIndep V := (sSupIndep_iff s).mp hind
  have hVsup : iSup V = ⊤ := by rw [← hsup, sSup_eq_iSup']
  let _ : DirectSum.Decomposition V :=
    DirectSum.IsInternal.chooseDecomposition V
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hVind hVsup)
  have hmem : ∀ i, DirectSum.idempotent V i ∈ V i := fun i =>
    (DirectSum.decompose V (1 : S) i).property
  have hspan : ∀ i, (Ideal.span {DirectSum.idempotent V i} : Ideal S) = V i := by
    intro i
    refine le_antisymm (Ideal.span_le.mpr ?_) fun x hx => ?_
    · rintro y hy
      rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hmem i
    · rw [TauCeti.mem_span_singleton_iff_mul_eq_self (DirectSum.isIdempotentElem_idempotent V i)]
      have h1 := DirectSum.decompose_eq_mul_idempotent V x i
      have h2 : (DirectSum.decompose V x i : S) = x := by
        have : DirectSum.decompose V ((⟨x, hx⟩ : V i) : S) =
            DirectSum.of (fun i => ↥(V i)) i ⟨x, hx⟩ := DirectSum.decompose_coe V _
        rw [this, DirectSum.of_eq_same]
      rw [← h1, h2]
  set ε : Fin (Fintype.card ↥s) ≃ ↥s := (Fintype.equivFin ↥s).symm with hε
  refine ⟨Fintype.card ↥s, fun i => DirectSum.idempotent V (ε i), ?_, fun i => ?_⟩
  · exact (CompleteOrthogonalIdempotents.equiv ε).mpr
      (DirectSum.completeOrthogonalIdempotents_idempotent V)
  · rw [hspan]
    exact hsimple _ (ε i).property

end Idempotents

section Semiprimary

variable {R : Type u} [Ring R]

/-- The kernel of `R → Re/Je`, i.e. the left ideal `{x | x * e ∈ J}`.  For a primitive idempotent
`e` of a semiprimary ring this is a maximal left ideal, and `R ⧸ topKernel R e` is the *top*
`Re/Je` of the principal indecomposable `Re`. -/
def topKernel (R : Type u) [Ring R] (e : R) : Ideal R :=
  Submodule.comap (LinearMap.toSpanSingleton R R e) (Ring.jacobson R)

theorem mem_topKernel {e x : R} : x ∈ topKernel R e ↔ x * e ∈ Ring.jacobson R := by
  simp [topKernel, LinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- If the principal left ideal `Sa` is a simple module then `{x | x * a = 0}` is a maximal left
ideal: `S ⧸ ker` is isomorphic to `Sa` by the first isomorphism theorem. -/
theorem isMaximal_ker_toSpanSingleton {S : Type u} [Ring S] {a : S}
    (h : IsSimpleModule S ↥(Ideal.span {a} : Ideal S)) :
    Ideal.IsMaximal (LinearMap.ker (LinearMap.toSpanSingleton S S a)) := by
  have hr : LinearMap.range (LinearMap.toSpanSingleton S S a) = Ideal.span {a} :=
    LinearMap.range_toSpanSingleton a
  have hsimple : IsSimpleModule S ↥(LinearMap.range (LinearMap.toSpanSingleton S S a)) := hr ▸ h
  rw [Ideal.isMaximal_def, ← isSimpleModule_iff_isCoatom]
  exact IsSimpleModule.congr (LinearMap.quotKerEquivRange _)

/-- **The top of `Re` is simple** — as a maximality statement: if the image `ē` of `e` generates a
simple left ideal of `R ⧸ J`, then `topKernel R e` is a maximal left ideal of `R`. -/
theorem isMaximal_topKernel {e : R}
    (h : IsSimpleModule (R ⧸ Ring.jacobson R)
      ↥(Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) e} : Ideal (R ⧸ Ring.jacobson R))) :
    (topKernel R e).IsMaximal := by
  have hmax := isMaximal_ker_toSpanSingleton h
  have heq : topKernel R e = Ideal.comap (Ideal.Quotient.mk (Ring.jacobson R))
      (LinearMap.ker (LinearMap.toSpanSingleton (R ⧸ Ring.jacobson R) _
        (Ideal.Quotient.mk (Ring.jacobson R) e))) := by
    ext x
    rw [mem_topKernel, Ideal.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  rw [heq]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

/-- **The principal indecomposable decomposition of a semiprimary ring.**  There is a complete
family of orthogonal idempotents `e i` such that each `topKernel R (e i)` is a maximal left ideal,
i.e. each `R (e i)` has a simple top.

The family is produced in the semisimple ring `R ⧸ J`
(`exists_completeOrthogonalIdempotents_isSimpleModule`) and lifted along the nilpotent ideal `J`
(`CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker`). -/
theorem exists_completeOrthogonalIdempotents_isMaximal_topKernel (R : Type u) [Ring R]
    [IsSemiprimaryRing R] :
    ∃ (n : ℕ) (e : Fin n → R), CompleteOrthogonalIdempotents e ∧
      ∀ i, (topKernel R (e i)).IsMaximal := by
  -- `R ⧸ J(R)` is semisimple, hence Noetherian; no hypothesis on `R` itself is needed.
  have hnoeth : IsNoetherianRing (R ⧸ Ring.jacobson R) := inferInstance
  obtain ⟨n, ē, hcomplete, hsimple⟩ :=
    exists_completeOrthogonalIdempotents_isSimpleModule (R ⧸ Ring.jacobson R)
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  have hnil : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x := by
    intro x hx
    refine ⟨k, ?_⟩
    have hxk : x ^ k ∈ (Ring.jacobson R) ^ k :=
      Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hx) k
    rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at hxk
  obtain ⟨e, he, hmap⟩ :=
    CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker (Ideal.Quotient.mk (Ring.jacobson R))
      hnil hcomplete fun i => RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective (ē i))
  refine ⟨n, e, he, fun i => isMaximal_topKernel ?_⟩
  rw [show Ideal.Quotient.mk (Ring.jacobson R) (e i) = ē i from congrFun hmap i]
  exact hsimple i

/-- **A simple top forces primitivity**: if `topKernel R e` is a maximal left ideal then the
idempotent `e` is primitive, so `Re` is an indecomposable module.

If `e = f + g` with `f, g` orthogonal idempotents and `f ∉ topKernel R e`, then
`topKernel R e ⊔ Rf = ⊤`, so `1 = y + z f` with `y e ∈ J`; multiplying by `g = e g` on the right
kills `z f g = 0` and leaves `g = y e g ∈ J`, whence `g = 0`.  Otherwise `f ∈ J` and `f = 0`. -/
theorem isPrimitiveIdempotent_of_isMaximal_topKernel {e : R}
    (he : IsIdempotentElem e) (hm : (topKernel R e).IsMaximal) : TauCeti.IsPrimitiveIdempotent e
      := by
  refine ⟨he, ?_, ?_⟩
  · rintro rfl
    refine hm.ne_top (Ideal.eq_top_iff_one _ |>.mpr ?_)
    rw [mem_topKernel, mul_zero]
    exact Submodule.zero_mem _
  · intro f g hf hg hfg hgf hsum
    by_cases hfmem : f ∈ topKernel R e
    · left
      refine eq_zero_of_isIdempotentElem_of_mem_jacobson hf ?_
      have hfe : f * e = f := by rw [← hsum, mul_add, hf.eq, hfg, add_zero]
      rwa [mem_topKernel, hfe] at hfmem
    · right
      have htop : topKernel R e ⊔ Ideal.span {f} = ⊤ := by
        by_contra hne
        exact hfmem (hm.eq_of_le hne le_sup_left ▸
          Submodule.mem_sup_right (Ideal.subset_span rfl))
      obtain ⟨y, hy, z, hz, h1⟩ :=
        Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : (1 : R) ∈ ⊤))
      have hzf : z * f = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp hz
      have heg : e * g = g := by rw [← hsum, add_mul, hfg, hg.eq, zero_add]
      have hg1 : g = y * g := by
        have h2 := congrArg (fun t : R => t * g) h1
        simp only [one_mul, add_mul] at h2
        rw [← hzf, mul_assoc, hfg, mul_zero, add_zero] at h2
        exact h2.symm
      refine eq_zero_of_isIdempotentElem_of_mem_jacobson hg ?_
      have hye : y * e ∈ Ring.jacobson R := mem_topKernel.mp hy
      have h3 : y * g = y * e * g := by rw [mul_assoc, heg]
      rw [hg1, h3]
      exact Ideal.mul_mem_right _ _ hye

end Semiprimary

section Tops

variable {R : Type u} [Ring R]

/-- **Every simple module is the top of some principal indecomposable.**  Given a complete family
of orthogonal idempotents whose tops are simple, a simple module `M` is isomorphic to
`R ⧸ topKernel R (e i)` for some `i`.

Pick `0 ≠ s ∈ M`; from `1 = ∑ e i` some `e i • s ≠ 0`, and `x ↦ x • (e i • s)` is a surjection
`R → M` whose kernel contains the maximal left ideal `topKernel R (e i)` (because `J` annihilates
`M`), hence equals it. -/
theorem exists_linearEquiv_quotient_topKernel {n : ℕ} {e : Fin n → R}
    (he : CompleteOrthogonalIdempotents e) (hmax : ∀ i, (topKernel R (e i)).IsMaximal)
    (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ∃ i, Nonempty ((R ⧸ topKernel R (e i)) ≃ₗ[R] M) := by
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  obtain ⟨s, hs⟩ := exists_ne (0 : M)
  have hex : ∃ i, e i • s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : s = 0 := by
      have h1 : (∑ i, e i) • s = s := by rw [he.complete, one_smul]
      rw [Finset.sum_smul] at h1
      simp only [hcon, Finset.sum_const_zero] at h1
      exact h1.symm
    exact hs this
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ⟨?_⟩⟩
  set g := LinearMap.toSpanSingleton R M (e i • s) with hg
  have hgsurj : Function.Surjective g := IsSimpleModule.toSpanSingleton_surjective R hi
  have hle : topKernel R (e i) ≤ LinearMap.ker g := by
    intro x hx
    have hxJ : x * e i ∈ Ring.jacobson R := mem_topKernel.mp hx
    have := Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator (R := R) (M := M) hxJ) s
    rw [LinearMap.mem_ker, hg, LinearMap.toSpanSingleton_apply, smul_smul]
    exact this
  have hne : LinearMap.ker g ≠ ⊤ := by
    intro hcon
    have h1 : (1 : R) ∈ LinearMap.ker g := hcon ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hg, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hi h1
  have hker : LinearMap.ker g = topKernel R (e i) := ((hmax i).eq_of_le hne hle).symm
  exact hker ▸ LinearMap.quotKerEquivOfSurjective g hgsurj

/-- The top `Re/Je` of the principal left ideal `Re`, realized as the quotient of `R` by
`topKernel R e`. -/
theorem nonempty_quotTopKernel_equiv {e : R} (he : IsIdempotentElem e) :
    Nonempty ((R ⧸ topKernel R e) ≃ₗ[R]
      (↥(Ideal.span {e} : Ideal R) ⧸
        (Ring.jacobson R • (⊤ : Submodule R ↥(Ideal.span {e} : Ideal R))))) := by
  have hmem : ∀ x : R, x * e ∈ (Ideal.span {e} : Ideal R) := fun x =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, he.eq])
  set ρ : R →ₗ[R] ↥(Ideal.span {e} : Ideal R) :=
    LinearMap.codRestrict _ (LinearMap.toSpanSingleton R R e)
      (fun x => by simpa [LinearMap.toSpanSingleton_apply, smul_eq_mul] using hmem x) with hρ
  have hρapp : ∀ x : R, (ρ x : R) = x * e := by
    intro x
    simp [hρ, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  set N : Submodule R ↥(Ideal.span {e} : Ideal R) :=
    Ring.jacobson R • (⊤ : Submodule R ↥(Ideal.span {e} : Ideal R)) with hN
  set ψ : R →ₗ[R] (↥(Ideal.span {e} : Ideal R) ⧸ N) := N.mkQ ∘ₗ ρ with hψ
  have hρsurj : Function.Surjective ρ := by
    intro y
    refine ⟨(y : R), Subtype.ext ?_⟩
    rw [hρapp]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp y.property
  have hsurj : Function.Surjective ψ := (Submodule.mkQ_surjective N).comp hρsurj
  have hker : LinearMap.ker ψ = topKernel R e := by
    ext x
    rw [LinearMap.mem_ker, hψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hN, Submodule.mem_smul_top_iff, hρapp, mem_topKernel]
    constructor
    · intro hx
      exact Submodule.smul_le.mpr
        (fun r hr y hy => Ideal.mul_mem_right _ _ hr) hx
    · intro hx
      have h2 : (x * e) * e ∈ Ring.jacobson R * (Ideal.span {e} : Ideal R) :=
        Ideal.mul_mem_mul hx (Ideal.subset_span rfl)
      rw [mul_assoc, he.eq] at h2
      rwa [Ideal.smul_eq_mul]
  exact ⟨hker ▸ LinearMap.quotKerEquivOfSurjective ψ hsurj⟩

/-- The top is a functor: isomorphic principal left ideals have isomorphic tops. -/
theorem nonempty_quotSmulTop_equiv_of_linearEquiv {L L' : Ideal R} (f : ↥L ≃ₗ[R] ↥L') :
    Nonempty ((↥L ⧸ (Ring.jacobson R • (⊤ : Submodule R ↥L))) ≃ₗ[R]
      (↥L' ⧸ (Ring.jacobson R • (⊤ : Submodule R ↥L')))) := by
  refine ⟨Submodule.Quotient.equiv _ _ f ?_⟩
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

end Tops

section Socle

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- In a uniform module `↥L`, every nonzero submodule of `M` contained in `L` is essential in `L`.
(Translation of `IsUniformModule R ↥L` into the language of submodules of the ambient `M`.) -/
theorem isEssentialIn_of_isUniformModule {L : Submodule R M} (h : IsUniformModule R ↥L)
    {N : Submodule R M} (hNL : N ≤ L) (hN : N ≠ ⊥) : IsEssentialIn N L := by
  have hcomap : ∀ {X : Submodule R M}, X ≤ L → X ≠ ⊥ → X.comap L.subtype ≠ ⊥ := by
    intro X hXL hX hcon
    refine hX (Submodule.eq_bot_iff _ |>.mpr fun x hx => ?_)
    have : (⟨x, hXL hx⟩ : ↥L) ∈ X.comap L.subtype := hx
    rw [hcon, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  refine ⟨hNL, fun K hKL hK hcon => ?_⟩
  refine h.2 _ (hcomap hNL hN) _ (hcomap hKL hK) ?_
  rw [← Submodule.comap_inf, hcon, Submodule.comap_bot, Submodule.ker_subtype]

/-- An Artinian module has a simple submodule inside every nonzero submodule. -/
theorem exists_isSimpleModule_le [IsArtinian R M] {L : Submodule R M} (hL : L ≠ ⊥) :
    ∃ S : Submodule R M, S ≤ L ∧ IsSimpleModule R ↥S ∧ S ≠ ⊥ := by
  obtain ⟨S, hSatom, hSL⟩ := (eq_bot_or_exists_atom_le L).resolve_left hL
  exact ⟨S, hSL, isSimpleModule_iff_isAtom.mpr hSatom, hSatom.1⟩

/-- **A nonzero module over a semiprimary ring contains a simple submodule.**

This is the chain-condition-free replacement for `exists_isSimpleModule_le`, and it is all the
Nakayama permutation below actually needs: a semiprimary ring is *semi-Artinian* on both sides
even when it is Artinian on neither.

Pick `0 ≠ x ∈ L` and let `n` be least with `Jⁿ ∙ (R x) = 0` — such an `n` exists because `J` is
nilpotent, and `n ≠ 0` because `J⁰ ∙ (R x) = R x ∋ x`.  Then `N = Jⁿ⁻¹ ∙ (R x)` is a nonzero
submodule of `L` killed by `J`, i.e. a module over the semisimple ring `R ⧸ J`; hence `N` is a
semisimple `R`-module and contains a simple submodule. -/
theorem exists_isSimpleModule_le_of_isSemiprimaryRing [IsSemiprimaryRing R] {L : Submodule R M}
    (hL : L ≠ ⊥) : ∃ S : Submodule R M, S ≤ L ∧ IsSimpleModule R ↥S ∧ S ≠ ⊥ := by
  classical
  obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL
  set C : Submodule R M := Submodule.span R {x} with hCdef
  have hxC : x ∈ C := Submodule.mem_span_singleton_self x
  have hC0 : C ≠ ⊥ := fun h => hx0 (by simpa [h] using (h ▸ hxC : x ∈ (⊥ : Submodule R M)))
  have hCL : C ≤ L := by rw [hCdef, Submodule.span_le, Set.singleton_subset_iff]; exact hxL
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  have hex : ∃ n, ((Ring.jacobson R) ^ n) • C = ⊥ := ⟨k, by rw [hk]; simp⟩
  have hn : ((Ring.jacobson R) ^ Nat.find hex) • C = ⊥ := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hn
    exact hC0 hn
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  set N : Submodule R M := ((Ring.jacobson R) ^ m) • C with hNdef
  have hN0 : N ≠ ⊥ := Nat.find_min hex (by omega)
  have hNL : N ≤ L := le_trans Submodule.smul_le_right hCL
  have hJN : (Ring.jacobson R) • N = ⊥ := by
    rw [hNdef, ← Submodule.mul_smul, ← Ideal.IsTwoSided.pow_succ, ← hm]
    exact hn
  -- `N` is killed by `J`, hence a module over the semisimple ring `R ⧸ J`, hence semisimple.
  have htor : Module.IsTorsionBySet R ↥N ((Ring.jacobson R : Ideal R) : Set R) := by
    intro y a
    have hmem : (a : R) • (y : M) ∈ (Ring.jacobson R) • N :=
      Submodule.smul_mem_smul a.property y.property
    rw [hJN, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  let _ := htor.module
  have _hss : IsSemisimpleModule R ↥N :=
    (htor.semilinearMap.isSemisimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance
  have _hnt : Nontrivial ↥N := Submodule.nontrivial_iff_ne_bot.mpr hN0
  obtain ⟨S₀, hS₀⟩ := IsSemisimpleModule.exists_simple_submodule R ↥N
  have hS₀0 : S₀ ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R _)
  refine ⟨S₀.map N.subtype, le_trans (Submodule.map_subtype_le N S₀) hNL, ?_, ?_⟩
  · exact IsSimpleModule.congr (Submodule.equivMapOfInjective N.subtype N.injective_subtype S₀).symm
  · intro hcon
    refine hS₀0 (Submodule.eq_bot_iff _ |>.mpr fun z hz => ?_)
    have hmem : ((z : ↥N) : M) ∈ S₀.map N.subtype := ⟨z, hz, rfl⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem

/-- **Isomorphic socles force isomorphic hulls.**  If `S ≤ₑ L` and `S' ≤ₑ L'` with `L`, `L'`
injective, then `L` and `L'` are injective hulls of `S` and `S'`, so an isomorphism `S ≅ S'`
propagates to `L ≅ L'` by Eckmann–Schopf uniqueness. -/
theorem nonempty_linearEquiv_of_linearEquiv_of_isEssentialIn {L L' S S' : Submodule R M}
    (hS : IsEssentialIn S L) (hS' : IsEssentialIn S' L') (hL : Module.Injective R ↥L)
    (hL' : Module.Injective R ↥L') (σ : ↥S ≃ₗ[R] ↥S') : Nonempty (↥L ≃ₗ[R] ↥L') := by
  have h1 : IsInjectiveHull (Submodule.inclusion hS.le) := isInjectiveHull_inclusion hS hL
  have h2 : IsInjectiveHull (Submodule.inclusion hS'.le) := isInjectiveHull_inclusion hS' hL'
  obtain ⟨f, -⟩ := IsInjectiveHull.linearEquiv h1 (h2.comp_linearEquiv σ)
  exact ⟨f⟩

end Socle

section Kasch

variable {R : Type u} [Ring R] [IsSemiprimaryRing R]

/-- **Each principal indecomposable has a simple essential socle.**  For a primitive idempotent
`e` of a semiprimary, left self-injective ring, `Re` is an injective (direct summand of `R`)
indecomposable module, hence uniform, and — the ring being semiprimary — it contains a simple
submodule, which uniformity makes essential in `Re`.  So `Re` is an injective hull of a simple
module.

Only *semiprimarity* is needed, not left Artinian-ness: that is what lets this feed the mixed
right-Noetherian/left-self-injective setting of `T78`
    (`DartLean/Slop/Injectivity/FaithMixed.lean`), where
left Artinian-ness is the conclusion rather than a hypothesis. -/
theorem exists_isSimpleModule_isEssentialIn (inj : Module.Injective R R) {e : R}
    (hprim : TauCeti.IsPrimitiveIdempotent e) :
    ∃ S : Ideal R, IsSimpleModule R ↥S ∧ IsEssentialIn S (Ideal.span {e}) := by
  have hinj : Module.Injective R ↥(Ideal.span {e} : Ideal R) :=
    injective_of_isCompl inj (DartLean.isCompl_span_singleton_idempotent hprim.isIdempotentElem)
  have huni : IsUniformModule R ↥(Ideal.span {e} : Ideal R) :=
    isUniformModule_of_isIndecomposableModule hinj hprim.isIndecomposableModule
  have hmem : e ∈ (Ideal.span {e} : Ideal R) := Ideal.subset_span rfl
  have hne : (Ideal.span {e} : Ideal R) ≠ ⊥ := fun hcon =>
    hprim.ne_zero (Ideal.mem_bot.mp (hcon ▸ hmem))
  obtain ⟨S, hSL, hSsimple, hS0⟩ := exists_isSimpleModule_le_of_isSemiprimaryRing hne
  exact ⟨S, hSsimple, isEssentialIn_of_isUniformModule huni hSL hS0⟩

/-- **The Nakayama data of a semiprimary, left self-injective ring.**  A complete family of
orthogonal idempotents `e i` with simple tops `R ⧸ topKernel R (e i)`, simple essential socles
`S i ≤ R (e i)`, and a map `ν` with `top (e (ν i)) ≅ S i` that is injective on isomorphism classes
of tops (`r i j` = "the tops of `e i` and `e j` are isomorphic"). -/
theorem exists_nakayama_data (inj : Module.Injective R R) :
    ∃ (n : ℕ) (e : Fin n → R) (S : Fin n → Ideal R) (ν : Fin n → Fin n),
      CompleteOrthogonalIdempotents e ∧ (∀ i, (topKernel R (e i)).IsMaximal) ∧
      (∀ i, IsSimpleModule R ↥(S i) ∧ IsEssentialIn (S i) (Ideal.span {e i})) ∧
      (∀ i, Nonempty ((R ⧸ topKernel R (e (ν i))) ≃ₗ[R] ↥(S i))) ∧
      ∀ i j, Nonempty ((R ⧸ topKernel R (e (ν i))) ≃ₗ[R] (R ⧸ topKernel R (e (ν j)))) →
        Nonempty ((R ⧸ topKernel R (e i)) ≃ₗ[R] (R ⧸ topKernel R (e j))) := by
  classical
  obtain ⟨n, e, hcomp, hmaxi⟩ := exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  have hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i) := fun i =>
    isPrimitiveIdempotent_of_isMaximal_topKernel (hcomp.idem i) (hmaxi i)
  have hLinj : ∀ i, Module.Injective R ↥(Ideal.span {e i} : Ideal R) := fun i =>
    injective_of_isCompl inj (DartLean.isCompl_span_singleton_idempotent (hcomp.idem i))
  choose S hSsimple hSess using fun i => exists_isSimpleModule_isEssentialIn inj (hprim i)
  have hφex : ∀ i, ∃ k, Nonempty ((R ⧸ topKernel R (e k)) ≃ₗ[R] ↥(S i)) := by
    intro i
    have := hSsimple i
    exact exists_linearEquiv_quotient_topKernel hcomp hmaxi ↥(S i)
  choose φ hφ using hφex
  have htop : ∀ i j,
      Nonempty (↥(Ideal.span {e i} : Ideal R) ≃ₗ[R] ↥(Ideal.span {e j} : Ideal R)) →
        Nonempty ((R ⧸ topKernel R (e i)) ≃ₗ[R] (R ⧸ topKernel R (e j))) := by
    rintro i j ⟨f⟩
    obtain ⟨u⟩ := nonempty_quotTopKernel_equiv (hcomp.idem i)
    obtain ⟨v⟩ := nonempty_quotTopKernel_equiv (hcomp.idem j)
    obtain ⟨w⟩ := nonempty_quotSmulTop_equiv_of_linearEquiv f
    exact ⟨u.trans (w.trans v.symm)⟩
  refine ⟨n, e, S, φ, hcomp, hmaxi, fun i => ⟨hSsimple i, hSess i⟩, hφ, ?_⟩
  rintro i j ⟨f⟩
  obtain ⟨fi⟩ := hφ i
  obtain ⟨fj⟩ := hφ j
  exact htop i j (nonempty_linearEquiv_of_linearEquiv_of_isEssentialIn (hSess i) (hSess j)
    (hLinj i) (hLinj j) (fi.symm.trans (f.trans fj)))

/-- **The left Kasch condition for a semiprimary, left self-injective ring**: every maximal left
ideal `m` has a nonzero right annihilator, i.e. every simple left module embeds into `_R R`.
(A left Artinian ring is semiprimary, so this covers the classical statement; the extra generality
is what `T78` needs, where semiprimarity is available before either chain condition on the left.)

This is the **Nakayama permutation** argument.  Write `1 = ∑ e i` with the `e i` orthogonal
idempotents lifted from a decomposition of the semisimple ring `R ⧸ J` into simple left ideals
(`exists_completeOrthogonalIdempotents_isMaximal_topKernel`), so that each `R (e i)` has a simple
top `R ⧸ topKernel R (e i)` and — being an injective indecomposable, hence uniform, Artinian
module — also a simple *essential socle* `S i` (`exists_isSimpleModule_isEssentialIn`).  Every
simple module is one of the tops (`exists_linearEquiv_quotient_topKernel`), so `S i` is
isomorphic to the top of `R (e (φ i))` for some `φ i`.  The assignment `φ` is injective on
isomorphism classes: `Sᵢ ≅ Sⱼ` makes `R (e i)` and `R (e j)` injective hulls of isomorphic
modules, hence isomorphic (`nonempty_linearEquiv_of_linearEquiv_of_isEssentialIn`), hence with
isomorphic tops.  Since the index set is finite, `φ` is therefore surjective on isomorphism
classes (`exists_rel_of_finite`): every top — that is, every simple module, in particular
`R ⧸ m` — is isomorphic to some socle `S i ≤ R`. -/
theorem exists_ne_zero_forall_mul_eq_zero_of_injective (inj : Module.Injective R R)
    (m : Ideal R) (hm : m.IsMaximal) : ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0 := by
  obtain ⟨n, e, S, φ, hcomp, hmaxi, -, hφ, hkey⟩ := exists_nakayama_data inj
  set r : Fin n → Fin n → Prop := fun i j =>
    Nonempty ((R ⧸ topKernel R (e i)) ≃ₗ[R] (R ⧸ topKernel R (e j))) with hrdef
  have hr : Equivalence r :=
    ⟨fun i => ⟨LinearEquiv.refl _ _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩
  have hmsimple : IsSimpleModule R (R ⧸ m) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm)
  obtain ⟨k, ⟨fk⟩⟩ := exists_linearEquiv_quotient_topKernel hcomp hmaxi (R ⧸ m)
  obtain ⟨i, ⟨g⟩⟩ := exists_rel_of_finite hr φ hkey k
  obtain ⟨fi⟩ := hφ i
  set F : (R ⧸ m) ≃ₗ[R] ↥(S i) := fk.symm.trans (g.symm.trans fi) with hF
  refine ⟨(F (Submodule.Quotient.mk 1) : R), ?_, fun x hx => ?_⟩
  · intro hc
    have h0 : F (Submodule.Quotient.mk (1 : R)) = 0 := Subtype.ext hc
    have h1 : (Submodule.Quotient.mk (1 : R) : R ⧸ m) = 0 := by
      have h2 : F (Submodule.Quotient.mk (1 : R)) = F 0 := by rw [h0, map_zero]
      exact F.injective h2
    rw [Submodule.Quotient.mk_eq_zero] at h1
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  · have hxm : x • (Submodule.Quotient.mk (1 : R) : R ⧸ m) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact hx
    have h2 : F (x • (Submodule.Quotient.mk (1 : R) : R ⧸ m)) = 0 := by rw [hxm, map_zero]
    rw [map_smul] at h2
    have h3 := congrArg (Subtype.val) h2
    simpa using h3

end Kasch

end DartLean
