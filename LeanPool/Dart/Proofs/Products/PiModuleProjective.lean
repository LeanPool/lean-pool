/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.FinitePresentation

/-! # Projectivity transfers along a "pullback-projective" ring hom

If `f : S →+* R` is a ring hom and `R` carries a compatible `S`-module structure (`c • x = f c •
x`) making it a projective `S`-module, then restriction of scalars along `f` sends every
projective `R`-module (again equipped with a compatible `S`-action) to a projective `S`-module.

Applied (via `Ideal.piOrderIso`) to the evaluation ring hom `∀ j, R j →+* R i` of a *finite*
product of rings — where the pulled-back copy of `R i` is a direct summand of the free rank-one
module `∀ j, R j`, via the central idempotent `Pi.single i 1` — this transports `MP5` (finite
products) for ideal-projectivity-shaped properties (`P70`/`P71`/`P87`). -/

@[expose] public section

namespace DartLean

universe u



section Pullback

variable {S R : Type u} [Semiring S] [Semiring R] (f : S →+* R)

/-- Coproducts of a projective module are projective: `Module.instProjectiveDFinsupp` transported
along `Finsupp ≃ DFinsupp` (constant family). -/
theorem Module.Projective.finsupp_of_projective {N : Type u} [AddCommMonoid N] [Module S N]
    [Module.Projective S N] (κ : Type u) :
    Module.Projective S (κ →₀ N) := by
  classical
  have : ∀ _ : κ, Module.Projective S N := fun _ => ‹_›
  exact Module.Projective.of_equiv (finsuppLequivDFinsupp (M := N) (ι := κ) S).symm

/-- If `R`, given a compatible `S`-module structure via `f`, is `S`-projective, then restriction
of scalars along `f` preserves projectivity of any `R`-module (also given a compatible
`S`-module structure). -/
theorem Module.Projective.of_pullback
    [Module S R] (hR : ∀ (c : S) (x : R), c • x = f c • x) [Module.Projective S R]
    {X : Type u} [AddCommGroup X] [Module R X]
    [Module S X] (hX : ∀ (c : S) (x : X), c • x = f c • x) [Module.Projective R X] :
    Module.Projective S X := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R X›
  have hRF : ∀ (c : S) (g : X →₀ R), c • g = f c • g := fun c g => by
    ext a; simp [hR]
  have hproj : Module.Projective S (X →₀ R) := Module.Projective.finsupp_of_projective X
  refine Module.Projective.of_split (M := X →₀ R)
    (i := { toFun := s
            map_add' := map_add s
            map_smul' := fun c x => by
              change s (c • x) = c • s x
              rw [hX, s.map_smul, ← hRF] })
    (s := { toFun := Finsupp.linearCombination R id
            map_add' := map_add _
            map_smul' := fun c g => by
              change Finsupp.linearCombination R id (c • g) = c • Finsupp.linearCombination R id g
              rw [hRF, (Finsupp.linearCombination R id).map_smul, ← hX] })
    ?_
  ext x
  exact DFunLike.congr_fun hs x

end Pullback

section FiniteProduct

variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)]

/-- `R i`, given *any* compatible `(∀ j, R j)`-module structure (`s • x = s i * x`, as pulled
back along the evaluation ring hom), is `S`-projective: it is (via `Pi.single i`) a direct
summand of the free rank-one module `∀ j, R j`. -/
theorem projective_single (i : ι) [Module (∀ j, R j) (R i)]
    (hsmul : ∀ (s : ∀ j, R j) (x : R i), s • x = s i * x) :
    Module.Projective (∀ j, R j) (R i) := by
  classical
  refine Module.Projective.of_split
    (M := ∀ j, R j)
    (i := { toFun := fun x => Pi.single i x
            map_add' := fun x y => by
              funext j; rcases eq_or_ne j i with rfl | hne
              · simp
              · simp [Pi.single_eq_of_ne hne]
            map_smul' := fun s x => by
              change Pi.single i (s • x) = s • Pi.single i x
              funext j
              rcases eq_or_ne j i with rfl | hne
              · simp [hsmul]
              · simp [Pi.single_eq_of_ne hne] })
    (s := { toFun := fun g => g i
            map_add' := fun _ _ => rfl
            map_smul' := fun s g => by
              change (s • g) i = s • g i
              rw [hsmul, Pi.smul_apply', smul_eq_mul] })
    ?_
  ext x
  simp

/-- **Finite products of projective modules over the corresponding rings are projective over the
product ring.** `M i`, a projective left `R i`-module for every `i` in a *finite* index type,
assembles into a projective left `(∀ i, R i)`-module `∀ i, M i` (the natural `Pi.module'`
structure). The proof pulls each `M i` back to an `S := ∀ j, R j`-module along the evaluation
ring hom (`Module.Projective.of_pullback`, seeded by `projective_single`), assembles the finite
family into `Π₀ i, M i` (`Module.instProjectiveDFinsupp`), and transports along the explicit
(pointwise) equivalence `Π₀ i, M i ≃ₗ[S] ∀ i, M i` — built by hand, and checked against the raw
`Pi.module'`/`Module.compHom` smul formulas directly, rather than relying on the two `Module S`
instances involved (one ambient, one local to this proof) being syntactically the same
`instance`. -/
theorem projective_pi_finite [Finite ι] (M : ι → Type u) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (R i) (M i)] (h : ∀ i, Module.Projective (R i) (M i)) :
    Module.Projective (∀ i, R i) (∀ i, M i) := by
  classical
  have := Fintype.ofFinite ι
  let instRi : ∀ i, Module (∀ j, R j) (R i) :=
    fun i => Module.compHom (R i) (Pi.evalRingHom R i)
  let instMi : ∀ i, Module (∀ j, R j) (M i) :=
    fun i => Module.compHom (M i) (Pi.evalRingHom R i)
  have hRi : ∀ i (c : ∀ j, R j) (x : R i), c • x = c i • x := fun _ _ _ => rfl
  have hMi : ∀ i (c : ∀ j, R j) (x : M i), c • x = c i • x := fun _ _ _ => rfl
  have hprojRi : ∀ i, Module.Projective (∀ j, R j) (R i) := fun i => projective_single R i (hRi i)
  have hi : ∀ i, Module.Projective (R i) (M i) := h
  have hprojMi : ∀ i, Module.Projective (∀ j, R j) (M i) := fun i =>
    Module.Projective.of_pullback (Pi.evalRingHom R i) (hRi i) (hMi i)
  have hDFinsupp : Module.Projective (∀ j, R j) (Π₀ i, M i) := Module.instProjectiveDFinsupp M
  exact Module.Projective.of_equiv
    (M := Π₀ i, M i)
    ({ toFun := fun x i => x i
       invFun := fun y => DFinsupp.mk Finset.univ (fun i => y i)
       left_inv := fun x => by ext i; simp
       right_inv := fun y => by funext i; simp
       map_add' := fun x y => by funext i; simp
       map_smul' := fun c x => by
         funext i
         change (c • x) i = c i • x i
         rw [DFinsupp.smul_apply, hMi] } : (Π₀ i, M i) ≃ₗ[∀ j, R j] (∀ i, M i))

end FiniteProduct

section PullbackFinitePresentation

variable {S R : Type u} [Ring S] [Ring R] (f : S →+* R)

/-- **Along a surjective ring hom the `S`-span and the `R`-span of a set agree** (when the
`S`-action is the pullback of the `R`-action).  `≤` is `hM` termwise; `≥` needs surjectivity, to
write an `R`-scalar as `f c`. -/
theorem mem_span_pullback_iff (hf : Function.Surjective f) {M : Type u} [AddCommGroup M]
    [Module R M] [Module S M] (hM : ∀ (c : S) (x : M), c • x = f c • x) (t : Set M) (x : M) :
    x ∈ Submodule.span S t ↔ x ∈ Submodule.span R t := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [hM]; exact Submodule.smul_mem _ _ hu
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
        obtain ⟨s, rfl⟩ := hf c
        rw [← hM]
        exact Submodule.smul_mem _ _ hu

/-- **Finite presentation transfers along a `pullback`-finitely-presented *surjective* ring hom**
— the finite-presentation mirror of `Module.Projective.of_pullback`.

Given a surjection `p : Rⁿ ↠ X` of `R`-modules with finitely generated kernel, the same map is
`S`-linear for the pulled-back actions; `Rⁿ` is a finitely presented `S`-module because `R` is
(`Module.FinitePresentation.pi`), and `ker p` has the same finite generating set over `S` as over
`R` (`mem_span_pullback_iff`, using surjectivity of `f`), so
`Module.finitePresentation_of_surjective` applies over `S`. -/
theorem Module.FinitePresentation.of_pullback (hf : Function.Surjective f)
    [Module S R] (hR : ∀ (c : S) (x : R), c • x = f c • x) [Module.FinitePresentation S R]
    {X : Type u} [AddCommGroup X] [Module R X]
    [Module S X] (hX : ∀ (c : S) (x : X), c • x = f c • x) [Module.FinitePresentation R X] :
    Module.FinitePresentation S X := by
  classical
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R X
  have hpi : ∀ (c : S) (x : Fin n → R), c • x = f c • x := fun c x => by
    funext k; exact hR c (x k)
  set p' : (Fin n → R) →ₗ[S] X :=
    { toFun := p
      map_add' := map_add p
      map_smul' := fun c x => by
        change p (c • x) = c • p x
        rw [hpi, p.map_smul, ← hX] } with hp'
  have hkerR : (LinearMap.ker p).FG := Module.FinitePresentation.fg_ker p hp
  obtain ⟨t, ht⟩ := hkerR
  have hkerS : (LinearMap.ker p').FG := by
    refine ⟨t, ?_⟩
    refine SetLike.ext fun x => ?_
    rw [mem_span_pullback_iff f hf hpi, ht]
    exact Iff.rfl
  exact Module.finitePresentation_of_surjective p' hp hkerS

end PullbackFinitePresentation

section FiniteProductFinitePresentation

variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)]

/-- `R i`, given the compatible `(∀ j, R j)`-module structure pulled back along the evaluation
ring hom, is a finitely presented `S`-module: it is `S`-projective (`projective_single`) and
`S`-cyclic (generated by `1`, since evaluation is surjective). -/
theorem finitePresentation_single (i : ι) [Module (∀ j, R j) (R i)]
    (hsmul : ∀ (s : ∀ j, R j) (x : R i), s • x = s i * x) :
    Module.FinitePresentation (∀ j, R j) (R i) := by
  have hproj : Module.Projective (∀ j, R j) (R i) := projective_single R i hsmul
  have hfin : Module.Finite (∀ j, R j) (R i) := by
    classical
    refine Module.finite_def.2 ⟨{(1 : R i)}, ?_⟩
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = (Pi.single i x : ∀ j, R j) • (1 : R i) := by
      rw [hsmul, Pi.single_eq_same, mul_one]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact Module.finitePresentation_of_projective _ _

/-- **Finite products of finitely presented modules over the corresponding rings are finitely
presented over the product ring** — the finite-presentation mirror of `projective_pi_finite`.
Each `M i` is pulled back to a finitely presented `∀ j, R j`-module along the (surjective)
evaluation ring hom (`Module.FinitePresentation.of_pullback`, seeded by
`finitePresentation_single`), and `Module.FinitePresentation.pi` assembles the finite family. -/
theorem finitePresentation_pi_finite [Finite ι] (M : ι → Type u) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (R i) (M i)] (h : ∀ i, Module.FinitePresentation (R i) (M i)) :
    Module.FinitePresentation (∀ i, R i) (∀ i, M i) := by
  classical
  let instRi : ∀ i, Module (∀ j, R j) (R i) :=
    fun i => Module.compHom (R i) (Pi.evalRingHom R i)
  let instMi : ∀ i, Module (∀ j, R j) (M i) :=
    fun i => Module.compHom (M i) (Pi.evalRingHom R i)
  have hRi : ∀ i (c : ∀ j, R j) (x : R i), c • x = c i • x := fun _ _ _ => rfl
  have hMi : ∀ i (c : ∀ j, R j) (x : M i), c • x = c i • x := fun _ _ _ => rfl
  have hfpRi : ∀ i, Module.FinitePresentation (∀ j, R j) (R i) := fun i =>
    finitePresentation_single R i (fun s x => hRi i s x)
  have hi : ∀ i, Module.FinitePresentation (R i) (M i) := h
  have hfpMi : ∀ i, Module.FinitePresentation (∀ j, R j) (M i) := fun i =>
    Module.FinitePresentation.of_pullback (Pi.evalRingHom R i)
      (fun r => ⟨Pi.single i r, by simp⟩) (hRi i) (hMi i)
  exact Module.FinitePresentation.pi M

end FiniteProductFinitePresentation

end DartLean
