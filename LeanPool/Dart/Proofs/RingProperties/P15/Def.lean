/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P44.Def
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! ### Left-right symmetry of the semifir condition

The lemmas in this section prove Cohn's theorem that the semifir condition is left-right
symmetric (P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006,
Theorem 2.3.1): if every finitely generated left ideal of `R` is free and `R` has invariant
basis number, then every finitely generated right ideal of `R` (= ideal of `Rᵐᵒᵖ`) is free.

Instead of routing through Cohn's matrix formulation ("every relation `∑ aᵢbᵢ = 0` is
trivializable"), we run the argument directly on generating families, by strong induction on
the number of generators of the right ideal:

* if the generators `op (b i)` are `Rᵐᵒᵖ`-linearly independent they are a basis, done;
* otherwise there is a nontrivial relation `∑ i, b i * y i = 0` with `y ≠ 0`. Consider the
  *left*-linear map `φ : (Fin n → R) →ₗ[R] R`, `x ↦ ∑ i, x i * y i`. Its image is a f.g.
  left ideal, hence free, hence projective, so `R^n ≃ ker φ × range φ`; `ker φ` is a f.g.
  submodule of `R^n`, hence free of some rank `m` (`semifir_free_fg_submodule`), and IBN
  forces `m + r = n` with `r = rank (range φ) ≥ 1` (as `y ≠ 0`), so `m < n`. The row `b`
  lies in `ker φ`, and its `m` coordinates w.r.t. a basis of `ker φ` generate the same
  right ideal as `b` (both change-of-generators matrices have entries in `R`: one from
  expanding basis vectors of `ker φ` componentwise, one from the coordinate functionals of
  the basis extended to all of `R^n` along the projection `R^n → ker φ`). Recurse with
  `m < n` generators.
-/

@[expose] public section

namespace DartLean



section SemifirSymmetric

open MulOpposite

variable {R : Type*} [Ring R]

/-- A linear map with projective range splits: `M ≃ₗ ker f × range f`, by an equivalence
that is the canonical inclusion on `ker f`. -/
theorem semifir_split_ker {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    [Module.Projective R ↥(LinearMap.range f)] :
    ∃ e : M ≃ₗ[R] ↥(LinearMap.ker f) × ↥(LinearMap.range f),
      ∀ (x : M) (hx : x ∈ LinearMap.ker f), e x = (⟨x, hx⟩, 0) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  have hexact : Function.Exact ⇑(LinearMap.ker f).subtype ⇑f.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  obtain ⟨e, he, -⟩ := hexact.splitSurjectiveEquiv (Submodule.injective_subtype _) ⟨s, hs⟩
  refine ⟨e, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun he ⟨x, hx⟩
  simp only [Submodule.subtype_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearMap.inl_apply] at h1
  have h2 := congrArg (⇑e) h1
  rwa [LinearEquiv.apply_symm_apply] at h2

/-- In a ring all of whose f.g. left ideals are free, every f.g. submodule of a f.g. free
left module `Fin n → R` is free (Cohn, op. cit., Theorem 1.1.1, semifir case). Induction on
`n`, splitting off the (free) image of the last-coordinate functional. -/
theorem semifir_free_fg_submodule
    (hfree : ∀ I : Ideal R, I.FG → Module.Free R I) :
    ∀ (n : ℕ) (M : Submodule R (Fin n → R)), M.FG → Module.Free R ↥M := by
  intro n
  induction n with
  | zero =>
    intro M _
    have : Subsingleton ↥M := ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
    exact Module.Free.of_subsingleton R ↥M
  | succ n ih =>
    intro M hM
    have : Module.Finite R ↥M := Module.Finite.iff_fg.mpr hM
    -- the last-coordinate functional on `M`
    set ψ : ↥M →ₗ[R] R := (LinearMap.proj (Fin.last n)).comp M.subtype with hψdef
    have : Module.Finite R ↥(LinearMap.range ψ) := Module.Finite.range ψ
    have : Module.Free R ↥(LinearMap.range ψ) :=
      hfree (LinearMap.range ψ) (Module.Finite.iff_fg.mp ‹_›)
    have : Module.Projective R ↥(LinearMap.range ψ) := Module.Projective.of_free
    obtain ⟨e, -⟩ := semifir_split_ker ψ
    have : Module.Finite R ↥(LinearMap.ker ψ) :=
      Module.Finite.of_surjective ((LinearMap.fst R _ _).comp e.toLinearMap)
        (Prod.fst_surjective.comp e.surjective)
    -- embed `ker ψ` into `Fin n → R` by dropping the (zero) last coordinate
    set j : ↥(LinearMap.ker ψ) →ₗ[R] (Fin n → R) :=
      (LinearMap.funLeft R R Fin.castSucc).comp (M.subtype.comp (LinearMap.ker ψ).subtype)
      with hjdef
    have hjinj : Function.Injective j := by
      intro a b hab
      have ha := LinearMap.mem_ker.mp a.property
      have hb := LinearMap.mem_ker.mp b.property
      simp only [hψdef, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.proj_apply] at ha hb
      simp only [hjdef, LinearMap.comp_apply, Submodule.subtype_apply] at hab
      apply Subtype.ext; apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | last => rw [ha, hb]
      | cast i => exact congrFun hab i
    have : Module.Finite R ↥(LinearMap.range j) := Module.Finite.range j
    have : Module.Free R ↥(LinearMap.range j) := ih _ (Module.Finite.iff_fg.mp ‹_›)
    have : Module.Free R ↥(LinearMap.ker ψ) :=
      Module.Free.of_equiv (LinearEquiv.ofInjective j hjinj).symm
    exact Module.Free.of_equiv e.symm

/-- The generator-reduction step: if the right ideal generated by `b : Fin n → R` admits a
nontrivial right relation `∑ i, b i * y i = 0`, then it is generated by fewer than `n`
elements. This is where both hypotheses of the semifir condition enter: freeness of f.g.
left ideals (via `semifir_free_fg_submodule` applied to `ker (· ⬝ y)`) and IBN (to force
`rank (ker) < n`). -/
private theorem semifir_reduce_generators
    (hfree : ∀ I : Ideal R, I.FG → Module.Free R I) [InvariantBasisNumber R]
    {n : ℕ} (b y : Fin n → R) (hy : y ≠ 0) (hrel : ∑ i, b i * y i = 0) :
    ∃ m < n, ∃ c : Fin m → R,
      Ideal.span (Set.range fun j => op (c j)) = Ideal.span (Set.range fun i => op (b i)) := by
  classical
  -- the left-linear "multiply by `y` on the right and sum" map
  set φ : (Fin n → R) →ₗ[R] R :=
    ∑ i, (LinearMap.toSpanSingleton R R (y i)).comp (LinearMap.proj i) with hφdef
  have hφ : ∀ x, φ x = ∑ i, x i * y i := by
    intro x
    simp [hφdef, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hbker : b ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker, hφ]; exact hrel
  have : Module.Finite R ↥(LinearMap.range φ) := Module.Finite.range φ
  have : Module.Free R ↥(LinearMap.range φ) :=
    hfree (LinearMap.range φ) (Module.Finite.iff_fg.mp ‹_›)
  have : Module.Projective R ↥(LinearMap.range φ) := Module.Projective.of_free
  obtain ⟨e, he⟩ := semifir_split_ker φ
  have hKfin : Module.Finite R ↥(LinearMap.ker φ) :=
    Module.Finite.of_surjective ((LinearMap.fst R _ _).comp e.toLinearMap)
      (Prod.fst_surjective.comp e.surjective)
  have hKfree : Module.Free R ↥(LinearMap.ker φ) :=
    semifir_free_fg_submodule hfree n _ (Module.Finite.iff_fg.mp hKfin)
  -- extract finite ranks
  obtain ⟨m, ⟨eK⟩⟩ : ∃ m, Nonempty (↥(LinearMap.ker φ) ≃ₗ[R] (Fin m → R)) := by
    have := Module.Free.ChooseBasisIndex.fintype R ↥(LinearMap.ker φ)
    exact ⟨_, ⟨((Module.Free.chooseBasis R _).reindex (Fintype.equivFin _)).equivFun⟩⟩
  obtain ⟨r, ⟨eI⟩⟩ : ∃ r, Nonempty (↥(LinearMap.range φ) ≃ₗ[R] (Fin r → R)) := by
    have := Module.Free.ChooseBasisIndex.fintype R ↥(LinearMap.range φ)
    exact ⟨_, ⟨((Module.Free.chooseBasis R _).reindex (Fintype.equivFin _)).equivFun⟩⟩
  -- `y ≠ 0` forces the image to be nonzero, so `r ≥ 1`
  have hr : r ≠ 0 := by
    rintro rfl
    have : Subsingleton ↥(LinearMap.range φ) := eI.toEquiv.subsingleton
    obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    have hmem : y i₀ ∈ LinearMap.range φ :=
      ⟨Pi.single i₀ 1, by simp [hφ, Pi.single_apply]⟩
    exact hi₀ (by simpa [Submodule.mk_eq_zero] using
      Subsingleton.elim (⟨y i₀, hmem⟩ : ↥(LinearMap.range φ)) 0)
  -- IBN pins down the ranks: `m + r = n`
  have hmr : m + r = n := by
    have eqv : (Fin (m + r) → R) ≃ₗ[R] (Fin n → R) :=
      (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
        ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin r) R R).trans
          ((eK.symm.prodCongr eI.symm).trans e.symm))
    exact eq_of_fin_equiv R eqv
  have hm : m < n := by omega
  -- the reduced generating family: coordinates of `b` in a basis of `ker φ`
  set gK : Module.Basis (Fin m) R ↥(LinearMap.ker φ) := Module.Basis.ofEquivFun eK with hgKdef
  set bK : ↥(LinearMap.ker φ) := ⟨b, hbker⟩ with hbKdef
  set c : Fin m → R := fun j => gK.repr bK j with hcdef
  refine ⟨m, hm, c, ?_⟩
  -- coordinate functionals extended to all of `R^n` along the projection onto `ker φ`
  set ℓ : Fin m → ((Fin n → R) →ₗ[R] R) :=
    fun j => (gK.coord j).comp ((LinearMap.fst R _ _).comp e.toLinearMap) with hℓdef
  have hℓb : ∀ j, ℓ j b = c j := by
    intro j
    simp only [hℓdef, LinearMap.comp_apply, LinearMap.fst_apply, LinearEquiv.coe_toLinearMap]
    rw [he b hbker]
    simp [Module.Basis.coord_apply, hcdef, hbKdef]
  set d : Fin n → Fin m → R := fun i j => ℓ j (fun k => if i = k then 1 else 0) with hddef
  -- `c` is a right combination of `b`
  have hc : ∀ j, c j = ∑ i, b i * d i j := by
    intro j
    rw [← hℓb j]
    conv_lhs => rw [pi_eq_sum_univ b]
    rw [map_sum]
    simp [hddef, smul_eq_mul]
  -- `b` is a right combination of `c`
  have hb : ∀ i, b i = ∑ j, c j * ((gK j : Fin n → R) i) := by
    intro i
    have h1 : (∑ j, gK.repr bK j • gK j) = bK := gK.sum_repr bK
    have hsum := congrArg ((LinearMap.ker φ).subtype) h1
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hsum
    have h2 := congrFun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    simp only [hcdef]
    rw [h2, hbKdef]
  -- span equality, both inclusions elementwise
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change op (c j) ∈ Ideal.span (Set.range fun i => op (b i))
    have hop : op (c j) = ∑ i, op (d i j) * op (b i) := by
      rw [hc j, Finset.op_sum]
      simp [op_mul]
    rw [hop]
    exact sum_mem fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change op (b i) ∈ Ideal.span (Set.range fun j => op (c j))
    have hop : op (b i) = ∑ j, op ((gK j : Fin n → R) i) * op (c j) := by
      rw [hb i, Finset.op_sum]
      simp [op_mul]
    rw [hop]
    exact sum_mem fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Cohn's symmetry theorem, generator form: over a ring whose f.g. left ideals are all
free and which has IBN, the right ideal generated by any finite family is free as a right
module (i.e. as a module over `Rᵐᵒᵖ`). Strong induction on the number of generators via
`semifir_reduce_generators`. -/
private theorem semifir_free_span_op
    (hfree : ∀ I : Ideal R, I.FG → Module.Free R I) [InvariantBasisNumber R] :
    ∀ (n : ℕ) (b : Fin n → R),
      Module.Free Rᵐᵒᵖ ↥(Ideal.span (Set.range fun i => op (b i))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b
    by_cases hli : LinearIndependent Rᵐᵒᵖ (fun i => op (b i))
    · have hb := Module.Basis.span hli
      rw [Ideal.submodule_span_eq] at hb
      exact Module.Free.of_basis hb
    · rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨g, hg0, i₀, hi₀⟩ := hli
      set y : Fin n → R := fun i => (g i).unop with hydef
      have hy : y ≠ 0 := by
        intro h0
        apply hi₀
        have h1 : (g i₀).unop = 0 := congrFun h0 i₀
        rw [← op_unop (g i₀), h1, op_zero]
      have hrel : ∑ i, b i * y i = 0 := by
        have h1 : ∀ i, g i • op (b i) = op (b i * y i) := by
          intro i
          simp [smul_eq_mul, op_mul, hydef]
        have h2 : op (∑ i, b i * y i) = 0 := by
          rw [Finset.op_sum]
          simp only [← h1]
          exact hg0
        exact op_injective (h2.trans op_zero.symm)
      obtain ⟨m, hm, c, hspan⟩ := semifir_reduce_generators hfree b y hy hrel
      rw [← hspan]
      exact ih m hm c

end SemifirSymmetric

/-- DART `PROP_000015`, "semi free ideal ring" (Cohn's *semifir*): "all finitely generated
right ideals are free and of unique rank".

Two clauses:

* every finitely generated ideal, viewed as a module over the ring, is free
  (`∀ I : Ideal R, I.FG → Module.Free R I`);
* "of unique rank" is invariant basis number, i.e. `P44` (`InvariantBasisNumber R`). This is
  the standard reading of Cohn's phrase — a free module over `R` has a well-defined rank
  exactly when `R` has IBN (Cohn, *Free Ideal Rings and Localization in General Rings*,
  §2.3). A weaker literal reading ("each individual f.g. free ideal has only one rank") is
  not what the phrase means in the semifir literature, where the rank function on f.g.
  ideals is required to be globally well behaved.

Per this project's left-handed convention the ideals here are Mathlib's `Ideal R`
(`= Submodule R R`, the *left*-ideal lattice), not DART's stated right ideals.

DART records `symmetric = true`: this is Cohn's theorem that semifirs
are left-right symmetric (op. cit., Theorem 2.3.1). It is proved here
as `semifir_free_span_op` above: the freeness half transfers to
`Rᵐᵒᵖ` by strong induction on the number of generators of a right ideal, with the
generator-count reduction supplied by freeness of f.g. left ideals (applied to the kernel of
right-multiplication `x ↦ ∑ xᵢyᵢ` by a nontrivial relation `y`) together with IBN; the IBN
half is `P44.symmetric`. -/
@[dart_property]
def P15 : SymmetricRingProperty where
  toPred R := (∀ I : Ideal R, I.FG → Module.Free R I) ∧ P44 R
  well_defined {R S} _ _ φ h := by
    refine ⟨fun I hI ↦ ?_, P44.well_defined φ h.2⟩
    -- Pull `I` back to `J : Ideal R` along `φ`; `J` is f.g. and free, and `φ` restricts to a
    -- `φ`-semilinear equivalence `J ≃ₛₗ[φ] I`, so `I` is free over `S`.
    set J : Ideal R := I.comap (φ : R →+* S) with hJdef
    have hmemJ : ∀ x : R, x ∈ J ↔ φ x ∈ I := fun _ ↦ Iff.rfl
    have hJfg : J.FG := by
      have h2 := hI.map (φ.symm : S →+* R)
      have hEq : Ideal.map (φ.symm : S →+* R) I = J := by
        apply le_antisymm
        · rw [Ideal.map_le_iff_le_comap]
          intro y hy
          rw [Ideal.mem_comap, hmemJ]
          simpa using hy
        · intro x hx
          rw [hmemJ] at hx
          have hx' : x = (φ.symm : S →+* R) (φ x) := by simp
          rw [hx']
          exact Ideal.mem_map_of_mem _ hx
      rwa [hEq] at h2
    have hJfree := h.1 J hJfg
    have := RingHomInvPair.of_ringEquiv φ
    have := RingHomInvPair.of_ringEquiv_symm φ
    let e : J ≃ₛₗ[(φ : R →+* S)] I :=
      { toFun := fun x ↦ ⟨φ x.val, (hmemJ x.val).mp x.property⟩
        invFun := fun y ↦ ⟨φ.symm y.val, (hmemJ _).mpr (by simp)⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun r x ↦ by ext; simp }
    exact Module.Free.of_equiv e
  symmetric {R} _ h := by
    have : InvariantBasisNumber R := h.2
    refine ⟨fun I hI => ?_, P44.symmetric h.2⟩
    obtain ⟨s, hs⟩ := hI
    obtain ⟨b, hb⟩ : ∃ b : Fin s.card → R,
        (Set.range fun i => MulOpposite.op (b i)) = (↑s : Set Rᵐᵒᵖ) := by
      refine ⟨fun i => (s.equivFin.symm i : Rᵐᵒᵖ).unop, ?_⟩
      ext x
      simp only [Set.mem_range, MulOpposite.op_unop]
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).property
      · intro hx
        exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    have hkey := semifir_free_span_op h.1 s.card b
    rwa [hb, hs] at hkey

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private theorem P15.transferIdeal {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, I.FG → Module.Free R I) :
    ∀ I : Ideal S, I.FG → Module.Free S I := by
  intro I hI
  set J : Ideal R := I.comap (φ : R →+* S) with hJdef
  have hmemJ : ∀ x : R, x ∈ J ↔ φ x ∈ I := fun _ ↦ Iff.rfl
  have hJfg : J.FG := by
    have h2 := hI.map (φ.symm : S →+* R)
    have hEq : Ideal.map (φ.symm : S →+* R) I = J := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro y hy
        rw [Ideal.mem_comap, hmemJ]
        simpa using hy
      · intro x hx
        rw [hmemJ] at hx
        have hx' : x = (φ.symm : S →+* R) (φ x) := by simp
        rw [hx']
        exact Ideal.mem_map_of_mem _ hx
    rwa [hEq] at h2
  have hJfree := h J hJfg
  let e : J ≃ₛₗ[(φ : R →+* S)] I :=
    { toFun := fun x ↦ ⟨φ x.val, (hmemJ x.val).mp x.property⟩
      invFun := fun y ↦ ⟨φ.symm y.val, (hmemJ _).mpr (by simp)⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
  exact Module.Free.of_equiv e

/-- `P15` ("semifir") is invariant under `ULift`. -/
theorem P15.ulift_iff : RingPropertyULifts.{v, w} P15 P15 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P15.transferIdeal (ULift.ringEquiv : ULift.{w} R ≃+* R) h1, P44.ulift_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P15.transferIdeal (ULift.ringEquiv : ULift.{w} R ≃+* R).symm h1, P44.ulift_iff.mpr h2⟩

end

end DartLean
