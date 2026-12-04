/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Rickart
public import LeanPool.Dart.Proofs.ChainConditions.JonahACCP
public import LeanPool.Dart.RingProperties.P71.Def

/-! # Semihereditary rings and Small's left/right transfer

This file develops what is needed for DART's
`LOG_000263` and `LOG_000190`, following Lam, *Lectures on Modules and Rings*, §7D:

* `IsLeftSemihereditaryRing` (definitionally `P71.left`);
* `fgProjective_pi`: over a left semihereditary ring every f.g. submodule of a f.g. free module
  is projective (the standard induction on the rank);
* `isLeftRickartRing_matrix` and `isLeftSemihereditaryRing_of_isLeftRickartRing_matrix`:
  Lam (7.63), *without* Morita theory — `Mₙ(R)` is left Rickart for every `n` iff `R` is left
  semihereditary, proved by translating one-sided annihilators of a matrix into kernels of
  `v ↦ v ᵥ* A` on the free left module `Rⁿ`;
* `isLeftSemihereditaryRing_op_of_forall_orthogonallyFinite`: **Small's theorem**, Lam (7.64):
  if every matrix ring `Mₙ(R)` is orthogonally finite, then left semihereditary implies right
  semihereditary.

The orthogonal-finiteness hypothesis is stated for *all* matrix rings on purpose: orthogonal
finiteness does **not** pass from `R` to `Mₙ(R)` (Shepherdson's domain `R` with `M₂(R)` not
Dedekind-finite, Lam (6.61)ff.), so the hypothesis really has to be assumed at every `n`.  Both
finite uniform dimension and semiprimarity do pass to matrix rings, which is what makes
`LOG_000263` and `LOG_000190` work.
-/

@[expose] public section

namespace DartLean

universe u v

open Matrix



section Defs

variable (R : Type u) [Ring R]

/-- `R` is **left semihereditary** if every finitely generated left ideal is projective.
Definitionally `P71.left R`. -/
def IsLeftSemihereditaryRing : Prop :=
  ∀ I : Ideal R, I.FG → Module.Projective R I

theorem isLeftSemihereditaryRing_iff_p71 : IsLeftSemihereditaryRing R ↔ P71.left R := Iff.rfl

/-- Auxiliary predicate: every finitely generated submodule of `M` is projective. -/
def FGProjective (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, N.FG → Module.Projective R N

end Defs

section FGProjective

variable {R : Type u} [Ring R] {M M' : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

theorem FGProjective.congr (e : M ≃ₗ[R] M') (h : FGProjective R M) : FGProjective R M' := by
  intro N hN
  have h1 : (Submodule.map (e.symm : M' →ₗ[R] M) N).FG := hN.map _
  have h2 := h _ h1
  exact Module.Projective.of_equiv (e.symm.submoduleMap N).symm

/-- The inductive step: if every f.g. submodule of `M` is projective and `R` is left
semihereditary, then every f.g. submodule of `R × M` is projective.  Split off the first
coordinate: its image is a f.g. left ideal, hence projective, so the projection splits. -/
theorem FGProjective.prod (hR : IsLeftSemihereditaryRing R) (hM : FGProjective R M) :
    FGProjective R (R × M) := by
  intro N hN
  classical
  set I : Ideal R := Submodule.map (LinearMap.fst R R M) N with hI_def
  have hIfg : I.FG := hN.map _
  have hIproj : Module.Projective R I := hR I hIfg
  set π : N →ₗ[R] I :=
    LinearMap.codRestrict I ((LinearMap.fst R R M).comp N.subtype)
      (fun x => Submodule.mem_map_of_mem x.property) with hπ_def
  have hπ_apply : ∀ x : N, (π x : R) = (x : R × M).1 := fun _ => rfl
  have hπsurj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π (LinearMap.id : I →ₗ[R] I) hπsurj
  have hs' : ∀ y : I, π (s y) = y := fun y => congrArg (fun f => f y) hs
  set q : N →ₗ[R] N := LinearMap.id - s.comp π with hq_def
  have hq_apply : ∀ x : N, q x = x - s (π x) := fun _ => rfl
  have hqK : ∀ x : N, π (q x) = 0 := by
    intro x
    rw [hq_apply, map_sub, hs', sub_self]
  set K : Submodule R N := LinearMap.ker π with hK_def
  have hqmem : ∀ x : N, q x ∈ K := fun x => hqK x
  have hKq : ∀ x ∈ K, q x = x := by
    intro x hx
    have : π x = 0 := hx
    rw [hq_apply, this, map_zero, sub_zero]
  -- `K` is finitely generated: it is the image of `q`
  have hNfin : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  have hKfg : K.FG := by
    have : K = Submodule.map q ⊤ := by
      refine le_antisymm (fun x hx => ⟨x, trivial, hKq x hx⟩) ?_
      rintro _ ⟨x, -, rfl⟩
      exact hqmem x
    rw [this]
    exact hNfin.fg_top.map q
  -- `K` embeds in `M`
  have hKproj : Module.Projective R K := by
    set j : K →ₗ[R] M := (LinearMap.snd R R M).comp (N.subtype.comp K.subtype) with hj_def
    have hjinj : Function.Injective j := by
      intro x y hxy
      have h1 : ((x : N) : R × M).2 = ((y : N) : R × M).2 := hxy
      have h2 : ((x : N) : R × M).1 = ((y : N) : R × M).1 := by
        have hx : π (x : N) = 0 := x.property
        have hy : π (y : N) = 0 := y.property
        have hx' : ((x : N) : R × M).1 = 0 := congrArg Subtype.val hx
        have hy' : ((y : N) : R × M).1 = 0 := congrArg Subtype.val hy
        rw [hx', hy']
      exact Subtype.ext (Subtype.ext (Prod.ext h2 h1))
    have hrange : (LinearMap.range j).FG := by
      have : Module.Finite R K := Module.Finite.iff_fg.mpr hKfg
      exact Module.Finite.iff_fg.mp (Module.Finite.range j)
    have := hM _ hrange
    exact Module.Projective.of_equiv (LinearEquiv.ofInjective j hjinj).symm
  -- `N` is a direct summand of `K × I`
  have : Module.Projective R K := hKproj
  refine Module.Projective.of_split (M := K × I)
    (LinearMap.prod (q.codRestrict K hqmem) π) (LinearMap.coprod K.subtype s) ?_
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply, Function.prod,
    LinearMap.codRestrict_apply, Submodule.coe_subtype, LinearMap.id_apply]
  rw [hq_apply, sub_add_cancel]

/-- Over a left semihereditary ring every f.g. submodule of `Rⁿ` is projective. -/
theorem fgProjective_pi (hR : IsLeftSemihereditaryRing R) (n : ℕ) :
    FGProjective R (Fin n → R) := by
  induction n with
  | zero =>
    intro N _
    have : Subsingleton N := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    infer_instance
  | succ n ih =>
    exact FGProjective.congr (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => R))
      (FGProjective.prod hR ih)

end FGProjective

section MatrixRickart

variable {R : Type u} [Ring R]

/-- Right multiplication by a matrix, acting on row vectors: a linear endomorphism of the free
*left* module `Rⁿ`.  (Mathlib's `Matrix.mulVecLin` is the column-vector version and needs a
commutative base ring.) -/
def vecMulLinear (n : ℕ) (A : Matrix (Fin n) (Fin n) R) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun v := v ᵥ* A
  map_add' v w := Matrix.add_vecMul A v w
  map_smul' r v := Matrix.smul_vecMul r v A

@[simp] theorem vecMulLinear_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    vecMulLinear n A v = v ᵥ* A := rfl

/-- Every row vector is the sum of its coordinates against the standard basis. -/
theorem eq_sum_single (n : ℕ) (v : Fin n → R) : v = ∑ i, v i • Pi.single i (1 : R) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite, Finset.sum_ite_eq]

/-- A linear endomorphism of `Rⁿ` is right multiplication by the matrix of its values on the
standard basis. -/
theorem vecMul_matrixOf (n : ℕ) (p : (Fin n → R) →ₗ[R] (Fin n → R)) (v : Fin n → R) :
    v ᵥ* (fun i j => p (Pi.single i (1 : R)) j : Matrix (Fin n) (Fin n) R) = p v := by
  have hv : p v = ∑ i, v i • p (Pi.single i (1 : R)) := by
    conv_lhs => rw [eq_sum_single n v]
    rw [map_sum]
    simp
  funext j
  rw [hv]
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- **Lam (7.63), easy half.**  If `R` is left semihereditary then every matrix ring `Mₙ(R)` is
left Rickart: the left annihilator of `A` is `Mₙ(R) E`, where `E` is the matrix of a projection
of `Rⁿ` onto `ker (· ᵥ* A)` (a direct summand because the image, a f.g. submodule of the free
module `Rⁿ`, is projective). -/
theorem isLeftRickartRing_matrix (hR : IsLeftSemihereditaryRing R) (n : ℕ) :
    IsLeftRickartRing (Matrix (Fin n) (Fin n) R) := by
  intro A
  set φ : (Fin n → R) →ₗ[R] (Fin n → R) := vecMulLinear n A with hφ_def
  have hrange : (LinearMap.range φ).FG := Module.Finite.iff_fg.mp (Module.Finite.range φ)
  have hproj : Module.Projective R (LinearMap.range φ) := fgProjective_pi hR n _ hrange
  obtain ⟨t, ht⟩ := Module.projective_lifting_property φ.rangeRestrict
    (LinearMap.id : LinearMap.range φ →ₗ[R] LinearMap.range φ) φ.surjective_rangeRestrict
  have ht' : ∀ y : LinearMap.range φ, φ.rangeRestrict (t y) = y := fun y => congrArg (fun f => f
    y) ht
  set p : (Fin n → R) →ₗ[R] (Fin n → R) := LinearMap.id - t.comp φ.rangeRestrict with hp_def
  have hp_apply : ∀ v, p v = v - t (φ.rangeRestrict v) := fun _ => rfl
  have hφp : ∀ v, φ (p v) = 0 := by
    intro v
    have h : φ (t (φ.rangeRestrict v)) = φ v := congrArg Subtype.val (ht' (φ.rangeRestrict v))
    rw [hp_apply, map_sub, h, sub_self]
  have hpfix : ∀ v, φ v = 0 → p v = v := by
    intro v hv
    have h1 : φ.rangeRestrict v = 0 := Subtype.ext hv
    rw [hp_apply, h1, map_zero, sub_zero]
  have hpp : ∀ v, p (p v) = p v := by
    intro v
    exact hpfix _ (hφp v)
  set E : Matrix (Fin n) (Fin n) R := (fun i j => p (Pi.single i (1 : R)) j) with hE_def
  have hpE : ∀ v : Fin n → R, v ᵥ* E = p v := fun v => vecMul_matrixOf n p v
  have hrow : ∀ i, E i = p (Pi.single i (1 : R)) := fun i => rfl
  refine ⟨E, ?_, fun X => ⟨fun hXA => ?_, fun hXE => ?_⟩⟩
  · change E * E = E
    funext i
    rw [Matrix.mul_apply_eq_vecMul, hrow i, hpE, hpp]
  · funext i
    have h1 : (X i) ᵥ* A = 0 := by
      have := congrFun hXA i
      rw [Matrix.mul_apply_eq_vecMul] at this
      exact this
    have h2 : p (X i) = X i := hpfix _ h1
    rw [Matrix.mul_apply_eq_vecMul, hpE, h2]
  · have hEA : E * A = 0 := by
      funext i
      rw [Matrix.mul_apply_eq_vecMul, hrow i]
      exact hφp (Pi.single i (1 : R))
    calc X * A = (X * E) * A := by rw [hXE]
      _ = X * (E * A) := by rw [mul_assoc]
      _ = 0 := by rw [hEA, mul_zero]

/-- **Lam (7.63), main half**, with no Morita theory: if every matrix ring `Mₙ(R)` is left
Rickart then `R` is left semihereditary.  Given a f.g. left ideal `I = R a₀ + ⋯ + R aₘ`, put the
generators in the first column of a matrix `A`; the left annihilator of `A` being generated by an
idempotent means that `ker (v ↦ ∑ vᵢ aᵢ)` is a direct summand of `Rⁿ`, and `I` is the
complement. -/
theorem isLeftSemihereditaryRing_of_isLeftRickartRing_matrix
    (h : ∀ n : ℕ, IsLeftRickartRing (Matrix (Fin n) (Fin n) R)) : IsLeftSemihereditaryRing R := by
  intro I hI
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  match n, a, ha with
  | 0, a, ha =>
    have : I = ⊥ := by
      rw [← ha]
      simp [Set.range_eq_empty]
    subst this
    have : Subsingleton ((⊥ : Ideal R) : Type u) := ⟨fun x y => Subtype.ext (by
      rw [(Submodule.mem_bot R).mp x.property, (Submodule.mem_bot R).mp y.property])⟩
    infer_instance
  | (m + 1), a, ha =>
    classical
    set A : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of (fun i j => if j = 0 then a i else 0)
      with hA_def
    obtain ⟨E, hE, hEiff⟩ := h (m + 1) A
    have hEA : E * A = 0 := (hEiff E).mpr hE.eq
    have hfix : ∀ v : Fin (m + 1) → R, v ᵥ* A = 0 → v ᵥ* E = v := by
      intro v hv
      have hX : (Matrix.of fun _ => v : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * A = 0 := by
        funext i
        rw [Matrix.mul_apply_eq_vecMul]
        exact hv
      have h2 := congrFun ((hEiff _).mp hX) 0
      rw [Matrix.mul_apply_eq_vecMul] at h2
      exact h2
    -- the linear maps
    set p : (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) := vecMulLinear (m + 1) E with hp_def
    set ψ : (Fin (m + 1) → R) →ₗ[R] R :=
      (LinearMap.proj (0 : Fin (m + 1))).comp (vecMulLinear (m + 1) A) with hψ_def
    have hψ_apply : ∀ v : Fin (m + 1) → R, ψ v = ∑ i, v i * a i := by
      intro v
      change (v ᵥ* A) 0 = _
      simp [Matrix.vecMul, dotProduct, hA_def]
    have hψker : ∀ v : Fin (m + 1) → R, ψ v = 0 → v ᵥ* A = 0 := by
      intro v hv
      funext j
      by_cases hj : j = 0
      · subst hj; exact hv
      · simp [Matrix.vecMul, dotProduct, hA_def, hj]
    have hprange : ∀ v : Fin (m + 1) → R, ψ (p v) = 0 := by
      intro v
      have : (v ᵥ* E) ᵥ* A = 0 := by
        rw [Matrix.vecMul_vecMul, hEA]
        simp
      change ((v ᵥ* E) ᵥ* A) 0 = 0
      rw [this]
      rfl
    have hpfix : ∀ v : Fin (m + 1) → R, ψ v = 0 → p v = v := fun v hv => hfix v (hψker v hv)
    -- `I` is the range of `ψ`
    have hIrange : LinearMap.range ψ = I := by
      rw [← ha]
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [hψ_apply]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i (1 : R), ?_⟩
        rw [hψ_apply]
        simp [Pi.single_apply]
    -- the complement `C = range (1 - p)`
    set π : (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) := LinearMap.id - p with hπ_def
    set C : Submodule R (Fin (m + 1) → R) := LinearMap.range π with hC_def
    set ψ' : (Fin (m + 1) → R) →ₗ[R] I := LinearMap.codRestrict I ψ (fun v => hIrange ▸ ⟨v, rfl⟩)
      with hψ'_def
    have hψC : Function.Bijective (ψ'.comp C.subtype) := by
      constructor
      · rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩ hvw
        have h1 : ψ (π v) = ψ (π w) := congrArg Subtype.val hvw
        have hz : ψ (π v - π w) = 0 := by rw [map_sub, h1, sub_self]
        have hz2 : p (π v - π w) = π v - π w := hpfix _ hz
        have hpπ : ∀ u, p (π u) = 0 := by
          intro u
          change p (u - p u) = 0
          rw [map_sub]
          have : p (p u) = p u := by
            change (u ᵥ* E) ᵥ* E = u ᵥ* E
            rw [Matrix.vecMul_vecMul, hE.eq]
          rw [this, sub_self]
        rw [map_sub, hpπ, hpπ, sub_self] at hz2
        exact Subtype.ext (sub_eq_zero.mp hz2.symm)
      · rintro ⟨y, hy⟩
        obtain ⟨v, rfl⟩ := hIrange ▸ hy
        refine ⟨⟨π v, ⟨v, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change ψ (v - p v) = ψ v
        rw [map_sub, hprange, sub_zero]
    set eq : C ≃ₗ[R] I := LinearEquiv.ofBijective (ψ'.comp C.subtype) hψC with heq_def
    refine Module.Projective.of_split (M := Fin (m + 1) → R)
      (C.subtype.comp (eq.symm : I →ₗ[R] C)) ψ' ?_
    refine LinearMap.ext fun y => ?_
    have : (ψ'.comp C.subtype) (eq.symm y) = y := eq.apply_symm_apply y
    simpa using this

end MatrixRickart

section MatrixOrthogonallyFinite

/-- Right multiplication by `a`, as an `R`-linear endomorphism of a ring `S` on which `R` acts
compatibly. -/
def mulRightₗ (R : Type u) [Ring R] {S : Type v} [Ring S] [Module R S] [IsScalarTower R S S]
    (a : S) : S →ₗ[R] S where
  toFun x := x * a
  map_add' x y := add_mul x y a
  map_smul' r x := smul_mul_assoc r x a

/-- If a ring `S` has finite uniform dimension as a module over some ring `R` acting compatibly
on it, then `S` is orthogonally finite: an infinite orthogonal family of nonzero idempotents
`fₙ` gives the infinite independent family of nonzero `R`-submodules `S fₙ`. -/
theorem orthogonallyFinite_of_hasFiniteUniformDimension {R : Type u} [Ring R] {S : Type v}
    [Ring S] [Module R S] [IsScalarTower R S S] (h : HasFiniteUniformDimension R S) :
    OrthogonallyFinite S := by
  rintro ⟨f, hf, hf0⟩
  refine h ⟨fun n => LinearMap.range (mulRightₗ R (f n)), fun n hbot => hf0 n ?_, ?_⟩
  · have hbot' : LinearMap.range (mulRightₗ R (f n)) = ⊥ := hbot
    have hmem : f n ∈ LinearMap.range (mulRightₗ R (f n)) := ⟨f n, (hf.idem n).eq⟩
    rw [hbot', Submodule.mem_bot] at hmem
    exact hmem
  · intro n
    rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    have hker : (⨆ m, ⨆ _ : m ≠ n, LinearMap.range (mulRightₗ R (f m)))
        ≤ LinearMap.ker (mulRightₗ R (f n)) := by
      refine iSup_le fun m => iSup_le fun hmn => ?_
      rintro _ ⟨x, rfl⟩
      change x * f m * f n = 0
      rw [mul_assoc, hf.ortho hmn, mul_zero]
    have h0 : y * f n = 0 := hker hy2
    have hfix : y * f n = y := by
      obtain ⟨x, hx⟩ := hy1
      rw [← hx]
      change x * f n * f n = x * f n
      rw [mul_assoc, (hf.idem n).eq]
    rw [Submodule.mem_bot, ← hfix, h0]

/-- `Matrix.of` as a linear equivalence (the two `Module` instances are definitionally the Pi
ones, but Lean will not unify them without help). -/
def matrixLinearEquiv (R : Type u) [Ring R] (n : ℕ) :
    (Fin n → Fin n → R) ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := Matrix.of
  invFun := Matrix.of.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite uniform dimension **does** pass to matrix rings (Lam (6.62)), so it makes every
`Mₙ(R)` orthogonally finite. -/
theorem orthogonallyFinite_matrix_of_hasFiniteUniformDimension {R : Type u} [Ring R]
    (h : HasFiniteUniformDimension R R) (n : ℕ) :
    OrthogonallyFinite (Matrix (Fin n) (Fin n) R) :=
  orthogonallyFinite_of_hasFiniteUniformDimension (R := R)
    (hasFiniteUniformDimension_congr (matrixLinearEquiv R n)
      (hasFiniteUniformDimension_pi_fin (hasFiniteUniformDimension_pi_fin h n) n))

/-- The entries of a power of a matrix with entries in a two-sided ideal `J` lie in the
corresponding power of `J`. -/
theorem matrix_pow_entries_mem {R : Type u} [Ring R] {J : Ideal R} [J.IsTwoSided] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j, M i j ∈ J) :
    ∀ (k : ℕ) (i j), (M ^ (k + 1)) i j ∈ J ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [zero_add, Submodule.pow_one, pow_one]
    exact hM i j
  | succ k ih =>
    intro i j
    have hmul : (M ^ (k + 1 + 1)) i j = ∑ l, M i l * (M ^ (k + 1)) l j := by
      rw [pow_succ']
      exact Matrix.mul_apply
    rw [hmul, Ideal.IsTwoSided.pow_succ]
    exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_mul (hM i l) (ih l j)

/-- Semiprimarity **also** passes to matrix rings, so it too makes every `Mₙ(R)` orthogonally
finite: idempotents survive the reduction `Mₙ(R) → Mₙ(R ⧸ J(R))` because `Mₙ(J(R))` is nil, and
`R ⧸ J(R)` is semisimple, hence Noetherian, so `Mₙ(R ⧸ J(R))` has finite uniform dimension. -/
theorem orthogonallyFinite_matrix_of_isSemiprimaryRing {R : Type u} [Ring R]
    (hR : IsSemiprimaryRing R) (n : ℕ) : OrthogonallyFinite (Matrix (Fin n) (Fin n) R) := by
  classical
  have := hR
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  have hquot : OrthogonallyFinite (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) := by
    refine orthogonallyFinite_matrix_of_hasFiniteUniformDimension ?_ n
    have : IsNoetherianRing (R ⧸ Ring.jacobson R) := inferInstance
    exact hasFiniteUniformDimension_of_wellFoundedGT inferInstance
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  have hk1 : (Ring.jacobson R) ^ (k + 1) = ⊥ := by
    rw [Ideal.IsTwoSided.pow_succ, hk]
    simp
  rintro ⟨f, hf, hf0⟩
  refine hquot ⟨fun m => (Ideal.Quotient.mk (Ring.jacobson R)).mapMatrix (f m),
    ⟨fun m => ?_, fun i j hij => ?_⟩, fun m hm => hf0 m ?_⟩
  · change _ * _ = _
    rw [← map_mul, (hf.idem m).eq]
  · change _ * _ = _
    rw [← map_mul, hf.ortho hij, map_zero]
  · -- the reduction of `f m` vanishes, so all its entries lie in `J`, so `f m = (f m) ^ (k+1) = 0`
    have hentry : ∀ i j, (f m) i j ∈ Ring.jacobson R := by
      intro i j
      have := congrFun (congrFun hm i) j
      exact (Ideal.Quotient.eq_zero_iff_mem).mp this
    have hpow := matrix_pow_entries_mem (J := Ring.jacobson R) hentry k
    have hfm : f m = (f m) ^ (k + 1) := (IsIdempotentElem.pow_succ_eq k (hf.idem m)).symm
    funext i j
    rw [hfm]
    have := hpow i j
    rw [hk1] at this
    simpa using this

end MatrixOrthogonallyFinite

section Small

variable {R : Type u} [Ring R]

/-- **Small's Theorem** (L. W. Small, *Semihereditary rings*, Bull. AMS **73** (1967) 656–658;
Lam, *Lectures on Modules and Rings* (7.64)): if every matrix ring over `R` is orthogonally
finite then left semihereditary implies right semihereditary.

The chain is Lam's: `R` left semihereditary makes every `Mₙ(R)` left Rickart (7.63); Small's
(7.55) upgrades that to Baer, hence right Rickart, using orthogonal finiteness of `Mₙ(R)`; and
(7.63) read in `Mₙ(Rᵐᵒᵖ) ≅ Mₙ(R)ᵐᵒᵖ` gives right semihereditary. -/
theorem isLeftSemihereditaryRing_op_of_orthogonallyFinite (hR : IsLeftSemihereditaryRing R)
    (horth : ∀ n : ℕ, OrthogonallyFinite (Matrix (Fin n) (Fin n) R)) :
    IsLeftSemihereditaryRing Rᵐᵒᵖ := by
  refine isLeftSemihereditaryRing_of_isLeftRickartRing_matrix fun n => ?_
  have h1 : IsLeftRickartRing (Matrix (Fin n) (Fin n) R) := isLeftRickartRing_matrix hR n
  have h2 : IsRightRickartRing (Matrix (Fin n) (Fin n) R) :=
    IsRightBaerRing.isRightRickartRing (isRightBaerRing_of_isLeftRickartRing h1 (horth n))
  exact IsLeftRickartRing.congr (RingEquiv.mopMatrix (m := Fin n) (α := R)).symm
    (IsRightRickartRing.op h2)

/-- The mirror image of `isLeftSemihereditaryRing_op_of_orthogonallyFinite`: **right**
semihereditary plus orthogonal finiteness of all matrix rings gives **left** semihereditary.
This is the form DART's `LOG_000263` and `LOG_000190` need. -/
theorem isLeftSemihereditaryRing_of_op_of_orthogonallyFinite
    (hR : IsLeftSemihereditaryRing Rᵐᵒᵖ)
    (horth : ∀ n : ℕ, OrthogonallyFinite (Matrix (Fin n) (Fin n) R)) :
    IsLeftSemihereditaryRing R := by
  have horth' : ∀ n : ℕ, OrthogonallyFinite (Matrix (Fin n) (Fin n) Rᵐᵒᵖ) := fun n =>
    OrthogonallyFinite.congr (RingEquiv.mopMatrix (m := Fin n) (α := R)).symm
      (OrthogonallyFinite.op (horth n))
  have h := isLeftSemihereditaryRing_op_of_orthogonallyFinite hR horth'
  exact P71.well_defined (RingEquiv.opOp R).symm h

end Small

section Hereditary

variable {R : Type u} [Ring R]

/-- **Relation lifting over a left semihereditary ring.**  Given `y : Fin m → R` and a relation
`∑ vₜ yₜ = 0`, the relation is "generated by relations independent of `v`": there is a matrix `E`
whose rows are themselves relations (`∑ₛ Eᵤₛ yₛ = 0`) and which fixes every relation vector
(`v ᵥ* E = v`).

This is the equational criterion for flatness, obtained here directly from projectivity of the
f.g. left ideal `∑ R yₜ`: the kernel of `v ↦ ∑ vₜ yₜ` is a direct summand of `Rᵐ`, and `E` is
the matrix of the projection onto it. -/
theorem exists_matrix_of_relation (hR : IsLeftSemihereditaryRing R) {m : ℕ} (y : Fin m → R) :
    ∃ E : Matrix (Fin m) (Fin m) R,
      (∀ u, ∑ s, E u s * y s = 0) ∧
      (∀ v : Fin m → R, (∑ t, v t * y t) = 0 → ∀ s, ∑ t, v t * E t s = v s) := by
  set ψ : (Fin m → R) →ₗ[R] R :=
    { toFun := fun v => ∑ t, v t * y t
      map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    with hψ_def
  have hψ_apply : ∀ v, ψ v = ∑ t, v t * y t := fun _ => rfl
  have hrange : (LinearMap.range ψ).FG := Module.Finite.iff_fg.mp (Module.Finite.range ψ)
  have hproj : Module.Projective R (LinearMap.range ψ) := hR _ hrange
  obtain ⟨t', ht'⟩ := Module.projective_lifting_property ψ.rangeRestrict
    (LinearMap.id : LinearMap.range ψ →ₗ[R] LinearMap.range ψ) ψ.surjective_rangeRestrict
  have ht'' : ∀ z : LinearMap.range ψ, ψ.rangeRestrict (t' z) = z := fun z =>
    congrArg (fun g => g z) ht'
  set p : (Fin m → R) →ₗ[R] (Fin m → R) := LinearMap.id - t'.comp ψ.rangeRestrict with hp_def
  have hp_apply : ∀ v, p v = v - t' (ψ.rangeRestrict v) := fun _ => rfl
  have hψp : ∀ v, ψ (p v) = 0 := by
    intro v
    have h : ψ (t' (ψ.rangeRestrict v)) = ψ v := congrArg Subtype.val (ht'' (ψ.rangeRestrict v))
    rw [hp_apply, map_sub, h, sub_self]
  have hpfix : ∀ v, ψ v = 0 → p v = v := by
    intro v hv
    have h1 : ψ.rangeRestrict v = 0 := Subtype.ext hv
    rw [hp_apply, h1, map_zero, sub_zero]
  refine ⟨(fun i j => p (Pi.single i (1 : R)) j : Matrix (Fin m) (Fin m) R), fun u => ?_,
    fun v hv s => ?_⟩
  · exact hψp (Pi.single u (1 : R))
  · have := congrFun (vecMul_matrixOf m p v) s
    rw [hpfix v hv] at this
    simpa [Matrix.vecMul, dotProduct] using this

/-- **The flatness step, done by hand.**  If `R` is left semihereditary, `I` is a left ideal and
`π : P →ₗ[R] I` is any map from any module, then every element of `ker π` that lies in `J • P`
already lies in `J • ker π`, for any two-sided ideal `J`.

Writing `x = ∑ jₜ • pₜ` with `jₜ ∈ J`, the images `yₜ = π pₜ` satisfy `∑ jₜ yₜ = 0` in `R`;
`exists_matrix_of_relation` produces `E`, and then `kᵤ = ∑ₛ Eᵤₛ • pₛ` lies in `ker π` while
`x = ∑ᵤ jᵤ • kᵤ`. -/
theorem ker_inf_smul_le_smul_ker (hR : IsLeftSemihereditaryRing R)
    {P : Type v} [AddCommGroup P] [Module R P] {I : Ideal R} (π : P →ₗ[R] I)
    (J : Ideal R) [J.IsTwoSided] :
    LinearMap.ker π ⊓ (J • (⊤ : Submodule R P)) ≤ J • LinearMap.ker π := by
  classical
  rintro x ⟨hxK, hxJ⟩
  -- a finite representation of `x` as a `J`-combination
  have htop : (⊤ : Submodule R P) = Submodule.span R (Set.range (id : P → P)) := by
    simp [Set.range_id]
  have hxJ' : x ∈ J • Submodule.span R (Set.range (id : P → P)) := by
    rw [← htop]; exact hxJ
  rw [Submodule.mem_ideal_smul_span_iff_exists_sum] at hxJ'
  obtain ⟨a, haJ, hax⟩ := hxJ'
  set sfin := a.support with hsfin
  set m := sfin.card with hm
  set σ : Fin m ≃ sfin := sfin.equivFin.symm with hσ
  set j : Fin m → R := fun t => a (σ t) with hj_def
  set pp : Fin m → P := fun t => ((σ t : P)) with hpp_def
  have hx : x = ∑ t, j t • pp t := by
    rw [← hax, Finsupp.sum]
    simp only [id_eq]
    rw [← Finset.sum_coe_sort sfin (fun q => a q • q)]
    exact (Fintype.sum_equiv σ (fun t => j t • pp t) (fun q => a q • (q : P))
      (fun t => rfl)).symm
  set y : Fin m → R := fun t => ((π (pp t) : R)) with hy_def
  have hrel : ∑ t, j t * y t = 0 := by
    have h1 : π x = 0 := hxK
    rw [hx, map_sum] at h1
    simp only [map_smul] at h1
    have h3 : ((∑ t, j t • π (pp t) : ↥I) : R) = ∑ t, j t * y t := by
      simp [hy_def]
    rw [← h3, h1, ZeroMemClass.coe_zero]
  obtain ⟨E, hErow, hEfix⟩ := exists_matrix_of_relation hR y
  set k : Fin m → P := fun u => ∑ s, E u s • pp s with hk_def
  have hkK : ∀ u, k u ∈ LinearMap.ker π := by
    intro u
    have : π (k u) = 0 := by
      apply Subtype.ext
      rw [hk_def]
      simp only [map_sum, map_smul]
      have : ((∑ s, E u s • π (pp s) : I) : R) = ∑ s, E u s * y s := by
        push_cast
        simp [hy_def]
      rw [this, hErow u]
      rfl
    exact this
  have hxk : x = ∑ u, j u • k u := by
    have hcalc : ∑ u, j u • k u = ∑ s, (∑ u, j u * E u s) • pp s := by
      simp only [hk_def, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
    rw [hcalc, hx]
    exact Finset.sum_congr rfl fun s _ => by rw [hEfix j hrel s]
  rw [hxk]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem_smul (haJ (σ u)) (hkK u)

/-- **Left perfect + left semihereditary ⟹ left hereditary.**

A left perfect ring has enough projective covers (Bass's Theorem P, (1) ⟹ (4)), so a left ideal
`I` has a projective cover `f : P ↠ I`.  Its kernel `K` is superfluous, hence contained in
`rad P = J(R) • P` (`jacobson_eq_jacobson_smul_top_of_projective`); the semihereditary hypothesis
then forces `K ≤ J(R) • K` (`ker_inf_smul_le_smul_ker`, the equational criterion for flatness
applied by hand); and Nakayama for the left T-nilpotent radical of a left perfect ring gives
`K = 0`, so `I ≅ P` is projective.

Note this is stronger than the semiprimary statement of Lam (5.72) — "left perfect" is all the
proof uses — and it avoids homological algebra entirely, which matters because Mathlib's
`Module.Flat` requires a commutative base ring and so cannot even state Bass's flat ⟹ projective
condition. -/
theorem projective_of_isLeftPerfectRing (hR : IsLeftSemihereditaryRing R)
    (hperf : IsLeftPerfectRing R) (I : Ideal R) : Module.Projective R I := by
  obtain ⟨P, _, _, f, hf⟩ := hperf.hasEnoughProjectiveCovers (I : Type u)
  have : Module.Projective R P := hf.projective
  have hK1 : LinearMap.ker f ≤ Module.jacobson R P := hf.isSuperfluous_ker.le_jacobson
  have hK2 : Module.jacobson R P = Ring.jacobson R • (⊤ : Submodule R P) :=
    jacobson_eq_jacobson_smul_top_of_projective P
  have hK3 : LinearMap.ker f ≤ Ring.jacobson R • LinearMap.ker f := fun x hx =>
    ker_inf_smul_le_smul_ker hR f (Ring.jacobson R) ⟨hx, hK2 ▸ hK1 hx⟩
  have hK4 : LinearMap.ker f = ⊥ :=
    eq_of_le_sup_smul hperf.2 bot_le (by simpa using hK3)
  have hbij : Function.Bijective f :=
    ⟨LinearMap.ker_eq_bot.mp hK4, hf.surjective⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective f hbij)

/-- **Semiprimary + left semihereditary ⟹ left hereditary**: Lam, *Lectures on Modules and
Rings* (5.72), the implication (1) ⟹ (2) of Auslander's theorem, which is what DART's
`LOG_000190` cites.  A semiprimary ring is left perfect, so this is a special case of
`projective_of_isLeftPerfectRing`. -/
theorem projective_of_isSemiprimaryRing (hR : IsLeftSemihereditaryRing R)
    (hsp : IsSemiprimaryRing R) (I : Ideal R) : Module.Projective R I :=
  haveI := hsp
  projective_of_isLeftPerfectRing hR IsSemiprimaryRing.isLeftPerfectRing I

end Hereditary

end DartLean
