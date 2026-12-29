/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.TotallySplit
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Places.CyclotomicCharacter
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.GaloisCohomology.CupProduct

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Herbrand-type index; counting equivariant maps from a lattice to a projective module.
Tate's index formula for the Herbrand quotient of a prime-order action. -/

@[expose] public section

namespace GRH

open Module Nat Submodule AddSubgroup Fint Function LinearMap Matrix MonoidAlgebra Representation

attribute [-simp] map_inv

attribute [local simp] toMatrix_apply Matrix.sum_apply bot_inf_eq finrank_quotient_eq_of_le_torsion

variable {l : ℕ} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →ₗ[ℤ] B)
  (g : B →ₗ[ℤ] C)

/-- For a linear map f : A → B, the rational number #coker f / #ker f; it is 0 if either group
is infinite. -/
noncomputable def cokerKerIndex : ℚ := Nat.card (B ⧸ f.range) / Nat.card f.ker

lemma cokerKerIndex_comp : cokerKerIndex (g ∘ₗ f) = g.range.cardQuot * ((f.range ⊔ g.ker).cardQuot /
  Nat.card (f.range ⊓ g.ker :)) / Nat.card f.ker ∧ (cokerKerIndex f ≠ 0 ∨ cokerKerIndex g ≠ 0 →
  cokerKerIndex (g ∘ₗ f) = cokerKerIndex f * cokerKerIndex g) := by
  rcases (relIndex_inf_mul_relIndex ⊥ f.range.toAddSubgroup g.ker.toAddSubgroup).symm,
    (relIndex_mul_relIndex ⊥ _ _ bot_le ((f : A →+ B).ker_le_comap (g : B →+ C).ker)).symm
  simp_all only [bot_le, inf_of_le_left, relIndex_bot_left, AddSubgroup.mem_mk,
    Submodule.mem_toAddSubmonoid, mem_ker, AddSubgroup.mem_inf, mem_range, AddSubgroup.mem_comap,
    AddMonoidHom.coe_ofClass, AddMonoidHom.mem_ker, relIndex_ker, AddSubgroup.map_comap_eq,
    AddMonoidHom.mem_range, cokerKerIndex, range_comp, ← cardQuot_apply, cardQuot,
    map_toAddSubgroup,
    index_map, cast_mul, SubmoduleElem, coe_comp, Function.comp_apply, sup_toAddSubgroup,
    Submodule.mem_inf, ← relIndex_mul_index (toAddSubgroup_mono (@le_sup_left _ _ _ g.ker)),
    relIndex_sup_left, ne_eq, div_eq_zero_iff, _root_.mul_eq_zero, cast_eq_zero, not_or]
  have rangeAgrees : (g : B →+ C).range = g.range.toAddSubgroup :=
    (LinearMap.range_toAddSubgroup g).symm
  have kerAgrees : (g : B →+ C).ker = g.ker.toAddSubgroup :=
    (LinearMap.ker_toAddSubgroup g).symm
  rw [rangeAgrees, kerAgrees]
  constructor
  · ring
  · intro h
    have relative_index : f.range.toAddSubgroup.relIndex g.ker.toAddSubgroup ≠ 0 :=
      h.elim (fun h ↦ h.1.1) (fun h ↦ h.2.2)
    have ne_cast : (f.range.toAddSubgroup.relIndex g.ker.toAddSubgroup : ℚ) ≠ 0 := by
      exact_mod_cast relative_index
    field_simp [ne_cast]

lemma cokerKerIndex_mul_of_exact (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    cokerKerIndex (l : End ℤ A) ≠ 0 → cokerKerIndex (l : End ℤ B) =
  cokerKerIndex (l : End ℤ A) * cokerKerIndex (l : End ℤ C) := by
  intro hA
  -- Multiplication by `l` on `B` factors through the range `X` of `ψ (b, a) = (l b - f a, g b)` as
  -- `B → X → B`. The first map has the index of `l` on `A`, the second that of `l` on `C`; both
  -- are read off from the exact sequence `A → B × A → B × C → C` by the first part of
  -- `cokerKerIndex_comp`.
  let ψ : B × A →ₗ[ℤ] B × C := (coprod (l : End ℤ B) (-f)).prod (g ∘ₗ fst ℤ B A)
  have exact_left : Exact (f.prod (l : End ℤ A)) ψ := by
    suffices h_iff : ∀ (b : B) (a : A),
        (l • b + -f a = 0 ∧ ∃ y : A, f y = b) ↔ ∃ y : A, f y = b ∧ l • f y = f a by
      simpa [Exact, ψ, h _, ← hf.eq_iff] using h_iff
    grind
  have exact_right : Exact ψ (coprod (-g) (l : End ℤ C)) := by
    -- If `g b = l • g x`, then `l • x - b` lies in the range of `f`; take `b' = x`.
    have h_iff (b x : B) :
        -g b + l • g x = 0 ↔ ∃ b' : B, (∃ a : A, l • b' + -f a = b) ∧ g b' = g x := by
      grind [Exact, h (l • x - b)]
    simpa [Exact, ψ, hg.forall] using h_iff
  let α : B →ₗ[ℤ] ψ.range := ψ.rangeRestrict ∘ₗ inl ℤ B A
  let β : ψ.range →ₗ[ℤ] B := fst ℤ B C ∘ₗ ψ.range.subtype
  have h_factor : (l : End ℤ B) = β ∘ₗ α := by aesop
  -- Write `l = snd ∘ (f, l)` on `A`: both indices compare `B × 0` with `ker ψ` inside `B × A`.
  have idx_α : cokerKerIndex (l : End ℤ A) = cokerKerIndex α := by
    rw [← LinearMap.snd_comp_prod f (l : End ℤ A),
      (cokerKerIndex_comp (f.prod (l : End ℤ A)) (snd ℤ B A)).left,
      (cokerKerIndex_comp (inl ℤ B A) ψ.rangeRestrict).left]
    simp_all [α, exact_iff, range_inl, ← ker_eq_bot, sup_comm, inf_comm]
  -- Write `l = coprod (-g) l ∘ inr` on `C`: both compare `0 × C` with `range ψ` in `B × C`.
  have idx_β : cokerKerIndex (l : End ℤ C) = cokerKerIndex β := by
    rw [← coprod_inr (-g) (l : End ℤ C),
      (cokerKerIndex_comp (inr ℤ B C) (coprod (-g) (l : End ℤ C))).left,
      (cokerKerIndex_comp ψ.range.subtype (fst ℤ B C)).left]
    simp_all [β, exact_iff, range_inr, ← range_eq_top, range_coprod, sup_comm, inf_comm]
  -- The index is multiplicative in `l = β ∘ α`, since `α` has nonzero index.
  rw [idx_α, idx_β, h_factor]
  exact (cokerKerIndex_comp α β).right (.inl (by rwa [← idx_α]))

/-- If f : A → B has finite kernel and cokernel, then #(A/lA) / #A[l] = #(B/lB) / #B[l], each
side read as 0 when one of its groups is infinite. -/
lemma cokerKerIndex_natCast_eq_of_ne_zero (h : cokerKerIndex f ≠ 0) : cokerKerIndex (l : End ℤ A) =
  cokerKerIndex (l : End ℤ B) := by
  have commute : (l : End ℤ B) ∘ₗ f = f ∘ₗ (l : End ℤ A) := by
    ext x
    simp
  apply mul_right_cancel₀ h
  calc
    cokerKerIndex (l : End ℤ A) * cokerKerIndex f =
        cokerKerIndex (f ∘ₗ (l : End ℤ A)) := ((cokerKerIndex_comp _ _).2 (Or.inr h)).symm
    _ = cokerKerIndex ((l : End ℤ B) ∘ₗ f) := congrArg cokerKerIndex commute.symm
    _ = cokerKerIndex (l : End ℤ B) * cokerKerIndex f :=
      ((cokerKerIndex_comp _ _).2 (Or.inl h)).trans (mul_comm _ _)

variable [NeZero l] [Module.Finite ℤ A]

lemma cokerKerIndex_eq_pow_finrank : cokerKerIndex (l : End ℤ A) ≠ 0 ∧ cokerKerIndex (l : End ℤ A) =
  l ^ finrank ℤ A := by erw [cokerKerIndex_natCast_eq_of_ne_zero
  (torsion ..).mkQ (by simp [cokerKerIndex, card_pos.ne', finite_of_fg_torsion]), cokerKerIndex,
  ← index_eq_card, index_range_nsmul]; simp [NeZero.ne, ← natCast_zsmul, SubmoduleElem]

section EquivariantCount

open Polynomial

variable {l : ℕ} {Δ V : Type} [Group Δ] [Fintype Δ] [AddCommGroup V] [Fact l.Prime]
  {σ : Representation ℤ Δ V} {τ : V →+ V}

/-- Let `L` be a free `ℤ`-module of finite rank with basis `b` and `Δ`-action `ρ`, and `V` an
`𝔽_l`-space (`l` prime) with basis `c` and `Δ`-action `σ`. If `τ` satisfies
`∑ g, σ g ∘ τ ∘ σ g⁻¹ = id` (`hτ`), the averaging operator `π f = ∑ g, σ g ∘ τ ∘ f ∘ ρ g⁻¹` projects
`Hom(L, V)` onto the equivariant maps. So their number is `l ^ m`, with `m` the multiplicity of `1`
as a root modulo `l` of the characteristic polynomial of an integral lift of `π`, built from the
transposed matrices of `ρ g⁻¹` and integral lifts `T g` of the matrices of `σ g ∘ τ`. -/
private lemma card_invariants_linHom (l : ℕ)
    (hτ : ∀ a : V, ∑ g : Δ, σ g (τ (σ g⁻¹ a)) = a) [Module (ZMod l) V]
    {ι κ L : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [AddCommGroup L] [Fact l.Prime]
    (c : Basis κ (ZMod l) V) {T : Δ → Matrix κ κ ℤ}
    (hT : ∀ (g : Δ) (i j : κ), T g i j = c.repr (σ g (τ (c j))) i) (b : Basis ι ℤ L)
    (ρ : Representation ℤ Δ L) :
    Nat.card (linHom ρ σ).invariants =
      Nat.card (ZMod l) ^
        ((∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).charpoly.map
            (algebraMap ℤ (ZMod l))).rootMultiplicity 1 := by
  classical
  -- The matrix of `π` in the basis `e` built from `b` and `c` is the integral lift modulo `l`.
  let π : (L →ₗ[ℤ] V) →ₗ[ZMod l] L →ₗ[ℤ] V :=
    ((∑ g, ρ.linHom σ g) ∘ₗ .compRight ℤ τ.toIntLinearMap).toAddMonoidHom.toZModLinearMap l
  let e : Basis (ι × κ) (ZMod l) (L →ₗ[ℤ] V) :=
    ((Pi.basis fun _ ↦ c).reindex (.sigmaEquivProd ι κ)).map (b.constr (ZMod l))
  have matrix_eq : (∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).map (algebraMap ℤ (ZMod l)) =
      toMatrix e e π := by
    aesop (add simp Pi.single_apply) (add simp [Matrix.sum_apply, toMatrix_apply])
  have h_finite_hom : Module.Finite (ZMod l) (L →ₗ[ℤ] V) := Module.Finite.of_basis e
  have h_π_fixed (x : L →ₗ[ℤ] V) (hx : x ∈ (linHom ρ σ).invariants) : π x = x := by
    ext y
    simp_all [π, isIntertwiningMap_iff]
  have π_mem (x : L →ₗ[ℤ] V) : π x ∈ (linHom ρ σ).invariants := fun g ↦ self_norm_apply _ g _
  -- If `(π - 1) ^ (k + 1)` kills `x`, then `π x - x` is invariant by induction, hence so is `x`.
  have mem_of_pow (k : ℕ) (x : L →ₗ[ℤ] V)
      (hx : ((π - (1 : ZMod l) • 1 : End (ZMod l) (L →ₗ[ℤ] V)) ^ k) x = 0) :
      x ∈ (linHom ρ σ).invariants := by
    induction k generalizing x with
    | zero => simp_all
    | succ k ih =>
      simpa using sub_mem (π_mem x) (ih (π x - x) (by simpa [pow_succ] using hx))
  -- So the invariants are the generalised eigenspace of `π` for the eigenvalue `1`.
  rw [← charpoly_map, matrix_eq, π.charpoly_toMatrix, ← finrank_maxGenEigenspace_eq,
    ← natCard_eq_pow_finrank]
  congr! 3 with x
  rw [End.mem_maxGenEigenspace]
  exact ⟨fun hx ↦ ⟨1, by simp [h_π_fixed x hx]⟩, fun ⟨k, hk⟩ ↦ mem_of_pow k x hk⟩

/-- Let `Δ` act on the lattice `L` by `ρ` and suppose that some real basis `γ` of `Hom(L, ℝ)` is
permuted as `Δ` permutes `Z`. For integral matrices `T g`, the sum of the Kronecker products of
the transposed matrices of `ρ g⁻¹` with `T g` then has the same characteristic polynomial as the
same sum for the permutation representation on `ℤ[Z]`. -/
private lemma charpoly_sum_kronecker_eq_of_perm {Δ Z ι κ L : Type} [Group Δ] [Fintype Δ]
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype Z] [DecidableEq Z] [MulAction Δ Z] [AddCommGroup L] (b : Basis ι ℤ L)
    (ρ : Representation ℤ Δ L) (γ : Basis Z ℝ (L →ₗ[ℤ] ℝ))
    (hγ : ∀ (g : Δ) (z : Z), (ρ g⁻¹).lcomp ℝ ℝ (γ z) = γ (g • z)) (T : Δ → Matrix κ κ ℤ) :
    (∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).charpoly =
      (∑ g : Δ, (toMatrix (MonoidAlgebra.basis Z ℤ) (MonoidAlgebra.basis Z ℤ)
        (ofMulAction ℤ Δ Z g⁻¹))ᵀ.kronecker (T g)).charpoly := by
  classical
  -- Both are matrices of one real operator `Φ`, taking on the first tensor factor the basis dual
  -- to `b` or the basis `γ`.
  let Φ : Module.End ℝ (TensorProduct ℝ (L →ₗ[ℤ] ℝ) (κ → ℝ)) :=
    ∑ g, TensorProduct.map (lcomp ℝ ℝ (ρ g⁻¹)) (toLin' ((T g).map (algebraMap ℤ ℝ)))
  simp_rw [← (Polynomial.map_injective _ (algebraMap ℤ ℝ).injective_int).eq_iff, ← charpoly_map]
  let e_b := ((Pi.basisFun ℝ ι).map (b.constr ℝ)).tensorProduct (Pi.basisFun ℝ κ)
  let e_γ := γ.tensorProduct (Pi.basisFun ℝ κ)
  have h_mat_b : (∑ g, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).map (algebraMap ℤ ℝ) =
      toMatrix e_b e_b Φ := by
    ext ⟨⟩ ⟨⟩
    simp [e_b, Φ, Pi.single_apply, mul_comm, Matrix.sum_apply, toMatrix_apply]
  have h_mat_γ : (∑ g, (toMatrix (MonoidAlgebra.basis Z ℤ) (MonoidAlgebra.basis Z ℤ)
      (ofMulAction ℤ Δ Z g⁻¹))ᵀ.kronecker (T g)).map (algebraMap ℤ ℝ) = toMatrix e_γ e_γ Φ := by
    ext ⟨⟩ ⟨⟩
    simp [e_γ, Φ, mul_comm, hγ, basis, Finsupp.single_apply, eq_inv_smul_iff, eq_comm,
      Matrix.sum_apply, toMatrix_apply]
  have : Module.Finite ℝ (L →ₗ[ℤ] ℝ) := Module.Finite.of_basis γ
  rw [h_mat_b, h_mat_γ, Φ.charpoly_toMatrix, Φ.charpoly_toMatrix]

end EquivariantCount

/-- Let a finite group Δ act on a finite set Z, a finitely generated abelian group C and a finite
projective 𝔽_l[Δ]-module B (∑ gτg⁻¹ = 1). If an equivariant C → ℝ^Z has full rank and rank C ≤ #Z,
then #Hom_Δ(C/torsion, B) = #Map_Δ(Z, B). -/
lemma card_hom_lattice_eq_card_equivariant (l : ℕ) [NeZero l] [Module.Finite ℤ C] {Δ Z : Type}
  [Group Δ] [Fintype Δ] [Finite
  B] [MulAction Δ Z] [Fact l.Prime] {σ : Representation ℤ Δ B} {τ : B →+ B} (hτ : ∀ a, ∑ g, σ g (τ
  (σ g⁻¹ a)) = a) [Module (ZMod l) B] {ρ} {Λ : Z → C →ₗ[ℤ] ℝ} (h : ∀ g z y, Λ z (ρ g⁻¹ y) = Λ (g •
  z) y) (hi : LinearIndependent ℝ Λ) (hr : finrank ℤ C ≤ .card Z) : Nat.card {f : IntertwiningMap
  ρ σ // torsion ℤ C ≤ ker f.toLinearMap} = .card {F : Z → B // ∀ g z, F (g • z) = σ g (F z)} := by
  classical
  -- Both sides count invariants of `Hom(L, B)`, for `L = C / torsion` and for `L = ℤ[Z]`. The two
  -- integral matrices of `card_invariants_linHom` become conjugate over `ℝ`.
  let c := finBasis (ZMod l) B
  let T (g : Δ) : Matrix (Fin (finrank (ZMod l) B)) (Fin (finrank (ZMod l) B)) ℤ :=
    of fun i j ↦ (c.repr (σ g (τ (c j))) i).val
  have hT (g : Δ) (i j : Fin (finrank (ZMod l) B)) : T g i j = c.repr (σ g (τ (c j))) i := by
    simp [T]
  -- `ρ` keeps torsion, and the forms `Λ z` kill it, as `ℝ` has no torsion.
  have h_smul_zero (g : Δ) (x : C) : ∀ a : nonZeroDivisors ℤ, a • x = 0 → a • ρ g x = 0 := by
    simp_all [← map_smul]
  have h_torsion_ker (z : Z) : torsion ℤ C ≤ (Λ z).ker := by
    rintro y ⟨a, h_smul⟩
    simpa [Submonoid.smul_def] using congrArg (Λ z) h_smul
  let ρ' : Representation ℤ Δ (C ⧸ torsion ℤ C) :=
    ρ.quotient (torsion ℤ C) fun g x ↦ Exists.imp (h_smul_zero g x)
  -- So the forms `Λ z` descend to independent forms on `C / torsion`.
  let Λ' (z : Z) : C ⧸ torsion ℤ C →ₗ[ℤ] ℝ := liftQ _ (Λ z) (h_torsion_ker z)
  have indep : LinearIndependent ℝ Λ' := hi.of_comp (lcomp ℝ ℝ (mkQ _))
  have : Finite Z := indep.finite
  let := Fintype.ofFinite Z
  -- By `hr` they are a basis `γ` of `Hom(C / torsion, ℝ)`, and `Δ` permutes it as it does `Z`.
  let γ : Basis Z ℝ (C ⧸ torsion ℤ C →ₗ[ℤ] ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' Λ' indep (indep.fintype_card_le_finrank.antisymm
      (by simp_all [finrank_linearMap, finrank_quotient_eq_of_le_torsion]))
  have γ_perm (g : Δ) (z : Z) : (ρ' g⁻¹).lcomp ℝ ℝ (γ z) = γ (g • z) := by
    -- On the class of `y : C` both sides are `Λ z (ρ g⁻¹ y) = Λ (g • z) y`.
    ext y
    have h_ρ'_mk : ρ' g⁻¹ (Submodule.Quotient.mk y) = Submodule.Quotient.mk (ρ g⁻¹ y) := rfl
    simpa [γ, Λ', h_ρ'_mk] using h g z y
  let b := finBasis ℤ (C ⧸ torsion ℤ C)
  let b₀ := MonoidAlgebra.basis Z ℤ
  let ρ₀ : Representation ℤ Δ (MonoidAlgebra ℤ Z) := ofMulAction ℤ Δ Z
  -- An equivariant map on `C` that kills the torsion is an equivariant map on `C / torsion`.
  let descend :
      {f : IntertwiningMap ρ σ // torsion ℤ C ≤ ker f.toLinearMap} ≃ IntertwiningMap ρ' σ :=
    { toFun f := ⟨liftQ (torsion ℤ C) f.val.toLinearMap f.property,
        fun g ↦ linearMap_qext _ (f.val.isIntertwining' g)⟩
      invFun x := ⟨x.comp ⟨mkQ (torsion ℤ C), fun _ ↦ rfl⟩, le_comap_mkQ _ x.toLinearMap.ker⟩ }
  calc
    _ = Nat.card (linHom ρ' σ).invariants :=
      card_congr (descend.trans (invariantsEquivIntertwiningMap ρ' σ).symm.toEquiv)
    _ = Nat.card (linHom ρ₀ σ).invariants := by
      rw [card_invariants_linHom l hτ c hT b, card_invariants_linHom l hτ c hT b₀,
        charpoly_sum_kronecker_eq_of_perm b ρ' γ γ_perm T]
    -- An equivariant map on `ℤ[Z]` is given by its values on the basis `Z`.
    _ = Nat.card {F : Z → B // ∀ (g : Δ) (z : Z), F (g • z) = σ g (F z)} := by
      refine card_congr ((b₀.constr ℕ).symm.subtypeEquiv fun F ↦ ?_)
      -- Invariance under every `g⁻¹`, read on the basis, is equivariance of the values.
      refine inv_surjective.forall.trans ?_
      simp [b₀, ρ₀, MonoidAlgebra.lhom_ext'_iff, LinearMap.ext_ring_iff, inv_apply_eq_iff]

open End Polynomial GeneralLinearGroup IsCyclotomicExtension QuotientGroup

/-- Tate's index formula: let σ^l = 1 on B, l prime, C → B → B → C (j, σ − 1, s) exact, j
injective, sj = l. With q_A = #(A/lA)/#A[l] and q_C ≠ 0, [C : sB]^{l−1}
q_B = q_C^l. -/
lemma Tate.index_formula {B C} [AddCommGroup B] [AddCommGroup C] (s : B →ₗ[ℤ] C)
  (j : C →ₗ[ℤ] B) {l : ℕ} [Fact l.Prime] (σ : End ℤ B) (iV : cokerKerIndex (l : End ℤ C) ≠ 0) (hσ :
  σ ^ l = 1) (hj : Injective j) (h0 : Exact j ⇑(σ - 1)) (h1 : Exact ⇑(σ - 1) s) (e : s ∘ₗ j = l) :
  s.range.cardQuot ^ (l - 1) * cokerKerIndex (l : End ℤ B) = cokerKerIndex (l : End ℤ C) ^ l := by
  let t := (σ - 1).rangeRestrict ∘ₗ (σ - 1).range.subtype
  obtain ⟨z, this : s.range.cardQuot * cokerKerIndex t = cokerKerIndex (s ∘ₗ j)⟩ :=
    zeta_spec l ℚ (cycloField l), by
    simp_all [t, SubmoduleElem, ↓cokerKerIndex_comp, exact_iff, sup_comm, inf_comm]
  obtain ⟨u, hu⟩ := (Rat.associated_zeta_sub_one_pow_prime _ z).map
    (z.integralPowerBasis.lift (σ.restrict (by simp) : End ℤ (σ - 1).range) (by
    ext ⟨_, x, ⟨⟩⟩; simpa [cyclotomic_prime, pow_restrict _, ← z.toInteger.minpoly_coe ▸
    cyclotomic_eq_minpoly z Fin.pos', hσ] using congr($(geom_sum_mul σ l) x)))
  simp only [← IsPrimitiveRoot.integralPowerBasis_gen, map_pow, map_sub, PowerBasis.lift_gen,
    map_one, map_natCast] at hu
  have H m : cokerKerIndex (t ^ m * (LinearMap.GeneralLinearGroup.toLinearEquiv u).toLinearMap) =
    cokerKerIndex t ^ m := by
    induction m with
    | zero => simp [cokerKerIndex]
    | succ m ih =>
      erw [_root_.pow_succ', mul_assoc, (cokerKerIndex_comp ..).2] <;> grind
  rw [cokerKerIndex_mul_of_exact _ _ hj (by simp_all [exact_iff]) (σ - 1).surjective_rangeRestrict
    iV, (hu ▸ H _ :), mul_left_comm, ← mul_pow, this, e, mul_pow_sub_one NeZero.out]

/-- Let f : A → G and θ : A → C be homomorphisms of abelian groups, C divisible, H a subgroup of
G. If θ is trivial on f⁻¹(H), some homomorphism χ : G → C kills H and has χ∘f = θ. -/
lemma exists_monoidHom_extend {A G C} [CommGroup A] [CommGroup G] [CommGroup C] [d : IsDivisibleBy
  (Additive C) ℤ] (f : A →* G) (θ : A →* C) H (h : ∀ a, f a ∈ H → θ a = 1) : ∃ χ : G →* C, H ≤
  χ.ker ∧ ∀ a, χ (f a) = θ a := (QZ.exists_extend ((mk' H).comp f).toAdditive θ.toAdditive
  (h · ∘ (eq_one_iff _).1)).elim (⟨_, ·.toMultiplicative.comap_ker _ |>.subst (le_comap_mk' ..), ·⟩)

end GRH
