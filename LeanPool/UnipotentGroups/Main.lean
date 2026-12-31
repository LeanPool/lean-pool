/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.UnipotentGroups.Saturated
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced
public import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Unipotent groups are successive extensions of `𝔾_a`

This file proves that, over an algebraically closed field, a smooth connected unipotent group is a
successive extension of groups `𝔾_a`. The outline of the proof is in
`LeanPool.UnipotentGroups.Defect`.

* `IsGaExtension i q`: the sequence `1 → 𝔾_a → Spec A → Spec B → 1` given by `i : B → A` and
  `q : A → O(𝔾_a)` is exact.
* `IsIteratedGaExtension`: the successive extensions of groups `𝔾_a`.
* `isIteratedGaExtension_of_unipotent`: the theorem.
-/

@[expose] public section

namespace LeanPool.UnipotentGroups

open TensorProduct Coalgebra Polynomial TauCeti

universe u

-- `B[X]` has here the structure of `polyHopf`, and not the one of a monoid algebra
attribute [-instance] AddMonoidAlgebra.instCoalgebra AddMonoidAlgebra.instBialgebra
  AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instHopfAlgebra

variable {k : Type u} [Field k]

/-- The morphisms `i : B → A` and `q : A → O(𝔾_a)` give an exact sequence of affine groups
`1 → 𝔾_a → Spec A → Spec B → 1`: `Spec A → Spec B` is faithfully flat, `𝔾_a → Spec A` is a closed
immersion, and its image is the kernel, defined by the augmentation ideal of `B`. -/
structure IsGaExtension {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] (i : B →ₐc[k] A) (q : A →ₐc[k] SymmetricAlgebra k k) : Prop where
  faithfullyFlat : (i : B →+* A).FaithfullyFlat
  surjective : Function.Surjective q
  ker_eq : RingHom.ker (q : A →+* SymmetricAlgebra k k) =
    (RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k)).map (i : B →+* A)

/-- The Hopf algebras of the successive extensions of groups `𝔾_a`: the smallest class which
contains the trivial group, is stable under isomorphisms, and contains `Spec A` if there is an
exact sequence `1 → 𝔾_a → Spec A → Spec B → 1` with `Spec B` in the class. -/
inductive IsIteratedGaExtension (k : Type u) [Field k] :
    ∀ (A : Type u) [CommRing A] [HopfAlgebra k A], Prop
  | trivial : IsIteratedGaExtension k k
  | iso {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
      (f : B →ₐc[k] A) (hf : Function.Bijective f) (hB : IsIteratedGaExtension k B) :
      IsIteratedGaExtension k A
  | extension {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
      (i : B →ₐc[k] A) (q : A →ₐc[k] SymmetricAlgebra k k) (h : IsGaExtension i q)
      (hB : IsIteratedGaExtension k B) : IsIteratedGaExtension k A

/-- The isomorphism `k[X] ≃ O(𝔾_a)` which sends `X` to `T + c`. -/
noncomputable def gaEquiv (c : k) : k[X] ≃ₐ[k] SymmetricAlgebra k k :=
  AlgEquiv.ofAlgHom (aeval (SymmetricAlgebra.ι k k 1 + algebraMap k _ c))
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton k k[X] (X - C c)))
    (SymmetricAlgebra.algHom_ext (by ext; simp [SymmetricAlgebra.lift_ι_apply]))
    (by ext; simp [SymmetricAlgebra.lift_ι_apply])

section Step

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {j : B →ₐc[k] A} {a : A} {s : B ⊗[k] B}
  (has : defect (Bialgebra.comulAlgHom k A) a = sq j s) (hinj : Function.Injective (evX j a))

variable (k) in
/-- The morphism `B[X] → O(𝔾_a)`. -/
noncomputable def toGa (a : A) : B[X] →ₐ[k] SymmetricAlgebra k k :=
  (gaEquiv (Bialgebra.counitAlgHom k A a)).toAlgHom.comp (mapAlgHom (Bialgebra.counitAlgHom k B))

theorem toGa_C (b : B) : toGa k a (C b) = algebraMap k _ (Bialgebra.counitAlgHom k B b) := by
  simp [toGa, gaEquiv]

theorem toGa_X : toGa (B := B) k a X =
    SymmetricAlgebra.ι k k 1 + algebraMap k _ (Bialgebra.counitAlgHom k A a) := by
  simp [toGa, gaEquiv]

/-- The product of the counits. -/
theorem lift_counit (x : A) : Algebra.TensorProduct.lift (Bialgebra.counitAlgHom k A)
    (Bialgebra.counitAlgHom k A) (fun _ _ ↦ Commute.all _ _) (Bialgebra.comulAlgHom k A x) =
      Bialgebra.counitAlgHom k A x := by
  have h (t : A ⊗[k] A) : Algebra.TensorProduct.lift (Bialgebra.counitAlgHom k A)
      (Bialgebra.counitAlgHom k A) (fun _ _ ↦ Commute.all _ _) t = Bialgebra.counitAlgHom k A
        (TensorProduct.lid k A ((Coalgebra.counit (R := k)).rTensor A t)) := by
    induction t with
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (h _).trans (congrArg _ ?_)
  refine (congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) x)).trans ?_
  simp

include has in
/-- The groups `Spec B[X] → Spec B` and `𝔾_a → Spec B[X]` give an extension by `𝔾_a`. -/
theorem exists_isGaExtension : letI := polyHopf has hinj;
    ∃ q : B[X] →ₐc[k] SymmetricAlgebra k k, IsGaExtension (polyIncl has hinj) q := by
  let := polyHopf has hinj
  have : Nontrivial B := (Bialgebra.counitAlgHom k B).toRingHom.domain_nontrivial
  let ε := Bialgebra.counitAlgHom k B
  let e : k := Bialgebra.counitAlgHom k A a
  have hεj (b : B) : Bialgebra.counitAlgHom k A (j b) = ε b := CoalgHomClass.counit_comp_apply j b
  have hq (t : B ⊗[k] B) : Algebra.TensorProduct.map (toGa k a) (toGa k a) (incl k B t) =
      algebraMap k _ (Algebra.TensorProduct.lift ε ε (fun _ _ ↦ Commute.all _ _) t) := by
    induction t with
    | tmul x y =>
      rw [incl_tmul, Algebra.TensorProduct.map_tmul, toGa_C, toGa_C,
        Algebra.TensorProduct.lift_tmul, map_mul]
      simp [Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one, smul_tmul, ε]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hs : Algebra.TensorProduct.lift ε ε (fun _ _ ↦ Commute.all _ _) s = - e := by
    have h1 (t : B ⊗[k] B) : Algebra.TensorProduct.lift (Bialgebra.counitAlgHom k A)
        (Bialgebra.counitAlgHom k A) (fun _ _ ↦ Commute.all _ _) (sq j t) =
          Algebra.TensorProduct.lift ε ε (fun _ _ ↦ Commute.all _ _) t := by
      induction t with
      | tmul x y => rw [sq_tmul, Algebra.TensorProduct.lift_tmul, hεj, hεj]; rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [← h1, ← has, defect_apply, map_sub, map_sub, lift_counit, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul]
    simp only [e]
    ring
  let q : B[X] →ₐc[k] SymmetricAlgebra k k := BialgHom.ofAlgHom (toGa k a)
    (polyAlgHom_ext k (fun b ↦ by
      change Bialgebra.counitAlgHom k _ (toGa k a (C b)) =
        Bialgebra.counitAlgHom k A (evX j a (C b))
      rw [toGa_C, AlgHom.commutes, evX_C, hεj]
      rfl) (by
      change Bialgebra.counitAlgHom k _ (toGa k a X) = Bialgebra.counitAlgHom k A (evX j a X)
      rw [toGa_X, map_add, AlgHom.commutes, evX_X, show Bialgebra.counitAlgHom k _
        (SymmetricAlgebra.ι k k 1) = 0 from SymmetricAlgebra.counit_ι k k 1, zero_add]
      rfl))
    (polyAlgHom_ext k (fun b ↦ by
      change Algebra.TensorProduct.map (toGa k a) (toGa k a) (Bialgebra.comulAlgHom k B[X] (C b)) =
        Bialgebra.comulAlgHom k _ (toGa k a (C b))
      rw [comul_poly_C, hq, toGa_C, AlgHom.commutes]
      exact congrArg _ (lift_counit b)) (by
      change Algebra.TensorProduct.map (toGa k a) (toGa k a) (Bialgebra.comulAlgHom k B[X] X) =
        Bialgebra.comulAlgHom k _ (toGa k a X)
      rw [comul_poly_X, map_add, hq, hs, toGa_X, map_add (Bialgebra.comulAlgHom k _),
        AlgHom.commutes, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        toGa_X, map_one (toGa k a)]
      simp only [Bialgebra.comulAlgHom_apply, SymmetricAlgebra.comul_ι, add_tmul, tmul_add,
        Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one, smul_tmul,
        neg_smul, tmul_smul, e]
      abel))
  refine ⟨q, ?_, ?_, ?_⟩
  · exact RingHom.faithfullyFlat_algebraMap_iff.2 (inferInstanceAs (Module.FaithfullyFlat B B[X]))
  · exact (gaEquiv e).surjective.comp (map_surjective _ fun c ↦ ⟨algebraMap k B c, ε.commutes c⟩)
  · refine Eq.trans ?_ (ker_mapRingHom (ε : B →+* k))
    ext P
    exact map_eq_zero_iff _ (gaEquiv e).injective

end Step

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A proper Hopf subalgebra of the Hopf algebra of a unipotent group is not additively closed. -/
theorem exists_addMod_of_unipotent [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced A]
    (hA : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A))
    {B : Type u} [CommRing B] [HopfAlgebra k B] (j : B →ₐc[k] A) (hj : ¬ Function.Surjective j) :
    ∃ a ∈ addMod j, ∀ b, j b ≠ a := by
  by_contra! h
  obtain ⟨M, n, b, hb, hsurj⟩ :=
    Comodule.exists_coordinateBialgHom_surjective_of_forall_isUnipotentPoint (k := k) (H := A)
      (geometricallyUnipotentPointsCommHopfAlgProperty.isUnipotentPoint hA)
  have hsurj' := open Comodule in
    upperUnitriangularCoordinateBialgHom_surjective_of_coordinateBialgHom_surjective b hb hsurj
  have key : ∀ d (i l : Fin n), (l : ℕ) ≤ i + d →
      Comodule.coefficientMatrix (C := A) b i l ∈ (j : B →ₐ[k] A).range := by
    set T := Comodule.coefficientMatrix (C := A) b with hT
    have h0 {i l : Fin n} (hil : l < i) : T i l = 0 := hb.isUpperTriangular hil
    intro d
    induction d with
    | zero =>
      intro i l hil
      rcases (Fin.le_def.2 hil : l ≤ i).lt_or_eq with hlt | rfl
      · rw [h0 hlt]; exact zero_mem _
      · rw [hb.apply_diag]; exact one_mem _
    | succ d ih =>
      intro i l hil
      by_cases hil' : (l : ℕ) ≤ i + d
      · exact ih i l hil'
      have hne : l ≠ i := by rintro rfl; lia
      refine h _ ((mem_addMod j).2 ?_)
      have h1 : defect (Bialgebra.comulAlgHom k A) (T i l) =
          ∑ m ∈ (Finset.univ.erase i).erase l, T i m ⊗ₜ T m l := by
        have h2 : Bialgebra.comulAlgHom k A (T i l) = ∑ m, T i m ⊗ₜ T m l :=
          Comodule.comul_coefficientMatrix_eq_sum (C := A) b i l
        rw [defect_apply, h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ l⟩),
          hb.apply_diag, hb.apply_diag]
        ring
      have h3 : ∑ m ∈ (Finset.univ.erase i).erase l, T i m ⊗ₜ T m l ∈ (sq j).range := by
        refine sum_mem fun m hm ↦ ?_
        obtain ⟨hml, hm⟩ := Finset.mem_erase.1 hm
        have hmi := (Finset.mem_erase.1 hm).1
        rcases lt_or_gt_of_ne hmi with h4 | h4
        · rw [h0 h4, zero_tmul]; exact zero_mem _
        rcases lt_or_gt_of_ne hml with h5 | h5
        · obtain ⟨x, hx⟩ := ih i m (by have := Fin.lt_def.1 h5; lia)
          obtain ⟨y, hy⟩ := ih m l (by have := Fin.lt_def.1 h4; lia)
          exact ⟨x ⊗ₜ y, (sq_tmul j x y).trans (congrArg₂ _ hx hy)⟩
        · rw [h0 h5, tmul_zero]; exact zero_mem _
      obtain ⟨φ, hφ⟩ := h3
      exact ⟨φ, h1.trans hφ.symm⟩
  refine hj fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj' y
  obtain ⟨P, rfl⟩ := (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv k (Fin n)).surjective x
  change _ ∈ (j : B →ₐ[k] A).range
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap k B a, (AlgHomClass.commutes j a).trans (by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHomClass.commutes])⟩
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p ij hp =>
    rw [map_mul, map_mul, Comodule.upperUnitriangularCoordinateBialgHom_X]
    exact mul_mem hp (key n _ _ (by lia))

/-- **A smooth connected unipotent group over an algebraically closed field is a successive
extension of groups `𝔾_a`**, for a domain. -/
theorem isIteratedGaExtension_of_isDomain [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (hA : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A)) :
    IsIteratedGaExtension k A := by
  have key : ∀ n : ℕ, IsIteratedGaExtension k A ∨ ∃ (B : Type u) (_ : CommRing B)
      (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B) (_ : IsDomain (B ⊗[k] B))
      (j : B →ₐc[k] A), Function.Injective j ∧ Saturated j ∧ IsIteratedGaExtension k B ∧
        (n : Cardinal) ≤ Algebra.trdeg k B := by
    intro n
    induction n with
    | zero =>
      refine Or.inr ⟨k, inferInstance, inferInstance, inferInstance,
        (Algebra.TensorProduct.lid k k).injective.isDomain _, Bialgebra.unitBialgHom k A,
        (algebraMap k A).injective, fun c _ P hP h ↦ ?_, .trivial, by simp⟩
      have hc : IsAlgebraic k c := ⟨P, hP, h⟩
      exact minpoly.mem_range_of_degree_eq_one k c
        (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hc.isIntegral))
    | succ n ih =>
      refine ih.elim Or.inl ?_
      rintro ⟨B, _, _, _, _, j, hj, hs, hB, hn⟩
      by_cases hsurj : Function.Surjective j
      · exact Or.inl (.iso j ⟨hj, hsurj⟩ hB)
      obtain ⟨a₀, h₀, h₀'⟩ := exists_addMod_of_unipotent hA j hsurj
      obtain ⟨a, s, has, hinj, hsat⟩ := exists_saturated_step hj hs h₀ h₀'
      have : IsDomain B := hj.isDomain (j : B →+* A)
      let := polyHopf has hinj
      obtain ⟨q, hq⟩ := exists_isGaExtension has hinj
      refine Or.inr ⟨B[X], inferInstance, polyHopf has hinj, inferInstance, isDomain_poly k,
        polyHom has hinj, hinj, hsat, .extension _ q hq hB, ?_⟩
      have h1 := _root_.trdeg_add_eq k B (A := B[X])
      rw [Polynomial.trdeg_of_isDomain] at h1
      rw [Nat.cast_succ]
      exact (add_le_add_left hn 1).trans h1.le
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (_root_.trdeg_lt_aleph0_of_finiteType (R := k) (S := A))
  refine (key (n + 1)).resolve_right ?_
  rintro ⟨B, _, _, _, _, j, hj, -, -, h⟩
  have h1 := h.trans (_root_.trdeg_le_of_injective (j : B →ₐ[k] A) hj)
  rw [hn, Nat.cast_le] at h1
  exact absurd h1 (Nat.not_succ_le_self n)

variable (k) in
/-- A connected reduced affine group of finite type over an algebraically closed field is
integral: by translation, a point is on only one irreducible component. -/
theorem isDomain_of_connectedSpace [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced A]
    [ConnectedSpace (PrimeSpectrum A)] : IsDomain A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hfin : (minimalPrimes A).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A ⊥
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (J := m) bot_le
  have hprime := hp.isPrime
  let T := hfin.toFinset.erase p
  have hT {q : Ideal A} : q ∈ T ↔ q ≠ p ∧ q ∈ minimalPrimes A := by simp [T]
  -- a point `y` which is only on the component of `p`
  obtain ⟨f, hf, hfp⟩ := Set.not_subset.1 (show ¬ T.inf id ≤ p from fun h ↦ by
    obtain ⟨q, hq, hqp⟩ := (hprime.inf_le').1 h
    exact (hT.1 hq).1 (le_antisymm hqp (hp.2 ⟨(hT.1 hq).2.isPrime, bot_le⟩ hqp)))
  obtain ⟨y, -, hyf⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k) p
    (hprime.radical.symm ▸ hfp)
  have hy (q : Ideal A) (hq : q ∈ minimalPrimes A) (h : q ≤ RingHom.ker (y : A →+* k)) : q = p := by
    by_contra hqp
    exact hyf (h (Finset.inf_le (f := id) (hT.2 ⟨hqp, hq⟩) hf))
  -- by translation, this holds for all points
  have hx (x : A →ₐ[k] k) (q : Ideal A) (hq : q ∈ minimalPrimes A)
      (h : q ≤ RingHom.ker (x : A →+* k)) (h' : p ≤ RingHom.ker (x : A →+* k)) : q = p := by
    let τ := HopfAlgebra.rightTranslationAlgAut ((WithConv.toConv x)⁻¹ * WithConv.toConv y)
    have hτ (a : A) : x (τ a) = y a := by
      refine (congrArg x (DFunLike.congr_fun
        (HopfAlgebra.rightTranslationAlgAut_toAlgHom _) a)).trans
        ((HopfAlgebra.ofConv_rightTranslationAlgHom (WithConv.toConv x) _ a).trans ?_)
      rw [mul_inv_cancel_left]
    have h1 (q : Ideal A) (hq : q ∈ minimalPrimes A) (h : q ≤ RingHom.ker (x : A →+* k)) :
        q.comap (τ : A →+* A) = p := by
      refine hy _ ?_ fun a ha ↦ (hτ a).symm.trans (h ha)
      have := Ideal.minimalPrimes_comap_of_surjective (f := (τ : A →+* A)) τ.surjective hq
      rwa [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot (τ : A →+* A)).1
        τ.injective] at this
    exact Ideal.comap_injective_of_surjective (τ : A →+* A) τ.surjective
      ((h1 q hq h).trans (h1 p hp h').symm)
  -- hence the component of `p` is open and closed
  have hcl : IsClopen (PrimeSpectrum.zeroLocus (p : Set A)) := by
    refine ⟨PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
    have : (PrimeSpectrum.zeroLocus (p : Set A))ᶜ =
        ⋃ q ∈ T, PrimeSpectrum.zeroLocus ((q : Ideal A) : Set A) := by
      ext P
      simp only [Set.mem_compl_iff, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, exists_prop]
      refine ⟨fun h ↦ ?_, ?_⟩
      · obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ P.asIdeal)
        exact ⟨q, hT.2 ⟨by rintro rfl; exact h hqP, hq⟩, hqP⟩
      · rintro ⟨q, hq, hqP⟩ hpP
        obtain ⟨x, hPx, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k)
          P.asIdeal (P.isPrime.radical.symm ▸ P.asIdeal.one_notMem)
        exact (hT.1 hq).1 (hx x q (hT.1 hq).2 (hqP.trans hPx) (hpP.trans hPx))
    rw [← isClosed_compl_iff, this]
    exact T.finite_toSet.isClosed_biUnion fun q _ ↦ PrimeSpectrum.isClosed_zeroLocus _
  have huniv := hcl.eq_univ ⟨⟨p, hprime⟩, (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl⟩
  have hp0 : p = ⊥ := by
    rw [eq_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero A, nilradical_eq_sInf]
    exact le_sInf fun P hP ↦ (PrimeSpectrum.mem_zeroLocus _ _).1
      (huniv.symm ▸ Set.mem_univ (⟨P, hP⟩ : PrimeSpectrum A))
  subst hp0
  exact IsDomain.of_bot_isPrime A

/-- **A smooth connected unipotent group over an algebraically closed field is a successive
extension of groups `𝔾_a`.** -/
theorem isIteratedGaExtension_of_unipotent [IsAlgClosed k] [Algebra.FiniteType k A]
    [Algebra.Smooth k A] [ConnectedSpace (PrimeSpectrum A)]
    (hA : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A)) :
    IsIteratedGaExtension k A := by
  have : IsReduced A := TauCeti.isReduced_of_smooth k A
  have : IsDomain A := isDomain_of_connectedSpace k
  exact isIteratedGaExtension_of_isDomain hA

end LeanPool.UnipotentGroups
