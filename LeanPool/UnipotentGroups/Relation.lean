/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.UnipotentGroups.Defect
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Additive relations

Let `j : B → A` be an injective morphism of commutative Hopf algebras over an algebraically closed
field `k`, and let `c` be an element of `A` with `Δc - c ⊗ 1 - 1 ⊗ c` in `B ⊗ B`. This file proves
the following points of the plan given in `LeanPool.UnipotentGroups.Defect`.

* `mem_range_of_mul`: if `v c = w` with `v ≠ 0` and `w` in `B`, then `c` is in `B`. The ideal of
  the `v` in `B` with `v c ∈ B` is stable under the translations by the points of `Spec A`, which
  are dense in `Spec B`; so its set of zeros is empty.
* `exists_additive_relation`: in characteristic `p`, if `c` is algebraic over `B`, there is a
  relation `c ^ (p ^ m) + ∑_(i < m) γ_i c ^ (p ^ i) ∈ B` with `γ_i` in `k`.
* `mem_range_of_isAlgebraic`: in characteristic zero, if `c` is algebraic over `B`, it is in `B`.
-/

@[expose] public section

namespace LeanPool.UnipotentGroups

open TensorProduct Coalgebra Polynomial TauCeti

universe u

section Points

variable {k : Type u} [Field k]

/-- The evaluation of the second factor at a point. -/
noncomputable def evR {R : Type u} [CommRing R] [Algebra k R] (h : R →ₐ[k] k) :
    R ⊗[k] R →ₐ[k] R :=
  Algebra.TensorProduct.lift (AlgHom.id k R) ((Algebra.ofId k R).comp h)
    fun _ _ ↦ Commute.all _ _

/-- The evaluation of the first factor at a point. -/
noncomputable def evL {R : Type u} [CommRing R] [Algebra k R] (h : R →ₐ[k] k) :
    R ⊗[k] R →ₐ[k] R :=
  Algebra.TensorProduct.lift ((Algebra.ofId k R).comp h) (AlgHom.id k R)
    fun _ _ ↦ Commute.all _ _

section

variable {R : Type u} [CommRing R] [Algebra k R] (h : R →ₐ[k] k)

theorem evR_tmul (x y : R) : evR h (x ⊗ₜ y) = x * algebraMap k R (h y) := rfl

theorem evL_tmul (x y : R) : evL h (x ⊗ₜ y) = algebraMap k R (h x) * y := rfl

theorem apply_evR (z h : R →ₐ[k] k) (t : R ⊗[k] R) : z (evR h t) = h (evL z t) := by
  induction t with
  | tmul x y => rw [evR_tmul, evL_tmul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The morphism `B ⊗ B → A ⊗ A`. -/
noncomputable def sq (j : B →ₐc[k] A) : B ⊗[k] B →ₐ[k] A ⊗[k] A :=
  Algebra.TensorProduct.map (j : B →ₐ[k] A) (j : B →ₐ[k] A)

theorem sq_tmul (j : B →ₐc[k] A) (x y : B) : sq j (x ⊗ₜ y) = j x ⊗ₜ j y := rfl

theorem sq_comul (j : B →ₐc[k] A) (b : B) :
    sq j (Bialgebra.comulAlgHom k B b) = Bialgebra.comulAlgHom k A (j b) :=
  CoalgHomClass.map_comp_comul_apply j b

theorem evR_sq (j : B →ₐc[k] A) (h : A →ₐ[k] k) (t : B ⊗[k] B) :
    evR h (sq j t) = j (evR (h.comp (j : B →ₐ[k] A)) t) := by
  induction t with
  | tmul x y =>
    rw [sq_tmul, evR_tmul, evR_tmul, map_mul]
    congr 1
    exact (AlgHomClass.commutes j _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

theorem evL_comul_injective (z : B →ₐ[k] k) :
    Function.Injective fun x ↦ evL z (Bialgebra.comulAlgHom k B x) := by
  have : (fun x ↦ evL z (Bialgebra.comulAlgHom k B x)) =
      HopfAlgebra.leftTranslationAlgEquiv (WithConv.toConv z) := by
    funext x
    rw [HopfAlgebra.leftTranslationAlgEquiv_apply]
    change evL z (comul x) = _
    induction comul (R := k) x with
    | tmul x y => simp [evL_tmul, Algebra.smul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [this]
  exact AlgEquiv.injective _

variable [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
  (j : B →ₐc[k] A) (hj : Function.Injective j)

include hj in
/-- The elements of `A` which are quotients of elements of `B`, and additive modulo `B ⊗ B`, are
in `B`. -/
theorem mem_range_of_mul {c : A} {φ : B ⊗[k] B}
    (hφ : defect (Bialgebra.comulAlgHom k A) c = sq j φ) {v w : B} (hv : v ≠ 0)
    (h : j v * c = j w) : ∃ b, j b = c := by
  let D : Ideal B :=
    { carrier := {u | ∃ w, j u * c = j w}
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [map_add, add_mul, hx, hy, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro a b ⟨x, hx⟩
        exact ⟨a * x, by rw [smul_eq_mul, map_mul, mul_assoc, hx, map_mul]⟩ }
  by_cases h1 : (1 : B) ∈ D.radical
  · obtain ⟨b, hb⟩ : (1 : B) ∈ D := by
      obtain ⟨n, hn⟩ := h1
      rwa [one_pow] at hn
    exact ⟨b, by rw [← hb, map_one, one_mul]⟩
  obtain ⟨z, hz, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k) D h1
  refine absurd ?_ hv
  apply evL_comul_injective z
  change evL z _ = evL z _
  rw [map_zero, map_zero]
  apply hj
  rw [map_zero]
  by_contra hne
  obtain ⟨h', hh⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hne
  refine hh ?_
  change (h'.comp (j : B →ₐ[k] A)) (evL z _) = 0
  rw [← apply_evR]
  refine hz ⟨evR (h'.comp (j : B →ₐ[k] A)) (Bialgebra.comulAlgHom k B w) -
    evR (h'.comp (j : B →ₐ[k] A)) (Bialgebra.comulAlgHom k B v) *
      (algebraMap k B (h' c) + evR (h'.comp (j : B →ₐ[k] A)) φ), ?_⟩
  have h2 := congrArg (fun x ↦ evR h' (Bialgebra.comulAlgHom k A x)) h
  have h3 : Bialgebra.comulAlgHom k A c = c ⊗ₜ 1 + 1 ⊗ₜ c + sq j φ := by
    rw [← hφ, defect_apply]; ring
  simp only [map_mul, h3, map_add, ← sq_comul, evR_sq, evR_tmul, map_one, mul_one, one_mul] at h2
  rw [map_sub, map_mul, map_add, ← h2,
    show j (algebraMap k B (h' c)) = algebraMap k A (h' c) from AlgHomClass.commutes j _]
  ring

end Points

section Independence

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (j : B →ₐc[k] A) (hj : Function.Injective j)

include hj in
theorem sq_injective : Function.Injective (sq j) :=
  TensorProduct.map_injective_of_flat_flat _ _ hj hj

/-- The translation of `B` by a point of `Spec A`. -/
noncomputable def transl (x : A →ₐ[k] k) : B →ₐ[k] B :=
  (evR (x.comp (j : B →ₐ[k] A))).comp (Bialgebra.comulAlgHom k B)

theorem apply_transl (x : A →ₐ[k] k) (z : B →ₐ[k] k) (b : B) :
    z (transl j x b) = x (j (evL z (Bialgebra.comulAlgHom k B b))) := apply_evR _ _ _

/-- The translation of an additive element. -/
theorem transl_defect {c : A} {φ : B ⊗[k] B} (hφ : defect (Bialgebra.comulAlgHom k A) c = sq j φ)
    (x : A →ₐ[k] k) : ∃ β : B, (∀ z : B →ₐ[k] k, z β = x c + x (j (evL z φ))) ∧
      ∃ τ : A →ₐ[k] A, τ c = c + j β ∧ ∀ b, τ (j b) = j (transl j x b) := by
  refine ⟨algebraMap k B (x c) + evR (x.comp (j : B →ₐ[k] A)) φ, fun z ↦ ?_,
    (evR x).comp (Bialgebra.comulAlgHom k A), ?_, fun b ↦ ?_⟩
  · rw [map_add, AlgHom.commutes, apply_evR]; rfl
  · have h : Bialgebra.comulAlgHom k A c = c ⊗ₜ 1 + 1 ⊗ₜ c + sq j φ := by
      rw [← hφ, defect_apply]; ring
    rw [AlgHom.comp_apply, h, map_add, map_add, evR_sq, evR_tmul, evR_tmul, map_one, map_one,
      mul_one, one_mul, map_add, add_assoc,
      show j (algebraMap k B (x c)) = algebraMap k A (x c) from AlgHomClass.commutes j _]
  · rw [AlgHom.comp_apply, ← sq_comul, evR_sq]; rfl

include hj in
/-- The powers of an algebraic element are dependent. -/
theorem exists_relation [IsDomain A] {c : A} {P : B[X]} (hP : P ≠ 0)
    (hc : P.eval₂ (j : B →+* A) c = 0) (e : ℕ → ℕ) :
    ∃ (m : ℕ) (v : ℕ → B), v m ≠ 0 ∧ ∑ i ∈ Finset.range (m + 1), j (v i) * c ^ e i = 0 := by
  classical
  algebraize [(j : B →+* A)]
  have : IsDomain B := hj.isDomain (j : B →+* A)
  have hinj : Function.Injective (algebraMap B A) := hj
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).2 hinj
  let K := FractionRing B
  let F := FractionRing A
  let _ : Algebra K F := FractionRing.liftAlgebra B F
  have hint : IsAlgebraic K (algebraMap A F c) := by
    have h1 : IsAlgebraic B c := ⟨P, hP, hc⟩
    exact (h1.algebraMap (A := F)).extendScalars (IsFractionRing.injective B K)
  have hfin : FiniteDimensional K (IntermediateField.adjoin K {algebraMap A F c}) :=
    IntermediateField.adjoin.finiteDimensional hint.isIntegral
  have hdep : ¬ LinearIndependent B fun i : ℕ ↦ algebraMap A F c ^ e i := by
    rw [LinearIndependent.iff_fractionRing (R := B) (K := K)]
    intro h
    let g : ℕ → IntermediateField.adjoin K {algebraMap A F c} := fun i ↦
      ⟨algebraMap A F c, IntermediateField.mem_adjoin_simple_self K _⟩ ^ e i
    have h2 : LinearIndependent K g :=
      LinearIndependent.of_comp (IntermediateField.val _).toLinearMap h
    exact not_finite_iff_infinite.2 inferInstance h2.finite
  rw [not_linearIndependent_iff] at hdep
  obtain ⟨s, g, hg, i, his, hi⟩ := hdep
  let T := s.filter fun i ↦ g i ≠ 0
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.2 ⟨his, hi⟩⟩
  let v : ℕ → B := fun i ↦ if i ∈ T then g i else 0
  have hv1 {i : ℕ} (hi : i ∈ T) : v i = g i := ite_eq_left hi
  have hv0 {i : ℕ} (hi : i ∉ T) : v i = 0 := ite_eq_right hi
  refine ⟨T.max' hT, v, ?_, ?_⟩
  · rw [hv1 (T.max'_mem hT)]
    exact (Finset.mem_filter.1 (T.max'_mem hT)).2
  · apply IsFractionRing.injective A F
    have hsub : T ⊆ Finset.range (T.max' hT + 1) := fun i hi ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (T.le_max' i hi))
    rw [← Finset.sum_subset hsub fun i _ hi ↦ by rw [hv0 hi, map_zero, zero_mul],
      map_sum, map_zero, ← hg,
      ← Finset.sum_subset (Finset.filter_subset (fun i ↦ g i ≠ 0) s) fun i hi hi' ↦ by
        rw [not_not.1 fun h ↦ hi' (Finset.mem_filter.2 ⟨hi, h⟩), zero_smul]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hv1 hi, map_mul, map_pow, Algebra.smul_def, IsScalarTower.algebraMap_apply B A F]; rfl

include hj in
/-- **The additive relation**: in characteristic `p`, an element of `A` which is additive modulo
`B ⊗ B` and algebraic over `B` satisfies an additive relation with constant coefficients. -/
theorem exists_additive_relation [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] (p : ℕ) [Fact p.Prime] [CharP k p] {c : A}
    {φ : B ⊗[k] B} (hφ : defect (Bialgebra.comulAlgHom k A) c = sq j φ) {P : B[X]} (hP : P ≠ 0)
    (hc : P.eval₂ (j : B →+* A) c = 0) :
    ∃ (m : ℕ) (γ : ℕ → k) (b : B), c ^ p ^ m + ∑ i ∈ Finset.range m, γ i • c ^ p ^ i = j b := by
  classical
  have : IsDomain B := hj.isDomain (j : B →+* A)
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  have hex : ∃ (m : ℕ) (v : ℕ → B) (w : B), v m ≠ 0 ∧
      ∑ i ∈ Finset.range (m + 1), j (v i) * c ^ p ^ i = j w := by
    obtain ⟨m, v, h1, h2⟩ := exists_relation j hj hP hc fun i ↦ p ^ i
    exact ⟨m, v, 0, h1, by rw [h2, map_zero]⟩
  obtain ⟨v, w, hv, hw⟩ := Nat.find_spec hex
  have hmin := fun m' (h : m' < Nat.find hex) ↦ Nat.find_min hex h
  generalize Nat.find hex = m at v w hv hw hmin
  -- a shorter relation is trivial
  have hz (v' : ℕ → B) (w' : B) (hsum : ∑ i ∈ Finset.range m, j (v' i) * c ^ p ^ i = j w') :
      ∀ i < m, v' i = 0 := by
    by_contra! h
    let T := (Finset.range m).filter fun i ↦ v' i ≠ 0
    have hT : T.Nonempty := h.imp fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 hi.1, hi.2⟩
    obtain ⟨hl, hl0⟩ := Finset.mem_filter.1 (T.max'_mem hT)
    refine hmin _ (Finset.mem_range.1 hl) ⟨v', w', hl0, ?_⟩
    rw [← hsum]
    refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hi' ↦ ?_
    · rw [Finset.mem_range] at *; lia
    · rw [not_not.1 fun h0 ↦ hi' (Finset.mem_range.2 (Nat.lt_succ_of_le
        (T.le_max' i (Finset.mem_filter.2 ⟨hi, h0⟩)))), map_zero, zero_mul]
  -- elimination between the relation and its translates
  have h1 (x : A →ₐ[k] k) (i : ℕ) (hi : i < m) :
      v m * transl j x (v i) = transl j x (v m) * v i := by
    obtain ⟨β, -, τ, hτ, hτ'⟩ := transl_defect j hφ x
    have h2 := congrArg τ hw
    simp only [map_sum, map_mul, map_pow, hτ, hτ', add_pow_char_pow, mul_add,
      Finset.sum_add_distrib] at h2
    refine sub_eq_zero.1 (hz (fun i ↦ v m * transl j x (v i) - transl j x (v m) * v i)
      (v m * (transl j x w - ∑ i ∈ Finset.range (m + 1), transl j x (v i) * β ^ p ^ i) -
        transl j x (v m) * w) ?_ i hi)
    have h3 (i : ℕ) : j (v m * transl j x (v i) - transl j x (v m) * v i) * c ^ p ^ i =
        j (v m) * (j (transl j x (v i)) * c ^ p ^ i) -
          j (transl j x (v m)) * (j (v i) * c ^ p ^ i) := by
      simp only [map_sub, map_mul]; ring
    have h4 := Finset.sum_range_succ (fun i ↦ j (v m * transl j x (v i) -
      transl j x (v m) * v i) * c ^ p ^ i) m
    rw [mul_comm (v m), sub_self, map_zero, zero_mul, add_zero] at h4
    rw [← h4]
    simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
    simp only [map_sub, map_mul, map_sum, map_pow, ← h2]
    ring
  obtain ⟨z, hz'⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hv
  have h5 (i : ℕ) (hi : i < m) : v i = ((z (v m))⁻¹ * z (v i)) • v m := by
    have h2 : z (v m) • v i = z (v i) • v m := by
      refine evL_comul_injective z (hj ?_)
      refine eq_of_forall_algHom_apply_eq (k := k) (K := k) fun x ↦ ?_
      have h3 := congrArg z (h1 x i hi)
      rw [map_mul, map_mul, apply_transl, apply_transl] at h3
      simp only [map_smul, smul_eq_mul, h3, mul_comm]
    rw [mul_smul, ← h2, inv_smul_smul₀ hz']
  let γ : ℕ → k := fun i ↦ (z (v m))⁻¹ * z (v i)
  refine ⟨m, γ, ?_⟩
  obtain ⟨b, hb⟩ := mem_range_of_mul j hj (c := c ^ p ^ m + ∑ i ∈ Finset.range m, γ i • c ^ p ^ i)
    (φ := φ ^ p ^ m + ∑ i ∈ Finset.range m, γ i • φ ^ p ^ i) (v := v m) (w := w) (by
      rw [map_add, defect_sum, defect_pow, hφ, map_add, map_sum, map_pow]
      simp only [map_smul, map_pow]) hv (by
      rw [← hw, Finset.sum_range_succ, mul_add, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [h5 i (Finset.mem_range.1 hi), map_smul, mul_smul_comm, smul_mul_assoc])
  exact ⟨b, hb.symm⟩

/-- The first two coefficients of `F(X + r)`. -/
theorem taylor_coeff_top {R : Type*} [CommRing R] (r : R) {F : R[X]} {m : ℕ}
    (hF : F.natDegree ≤ m + 1) : (taylor r F).coeff (m + 1) = F.coeff (m + 1) ∧
      (taylor r F).coeff m = F.coeff m + (m + 1 : ℕ) * F.coeff (m + 1) * r := by
  have h (l : ℕ) (hl : m ≤ l) : (hasseDeriv l F).natDegree < 2 :=
    (natDegree_hasseDeriv_le F l).trans_lt (by lia)
  have h0 : F.coeff (1 + (m + 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  rw [taylor_coeff, taylor_coeff, eval_eq_sum_range' (h _ m.le_succ),
    eval_eq_sum_range' (h m le_rfl)]
  simp [Finset.sum_range_succ, hasseDeriv_coeff, h0, add_comm 1 m]

include hj in
/-- **The characteristic zero case**: an element of `A` which is additive modulo `B ⊗ B` and
algebraic over `B` is in `B`. -/
theorem mem_range_of_isAlgebraic [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [CharZero k] {c : A} {φ : B ⊗[k] B}
    (hφ : defect (Bialgebra.comulAlgHom k A) c = sq j φ) {P : B[X]} (hP : P ≠ 0)
    (hc : P.eval₂ (j : B →+* A) c = 0) : ∃ b, j b = c := by
  classical
  have : IsDomain B := hj.isDomain (j : B →+* A)
  have hex : ∃ (n : ℕ) (P : B[X]), P ≠ 0 ∧ P.eval₂ (j : B →+* A) c = 0 ∧ P.natDegree = n :=
    ⟨_, P, hP, hc, rfl⟩
  obtain ⟨P, hP, hc, hn⟩ := Nat.find_spec hex
  have hmin := fun m' (h : m' < Nat.find hex) ↦ Nat.find_min hex h
  generalize Nat.find hex = n at P hP hc hn hmin
  obtain _ | m := n
  · have hj0 : Function.Injective (j : B →+* A) := hj
    rw [eq_C_of_natDegree_eq_zero hn, eval₂_C] at hc
    refine absurd ?_ hP
    rw [eq_C_of_natDegree_eq_zero hn, hj0 (hc.trans (map_zero _).symm), C_0]
  have hv : P.coeff (m + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 hP
  -- elimination between the relation and its translates
  have h1 (x : A →ₐ[k] k) (β : B) (τ : A →ₐ[k] A) (hτ : τ c = c + j β)
      (hτ' : ∀ b, τ (j b) = j (transl j x b)) :
      transl j x (P.coeff (m + 1)) * P.coeff m = P.coeff (m + 1) * (transl j x (P.coeff m) +
        (m + 1 : ℕ) * transl j x (P.coeff (m + 1)) * β) := by
    let F := P.map (transl j x : B →+* B)
    have hF : F.natDegree ≤ m + 1 := natDegree_map_le.trans hn.le
    obtain ⟨h2, h3⟩ := taylor_coeff_top β hF
    let Q := C (transl j x (P.coeff (m + 1))) * P - C (P.coeff (m + 1)) * taylor β F
    have hQ : Q = 0 := by
      by_contra hQ
      refine hmin Q.natDegree ?_ ⟨Q, hQ, ?_, rfl⟩
      · refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_)
        rw [coeff_sub, coeff_C_mul, coeff_C_mul]
        rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN
        · rw [h2, coeff_map]; exact sub_eq_zero.2 (mul_comm _ _)
        · rw [coeff_eq_zero_of_natDegree_lt (hn.trans_lt hN), coeff_eq_zero_of_natDegree_lt
            ((natDegree_taylor F β).trans_lt (hF.trans_lt hN)), mul_zero, mul_zero, sub_zero]
      · have h4 : (taylor β F).eval₂ (j : B →+* A) c = τ (P.eval₂ (j : B →+* A) c) := by
          rw [taylor_apply, eval₂_comp, eval₂_map, eval₂_add, eval₂_X, eval₂_C]
          refine Eq.trans ?_ (hom_eval₂ P (j : B →+* A) (τ : A →+* A) c).symm
          exact congrArg₂ (fun f a ↦ eval₂ f a P) (RingHom.ext fun b ↦ (hτ' b).symm) hτ.symm
        rw [eval₂_sub, eval₂_mul, eval₂_mul, h4, hc, map_zero, mul_zero, mul_zero, sub_zero]
    have h4 := congrArg (fun Q ↦ Q.coeff m) hQ
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, h3, coeff_map, coeff_map, coeff_zero] at h4
    exact sub_eq_zero.1 h4
  obtain ⟨z, hz⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hv
  let E (b : B) := evL z (Bialgebra.comulAlgHom k B b)
  have hne : E (P.coeff (m + 1)) ≠ 0 := fun h ↦
    hv (evL_comul_injective z (h.trans (by simp)))
  have hne' : z (P.coeff (m + 1)) * ((m + 1 : ℕ) : k) ≠ 0 :=
    mul_ne_zero hz (Nat.cast_ne_zero.2 m.succ_ne_zero)
  refine mem_range_of_mul j hj hφ
    (v := (z (P.coeff (m + 1)) * ((m + 1 : ℕ) : k)) • E (P.coeff (m + 1)))
    (w := z (P.coeff m) • E (P.coeff (m + 1)) - z (P.coeff (m + 1)) • E (P.coeff m) -
      (z (P.coeff (m + 1)) * ((m + 1 : ℕ) : k)) • (E (P.coeff (m + 1)) * evL z φ))
    (smul_ne_zero hne' hne) ?_
  refine eq_of_forall_algHom_apply_eq (k := k) (K := k) fun x ↦ ?_
  obtain ⟨β, hβ, τ, hτ, hτ'⟩ := transl_defect j hφ x
  have h2 := congrArg z (h1 x β τ hτ hτ')
  simp only [map_mul, map_add, map_natCast, apply_transl, hβ] at h2
  simp only [map_sub, map_mul, map_smul, smul_eq_mul, E]
  linear_combination -h2

end Independence

end LeanPool.UnipotentGroups
