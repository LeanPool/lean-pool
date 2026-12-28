/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/FaceVector/Basic.lean`.
Modified for Lean Pool: module paths. -/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# Face Counts, Euler Characteristics, `f`- and `h`-Polynomials, and Collapse Invariance

Foundational enumerative and homological combinatorics of simplicial precomplexes and abstract
simplicial complexes: face counts, augmented face counts, combinatorial and reduced Euler
characteristics, CW realization bridges, `f`- and `h`-polynomials, Eulerian sphere complexes,
standard models, vertex deletion–link recurrences, and elementary collapse and cone invariance.

## Main declarations

- `PreAbstractSimplicialComplex.faceCount`, `PreAbstractSimplicialComplex.augFaceCount`,
  `AbstractSimplicialComplex.faceCount`,
  `AbstractSimplicialComplex.natCard_realizationCell_eq_faceCount`,
  `AbstractSimplicialComplex.finite_realizationCell_of_finite`.
- `PreAbstractSimplicialComplex.eulerChar`, `PreAbstractSimplicialComplex.reducedEulerChar`,
  `AbstractSimplicialComplex.eulerChar`, `AbstractSimplicialComplex.reducedEulerChar`,
  `AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar`,
  `AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar_of_finite`.
- `PreAbstractSimplicialComplex.fPolynomial`, `PreAbstractSimplicialComplex.hPolynomial`,
  `PreAbstractSimplicialComplex.hNumber`,
  `PreAbstractSimplicialComplex.sum_augFaces_eq_sum_range`,
  `PreAbstractSimplicialComplex.fPolynomial_eq_sum_augFaces`,
  `PreAbstractSimplicialComplex.hPolynomial_eq_sum_augFaces`,
  `PreAbstractSimplicialComplex.IsEulerianSphere`.
- `PreAbstractSimplicialComplex.faceCount_zero_eq_deletion_add_one`,
  `PreAbstractSimplicialComplex.faceCount_succ_eq_deletion_add_link`,
  `PreAbstractSimplicialComplex.eulerChar_eq_deletion_add_one_sub_link`,
  `PreAbstractSimplicialComplex.reducedEulerChar_eq_deletion_sub_link`,
  `PreAbstractSimplicialComplex.ElementaryCollapsesTo.eulerChar_eq`,
  `PreAbstractSimplicialComplex.CollapsesTo.eulerChar_eq`,
  `PreAbstractSimplicialComplex.Collapsible.eulerChar_eq_one`,
  `PreAbstractSimplicialComplex.IsCone.eulerChar_eq_one`,
  `PreAbstractSimplicialComplex.eulerChar_cone`.
-/

public section

/-! ### 1. Face counts, Euler characteristics, `f`- and `h`-polynomials, and Eulerian spheres -/

namespace PreAbstractSimplicialComplex

section Definitions

variable {ι : Type*}

private theorem mem_faces_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

/-- Simplicial precomplexes on a nonempty vertex type form a nontrivial type (`⊥ ≠ point v`). -/
instance instNontrivial [Nonempty ι] : Nontrivial (PreAbstractSimplicialComplex ι) := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  exact ⟨⊥, point v, (point_ne_bot v).symm⟩

/-- Membership in the join `K ⊔ L` of two simplicial precomplexes is disjunction of membership. -/
@[simp, grind =]
theorem mem_sup {K L : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K ⊔ L ↔ σ ∈ K ∨ σ ∈ L := Iff.rfl

/-- The `k`-dimensional face count `f_k(K)` of `K` (taking value `0` when infinite). -/
noncomputable def faceCount (K : PreAbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1}

/-- Definitional equation for `PreAbstractSimplicialComplex.faceCount`. -/
theorem faceCount_def (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    K.faceCount k = Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} := by rfl

/-- For `K` with finitely many faces, `f_k(K)` counts `(k + 1)`-vertex faces in `hK.toFinset`. -/
theorem faceCount_eq_card_filter {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (k : ℕ) : K.faceCount k = (hK.toFinset.filter fun σ ↦ σ.card = k + 1).card := by
  have heq : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} =
      ((hK.toFinset.filter fun σ ↦ σ.card = k + 1) : Set (Finset ι)) := by
    ext σ; simp [Set.Finite.mem_toFinset, mem_faces_iff]
  rw [faceCount_def, heq, Set.ncard_coe_finset]

/-- If every face of `K` has cardinality at most `d`, then `f_k(K) = 0` for all `d ≤ k`. -/
theorem faceCount_eq_zero_of_bound {K : PreAbstractSimplicialComplex ι} {d k : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hk : d ≤ k) : K.faceCount k = 0 := by
  have hempty : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun σ ⟨hσ, _⟩ ↦ by have := hd σ hσ; omega
  rw [faceCount_def, hempty, Set.ncard_empty]

/-- Augmented face count `\tilde{f}_i(K)`, equal to `1` at `0` and `f_{i - 1}(K)` at `i + 1`. -/
noncomputable def augFaceCount (K : PreAbstractSimplicialComplex ι) : ℕ → ℕ
  | 0 => 1
  | i + 1 => K.faceCount i

/-- Definitional equation for `PreAbstractSimplicialComplex.augFaceCount`. -/
theorem augFaceCount_def (K : PreAbstractSimplicialComplex ι) (i : ℕ) :
    K.augFaceCount i = match i with | 0 => 1 | j + 1 => K.faceCount j := by rfl

/-- The `0`-th augmented face count `\tilde{f}_0(K)` equals `1`. -/
@[simp, grind =]
theorem augFaceCount_zero (K : PreAbstractSimplicialComplex ι) : K.augFaceCount 0 = 1 := by rfl

/-- For `i : ℕ`, the `(i + 1)`-st augmented face count equals `K.faceCount i`. -/
@[simp, grind =]
theorem augFaceCount_succ (K : PreAbstractSimplicialComplex ι) (i : ℕ) :
    K.augFaceCount (i + 1) = K.faceCount i := by rfl

/-- Combinatorial Euler characteristic `χ(K) = ∑ᶠ σ : Face K, (-1)^(|σ| + 1)` of `K`. -/
noncomputable def eulerChar (K : PreAbstractSimplicialComplex ι) : ℤ :=
  ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℤ) ^ (σ.1.card + 1)

/-- Definitional equation for `PreAbstractSimplicialComplex.eulerChar`. -/
theorem eulerChar_def (K : PreAbstractSimplicialComplex ι) :
    K.eulerChar = ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℤ) ^ (σ.1.card + 1) := by rfl

/-- For `K` with finitely many faces, `χ(K)` is the sum of `(-1)^(|σ| + 1)` over `hK.toFinset`. -/
theorem eulerChar_eq_sum_toFinset {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    K.eulerChar = ∑ σ ∈ hK.toFinset, (-1 : ℤ) ^ (σ.card + 1) := by
  have : Finite (TauCeti.SetLike.Face K) := hK
  let := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [eulerChar_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun (σ : TauCeti.SetLike.Face K) _ ↦ σ.1)
    (fun σ _ ↦ hK.mem_toFinset.mpr σ.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, hK.mem_toFinset.mp hσ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private theorem eulerChar_eq_zero_of_infinite {K : PreAbstractSimplicialComplex ι}
    (hK : ¬ K.faces.Finite) : K.eulerChar = 0 := by
  rw [eulerChar_def, finsum_of_infinite_support]
  intro hfin
  have hsupp : Function.support (fun σ : TauCeti.SetLike.Face K ↦ (-1 : ℤ) ^ (σ.1.card + 1)) =
      Set.univ := Set.eq_univ_of_forall fun _ ↦ pow_ne_zero _ (by decide)
  rw [hsupp] at hfin
  have himg : K.faces = Subtype.val '' (Set.univ : Set (TauCeti.SetLike.Face K)) := by
    ext σ; exact ⟨fun hσ ↦ ⟨⟨σ, hσ⟩, trivial, rfl⟩, fun ⟨τ, _, hτ⟩ ↦ hτ ▸ τ.2⟩
  exact hK (himg ▸ hfin.image Subtype.val)

/-- Reduced combinatorial Euler characteristic `\tilde{χ}(K) = χ(K) - 1` of `K`. -/
noncomputable def reducedEulerChar (K : PreAbstractSimplicialComplex ι) : ℤ :=
  K.eulerChar - 1

/-- Definitional equation for `PreAbstractSimplicialComplex.reducedEulerChar`. -/
theorem reducedEulerChar_def (K : PreAbstractSimplicialComplex ι) :
    K.reducedEulerChar = K.eulerChar - 1 := by rfl

/-- Rank-`d` `f`-polynomial `F_{K, d}(X) = ∑_{i = 0}^d \tilde{f}_i(K) X^i` in `ℤ[X]`. -/
noncomputable def fPolynomial (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i

/-- Definitional equation for `PreAbstractSimplicialComplex.fPolynomial`. -/
theorem fPolynomial_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.fPolynomial d =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i := by rfl

/-- The `j`-th coefficient of `F_{K, d}(X)` is `\tilde{f}_j(K)` for `j ≤ d` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_fPolynomial (K : PreAbstractSimplicialComplex ι) (d j : ℕ) :
    (K.fPolynomial d).coeff j = if j ≤ d then (K.augFaceCount j : ℤ) else 0 := by
  rw [fPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · exact fun _ _ hij ↦ ite_eq_right hij.symm
    · exact fun hjmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjmem
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)

/-- Rank-`d` `h`-polynomial `H_{K, d}(X) = ∑_{i = 0}^d \tilde{f}_i(K) X^i (1 - X)^{d - i}`. -/
noncomputable def hPolynomial (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (d - i)

/-- Definitional equation for `PreAbstractSimplicialComplex.hPolynomial`. -/
theorem hPolynomial_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.hPolynomial d =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (d - i) := by
  rfl

/-- The `k`-th `h`-number `h_k(K, d) = [X^k] H_{K, d}(X)` of `K` at rank `d`. -/
noncomputable def hNumber (K : PreAbstractSimplicialComplex ι) (d k : ℕ) : ℤ :=
  (K.hPolynomial d).coeff k

/-- Definitional equation for `PreAbstractSimplicialComplex.hNumber`. -/
theorem hNumber_def (K : PreAbstractSimplicialComplex ι) (d k : ℕ) :
    K.hNumber d k = (K.hPolynomial d).coeff k := by rfl

/-- The `k`-th coefficient of `K.hPolynomial d` equals `K.hNumber d k`. -/
@[simp, grind =]
theorem coeff_hPolynomial (K : PreAbstractSimplicialComplex ι) (d k : ℕ) :
    (K.hPolynomial d).coeff k = K.hNumber d k := by rfl

private theorem faceCount_eq_card_filter_of_iff {K : PreAbstractSimplicialComplex ι}
    {A : Finset (Finset ι)} (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (k : ℕ) :
    K.faceCount k = (A.filter fun σ ↦ σ.card = k + 1).card := by
  have heq : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} =
      ((A.filter fun σ ↦ σ.card = k + 1) : Set (Finset ι)) := by
    ext σ; simp only [Set.mem_ofPred_eq, Finset.coe_filter, hA]
    exact ⟨fun ⟨hσ, hc⟩ ↦ ⟨Or.inr hσ, hc⟩, fun ⟨hσ, hc⟩ ↦
      ⟨hσ.elim (fun h0 ↦ by simp [h0] at hc) id, hc⟩⟩
  rw [faceCount_def, heq, Set.ncard_coe_finset]

/-- Groups a cardinality-dependent sum over an augmented face finset `A = K ∪ {∅}` by augmented
face counts `\tilde{f}_i(K)` when every face of `K` has cardinality at most `d`. -/
theorem sum_augFaces_eq_sum_range {M : Type*} [AddCommMonoid M]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {A : Finset (Finset ι)}
    (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (hd : ∀ σ ∈ K, σ.card ≤ d) (g : ℕ → M) :
    ∑ σ ∈ A, g σ.card = ∑ i ∈ Finset.range (d + 1), K.augFaceCount i • g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1)) (g := Finset.card)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const]
    cases i with
    | zero =>
      have hzero : A.filter (fun σ ↦ σ.card = 0) = {∅} := by
        ext σ; simp only [Finset.mem_filter, hA, Finset.card_eq_zero, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
      rw [hzero, Finset.card_singleton, augFaceCount_zero]
    | succ k => rw [augFaceCount_succ, faceCount_eq_card_filter_of_iff hA k]
  · exact fun σ hσ ↦ ((hA σ).mp hσ).elim (fun h0 ↦ by simp [h0])
      (fun hσK ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hd σ hσK)))

/-- Expresses `F_{K, d}(X)` as `∑_{σ ∈ A} X^{|σ|}` over an augmented face finset `A = K ∪ {∅}`. -/
theorem fPolynomial_eq_sum_augFaces {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {A : Finset (Finset ι)} (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.fPolynomial d = ∑ σ ∈ A, Polynomial.X ^ σ.card := by
  rw [sum_augFaces_eq_sum_range hA hd (fun i ↦ (Polynomial.X : Polynomial ℤ) ^ i),
    fPolynomial_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul]

/-- Expresses `H_{K, d}(X)` as `∑_{σ ∈ A} X^{|σ|} (1 - X)^{d - |σ|}` over `A = K ∪ {∅}`. -/
theorem hPolynomial_eq_sum_augFaces {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {A : Finset (Finset ι)} (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.hPolynomial d =
      ∑ σ ∈ A, Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (d - σ.card) := by
  rw [sum_augFaces_eq_sum_range hA hd
    (fun i ↦ (Polynomial.X : Polynomial ℤ) ^ i * (1 - Polynomial.X) ^ (d - i)), hPolynomial_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, ← mul_assoc]

end Definitions

section EulerianSphere

variable {ι : Type*} [DecidableEq ι]

/-- `K` is an Eulerian sphere complex of rank `d` if `K` is finite of face cardinality `≤ d` with
`1 - χ(K) = (-1)^d` and `1 - χ(\mathrm{lk}_K(σ)) = (-1)^{d - |σ|}` for every `σ ∈ K`. -/
def IsEulerianSphere (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.faces.Finite ∧ (∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ d) ∧
    1 - K.eulerChar = (-1 : ℤ) ^ d ∧
    ∀ ⦃σ : Finset ι⦄, σ ∈ K → 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d - σ.card)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsEulerianSphere`. -/
theorem isEulerianSphere_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.IsEulerianSphere d ↔
      K.faces.Finite ∧ (∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ d) ∧
        1 - K.eulerChar = (-1 : ℤ) ^ d ∧
        ∀ ⦃σ : Finset ι⦄, σ ∈ K → 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d - σ.card) := by rfl

/-- Characterization of `K.IsEulerianSphere d`: `K` is finite of face cardinality at most `d`,
with `1 - χ(K) = (-1)^d` and `1 - χ(\mathrm{lk}_K(σ)) = (-1)^{d - |σ|}` for every face `σ ∈ K`. -/
@[simp, grind =]
theorem isEulerianSphere_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.IsEulerianSphere d ↔
      K.faces.Finite ∧ (∀ σ ∈ K, σ.card ≤ d) ∧
        1 - K.eulerChar = (-1 : ℤ) ^ d ∧
        ∀ σ ∈ K, 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d - σ.card) := by
  rw [isEulerianSphere_def]

end EulerianSphere

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The `k`-dimensional face count `f_k(K)` of an abstract simplicial complex `K`. -/
noncomputable def faceCount (K : AbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  K.toPreAbstractSimplicialComplex.faceCount k

/-- Definitional equation for `AbstractSimplicialComplex.faceCount`. -/
theorem faceCount_def (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.faceCount k = K.toPreAbstractSimplicialComplex.faceCount k := by rfl

/-- The `k`-dimensional face count of `K.toPreAbstractSimplicialComplex` equals `K.faceCount k`. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_faceCount (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.toPreAbstractSimplicialComplex.faceCount k = K.faceCount k := by rfl

/-- For `K` with finitely many faces, `f_k(K)` counts `(k + 1)`-vertex faces in `hK.toFinset`. -/
theorem faceCount_eq_card_filter {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite) (k : ℕ) :
    K.faceCount k = (hK.toFinset.filter fun σ ↦ σ.card = k + 1).card := by
  rw [faceCount_def]; exact PreAbstractSimplicialComplex.faceCount_eq_card_filter hK k

/-- If every face of `K` has cardinality at most `d`, then `f_k(K) = 0` for all `d ≤ k`. -/
theorem faceCount_eq_zero_of_bound {K : AbstractSimplicialComplex ι} {d k : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hk : d ≤ k) : K.faceCount k = 0 := by
  rw [faceCount_def]; exact PreAbstractSimplicialComplex.faceCount_eq_zero_of_bound hd hk

/-- The combinatorial Euler characteristic `χ(K)` of an abstract simplicial complex `K`. -/
noncomputable def eulerChar (K : AbstractSimplicialComplex ι) : ℤ :=
  K.toPreAbstractSimplicialComplex.eulerChar

/-- Definitional equation for `AbstractSimplicialComplex.eulerChar`. -/
theorem eulerChar_def (K : AbstractSimplicialComplex ι) :
    K.eulerChar = K.toPreAbstractSimplicialComplex.eulerChar := by rfl

/-- The Euler characteristic of `K.toPreAbstractSimplicialComplex` equals `K.eulerChar`. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_eulerChar (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.eulerChar = K.eulerChar := by rfl

/-- The reduced combinatorial Euler characteristic `\tilde{χ}(K) = χ(K) - 1` of `K`. -/
noncomputable def reducedEulerChar (K : AbstractSimplicialComplex ι) : ℤ :=
  K.toPreAbstractSimplicialComplex.reducedEulerChar

/-- Definitional equation for `AbstractSimplicialComplex.reducedEulerChar`. -/
theorem reducedEulerChar_def (K : AbstractSimplicialComplex ι) :
    K.reducedEulerChar = K.toPreAbstractSimplicialComplex.reducedEulerChar := by rfl

/-- The reduced Euler characteristic of `K.toPreAbstractSimplicialComplex` equals
`K.reducedEulerChar`. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_reducedEulerChar (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.reducedEulerChar = K.reducedEulerChar := by rfl

/-- The reduced Euler characteristic of `K` equals `χ(K) - 1`. -/
theorem reducedEulerChar_eq_sub_one (K : AbstractSimplicialComplex ι) :
    K.reducedEulerChar = K.eulerChar - 1 := by
  rw [reducedEulerChar_def, PreAbstractSimplicialComplex.reducedEulerChar_def, eulerChar_def]

private def realizationCellEquivSubtype (K : AbstractSimplicialComplex ι) (n : ℕ) :
    RealizationCell K n ≃ {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1} where
  toFun c := ⟨c.1.1, c.1.2, c.2⟩
  invFun σ := ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Nat.card (RealizationCell K n)` equals the `n`-dimensional face count `K.faceCount n`. -/
theorem natCard_realizationCell_eq_faceCount (K : AbstractSimplicialComplex ι) (n : ℕ) :
    Nat.card (RealizationCell K n) = K.faceCount n := by
  rw [Nat.card_congr (realizationCellEquivSubtype K n), faceCount_def,
    PreAbstractSimplicialComplex.faceCount_def, Set.ncard_ofPred]
  rfl

/-- If `K` has finitely many faces, `RealizationCell K n` is `Finite` in every dimension `n`. -/
theorem finite_realizationCell_of_finite {K : AbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.faces.Finite) : Finite (RealizationCell K n) := by
  have hS : {σ : Finset ι | σ ∈ K ∧ σ.card = n + 1}.Finite := hK.subset fun _ h ↦ h.1
  have : Finite {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1} := hS
  exact Finite.of_equiv _ (realizationCellEquivSubtype K n).symm

end AbstractSimplicialComplex

/-! ### 2. Standard models, deletion–link recurrences, and collapse invariance -/

namespace PreAbstractSimplicialComplex

section StandardAndBounded

variable {ι : Type*}

/-- The void precomplex `⊥` has zero `k`-dimensional faces for every `k`. -/
@[simp, grind =]
theorem faceCount_bot (k : ℕ) : (⊥ : PreAbstractSimplicialComplex ι).faceCount k = 0 := by
  have h0 : {σ : Finset ι | σ ∈ (⊥ : PreAbstractSimplicialComplex ι) ∧ σ.card = k + 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ h.1
  rw [faceCount_def, h0, Set.ncard_empty]

/-- The void precomplex `⊥` has combinatorial Euler characteristic `0`. -/
@[simp, grind =]
theorem eulerChar_bot : (⊥ : PreAbstractSimplicialComplex ι).eulerChar = 0 := by
  have : IsEmpty (TauCeti.SetLike.Face (⊥ : PreAbstractSimplicialComplex ι)) := ⟨fun σ ↦ σ.2⟩
  rw [eulerChar_def, finsum_of_isEmpty]

/-- The void precomplex `⊥` has reduced Euler characteristic `-1`. -/
@[simp, grind =]
theorem reducedEulerChar_bot : (⊥ : PreAbstractSimplicialComplex ι).reducedEulerChar = -1 := by
  rw [reducedEulerChar_def, eulerChar_bot]; norm_num

/-- For any finite set `V`, `(simplex V).faceCount k = V.card.choose (k + 1)`. -/
@[simp, grind =]
theorem faceCount_simplex (V : Finset ι) (k : ℕ) :
    (simplex V).faceCount k = V.card.choose (k + 1) := by
  classical
  have heq : {σ : Finset ι | σ ∈ simplex V ∧ σ.card = k + 1} =
      (V.powersetCard (k + 1) : Set (Finset ι)) := by
    ext σ; simp only [Set.mem_ofPred_eq, mem_simplex, Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hsub⟩, hc⟩ ↦ ⟨hsub, hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hsub⟩, hc⟩⟩
  rw [faceCount_def, heq, Set.ncard_coe_finset, Finset.card_powersetCard]

/-- Alternating expansion `χ(K) = ∑_{k = 0}^{d - 1} (-1)^k f_k(K)` when bounded by `d`. -/
theorem eulerChar_eq_sum_faceCount {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * (K.faceCount k : ℤ) := by
  rw [eulerChar_eq_sum_toFinset hK,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range d) (g := fun σ : Finset ι ↦ σ.card - 1)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (hK.toFinset.filter fun σ ↦ σ.card - 1 = k) =
        hK.toFinset.filter fun σ ↦ σ.card = k + 1 :=
      Finset.filter_congr fun σ hσ ↦ by
        have := Finset.card_pos.mpr (K.isRelLowerSet_faces (hK.mem_toFinset.mp hσ)).1; omega
    have hconst : ∀ σ ∈ hK.toFinset.filter (fun σ ↦ σ.card = k + 1),
        (-1 : ℤ) ^ (σ.card + 1) = (-1 : ℤ) ^ k := fun σ hσ ↦ by
      rw [(Finset.mem_filter.mp hσ).2, pow_succ, pow_succ]; ring
    rw [hfilt, Finset.sum_congr rfl hconst, Finset.sum_const,
      faceCount_eq_card_filter hK k, nsmul_eq_mul, mul_comm]
  · intro σ hσ
    have hσK : σ ∈ K := hK.mem_toFinset.mp hσ
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσK).1
    have := hd σ hσK
    exact Finset.mem_range.mpr (by omega)

/-- Vertex deletion recurrence in dimension `0`: `f_0(K) = f_0(\mathrm{del}_K(\{v\})) + 1`. -/
theorem faceCount_zero_eq_deletion_add_one {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hK : K.faces.Finite) (hv : ({v} : Finset ι) ∈ K) :
    K.faceCount 0 = (deletion K {v}).faceCount 0 + 1 := by
  classical
  let S_del : Set (Finset ι) := {σ : Finset ι | σ ∈ deletion K {v} ∧ σ.card = 1}
  have hnotMem : ({v} : Finset ι) ∉ S_del := fun h ↦
    (mem_deletion.mp h.1).2 Finset.Subset.rfl
  have heq : {σ : Finset ι | σ ∈ K ∧ σ.card = 1} = insert ({v} : Finset ι) S_del := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, S_del, mem_deletion,
      Finset.singleton_subset_iff]
    refine ⟨fun ⟨hσ, hc⟩ ↦ ?_, ?_⟩
    · by_cases hvσ : v ∈ σ
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
        exact Or.inl (congrArg singleton (Finset.mem_singleton.mp hvσ).symm)
      · exact Or.inr ⟨⟨hσ, hvσ⟩, hc⟩
    · rintro (rfl | ⟨⟨hσ, _⟩, hc⟩)
      · exact ⟨hv, Finset.card_singleton v⟩
      · exact ⟨hσ, hc⟩
  rw [faceCount_def, faceCount_def, heq,
    Set.ncard_insert_of_notMem hnotMem (hK.subset fun _ h ↦ deletion_le h.1)]

end StandardAndBounded

section DeletionLink

variable {ι : Type*} [DecidableEq ι]

/-- Vertex deletion–link recurrence:
`f_{k + 1}(K) = f_{k + 1}(\mathrm{del}_K(\{v\})) + f_k(\mathrm{lk}_K(\{v\}))`. -/
theorem faceCount_succ_eq_deletion_add_link {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hK : K.faces.Finite) (k : ℕ) :
    K.faceCount (k + 1) = (deletion K {v}).faceCount (k + 1) + (link K {v}).faceCount k := by
  let S₁ : Set (Finset ι) := {σ : Finset ι | σ ∈ deletion K {v} ∧ σ.card = k + 2}
  let S₂ : Set (Finset ι) := {σ : Finset ι | σ ∈ K ∧ v ∈ σ ∧ σ.card = k + 2}
  have hdis : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_deletion.mp h₁.1).2 (Finset.singleton_subset_iff.mpr h₂.2.1)
  have hunion : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 2} = S₁ ∪ S₂ := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₂, mem_deletion,
      Finset.singleton_subset_iff]; tauto
  have hbij : S₂.ncard = {τ : Finset ι | τ ∈ link K {v} ∧ τ.card = k + 1}.ncard := by
    refine Set.ncard_congr (fun σ _ ↦ σ.erase v) ?_ ?_ ?_
    · rintro σ ⟨hσK, hvσ, hc⟩
      have hcard : (σ.erase v).card = k + 1 := by rw [Finset.card_erase_of_mem hvσ, hc]; omega
      refine ⟨mem_link_nonempty.mpr ⟨Finset.card_pos.mp (by omega),
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), ?_⟩, hcard⟩
      rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvσ]
    · rintro σ₁ σ₂ ⟨_, hv₁, _⟩ ⟨_, hv₂, _⟩ h
      rw [← Finset.insert_erase hv₁, h, Finset.insert_erase hv₂]
    · rintro τ ⟨hτ, hc⟩
      obtain ⟨_, hdisτ, hτv⟩ := mem_link_nonempty.mp hτ
      have hvτ : v ∉ τ := Finset.disjoint_singleton_right.mp hdisτ
      have hinsK : insert v τ ∈ K := by rwa [Finset.insert_eq, Finset.union_comm]
      refine ⟨insert v τ, ⟨hinsK, Finset.mem_insert_self v τ, ?_⟩, Finset.erase_insert hvτ⟩
      rw [Finset.card_insert_of_notMem hvτ, hc]
  rw [faceCount_def, hunion,
    Set.ncard_union_eq hdis (hK.subset fun _ h ↦ deletion_le h.1) (hK.subset fun _ h ↦ h.1),
    hbij, ← faceCount_def, ← faceCount_def]

/-- Deletion–link Euler formula:
`χ(K) = χ(\mathrm{del}_K(\{v\})) + 1 - χ(\mathrm{lk}_K(\{v\}))`. -/
theorem eulerChar_eq_deletion_add_one_sub_link {K : PreAbstractSimplicialComplex ι} (v : ι)
    (hK : K.faces.Finite) (hv : ({v} : Finset ι) ∈ K) :
    K.eulerChar = (deletion K {v}).eulerChar + 1 - (link K {v}).eulerChar := by
  let d := hK.toFinset.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hσ)
  have hdpos : 1 ≤ d := by simpa using hd {v} hv
  obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hdlk : ∀ τ ∈ link K {v}, τ.card ≤ m := fun τ hτ ↦ by
    obtain ⟨_, hdis, hτv⟩ := mem_link_nonempty.mp hτ
    have hle : (τ ∪ {v}).card ≤ m + 1 := hm ▸ hd _ hτv
    rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton] at hle; omega
  rw [eulerChar_eq_sum_faceCount hK (fun σ hσ ↦ hm ▸ hd σ hσ),
    eulerChar_eq_sum_faceCount (hK.subset deletion_le) (fun σ hσ ↦ hm ▸ hd σ (deletion_le hσ)),
    eulerChar_eq_sum_faceCount (hK.subset link_le) hdlk,
    Finset.sum_range_succ', Finset.sum_range_succ', faceCount_zero_eq_deletion_add_one hK hv]
  simp_rw [faceCount_succ_eq_deletion_add_link (v := v) hK, Nat.cast_add]
  have hsum : ∑ k ∈ Finset.range m,
      (-1 : ℤ) ^ (k + 1) * (((deletion K {v}).faceCount (k + 1) : ℤ) +
        ((link K {v}).faceCount k : ℤ)) =
      (∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) * ((deletion K {v}).faceCount (k + 1) : ℤ)) -
        ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * ((link K {v}).faceCount k : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  rw [hsum, Nat.cast_one]; ring

/-- Vertex deletion–link formula for `\tilde{χ}`:
`\tilde{χ}(K) = \tilde{χ}(\mathrm{del}_K(\{v\})) - \tilde{χ}(\mathrm{lk}_K(\{v\}))`. -/
theorem reducedEulerChar_eq_deletion_sub_link {K : PreAbstractSimplicialComplex ι} (v : ι)
    (hK : K.faces.Finite) (hv : ({v} : Finset ι) ∈ K) :
    K.reducedEulerChar = (deletion K {v}).reducedEulerChar - (link K {v}).reducedEulerChar := by
  rw [reducedEulerChar_def, reducedEulerChar_def, reducedEulerChar_def,
    eulerChar_eq_deletion_add_one_sub_link v hK hv]; ring

end DeletionLink

section CollapseAndCones

variable {ι : Type*}

/-- An elementary simplicial collapse preserves the combinatorial Euler characteristic. -/
theorem ElementaryCollapsesTo.eulerChar_eq {K L : PreAbstractSimplicialComplex ι}
    (h : ElementaryCollapsesTo K L) : K.eulerChar = L.eulerChar := by
  classical
  by_cases hK : K.faces.Finite
  · have hL : L.faces.Finite := hK.subset h.le
    obtain ⟨σ, τ, hfree, hcov, hmem⟩ := h.exists_pair
    obtain ⟨x, hxτ, hxσ⟩ := Finset.exists_of_ssubset hcov.lt
    have hins : insert x σ = τ :=
      (Finset.insert_subset hxτ hcov.le).eq_of_not_ssubset (hcov.2 (Finset.ssubset_insert hxσ))
    have hcardτ : τ.card = σ.card + 1 := by rw [← hins, Finset.card_insert_of_notMem hxσ]
    have hσL : σ ∉ hL.toFinset := fun hs ↦ ((hmem σ).mp (hL.mem_toFinset.mp hs)).2.1 rfl
    have hτL : τ ∉ hL.toFinset := fun ht ↦ ((hmem τ).mp (hL.mem_toFinset.mp ht)).2.2 rfl
    have htoFin : hK.toFinset = insert σ (insert τ hL.toFinset) := by
      ext ω; simp only [Set.Finite.mem_toFinset, mem_faces_iff, Finset.mem_insert, hmem ω]
      refine ⟨fun hω ↦ ?_, ?_⟩
      · by_cases hωσ : ω = σ
        · exact Or.inl hωσ
        by_cases hωτ : ω = τ
        · exact Or.inr (Or.inl hωτ)
        exact Or.inr (Or.inr ⟨hω, hωσ, hωτ⟩)
      · rintro (rfl | rfl | ⟨hω, -, -⟩)
        · exact hfree.lower_mem
        · exact hfree.upper_mem
        · exact hω
    have hσnot : σ ∉ insert τ hL.toFinset := by simp [hcov.ne, hσL]
    rw [eulerChar_eq_sum_toFinset hK, eulerChar_eq_sum_toFinset hL, htoFin,
      Finset.sum_insert hσnot, Finset.sum_insert hτL, hcardτ, pow_succ]; ring
  · rw [eulerChar_eq_zero_of_infinite hK,
      eulerChar_eq_zero_of_infinite fun hLf ↦ hK ((CollapsesTo.single h).finite_faces hLf)]

/-- An elementary simplicial collapse preserves the reduced Euler characteristic. -/
theorem ElementaryCollapsesTo.reducedEulerChar_eq {K L : PreAbstractSimplicialComplex ι}
    (h : ElementaryCollapsesTo K L) : K.reducedEulerChar = L.reducedEulerChar := by
  rw [reducedEulerChar_def, reducedEulerChar_def, h.eulerChar_eq]

/-- Any sequence of elementary collapses preserves the combinatorial Euler characteristic. -/
theorem CollapsesTo.eulerChar_eq {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    K.eulerChar = L.eulerChar := by
  induction h using CollapsesTo.trans_induction_on with
  | refl => rfl
  | single h1 => exact h1.eulerChar_eq
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Any sequence of elementary collapses preserves the reduced Euler characteristic. -/
theorem CollapsesTo.reducedEulerChar_eq {K L : PreAbstractSimplicialComplex ι}
    (h : CollapsesTo K L) : K.reducedEulerChar = L.reducedEulerChar := by
  rw [reducedEulerChar_def, reducedEulerChar_def, h.eulerChar_eq]

/-- A single-vertex precomplex `point v` has combinatorial Euler characteristic `1`. -/
@[simp, grind =]
theorem eulerChar_point (v : ι) : (point v).eulerChar = 1 := by
  have hfin : (point v).faces.Finite := (Set.finite_singleton {v}).subset fun _ ↦ mem_point.mp
  have hto : hfin.toFinset = {{v}} := by ext σ; simp [Set.Finite.mem_toFinset, mem_faces_iff]
  rw [eulerChar_eq_sum_toFinset hfin, hto, Finset.sum_singleton, Finset.card_singleton]; norm_num

/-- A single-vertex precomplex `point v` has reduced Euler characteristic `0`. -/
@[simp, grind =]
theorem reducedEulerChar_point (v : ι) : (point v).reducedEulerChar = 0 := by
  rw [reducedEulerChar_def, eulerChar_point]; norm_num

/-- If `K` collapses to `point v`, then `χ(K) = 1`. -/
theorem CollapsesTo.eulerChar_eq_one_of_point {K : PreAbstractSimplicialComplex ι} {v : ι}
    (h : CollapsesTo K (point v)) : K.eulerChar = 1 := h.eulerChar_eq.trans (eulerChar_point v)

/-- If `K` collapses to `point v`, then `\tilde{χ}(K) = 0`. -/
theorem CollapsesTo.reducedEulerChar_eq_zero_of_point {K : PreAbstractSimplicialComplex ι} {v : ι}
    (h : CollapsesTo K (point v)) : K.reducedEulerChar = 0 :=
  h.reducedEulerChar_eq.trans (reducedEulerChar_point v)

/-- Every collapsible precomplex has combinatorial Euler characteristic `1`. -/
theorem Collapsible.eulerChar_eq_one {K : PreAbstractSimplicialComplex ι} (h : Collapsible K) :
    K.eulerChar = 1 := let ⟨_, hv⟩ := collapsible_iff.mp h; hv.eulerChar_eq_one_of_point

/-- Every collapsible precomplex has reduced Euler characteristic `0`. -/
theorem Collapsible.reducedEulerChar_eq_zero {K : PreAbstractSimplicialComplex ι}
    (h : Collapsible K) : K.reducedEulerChar = 0 := by
  rw [reducedEulerChar_def, h.eulerChar_eq_one]; norm_num

/-- Every finite cone with apex `v` has combinatorial Euler characteristic `1`. -/
theorem IsCone.eulerChar_eq_one [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}
    (h : IsCone K v) (hK : K.faces.Finite) : K.eulerChar = 1 := (h.collapsible hK).eulerChar_eq_one

/-- Every finite cone with apex `v` has reduced Euler characteristic `0`. -/
theorem IsCone.reducedEulerChar_eq_zero [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {v : ι} (h : IsCone K v) (hK : K.faces.Finite) : K.reducedEulerChar = 0 :=
  (h.collapsible hK).reducedEulerChar_eq_zero

/-- The simplicial cone over any finite precomplex `K` has Euler characteristic `1`. -/
theorem eulerChar_cone {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    (cone K).eulerChar = 1 := (collapsible_cone hK).eulerChar_eq_one

/-- The simplicial cone over any finite precomplex `K` has reduced Euler characteristic `0`. -/
theorem reducedEulerChar_cone {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    (cone K).reducedEulerChar = 0 := (collapsible_cone hK).reducedEulerChar_eq_zero

/-- An abstract simplex on a nonempty set `V` has combinatorial Euler characteristic `1`. -/
theorem eulerChar_simplex {V : Finset ι} (hV : V.Nonempty) : (simplex V).eulerChar = 1 :=
  (collapsible_simplex hV).eulerChar_eq_one

end CollapseAndCones

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Bounded-dimension alternating face-count formula for an abstract simplicial complex `K`. -/
theorem eulerChar_eq_sum_faceCount {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * (K.faceCount k : ℤ) := by
  rw [eulerChar_def]; exact PreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount hK hd

/-- The realization of an abstract simplicial complex with `K.faces.Finite` has finite CW type. -/
theorem finiteCWType_realization_of_finite_faces {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) : TauCeti.FiniteCWType (Realization K) := by
  have : Finite (TauCeti.SetLike.Face K) := hK; infer_instance

/-- The CW Euler characteristic of `Realization K` equals `K.eulerChar`. -/
theorem eulerChar_realization_eq_eulerChar (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    TauCeti.eulerChar (Realization K) = K.eulerChar := by
  rw [eulerChar_realization, eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def]; rfl

/-- `K.faces.Finite` form of `TauCeti.eulerChar (Realization K) = K.eulerChar`. -/
theorem eulerChar_realization_eq_eulerChar_of_finite {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    @TauCeti.eulerChar (Realization K) inferInstance
      (finiteCWType_realization_of_finite_faces hK) = K.eulerChar := by
  have : Finite (TauCeti.SetLike.Face K) := hK
  exact eulerChar_realization_eq_eulerChar K

end AbstractSimplicialComplex
