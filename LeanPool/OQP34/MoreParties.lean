/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.MoreSettings
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# More parties (Lemma 10 and Theorem B)

PaperLib defines the correlation sets for two parties only (copied in
`OQP34.PaperLib.QuantumCorrelations`). This file defines them for `n`
parties, following PaperLib's two-party definitions: projection-valued measures and a unit
vector, with the parties' operators multiplied in party order.

* `OQP34.MultiCorrelation X A`: an `n`-party correlation `p(a | x)`, where party `i` has settings
  `X i` and outcomes `A i`.
* `OQP34.MultiFiniteTensorCorrelations`: `C_q`. Party `i` holds `ℂ^(d i)`, the joint space is
  `ℂ^(∏ i, d i)`, and party `i`'s operators act on coordinate `i` (`OQP34.ampCLM`).
* `OQP34.MultiCommutingOperatorCorrelations`: `C_qc`. One Hilbert space, a PVM for each party and
  setting, operators of different parties commuting.
* `OQP34.IsSemialgebraicMultiSet`: the flattened set in `ℝ^((∏ i, X i) × (∏ i, A i))` is
  semialgebraic.

For two parties these sets agree with PaperLib's (`OQP34.Controls.two_party_cq_consistency`,
`OQP34.Controls.two_party_cqc_consistency`). As in `OQP34.TheoremA`, `C_q` is the projective,
pure-state model, contained in the POVM and density-operator `C_q` of the written proof; since it
enters only through `C_q ⊆ C`, this makes the theorems below at least as strong as the written
ones. The `n`-party closure `C_qa` (`OQP34.MultiApproxTensorCorrelations`) is covered too: `ρ`
maps `n`-party `C_q` into two-party `C_q` (slice the state along the other parties' coordinates;
`C_q` is convex), so by continuity it maps `n`-party `C_qa` into two-party `C_qa ⊆ C_qc`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

/-! ### Definitions -/

section Defs

variable {n : ℕ}

/-- An `n`-party correlation `p(a | x)`: party `i` has settings `X i` and outcomes `A i`. -/
abbrev MultiCorrelation (X A : Fin n → Type*) : Type _ :=
  ((i : Fin n) → X i) → ((i : Fin n) → A i) → ℝ

/-- An `n`-party correlation as a vector in `ℝ^((∏ i, X i) × (∏ i, A i))`. -/
def multiFlatten (X A : Fin n → Type*) (p : MultiCorrelation X A) :
    ((i : Fin n) → X i) × ((i : Fin n) → A i) → ℝ :=
  fun q => p q.1 q.2

/-- A set of `n`-party correlations is semialgebraic if its flattened image is. -/
def IsSemialgebraicMultiSet {X A : Fin n → Type*} (C : Set (MultiCorrelation X A)) : Prop :=
  TauCeti.IsSemialgebraic (multiFlatten X A '' C)

/-- The Born rule `p(a | x) = Re ⟪ξ, E^1_{x_1,a_1} ⋯ E^n_{x_n,a_n} ξ⟫`, with the parties'
operators multiplied in party order. For the strategies in `C_q` and `C_qc` (PVMs, operators of
different parties commuting, a unit vector) this is a probability distribution; for arbitrary
operators it is just a real table. -/
def multiTable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X A : Fin n → Type*}
    (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H) : MultiCorrelation X A :=
  fun x a => (⟪ξ, (List.ofFn fun i => E i (x i) (a i)).prod ξ⟫_ℂ).re

/-- Party `i`'s operator `T` on `ℂ^(d i)`, acting on coordinate `i` of `ℂ^(∏ j, d j)`. -/
def ampCLM {d : Fin n → ℕ} (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    EuclideanSpace ℂ ((j : Fin n) → Fin (d j)) →L[ℂ] EuclideanSpace ℂ ((j : Fin n) → Fin (d j)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => WithLp.toLp 2 fun p =>
        T (WithLp.toLp 2 fun k => ξ (Function.update p i k)) (p i)
      map_add' := fun ξ η => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_add T
          (WithLp.toLp 2 fun k => ξ (Function.update p i k))
          (WithLp.toLp 2 fun k => η (Function.update p i k)))) (p i)
      map_smul' := fun c ξ => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_smul T c
          (WithLp.toLp 2 fun k => ξ (Function.update p i k)))) (p i) }

theorem ampCLM_apply {d : Fin n → ℕ} (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
    (ξ : EuclideanSpace ℂ ((j : Fin n) → Fin (d j))) (p : (j : Fin n) → Fin (d j)) :
    ampCLM i T ξ p = T (WithLp.toLp 2 fun k => ξ (Function.update p i k)) (p i) := rfl

variable (X A : Fin n → Type*) [∀ i, Fintype (A i)]

/-- `C_q` for `n` parties: party `i` holds `ℂ^(d i)` with `d i ≥ 1` and a PVM for each setting,
and the state is a unit vector of `ℂ^(∏ i, d i)`. -/
def MultiFiniteTensorCorrelations : Set (MultiCorrelation X A) :=
  {p | ∃ d : Fin n → ℕ, (∀ i, 1 ≤ d i) ∧
    ∃ (E : (i : Fin n) → X i → A i →
        EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
      (ξ : EuclideanSpace ℂ ((i : Fin n) → Fin (d i))),
      (∀ i, IsCompletePVMSystem (EuclideanSpace ℂ (Fin (d i))) (E i)) ∧ ‖ξ‖ = 1 ∧
      p = multiTable (fun i x a => ampCLM i (E i x a)) ξ}

/-- `C_qc` for `n` parties: one Hilbert space, a PVM for each party and setting, operators of
different parties commuting, and a unit vector. The Hilbert space is in `Type`, as in PaperLib.
For countable (in particular finite) sets of settings this loses nothing, since a realisation
restricts to the separable subspace generated by its vector under the operators. -/
def MultiCommutingOperatorCorrelations : Set (MultiCorrelation X A) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H),
      (∀ i, IsCompletePVMSystem H (E i)) ∧
      (∀ i j, i ≠ j → ∀ x y a b, E i x a * E j y b = E j y b * E i x a) ∧
      ‖ξ‖ = 1 ∧ p = multiTable E ξ}

end Defs

/-! ### Party operators on the joint space -/

section Amp

theorem isCompletePVMSystem_map {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {X A : Type*} [Fintype A] (φ : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (K' →L[ℂ] K')) {E : X → A → K →L[ℂ] K}
    (hE : IsCompletePVMSystem K E) : IsCompletePVMSystem K' (fun x a => φ (E x a)) :=
  ⟨fun x a => isStarProjection_map φ (hE.1 x a),
   fun x a b h => by simp only; rw [← map_mul, hE.2.1 x a b h, map_zero],
   fun x => by simp only; rw [← map_sum, hE.2.2 x, map_one]⟩

theorem euclidean_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ ι) (k : ι) :
    T v k = ∑ l, v l * T (EuclideanSpace.single l 1) k := by
  have hv : v = ∑ l, v l • EuclideanSpace.single l (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; simp [smul_eq_mul]

variable {n : ℕ} {d : Fin n → ℕ}

/-- The coordinates other than `i`. -/
abbrev Rest (d : Fin n → ℕ) (i : Fin n) : Type := (j : {j // j ≠ i}) → Fin (d j)

/-- `ℂ^(∏ j, d j)` split as coordinate `i` times the others. -/
def splitEquiv (d : Fin n → ℕ) (i : Fin n) :
    Fin (d i) × Fin (Fintype.card (Rest d i)) ≃ ((j : Fin n) → Fin (d j)) :=
  ((Equiv.refl _).prodCongr (Fintype.equivFin (Rest d i)).symm).trans
    (Equiv.piSplitAt i (fun j => Fin (d j))).symm

theorem splitEquiv_symm_fst (i : Fin n) (p : (j : Fin n) → Fin (d j)) :
    ((splitEquiv d i).symm p).1 = p i := rfl

theorem splitEquiv_update (i : Fin n) (p : (j : Fin n) → Fin (d j)) (k : Fin (d i)) :
    splitEquiv d i (k, ((splitEquiv d i).symm p).2) = Function.update p i k := by
  funext j
  by_cases h : j = i
  · subst h; simp [splitEquiv]
  · simp [splitEquiv, h]

/-- The isometry behind `splitEquiv`. -/
def splitIso (d : Fin n → ℕ) (i : Fin n) :
    EuclideanSpace ℂ (Fin (d i) × Fin (Fintype.card (Rest d i))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((j : Fin n) → Fin (d j)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv d i)

/-- Acting on coordinate `i` is `T ⊗ 1` after splitting off coordinate `i`. -/
theorem ampCLM_eq (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    ampCLM i T = (splitIso d i).conjStarAlgEquiv (tensorLeftCLM T) := by
  ext ξ p
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  simp only [splitIso, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, tensorLeftCLM_apply,
    ampCLM_apply, Equiv.symm_symm, splitEquiv_update, splitEquiv_symm_fst]

theorem isCompletePVMSystem_ampCLM {X A : Type*} [Fintype A] (i : Fin n)
    {E : X → A → EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))}
    (hE : IsCompletePVMSystem _ E) : IsCompletePVMSystem _ (fun x a => ampCLM i (E x a)) := by
  simp only [ampCLM_eq]
  exact isCompletePVMSystem_map _ (isCompletePVMSystem_tensorLeftCLM hE)

theorem ampCLM_sum (i : Fin n) {ι : Type*} (s : Finset ι)
    (T : ι → EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    ampCLM i (∑ k ∈ s, T k) = ∑ k ∈ s, ampCLM i (T k) := by
  simp only [ampCLM_eq, tensorLeftCLM_sum, map_sum]

theorem ampCLM_one (i : Fin n) :
    ampCLM i (1 : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) = 1 := by
  simp only [ampCLM_eq, tensorLeftCLM_one, map_one]

/-- Operators acting on different coordinates commute. -/
theorem ampCLM_mul_ampCLM {i j : Fin n} (hij : i ≠ j)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
    (S : EuclideanSpace ℂ (Fin (d j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j))) :
    ampCLM i T * ampCLM j S = ampCLM j S * ampCLM i T := by
  ext ξ p
  change ampCLM i T (ampCLM j S ξ) p = ampCLM j S (ampCLM i T ξ) p
  rw [ampCLM_apply, ampCLM_apply, euclidean_apply_eq_sum T, euclidean_apply_eq_sum S]
  have hl : ∀ l : Fin (d i), ampCLM j S ξ (Function.update p i l) =
      ∑ l' : Fin (d j), ξ (Function.update (Function.update p i l) j l') *
        S (EuclideanSpace.single l' 1) (p j) := fun l => by
    rw [ampCLM_apply, euclidean_apply_eq_sum S, Function.update_of_ne hij.symm]
  have hr : ∀ l' : Fin (d j), ampCLM i T ξ (Function.update p j l') =
      ∑ l : Fin (d i), ξ (Function.update (Function.update p i l) j l') *
        T (EuclideanSpace.single l 1) (p i) := fun l' => by
    rw [ampCLM_apply, euclidean_apply_eq_sum T, Function.update_of_ne hij]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Function.update_comm hij]
  simp only [hl, hr, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Amp

/-- `C_q ⊆ C_qc` for `n` parties. -/
theorem multiFiniteTensorCorrelations_subset {n : ℕ} (X A : Fin n → Type*)
    [∀ i, Fintype (A i)] :
    MultiFiniteTensorCorrelations X A ⊆ MultiCommutingOperatorCorrelations X A := by
  rintro p ⟨d, -, E, ξ, hE, hξ, rfl⟩
  exact ⟨EuclideanSpace ℂ ((i : Fin n) → Fin (d i)), inferInstance, inferInstance, inferInstance,
    fun i x a => ampCLM i (E i x a), ξ, fun i => isCompletePVMSystem_ampCLM i (hE i),
    fun i j hij x y a b => ampCLM_mul_ampCLM hij _ _, hξ, rfl⟩

/-! ### Summing out parties -/

/-- Summing an ordered product of one factor per party over a box of outcomes gives the ordered
product of the sums. No commutativity is needed. -/
theorem sum_piFinset_prod_ofFn {R : Type*} [Semiring R] :
    ∀ {n : ℕ} {A : Fin n → Type*} (G : (i : Fin n) → A i → R) (t : (i : Fin n) → Finset (A i)),
      ∑ a ∈ Fintype.piFinset t, (List.ofFn fun i => G i (a i)).prod =
        (List.ofFn fun i => ∑ b ∈ t i, G i b).prod
  | 0, A, G, t => by simp
  | n + 1, A, G, t => by
    have hS : Fintype.piFinset t =
        (t 0 ×ˢ Fintype.piFinset (Fin.tail t)).map (Fin.consEquiv A).toEmbedding := by
      simpa using Finset.filter_piFinset_eq_map_consEquiv t (fun _ => True)
    rw [hS, Finset.sum_map, Finset.sum_product, List.ofFn_succ, List.prod_cons, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.coe_toEmbedding, Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons,
      Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum]
    congr 1
    exact sum_piFinset_prod_ofFn (fun i => G i.succ) (Fin.tail t)

theorem isCompletePVMSystem_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X A : Type*} [Fintype A] [DecidableEq A] (c : A) :
    IsCompletePVMSystem H (fun (_ : X) (a : A) => if a = c then (1 : H →L[ℂ] H) else 0) := by
  refine ⟨fun x a => ?_, fun x a b hab => ?_, fun x => ?_⟩
  · simp only
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  · simp only
    split_ifs with h1 h2 <;> simp_all
  · rw [Finset.sum_ite_eq' Finset.univ c]
    simp

section Drop

variable {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (A i)]

/-- The outcomes kept by `dropParties`: `a₀` for party `0`, `a₁` for party `1`, and every
outcome for the other parties. -/
def keepSets (a₀ : A 0) (a₁ : A 1) : (i : Fin (m + 2)) → Finset (A i) :=
  Fin.cons {a₀} (Fin.cons {a₁} fun _ => Finset.univ)

/-- Lemma 10's `ρ`: keep parties `0` and `1`, give every other party `j` the fixed setting `z j`,
and sum over the other parties' outcomes. -/
def dropParties (z : (j : Fin m) → X j.succ.succ) (p : MultiCorrelation X A) :
    BipartiteCorrelation (X 0) (X 1) (A 0) (A 1) :=
  fun x₀ x₁ a₀ a₁ => ∑ a ∈ Fintype.piFinset (keepSets a₀ a₁), p (Fin.cons x₀ (Fin.cons x₁ z)) a

theorem dropParties_multiTable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : (i : Fin (m + 2)) → X i → A i → H →L[ℂ] H)
    (hE : ∀ i, IsCompletePVMSystem H (E i)) (ξ : H) (z : (j : Fin m) → X j.succ.succ) :
    dropParties z (multiTable E ξ) = pvmCorrelationTable (E 0) (E 1) ξ := by
  funext x₀ x₁ a₀ a₁
  have hsum : ∀ i x, ∑ a, E i x a = 1 := fun i => (hE i).2.2
  have key : ∑ a ∈ Fintype.piFinset (keepSets a₀ a₁),
      (List.ofFn fun i => E i ((Fin.cons x₀ (Fin.cons x₁ z) : (i : Fin (m + 2)) → X i) i)
        (a i)).prod = E 0 x₀ a₀ * E 1 x₁ a₁ := by
    rw [sum_piFinset_prod_ofFn, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    change (∑ b ∈ {a₀}, E 0 x₀ b) * ((∑ b ∈ {a₁}, E 1 x₁ b) *
      (List.ofFn fun j : Fin m => ∑ b, E j.succ.succ (z j) b).prod) = _
    simp [hsum]
  simp only [dropParties, multiTable, pvmCorrelationTable_apply]
  rw [← key]
  simp only [sum_apply, inner_sum, Complex.re_sum]

/-- Lemma 10, `C_qc` half: `ρ(C) ⊆ C_qc`. -/
theorem image_dropParties_subset (z : (j : Fin m) → X j.succ.succ) {C : Set (MultiCorrelation X A)}
    (hqc : C ⊆ MultiCommutingOperatorCorrelations X A) :
    dropParties z '' C ⊆ CommutingOperatorCorrelations (X 0) (X 1) (A 0) (A 1) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨H, i1, i2, i3, E, ξ, hE, hcomm, hξ, rfl⟩ := hqc hp
  exact ⟨H, i1, i2, i3, E 0, E 1, ξ, hE 0, hE 1, hcomm 0 1 zero_ne_one, hξ,
    dropParties_multiTable E hE ξ z⟩

/-- Dimensions for lifting a two-party strategy: `dA`, `dB`, then `1` for every other party. -/
def liftDim (m dA dB : ℕ) : Fin (m + 2) → ℕ := Fin.cons dA (Fin.cons dB fun _ => 1)

/-- `Fin dA × Fin dB` is the product of the coordinates of `liftDim`. -/
def liftEquiv (m dA dB : ℕ) : Fin dA × Fin dB ≃ ((j : Fin (m + 2)) → Fin (liftDim m dA dB j)) where
  toFun q := Fin.cons q.1 (Fin.cons q.2 fun _ => (0 : Fin 1))
  invFun p := (p 0, p 1)
  left_inv q := rfl
  right_inv p := by
    funext j
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) j
    exact Subsingleton.elim (α := Fin 1) _ _

/-- The isometry behind `liftEquiv`. -/
def liftIso (m dA dB : ℕ) : EuclideanSpace ℂ (Fin dA × Fin dB) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ ((j : Fin (m + 2)) → Fin (liftDim m dA dB j)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (liftEquiv m dA dB)

theorem liftIso_apply {dA dB : ℕ} (η : EuclideanSpace ℂ (Fin dA × Fin dB))
    (p : (j : Fin (m + 2)) → Fin (liftDim m dA dB j)) : liftIso m dA dB η p = η (p 0, p 1) := rfl

theorem ampCLM_zero_liftIso {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    ampCLM (d := liftDim m dA dB) 0 T (liftIso m dA dB η) =
      liftIso m dA dB (tensorLeftCLM T η) := by
  ext p
  change T (WithLp.toLp 2 fun k => liftIso m dA dB η (Function.update p 0 k)) (p 0) =
    tensorLeftCLM T η (p 0, p 1)
  have h : (fun k => liftIso m dA dB η (Function.update p 0 k)) = fun i => η (i, p 1) := by
    funext k
    rw [liftIso_apply, Function.update_self,
      Function.update_of_ne (zero_ne_one (α := Fin (m + 2))).symm]
  exact congrArg (fun v : Fin dA → ℂ => T (WithLp.toLp 2 v) (p 0)) h

theorem ampCLM_one_liftIso {dA dB : ℕ}
    (S : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    ampCLM (d := liftDim m dA dB) 1 S (liftIso m dA dB η) =
      liftIso m dA dB (tensorRightCLM S η) := by
  ext p
  change S (WithLp.toLp 2 fun k => liftIso m dA dB η (Function.update p 1 k)) (p 1) =
    tensorRightCLM S η (p 0, p 1)
  have h : (fun k => liftIso m dA dB η (Function.update p 1 k)) = fun j => η (p 0, j) := by
    funext k
    rw [liftIso_apply, Function.update_self, Function.update_of_ne (zero_ne_one (α := Fin (m + 2)))]
  exact congrArg (fun v : Fin dB → ℂ => S (WithLp.toLp 2 v) (p 1)) h

variable [∀ i, Nonempty (A i)]

/-- Lemma 10, `C_q` half: every two-party `C_q` correlation is `ρ` of an `n`-party `C_q`
correlation. The extra parties hold `ℂ` and always answer a fixed outcome. -/
theorem cq_subset_image_dropParties (z : (j : Fin m) → X j.succ.succ)
    {C : Set (MultiCorrelation X A)} (hq : MultiFiniteTensorCorrelations X A ⊆ C) :
    FiniteTensorCorrelations (X 0) (X 1) (A 0) (A 1) ⊆ dropParties z '' C := by
  classical
  rintro p ⟨dA, dB, h1, h2, E, F, ξ, hE, hF, hξ, rfl⟩
  let c₀ : (j : Fin m) → A j.succ.succ := fun j => Classical.arbitrary _
  let E' : (i : Fin (m + 2)) → X i → A i → EuclideanSpace ℂ (Fin (liftDim m dA dB i)) →L[ℂ]
      EuclideanSpace ℂ (Fin (liftDim m dA dB i)) :=
    Fin.cons E (Fin.cons F fun j _ c => if c = c₀ j then 1 else 0)
  have hE' : ∀ i, IsCompletePVMSystem _ (E' i) := fun i =>
    Fin.cases hE (fun i => Fin.cases hF (fun j => isCompletePVMSystem_const (c₀ j)) i) i
  refine ⟨multiTable (fun i x a => ampCLM i (E' i x a)) (liftIso m dA dB ξ),
    hq ⟨liftDim m dA dB, fun i => Fin.cases h1 (fun i => Fin.cases h2 (fun _ => le_rfl) i) i,
      E', _, hE', by rw [LinearIsometryEquiv.norm_map, hξ], rfl⟩, ?_⟩
  rw [dropParties_multiTable _ (fun i => isCompletePVMSystem_ampCLM i (hE' i))]
  funext x y a b
  simp only [pvmCorrelationTable_apply, mul_apply_eq_comp]
  change (⟪liftIso m dA dB ξ, ampCLM 0 (E x a) (ampCLM 1 (F y b) (liftIso m dA dB ξ))⟫_ℂ).re = _
  rw [ampCLM_one_liftIso, ampCLM_zero_liftIso, LinearIsometryEquiv.inner_map_map]

omit [∀ i, Nonempty (A i)] in
/-- `ρ` is linear, so it maps semialgebraic sets to semialgebraic sets. -/
theorem isSemialgebraic_image_dropParties [∀ i, Finite (X i)] (z : (j : Fin m) → X j.succ.succ)
    {C : Set (MultiCorrelation X A)} (hC : IsSemialgebraicMultiSet C) :
    IsSemialgebraicBehaviorSet (dropParties z '' C) := by
  let P : X 0 × X 1 × A 0 × A 1 → MvPolynomial (((i : Fin (m + 2)) → X i) ×
      ((i : Fin (m + 2)) → A i)) ℝ := fun q =>
    ∑ a ∈ Fintype.piFinset (keepSets q.2.2.1 q.2.2.2),
      MvPolynomial.X ((Fin.cons q.1 (Fin.cons q.2.1 z) : (i : Fin (m + 2)) → X i), a)
  have h := TauCeti.IsSemialgebraic.image_eval hC P
  unfold IsSemialgebraicBehaviorSet
  convert h using 1
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun p _ => ?_
  funext q
  simp [P, dropParties, multiFlatten, MvPolynomial.eval_X, map_sum]

end Drop

/-! ### Relabelling parties -/

section Relabel

theorem isCompletePVMSystem_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X X' A A' : Type*} [Fintype A] [Fintype A'] (eX : X ≃ X') (eA : A ≃ A')
    {E : X → A → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) :
    IsCompletePVMSystem H (fun x a => E (eX.symm x) (eA.symm a)) :=
  ⟨fun _ _ => hE.1 _ _, fun _ _ _ h => hE.2.1 _ _ _ (eA.symm.injective.ne h),
   fun x => by simp only; rw [eA.symm.sum_comp (fun a => E (eX.symm x) a)]; exact hE.2.2 _⟩

variable {n : ℕ}

/-- Renaming each party's settings and outcomes along bijections keeps a correlation in `C_q`. -/
theorem mem_multiFiniteTensorCorrelations_congr {X X' A A' : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Fintype (A' i)] (eX : ∀ i, X i ≃ X' i) (eA : ∀ i, A i ≃ A' i)
    {p : MultiCorrelation X A} (hp : p ∈ MultiFiniteTensorCorrelations X A) :
    (fun x a => p (fun i => (eX i).symm (x i)) (fun i => (eA i).symm (a i))) ∈
      MultiFiniteTensorCorrelations X' A' := by
  obtain ⟨d, hd, E, ξ, hE, hξ, rfl⟩ := hp
  exact ⟨d, hd, fun i x a => E i ((eX i).symm x) ((eA i).symm a), ξ,
    fun i => isCompletePVMSystem_congr (eX i) (eA i) (hE i), hξ, rfl⟩

variable (σ : Equiv.Perm (Fin n))

/-- An ordered product of pairwise commuting factors does not depend on the order. -/
theorem prod_ofFn_comp_perm {M : Type*} [Monoid M] (f : Fin n → M)
    (hf : ∀ i j, i ≠ j → f i * f j = f j * f i) :
    (List.ofFn (f ∘ σ)).prod = (List.ofFn f).prod :=
  (σ.ofFn_comp_perm f).prod_eq' (List.pairwise_ofFn.2 fun _ _ hij =>
    hf _ _ (σ.injective.ne hij.ne))

theorem prod_ofFn_map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (φ : F) (f : Fin n → M) :
    (List.ofFn fun k => φ (f k)).prod = φ (List.ofFn f).prod := by
  rw [map_list_prod, List.map_ofFn]; rfl

theorem piCongrLeft_update {P : Fin n → Type*} (f : (k : Fin n) → P (σ k)) (k : Fin n)
    (v : P (σ k)) :
    Equiv.piCongrLeft P σ (Function.update f k v) =
      Function.update (Equiv.piCongrLeft P σ f) (σ k) v := by
  funext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  by_cases h : j = k
  · subst h; simp
  · rw [Equiv.piCongrLeft_apply_apply, Function.update_of_ne h,
      Function.update_of_ne (σ.injective.ne h), Equiv.piCongrLeft_apply_apply]

theorem piCongrLeft_cast {P : Fin n → Type*} (x : (i : Fin n) → P i) :
    Equiv.piCongrLeft (fun k => P (σ k)) σ.symm
        (fun i => (Equiv.cast (congrArg P (σ.apply_symm_apply i))).symm (x i)) =
      (Equiv.piCongrLeft P σ).symm x := by
  funext k
  rw [Equiv.piCongrLeft_apply_eq_cast, Equiv.piCongrLeft_symm_apply]
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  rw [← Equiv.cast_symm, Equiv.cast_apply]
  exact cast_heq _ _

/-- Relabel the parties: party `k` of the new scenario is party `σ k` of the old one. -/
def relabel {X A : Fin n → Type*} (p : MultiCorrelation X A) :
    MultiCorrelation (fun k => X (σ k)) (fun k => A (σ k)) :=
  fun x a => p (Equiv.piCongrLeft X σ x) (Equiv.piCongrLeft A σ a)

variable {X A : Fin n → Type*}

theorem relabel_multiTable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H)
    (hc : ∀ i j, i ≠ j → ∀ x y a b, E i x a * E j y b = E j y b * E i x a) :
    relabel σ (multiTable E ξ) = multiTable (fun k => E (σ k)) ξ := by
  funext x a
  simp only [relabel, multiTable]
  have h : (List.ofFn fun k => E (σ k) (x k) (a k)) = List.ofFn ((fun i =>
      E i (Equiv.piCongrLeft X σ x i) (Equiv.piCongrLeft A σ a i)) ∘ σ) := by
    congr 1; funext k; simp only [Function.comp_apply, Equiv.piCongrLeft_apply_apply]
  rw [h, prod_ofFn_comp_perm σ _ fun i j hij => hc i j hij _ _ _ _]

/-- The isometry of `ℂ^(∏ i, d i)` that relabels the coordinates. -/
def relabelIso (d : Fin n → ℕ) :
    EuclideanSpace ℂ ((i : Fin n) → Fin (d i)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((k : Fin n) → Fin (d (σ k))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrLeft (fun i => Fin (d i)) σ).symm

theorem relabelIso_apply {d : Fin n → ℕ} (ξ : EuclideanSpace ℂ ((i : Fin n) → Fin (d i)))
    (q : (k : Fin n) → Fin (d (σ k))) :
    relabelIso σ d ξ q = ξ (Equiv.piCongrLeft (fun i => Fin (d i)) σ q) := rfl

theorem ampCLM_relabelIso {d : Fin n → ℕ} (k : Fin n)
    (T : EuclideanSpace ℂ (Fin (d (σ k))) →L[ℂ] EuclideanSpace ℂ (Fin (d (σ k))))
    (ξ : EuclideanSpace ℂ ((i : Fin n) → Fin (d i))) :
    ampCLM (d := fun k => d (σ k)) k T (relabelIso σ d ξ) = relabelIso σ d (ampCLM (σ k) T ξ) := by
  ext q
  change T (WithLp.toLp 2 fun l => ξ (Equiv.piCongrLeft (fun i => Fin (d i)) σ
      (Function.update q k l))) (q k) =
    T (WithLp.toLp 2 fun l => ξ (Function.update (Equiv.piCongrLeft (fun i => Fin (d i)) σ q)
      (σ k) l)) (Equiv.piCongrLeft (fun i => Fin (d i)) σ q (σ k))
  simp only [piCongrLeft_update, Equiv.piCongrLeft_apply_apply]

theorem ampCLM_relabel {d : Fin n → ℕ} (k : Fin n)
    (T : EuclideanSpace ℂ (Fin (d (σ k))) →L[ℂ] EuclideanSpace ℂ (Fin (d (σ k)))) :
    ampCLM (d := fun k => d (σ k)) k T =
      (relabelIso σ d).conjStarAlgEquiv (ampCLM (σ k) T) := by
  ext ξ q
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  conv_lhs => rw [← (relabelIso σ d).apply_symm_apply ξ]
  rw [ampCLM_relabelIso]

variable [∀ i, Fintype (A i)]

/-- Relabelling maps `C_qc` into `C_qc`. -/
theorem relabel_mem_cqc {p : MultiCorrelation X A}
    (hp : p ∈ MultiCommutingOperatorCorrelations X A) :
    relabel σ p ∈ MultiCommutingOperatorCorrelations (fun k => X (σ k)) (fun k => A (σ k)) := by
  obtain ⟨H, i1, i2, i3, E, ξ, hE, hc, hξ, rfl⟩ := hp
  exact ⟨H, i1, i2, i3, fun k => E (σ k), ξ, fun k => hE (σ k),
    fun k l hkl x y a b => hc _ _ (σ.injective.ne hkl) x y a b, hξ, relabel_multiTable σ E ξ hc⟩

/-- Relabelling maps `C_q` into `C_q`. -/
theorem relabel_mem_cq {p : MultiCorrelation X A}
    (hp : p ∈ MultiFiniteTensorCorrelations X A) :
    relabel σ p ∈ MultiFiniteTensorCorrelations (fun k => X (σ k)) (fun k => A (σ k)) := by
  obtain ⟨d, hd, E, ξ, hE, hξ, rfl⟩ := hp
  refine ⟨fun k => d (σ k), fun k => hd (σ k), fun k => E (σ k), relabelIso σ d ξ,
    fun k => hE (σ k), by rw [LinearIsometryEquiv.norm_map, hξ], ?_⟩
  rw [relabel_multiTable σ _ ξ fun i j hij x y a b => ampCLM_mul_ampCLM hij _ _]
  funext x a
  simp only [multiTable, ampCLM_relabel]
  rw [prod_ofFn_map, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

/-- Every `C_q` correlation of the relabelled scenario is a relabelled `C_q` correlation. -/
theorem cq_subset_image_relabel {C : Set (MultiCorrelation X A)}
    (hq : MultiFiniteTensorCorrelations X A ⊆ C) :
    MultiFiniteTensorCorrelations (fun k => X (σ k)) (fun k => A (σ k)) ⊆ relabel σ '' C := by
  intro p hp
  refine ⟨fun x a => p ((Equiv.piCongrLeft X σ).symm x) ((Equiv.piCongrLeft A σ).symm a),
    hq ?_, ?_⟩
  · have h := mem_multiFiniteTensorCorrelations_congr
      (X := fun i => X (σ (σ.symm i))) (A := fun i => A (σ (σ.symm i)))
      (fun i => Equiv.cast (congrArg X (σ.apply_symm_apply i)))
      (fun i => Equiv.cast (congrArg A (σ.apply_symm_apply i))) (relabel_mem_cq σ.symm hp)
    convert h using 1
    funext x a
    simp only [relabel, piCongrLeft_cast]
  · funext x a
    simp [relabel]

omit [∀ i, Fintype (A i)] in
/-- Relabelling permutes coordinates, so it maps semialgebraic sets to semialgebraic sets. -/
theorem isSemialgebraic_image_relabel [∀ i, Finite (X i)] [∀ i, Finite (A i)]
    {C : Set (MultiCorrelation X A)} (hC : IsSemialgebraicMultiSet C) :
    IsSemialgebraicMultiSet (relabel σ '' C) := by
  let P : ((k : Fin n) → X (σ k)) × ((k : Fin n) → A (σ k)) →
      MvPolynomial (((i : Fin n) → X i) × ((i : Fin n) → A i)) ℝ := fun q =>
    MvPolynomial.X (Equiv.piCongrLeft X σ q.1, Equiv.piCongrLeft A σ q.2)
  have h := TauCeti.IsSemialgebraic.image_eval hC P
  unfold IsSemialgebraicMultiSet
  convert h using 1
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun p _ => ?_
  funext q
  simp [P, relabel, multiFlatten, MvPolynomial.eval_X]

end Relabel

/-- Any two distinct parties can be moved to positions `0` and `1`. -/
theorem exists_perm_zero_one {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin (m + 2)), τ 0 = i ∧ τ 1 = j := by
  refine ⟨(Equiv.swap 1 (Equiv.swap 0 i j)).trans (Equiv.swap 0 i), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne zero_ne_one, Equiv.swap_apply_left]
    intro h
    apply hij
    have := congrArg (Equiv.swap 0 i) h
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-! ### `ρ` maps `n`-party `C_q` into two-party `C_q` -/

section DropCq

variable {m : ℕ} {d : Fin (m + 2) → ℕ}

/-- A coordinate tuple of `ℂ^(∏ j, d j)` split into coordinates `0`, `1` and the rest. -/
def split3 (d : Fin (m + 2) → ℕ) :
    Fin (d 0) × Fin (d 1) × ((j : Fin m) → Fin (d j.succ.succ)) ≃ ((j : Fin (m + 2)) → Fin (d j)) :=
  ((Equiv.refl _).prodCongr (Fin.consEquiv fun j : Fin (m + 1) => Fin (d j.succ))).trans
    (Fin.consEquiv fun j => Fin (d j))

theorem split3_apply (q : Fin (d 0) × Fin (d 1) × ((j : Fin m) → Fin (d j.succ.succ))) :
    split3 d q = (Fin.cons q.1 (Fin.cons q.2.1 q.2.2 : (j : Fin (m + 1)) → Fin (d j.succ)) :
      (j : Fin (m + 2)) → Fin (d j)) := rfl

/-- The slice of a vector of `ℂ^(∏ j, d j)` at fixed coordinates `r` of the other parties. -/
def slice (ξ : EuclideanSpace ℂ ((j : Fin (m + 2)) → Fin (d j)))
    (r : (j : Fin m) → Fin (d j.succ.succ)) : EuclideanSpace ℂ (Fin (d 0) × Fin (d 1)) :=
  WithLp.toLp 2 fun q => ξ (split3 d (q.1, q.2, r))

theorem slice_apply (ξ : EuclideanSpace ℂ ((j : Fin (m + 2)) → Fin (d j)))
    (r : (j : Fin m) → Fin (d j.succ.succ)) (q : Fin (d 0) × Fin (d 1)) :
    slice ξ r q = ξ (split3 d (q.1, q.2, r)) := rfl

theorem inner_eq_sum_slice (ξ η : EuclideanSpace ℂ ((j : Fin (m + 2)) → Fin (d j))) :
    ⟪ξ, η⟫_ℂ = ∑ r, ⟪slice ξ r, slice η r⟫_ℂ := by
  simp only [PiLp.inner_apply, slice_apply]
  rw [← (split3 d).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem slice_ampCLM (T : EuclideanSpace ℂ (Fin (d 0)) →L[ℂ] EuclideanSpace ℂ (Fin (d 0)))
    (S : EuclideanSpace ℂ (Fin (d 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d 1)))
    (ξ : EuclideanSpace ℂ ((j : Fin (m + 2)) → Fin (d j))) (r : (j : Fin m) → Fin (d j.succ.succ)) :
    slice (ampCLM 0 T (ampCLM 1 S ξ)) r = tensorLeftCLM T (tensorRightCLM S (slice ξ r)) := by
  ext q
  obtain ⟨i, k⟩ := q
  change T (WithLp.toLp 2 fun l => ampCLM 1 S ξ (Function.update (split3 d (i, k, r)) 0 l))
      (split3 d (i, k, r) 0) =
    T (WithLp.toLp 2 fun l => S (WithLp.toLp 2 fun l' => ξ (split3 d (l, l', r))) k) i
  have h : (fun l => ampCLM 1 S ξ (Function.update (split3 d (i, k, r)) 0 l)) =
      fun l => S (WithLp.toLp 2 fun l' => ξ (split3 d (l, l', r))) k := by
    funext l
    rw [split3_apply, Fin.update_cons_zero, ampCLM_apply]
    have hu : ∀ l' : Fin (d 1), Function.update (Fin.cons l (Fin.cons k r :
        (j : Fin (m + 1)) → Fin (d j.succ)) : (j : Fin (m + 2)) → Fin (d j)) 1 l' =
        split3 d (l, l', r) := fun l' => by
      change Function.update (Fin.cons l (Fin.cons k r : (j : Fin (m + 1)) → Fin (d j.succ)) :
        (j : Fin (m + 2)) → Fin (d j)) (Fin.succ (0 : Fin (m + 1))) l' = _
      exact (Fin.cons_update (α := fun j : Fin (m + 2) => Fin (d j)) l
        (Fin.cons k r : (j : Fin (m + 1)) → Fin (d j.succ)) 0 l').symm.trans
        (congrArg (Fin.cons (α := fun j : Fin (m + 2) => Fin (d j)) l)
          (Fin.update_cons_zero (α := fun j : Fin (m + 1) => Fin (d j.succ)) k r l'))
    simp only [hu]
    rfl
  exact congrArg (fun v : Fin (d 0) → ℂ => T (WithLp.toLp 2 v) i) h

theorem re_inner_smul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T S : H →L[ℂ] H) (c : ℝ) (v : H) :
    (⟪(c : ℂ) • v, T (S ((c : ℂ) • v))⟫_ℂ).re = c ^ 2 * (⟪v, T (S v)⟫_ℂ).re := by
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

variable {X A : Fin (m + 2) → Type*} [∀ i, Fintype (A i)]

/-- `ρ` maps `n`-party `C_q` into two-party `C_q`: slicing the state along the other parties'
coordinates writes `ρ(p)` as a convex combination of two-party `C_q` correlations. -/
theorem image_dropParties_cq_subset (z : (j : Fin m) → X j.succ.succ) :
    dropParties z '' MultiFiniteTensorCorrelations X A ⊆
      FiniteTensorCorrelations (X 0) (X 1) (A 0) (A 1) := by
  classical
  rintro _ ⟨p, ⟨d, hd, E, ξ, hE, hξ, rfl⟩, rfl⟩
  rw [dropParties_multiTable _ (fun i => isCompletePVMSystem_ampCLM i (hE i))]
  let t := Finset.univ.filter fun r : (j : Fin m) → Fin (d j.succ.succ) => slice ξ r ≠ 0
  let w : ((j : Fin m) → Fin (d j.succ.succ)) → ℝ := fun r => ‖slice ξ r‖ ^ 2
  let q : ((j : Fin m) → Fin (d j.succ.succ)) → BipartiteCorrelation (X 0) (X 1) (A 0) (A 1) :=
    fun r => pvmCorrelationTable (fun x a => tensorLeftCLM (dB := d 1) (E 0 x a))
      (fun y b => tensorRightCLM (dA := d 0) (E 1 y b)) (((‖slice ξ r‖⁻¹ : ℝ) : ℂ) • slice ξ r)
  have hq : ∀ r ∈ t, q r ∈ FiniteTensorCorrelations (X 0) (X 1) (A 0) (A 1) := fun r hr => by
    have hr' : slice ξ r ≠ 0 := (Finset.mem_filter.1 hr).2
    refine ⟨d 0, d 1, hd 0, hd 1, E 0, E 1, _, hE 0, hE 1, ?_, rfl⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hr')]
  have hsum : ∀ η : EuclideanSpace ℂ ((j : Fin (m + 2)) → Fin (d j)),
      ∑ r ∈ t, (⟪slice ξ r, slice η r⟫_ℂ) = ⟪ξ, η⟫_ℂ := fun η => by
    rw [inner_eq_sum_slice, Finset.sum_filter_of_ne]
    intro r _ h hr
    exact h (by rw [hr, inner_zero_left])
  have hw : ∑ r ∈ t, w r = 1 := by
    have h := congrArg Complex.re (hsum ξ)
    rw [Complex.re_sum] at h
    have e1 : ∀ v : EuclideanSpace ℂ (Fin (d 0) × Fin (d 1)), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
      fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
    have e2 : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ξ
    simp only [e1, e2, hξ, one_pow] at h
    exact h
  have heq : pvmCorrelationTable (fun x a => ampCLM 0 (E 0 x a)) (fun y b => ampCLM 1 (E 1 y b)) ξ
      = ∑ r ∈ t, w r • q r := by
    funext x y a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pvmCorrelationTable_apply, q, w,
      mul_apply_eq_comp]
    rw [← hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : ‖slice ξ r‖ ≠ 0 := norm_ne_zero_iff.2 (Finset.mem_filter.1 hr).2
    rw [slice_ampCLM, re_inner_smul_self, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr', one_pow,
      one_mul]
  rw [heq]
  exact (convex_finiteTensorCorrelations _ _ _ _).sum_mem (fun r _ => sq_nonneg _) hw hq

end DropCq

/-! ### Theorem B -/

/-- **Theorem B, parties 0 and 1.** Take `m + 2` parties. Suppose parties `0` and `1` each have
at least 3 settings and at least 3 outcomes; the other parties have any nonempty finite sets of
settings and outcomes. Then every set `C` with `C_q ⊆ C ⊆ C_qc` is not semialgebraic. -/
theorem not_isSemialgebraic_multi {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hX₀ : 3 ≤ Fintype.card (X 0)) (hX₁ : 3 ≤ Fintype.card (X 1))
    (hA₀ : 3 ≤ Fintype.card (A 0)) (hA₁ : 3 ≤ Fintype.card (A 1))
    (C : Set (MultiCorrelation X A)) (hq : MultiFiniteTensorCorrelations X A ⊆ C)
    (hqc : C ⊆ MultiCommutingOperatorCorrelations X A) :
    ¬IsSemialgebraicMultiSet C := by
  intro hC
  let z : (j : Fin m) → X j.succ.succ := fun j => Classical.arbitrary _
  exact not_isSemialgebraic_of_three_le hX₀ hX₁ hA₀ hA₁ (dropParties z '' C)
    (cq_subset_image_dropParties z hq) (image_dropParties_subset z hqc)
    (isSemialgebraic_image_dropParties z hC)

/-- `C_q` is not semialgebraic in the scenarios of Theorem B. -/
theorem not_isSemialgebraic_multi_cq {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hX₀ : 3 ≤ Fintype.card (X 0)) (hX₁ : 3 ≤ Fintype.card (X 1))
    (hA₀ : 3 ≤ Fintype.card (A 0)) (hA₁ : 3 ≤ Fintype.card (A 1)) :
    ¬IsSemialgebraicMultiSet (MultiFiniteTensorCorrelations X A) :=
  not_isSemialgebraic_multi hX₀ hX₁ hA₀ hA₁ _ subset_rfl (multiFiniteTensorCorrelations_subset X A)

/-- `C_qc` is not semialgebraic in the scenarios of Theorem B. -/
theorem not_isSemialgebraic_multi_cqc {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hX₀ : 3 ≤ Fintype.card (X 0)) (hX₁ : 3 ≤ Fintype.card (X 1))
    (hA₀ : 3 ≤ Fintype.card (A 0)) (hA₁ : 3 ≤ Fintype.card (A 1)) :
    ¬IsSemialgebraicMultiSet (MultiCommutingOperatorCorrelations X A) :=
  not_isSemialgebraic_multi hX₀ hX₁ hA₀ hA₁ _ (multiFiniteTensorCorrelations_subset X A) subset_rfl

/-- **Theorem B, any pair.** Take `m + 2` parties. Suppose two distinct parties `i` and `j` each
have at least 3 settings and at least 3 outcomes; the other parties have any nonempty finite sets
of settings and outcomes. Then every set `C` with `C_q ⊆ C ⊆ C_qc` is not semialgebraic. -/
theorem not_isSemialgebraic_multi_pair {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (MultiCorrelation X A)) (hq : MultiFiniteTensorCorrelations X A ⊆ C)
    (hqc : C ⊆ MultiCommutingOperatorCorrelations X A) :
    ¬IsSemialgebraicMultiSet C := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one hij
  intro hC
  refine not_isSemialgebraic_multi (X := fun k => X (τ k)) (A := fun k => A (τ k))
    ?_ ?_ ?_ ?_ (relabel τ '' C) (cq_subset_image_relabel τ hq) ?_
    (isSemialgebraic_image_relabel τ hC)
  · show 3 ≤ Fintype.card (X (τ 0)); rw [h0]; exact hXi
  · show 3 ≤ Fintype.card (X (τ 1)); rw [h1]; exact hXj
  · show 3 ≤ Fintype.card (A (τ 0)); rw [h0]; exact hAi
  · show 3 ≤ Fintype.card (A (τ 1)); rw [h1]; exact hAj
  · rintro _ ⟨p, hp, rfl⟩
    exact relabel_mem_cqc τ (hqc hp)

/-- `C_q` is not semialgebraic when any two parties have at least 3 settings and 3 outcomes. -/
theorem not_isSemialgebraic_multi_pair_cq {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬IsSemialgebraicMultiSet (MultiFiniteTensorCorrelations X A) :=
  not_isSemialgebraic_multi_pair hij hXi hXj hAi hAj _ subset_rfl
    (multiFiniteTensorCorrelations_subset X A)

/-- `C_qc` is not semialgebraic when any two parties have at least 3 settings and 3 outcomes. -/
theorem not_isSemialgebraic_multi_pair_cqc {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬IsSemialgebraicMultiSet (MultiCommutingOperatorCorrelations X A) :=
  not_isSemialgebraic_multi_pair hij hXi hXj hAi hAj _
    (multiFiniteTensorCorrelations_subset X A) subset_rfl


/-! ### `C_qa` for `n` parties -/

/-- `C_qa` for `n` parties: the closure of `C_q`. -/
def MultiApproxTensorCorrelations {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)] :
    Set (MultiCorrelation X A) :=
  closure (MultiFiniteTensorCorrelations X A)

theorem continuous_dropParties {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (A i)]
    (z : (j : Fin m) → X j.succ.succ) : Continuous (dropParties (A := A) z) := by
  unfold dropParties
  fun_prop

theorem continuous_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) {X A : Fin n → Type*} :
    Continuous (relabel σ (X := X) (A := A)) := by
  unfold relabel
  fun_prop

/-- `ρ` maps `n`-party `C_qa` into two-party `C_qc`: by continuity into the closure of two-party
`C_q`, which lies in `C_qc` by PaperLib. -/
theorem image_dropParties_cqa_subset {m : ℕ} {X A : Fin (m + 2) → Type} [∀ i, Fintype (A i)]
    [Finite (X 0)] [Finite (X 1)] (z : (j : Fin m) → X j.succ.succ) :
    dropParties z '' MultiApproxTensorCorrelations X A ⊆
      CommutingOperatorCorrelations (X 0) (X 1) (A 0) (A 1) :=
  (image_closure_subset_closure_image (continuous_dropParties z)).trans
    ((closure_mono (image_dropParties_cq_subset z)).trans
      (approxTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _))

/-- Theorem B for every set between `C_q` and `C_qa`, with parties `0` and `1` large. -/
theorem not_isSemialgebraic_multi_of_subset_cqa {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hX₀ : 3 ≤ Fintype.card (X 0)) (hX₁ : 3 ≤ Fintype.card (X 1))
    (hA₀ : 3 ≤ Fintype.card (A 0)) (hA₁ : 3 ≤ Fintype.card (A 1))
    (C : Set (MultiCorrelation X A)) (hq : MultiFiniteTensorCorrelations X A ⊆ C)
    (hqa : C ⊆ MultiApproxTensorCorrelations X A) :
    ¬IsSemialgebraicMultiSet C := by
  intro hC
  let z : (j : Fin m) → X j.succ.succ := fun j => Classical.arbitrary _
  exact not_isSemialgebraic_of_three_le hX₀ hX₁ hA₀ hA₁ (dropParties z '' C)
    (cq_subset_image_dropParties z hq)
    ((Set.image_mono hqa).trans (image_dropParties_cqa_subset z))
    (isSemialgebraic_image_dropParties z hC)

/-- `n`-party `C_qa` is not semialgebraic when parties `0` and `1` each have at least 3 settings
and 3 outcomes. -/
theorem not_isSemialgebraic_multi_cqa {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    (hX₀ : 3 ≤ Fintype.card (X 0)) (hX₁ : 3 ≤ Fintype.card (X 1))
    (hA₀ : 3 ≤ Fintype.card (A 0)) (hA₁ : 3 ≤ Fintype.card (A 1)) :
    ¬IsSemialgebraicMultiSet (MultiApproxTensorCorrelations X A) :=
  not_isSemialgebraic_multi_of_subset_cqa hX₀ hX₁ hA₀ hA₁ _ subset_closure subset_rfl

/-- `n`-party `C_qa` is not semialgebraic when two distinct parties each have at least 3
settings and 3 outcomes. -/
theorem not_isSemialgebraic_multi_pair_cqa {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬IsSemialgebraicMultiSet (MultiApproxTensorCorrelations X A) := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one hij
  intro hC
  refine not_isSemialgebraic_multi_of_subset_cqa (X := fun k => X (τ k))
    (A := fun k => A (τ k)) ?_ ?_ ?_ ?_ (relabel τ '' MultiApproxTensorCorrelations X A)
    (cq_subset_image_relabel τ subset_closure) ?_ (isSemialgebraic_image_relabel τ hC)
  · show 3 ≤ Fintype.card (X (τ 0)); rw [h0]; exact hXi
  · show 3 ≤ Fintype.card (X (τ 1)); rw [h1]; exact hXj
  · show 3 ≤ Fintype.card (A (τ 0)); rw [h0]; exact hAi
  · show 3 ≤ Fintype.card (A (τ 1)); rw [h1]; exact hAj
  · exact (image_closure_subset_closure_image (continuous_relabel τ)).trans
      (closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact relabel_mem_cq τ hp))

end OQP34
