/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import LeanPool.NumberTheoryToolkit.ChebotarevFourierMinors
public import LeanPool.NumberTheoryToolkit.WeightedCyclicShift
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Borel subgroups through tori in apposition in type `A`

Let `K` be an algebraically closed field of characteristic zero and `n ≥ 2`. In the matrix
model, `T` is the diagonal torus of `GL_n(K)` and `T'` is the centraliser of a weighted cyclic
shift `E` with all weights nonzero (`Matrix.GeneralLinearGroup.cyclicTorus`). The theorem
`areOppositeBorels_of_cyclicTorus_le_iff_prime` works with point subgroups of `GL_n(K)`.
It says that every coordinate flag stabiliser is opposite to every complete flag stabiliser
containing `T'`, for all such weights, exactly when `n` is prime. The stable flags are exactly
those whose stabilisers contain `T'`. Each of their stabilisers is opposite to the upper
triangular subgroup (`isOppositeUpperBorel_of_cyclicTorus_le`).

* Prime `n = p`. Let `λᵖ = Π cᵢ` and `ω` be a primitive `p`-th root of unity. The vectors
  `w_s(j) = μ_s^j / (c₀ ⋯ c_{j−1})`, `μ_s = λ ωˢ`, are eigenvectors of `E` for the `p` distinct
  eigenvalues `μ_s` (`weightedCyclicShift_mulVec_cyclicEigenvector`). A vector `v` of a
  `k`-dimensional `E`-stable subspace `W` has at most `k` nonzero coordinates in this basis,
  since each eigenvector with a nonzero coefficient lies in `W`. If `v` vanishes on the `k`
  coordinates `π(p − k), …, π(p − 1)`, its coefficients solve a square system whose matrix is,
  up to nonzero row factors, a minor `(ω^{b_j a_i})` of the Fourier matrix, invertible by
  Chebotarev's theorem (`IsPrimitiveRoot.det_pow_mul_ne_zero`). So `v = 0`
  (`eq_zero_of_mem_of_prime`).
* Composite `n = a b` with `2 ≤ b ≤ a`. For all weights `1` the eigenvectors are the Fourier
  vectors `v_s = (ζ^{s j})_j` (`fourierVector`). The indicator of the multiples of `a` is the
  average of the `a` Fourier vectors `v_{m b}`, so it lies in the step of dimension `a` of a
  Fourier flag listing them first, and in the coordinate step of dimension `n − a` of an ordering
  listing the multiples of `a` first (`fourierFlag_inf_coordinateFlag_ne_bot`).

Adapted from GrothendieckArchivesProofs (Kostant's question as transmitted by Grothendieck, folder
123; hexagon:2612.01515, AI-produced and checked by no person): the [prime case][prime], the
[composite case][composite] and the [Fourier flags][fourier], over `ℂ` there.

[prime]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/4b3486bb4992dd7c799e2f1fa0aadcf2411817ae/Literature/RepresentationTheory/Alderliefste2612_01515Prime.lean
[composite]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/4b3486bb4992dd7c799e2f1fa0aadcf2411817ae/Literature/RepresentationTheory/Alderliefste2612_01515Composite.lean
[fourier]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/4b3486bb4992dd7c799e2f1fa0aadcf2411817ae/Literature/RepresentationTheory/Alderliefste2612_01515OppositeBorels.lean

## Main statements

* `Matrix.GeneralLinearGroup.inf_coordinateFlag_eq_bot_iff_prime`: for `n ≥ 2`, every
  `E`-stable complete flag is in general position with every coordinate flag, for all weights,
  if and only if `n` is prime.
* `Matrix.GeneralLinearGroup.areOppositeBorels_of_cyclicTorus_le_iff_prime`: the same for the
  Borel subgroups through `T` and `T'`.
-/

@[expose] public section

open Module Polynomial

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K]

/-! ### The eigenvectors of the weighted cyclic shift -/

section Eigenvectors

variable {m : ℕ} (c : Fin (m + 1) → K)

/-- `P j = c₀ ⋯ c_{j−1}`. -/
noncomputable def partialProd (j : Fin (m + 1)) : K :=
  ∏ i ∈ Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < j, c i

theorem partialProd_ne_zero (hc : ∀ i, c i ≠ 0) (j : Fin (m + 1)) : partialProd c j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => hc i

theorem partialProd_zero : partialProd c 0 = 1 := by
  simp [partialProd]

theorem partialProd_add_one {j : Fin (m + 1)} (hj : (j : ℕ) < m) :
    partialProd c (j + 1) = partialProd c j * c j := by
  have hval : ((j + 1 : Fin (m + 1)) : ℕ) = j + 1 := Fin.val_add_one_of_lt (by
    rw [Fin.lt_def, Fin.val_last]; exact hj)
  have : (Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < (j + 1 : Fin (m + 1))) =
      insert j (Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  rw [partialProd, this, Finset.prod_insert (by simp), mul_comm]
  rfl

theorem partialProd_last_mul : partialProd c (Fin.last m) * c (Fin.last m) = ∏ i, c i := by
  have : (Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < (Fin.last m : ℕ)) =
      Finset.univ.erase (Fin.last m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true,
      Fin.val_last]
    constructor
    · intro h h'; rw [h'] at h; simp at h
    · intro h
      have hi := i.isLt
      have : (i : ℕ) ≠ m := fun h' => h (Fin.ext (by simpa using h'))
      omega
  rw [partialProd, this, Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

/-- The eigenvector `w(j) = μ^j / P j` of the weighted cyclic shift. -/
noncomputable def cyclicEigenvector (μ : K) : Fin (m + 1) → K :=
  fun j => μ ^ (j : ℕ) / partialProd c j

theorem cyclicEigenvector_zero_ne_zero (μ : K) : cyclicEigenvector c μ 0 ≠ 0 := by
  simp [cyclicEigenvector, partialProd_zero]

/-- `E w = μ w` when `μ^{m+1} = Π cᵢ`. -/
theorem weightedCyclicShift_mulVec_cyclicEigenvector (hc : ∀ i, c i ≠ 0) {μ : K}
    (hμ : μ ^ (m + 1) = ∏ i, c i) :
    weightedCyclicShift (m + 1) c *ᵥ cyclicEigenvector c μ = μ • cyclicEigenvector c μ := by
  funext i
  rw [weightedCyclicShift_mulVec_apply, Pi.smul_apply, smul_eq_mul, cyclicEigenvector,
    cyclicEigenvector]
  by_cases hi : (i : ℕ) < m
  · have hval : ((i + 1 : Fin (m + 1)) : ℕ) = i + 1 := Fin.val_add_one_of_lt (by
      rw [Fin.lt_def, Fin.val_last]; exact hi)
    rw [hval, partialProd_add_one c hi]
    have h1 := partialProd_ne_zero c hc i
    have h2 := hc i
    field_simp
    ring
  · have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    rw [Fin.last_add_one, Fin.val_zero, pow_zero, partialProd_zero, div_one, Fin.val_last]
    have h1 := partialProd_ne_zero c hc (Fin.last m)
    rw [← partialProd_last_mul c] at hμ
    field_simp
    rw [← pow_succ', hμ]
    ring

variable {ω : K} (hω : IsPrimitiveRoot ω (m + 1)) {lam : K} (hlam : lam ^ (m + 1) = ∏ i, c i)

/-- The eigenvalue `μ_s = λ ωˢ`. -/
def cyclicEigenvalue (lam ω : K) (s : Fin (m + 1)) : K := lam * ω ^ (s : ℕ)

include hω hlam in
theorem cyclicEigenvalue_pow (s : Fin (m + 1)) :
    cyclicEigenvalue lam ω s ^ (m + 1) = ∏ i, c i := by
  have h1 : (ω ^ (s : ℕ)) ^ (m + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  rw [cyclicEigenvalue, mul_pow, hlam, h1, mul_one]

include hlam in
theorem ne_zero_of_pow_eq_prod (hc : ∀ i, c i ≠ 0) : lam ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by omega)] at hlam
  exact (Finset.prod_ne_zero_iff.2 fun i _ => hc i) hlam.symm

include hω hlam in
theorem cyclicEigenvalue_injective (hc : ∀ i, c i ≠ 0) :
    Function.Injective (cyclicEigenvalue (m := m) lam ω) := by
  intro s t h
  simp only [cyclicEigenvalue, mul_right_inj' (ne_zero_of_pow_eq_prod c hlam hc)] at h
  exact Fin.ext (hω.pow_inj s.isLt t.isLt h)

include hω hlam in
theorem hasEigenvector_cyclicEigenvector (hc : ∀ i, c i ≠ 0) (s : Fin (m + 1)) :
    Module.End.HasEigenvector (Matrix.toLin' (weightedCyclicShift (m + 1) c))
      (cyclicEigenvalue lam ω s) (cyclicEigenvector c (cyclicEigenvalue lam ω s)) := by
  refine ⟨?_, fun h => cyclicEigenvector_zero_ne_zero c _ (congrFun h 0)⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  exact weightedCyclicShift_mulVec_cyclicEigenvector c hc (cyclicEigenvalue_pow c hω hlam s)

include hω hlam in
theorem linearIndependent_cyclicEigenvector (hc : ∀ i, c i ≠ 0) :
    LinearIndependent K fun s => cyclicEigenvector c (cyclicEigenvalue (m := m) lam ω s) :=
  Module.End.eigenvectors_linearIndependent'
    (Matrix.toLin' (weightedCyclicShift (m + 1) c)) _
    (cyclicEigenvalue_injective c hω hlam hc) _ (hasEigenvector_cyclicEigenvector c hω hlam hc)

/-- A polynomial in an endomorphism preserves the subspaces it preserves. -/
theorem aeval_apply_mem {V : Type*} [AddCommGroup V] [Module K V] {f : Module.End K V}
    {W : Submodule K V} (hW : ∀ v ∈ W, f v ∈ W) (q : K[X]) {v : V} (hv : v ∈ W) :
    aeval f q v ∈ W := by
  have hmul : ∀ (g h : Module.End K V) (y : V), (g * h) y = g (h y) := fun _ _ _ => rfl
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simpa using W.add_mem hq hr
  | monomial k a =>
    rw [aeval_monomial, hmul, Module.algebraMap_end_apply]
    refine W.smul_mem _ ?_
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', hmul]; exact hW _ ih

include hω hlam in
/-- An eigenvector with a nonzero coefficient in a vector of an `E`-stable subspace lies in it. -/
theorem cyclicEigenvector_mem (hc : ∀ i, c i ≠ 0) (W : Submodule K (Fin (m + 1) → K))
    (hW : ∀ v ∈ W, weightedCyclicShift (m + 1) c *ᵥ v ∈ W) (x : Fin (m + 1) → K)
    (hv : ∑ s, x s • cyclicEigenvector c (cyclicEigenvalue lam ω s) ∈ W) (s : Fin (m + 1))
    (hs : x s ≠ 0) : cyclicEigenvector c (cyclicEigenvalue lam ω s) ∈ W := by
  set w := fun s => cyclicEigenvector c (cyclicEigenvalue lam ω s)
  set q : K[X] := ∏ t ∈ Finset.univ.erase s, (X - C (cyclicEigenvalue lam ω t))
  set f := Matrix.toLin' (weightedCyclicShift (m + 1) c)
  have h1 := aeval_apply_mem (f := f)
    (fun u hu => hW u hu) q hv
  have hq : ∀ u, aeval f q (w u) = q.eval (cyclicEigenvalue lam ω u) • w u := fun u =>
    Module.End.aeval_apply_of_hasEigenvector (hasEigenvector_cyclicEigenvector c hω hlam hc u)
  have hqz : ∀ u, u ≠ s → q.eval (cyclicEigenvalue lam ω u) = 0 := by
    intro u hu
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩) (by simp)
  have hqs : q.eval (cyclicEigenvalue lam ω s) ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h => (Finset.mem_erase.1 ht).1 (cyclicEigenvalue_injective c hω hlam hc h).symm
  have h2 : aeval f q (∑ s, x s • w s) = (x s * q.eval (cyclicEigenvalue lam ω s)) • w s := by
    rw [map_sum, Finset.sum_eq_single s]
    · rw [map_smul, hq, smul_smul]
    · intro u _ hu; rw [map_smul, hq, hqz u hu, zero_smul, smul_zero]
    · simp
  rw [h2] at h1
  exact (W.smul_mem_iff (mul_ne_zero hs hqs)).1 h1

include hω hlam in
/-- **The prime case.** For `m + 1` prime, a vector of a `k`-dimensional `E`-stable subspace
vanishing on the `k` coordinates `π(m + 1 − k), …, π m` is zero. -/
theorem eq_zero_of_mem_of_prime [CharZero K] [Fact (m + 1).Prime] (hc : ∀ i, c i ≠ 0)
    (π : Equiv.Perm (Fin (m + 1))) (W : Submodule K (Fin (m + 1) → K)) (k : ℕ)
    (hk : k ≤ m + 1) (hdim : finrank K W = k)
    (hW : ∀ v ∈ W, weightedCyclicShift (m + 1) c *ᵥ v ∈ W) (v : Fin (m + 1) → K) (hv : v ∈ W)
    (hvan : ∀ j : Fin (m + 1), m + 1 - k ≤ (j : ℕ) → v (π j) = 0) : v = 0 := by
  classical
  set w := fun s => cyclicEigenvector c (cyclicEigenvalue lam ω s)
  have hli : LinearIndependent K w := linearIndependent_cyclicEigenvector c hω hlam hc
  set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hBw : ∀ s, B s = w s := fun s => by simp [B]
  set x := B.repr v
  have hvx : v = ∑ s, x s • w s := by
    conv_lhs => rw [← B.sum_repr v]
    simp only [hBw]
    rfl
  -- at most `k` nonzero coefficients
  set T := Finset.univ.filter fun s => x s ≠ 0
  have hmem : ∀ s ∈ T, w s ∈ W := fun s hs =>
    cyclicEigenvector_mem c hω hlam hc W hW x (by rw [hvx] at hv; exact hv) s
      (Finset.mem_filter.1 hs).2
  have hT : T.card ≤ k := by
    have hliT : LinearIndependent K (fun s : T => (⟨w s, hmem s s.property⟩ : W)) :=
      LinearIndependent.of_comp W.subtype (hli.comp _ Subtype.val_injective)
    have := hliT.fintype_card_le_finrank
    simpa [hdim] using this
  obtain ⟨T', hTT', hT'⟩ := Finset.exists_superset_card_eq hT (by simpa using hk)
  -- the square system on the `k` coordinates `π(m + 1 − k + j)`
  have hl := ne_zero_of_pow_eq_prod c hlam hc
  set e := T'.orderIsoOfFin hT'
  set a : Fin k → Fin (m + 1) := fun i => ((e i : T') : Fin (m + 1))
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  set b : Fin k → Fin (m + 1) := fun j => π ⟨m + 1 - k + j, by omega⟩
  have hb : Function.Injective b := by
    intro j j' h
    have := Fin.ext_iff.1 (π.injective h)
    exact Fin.ext (by simpa using this)
  have hsupp : ∀ s, s ∉ T' → x s = 0 := by
    intro s hs
    by_contra h
    exact hs (hTT' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hsumT : ∀ g : Fin (m + 1) → K, (∀ s, s ∉ T' → g s = 0) →
      ∑ s, g s = ∑ i, g (a i) := by
    intro g hg
    rw [← Finset.sum_subset (Finset.subset_univ T') (fun s _ hs => hg s hs),
      ← Finset.sum_coe_sort T']
    exact (Equiv.sum_comp e.toEquiv (fun s : T' => g s)).symm
  have hsys : (Matrix.of fun j i => ω ^ ((b j : ℕ) * (a i : ℕ))) *ᵥ (fun i => x (a i)) = 0 := by
    funext j
    have h0 : v (b j) = 0 := hvan ⟨m + 1 - k + j, by omega⟩ (by simp)
    rw [hvx, Finset.sum_apply] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    have hw : ∀ s, x s * w s (b j) =
        (lam ^ (b j : ℕ) / partialProd c (b j)) * (x s * ω ^ ((s : ℕ) * (b j : ℕ))) := by
      intro s
      simp only [w, cyclicEigenvector, cyclicEigenvalue]
      rw [mul_pow, ← pow_mul]
      ring
    simp only [hw] at h0
    rw [← Finset.mul_sum, mul_eq_zero] at h0
    have hne : lam ^ (b j : ℕ) / partialProd c (b j) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hl) (partialProd_ne_zero c hc _)
    have h1 := h0.resolve_left hne
    rw [hsumT _ (fun s hs => by rw [hsupp s hs, zero_mul])] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (b j : ℕ), mul_comm]
  have hxa := Matrix.eq_zero_of_mulVec_eq_zero (hω.det_pow_mul_ne_zero hb ha) hsys
  have hx : ∀ s, x s = 0 := by
    intro s
    by_cases hs : s ∈ T'
    · obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
      have := congrFun hxa i
      simp only [Pi.zero_apply] at this
      rwa [show a i = s from congrArg Subtype.val hi] at this
    · exact hsupp s hs
  rw [hvx]
  simp [hx]

end Eigenvectors

/-! ### Fourier flags -/

section Fourier

variable {n : ℕ}

/-- The Fourier vector `v_a = (ζ^{ja})_j`, written `((ζ^a)^j)_j`. -/
def fourierVector (ζ : K) (a : Fin n) : Fin n → K := fun j => (ζ ^ (a : ℕ)) ^ (j : ℕ)

/-- The Fourier flag of the ordering `σ`: `V^σ_k = ⟨v_{σ 0}, …, v_{σ (k-1)}⟩`. -/
def fourierFlag (ζ : K) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Submodule K (Fin n → K) :=
  Submodule.span K
    (Set.range fun a : Fin k => fourierVector ζ (σ (Fin.castLE (Nat.lt_succ_iff.1 k.isLt) a)))

variable {ζ : K}

/-- The Fourier vectors are the rows of the Vandermonde matrix of `ζ^a`, `a < n`: linearly
independent when `ζ` is a primitive `n`-th root of unity. -/
theorem linearIndependent_fourierVector (hζ : IsPrimitiveRoot ζ n) :
    LinearIndependent K (fourierVector (n := n) ζ) := by
  have hdet : (vandermonde fun a : Fin n => ζ ^ (a : ℕ)).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.2 fun a b hab => Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  exact linearIndependent_rows_of_det_ne_zero hdet

theorem isCompleteFlag_fourierFlag (hζ : IsPrimitiveRoot ζ n) (σ : Equiv.Perm (Fin n)) :
    IsCompleteFlag (fourierFlag ζ σ) := by
  refine ⟨fun _ _ hab => Submodule.span_mono ?_, fun k => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨Fin.castLE (Fin.le_def.1 hab) c, rfl⟩
  · rw [fourierFlag, finrank_span_eq_card, Fintype.card_fin]
    exact (linearIndependent_fourierVector hζ).comp _
      (σ.injective.comp (Fin.castLE_injective _))

/-- Each Fourier vector is an eigenvector of the cyclic shift with all weights `1`:
`E v_a = ζ^a v_a`. -/
theorem weightedCyclicShift_one_mulVec_fourierVector (hζ : IsPrimitiveRoot ζ n) (a : Fin n) :
    weightedCyclicShift n 1 *ᵥ fourierVector ζ a = ζ ^ (a : ℕ) • fourierVector ζ a := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have h1 : (ζ ^ (a : ℕ)) ^ (m + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [weightedCyclicShift_mulVec_apply, Pi.one_apply, one_mul, fourierVector, Fin.val_add,
      Fin.val_one', Nat.add_mod_mod, ← pow_eq_pow_mod _ h1, pow_succ, Pi.smul_apply,
      smul_eq_mul, mul_comm, fourierVector]

/-- The Fourier flags are stable under the cyclic shift with all weights `1`: they are spanned by
eigenvectors. -/
theorem weightedCyclicShift_one_mulVec_mem_fourierFlag (hζ : IsPrimitiveRoot ζ n)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) {v : Fin n → K} (hv : v ∈ fourierFlag ζ σ k) :
    weightedCyclicShift n 1 *ᵥ v ∈ fourierFlag ζ σ k := by
  have : fourierFlag ζ σ k ≤ (fourierFlag ζ σ k).comap
      (Matrix.toLin' (weightedCyclicShift n 1)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      weightedCyclicShift_one_mulVec_fourierVector hζ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  simpa using this hv

end Fourier

/-! ### The composite case -/

section Composite

/-- An embedding `Fin m ↪ Fin n` extends to a permutation of `Fin n` along `Fin.castLE`. -/
theorem exists_perm_castLE_eq {m n : ℕ} (hm : m ≤ n) (f : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin m, σ (Fin.castLE hm i) = f i := by
  let g : Fin m ↪ Fin n := Fin.castLEEmb hm
  let e : { x // x ∈ Set.range g } ≃ { x // x ∈ Set.range f } :=
    g.toEquivRange.symm.trans f.toEquivRange
  refine ⟨Equiv.extendSubtype e, fun i => ?_⟩
  have hi : g i ∈ Set.range g := ⟨i, rfl⟩
  rw [show Fin.castLE hm i = g i from rfl, Equiv.extendSubtype_apply_of_mem e _ hi]
  simp [e, Function.Embedding.toEquivRange_symm_apply_self]

variable {a b : ℕ} {ζ : K}

/-- The sum of the `a` Fourier vectors `v_{m b}`, `m < a`, at the coordinate `j`: `a` if
`a ∣ j`, `0` otherwise (`ζ^b` is a primitive `a`-th root of unity). -/
theorem sum_pow_mul_pow (hζ : IsPrimitiveRoot ζ (a * b)) (hb : 0 < b) (j : ℕ) :
    ∑ m ∈ Finset.range a, (ζ ^ (m * b)) ^ j = if a ∣ j then (a : K) else 0 := by
  have hω : IsPrimitiveRoot (ζ ^ b) a := by
    simpa [Nat.mul_div_cancel _ hb] using hζ.pow_of_dvd hb.ne' (dvd_mul_left b a)
  have h : ∀ m, (ζ ^ (m * b)) ^ j = ((ζ ^ b) ^ j) ^ m := fun m => by
    rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
  simp_rw [h]
  split_ifs with hj
  · rw [(hω.pow_eq_one_iff_dvd j).2 hj]; simp
  · have h1 : (ζ ^ b) ^ j ≠ 1 := fun h' => hj ((hω.pow_eq_one_iff_dvd j).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- The indicator of the multiples of `a` in `Fin (a b)`. -/
def multiplesIndicator (a b : ℕ) : Fin (a * b) → K := fun j => if a ∣ (j : ℕ) then 1 else 0

/-- The indicator of the multiples of `a` is the average of the Fourier vectors `v_{m b}`. -/
theorem multiplesIndicator_eq [CharZero K] (hζ : IsPrimitiveRoot ζ (a * b)) (ha : 0 < a)
    (hb : 0 < b) :
    multiplesIndicator a b = (a : K)⁻¹ • ∑ m : Fin a,
      fourierVector ζ (⟨m * b, by nlinarith [m.isLt]⟩ : Fin (a * b)) := by
  funext j
  have hs := sum_pow_mul_pow hζ hb j
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [Pi.smul_apply, Finset.sum_apply, fourierVector, smul_eq_mul, hs, multiplesIndicator]
  split_ifs <;> simp [ha.ne']

/-- **The composite case.** For `n = a b` with `2 ≤ b ≤ a`, some Fourier flag and some coordinate
flag are not in general position: the indicator of the multiples of `a` lies in the Fourier step
of dimension `a` and in the coordinate step of dimension `n − a`. -/
theorem fourierFlag_inf_coordinateFlag_ne_bot [CharZero K] (hζ : IsPrimitiveRoot ζ (a * b))
    (hb : 2 ≤ b) (hba : b ≤ a) : ∃ (π σ : Equiv.Perm (Fin (a * b))) (k : Fin (a * b + 1)),
      fourierFlag ζ σ k ⊓ coordinateFlag π (a * b - k) ≠ ⊥ := by
  have ha : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hab : a ≤ a * b := Nat.le_mul_of_pos_right a hb0
  have hba' : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  -- the Fourier ordering: `v_{m b}`, `m < a`, first
  obtain ⟨σ, hσ⟩ := exists_perm_castLE_eq hab
    ⟨fun m : Fin a => (⟨m * b, by nlinarith [m.isLt]⟩ : Fin (a * b)), fun m m' hm => by
      simp only [Fin.mk.injEq, Nat.mul_left_inj hb0.ne'] at hm; exact Fin.ext hm⟩
  -- the coordinate ordering: the multiples of `a` first
  obtain ⟨π, hπ⟩ := exists_perm_castLE_eq hba'
    ⟨fun i : Fin b => (⟨i * a, by nlinarith [i.isLt]⟩ : Fin (a * b)), fun i i' hi => by
      simp only [Fin.mk.injEq, Nat.mul_left_inj ha.ne'] at hi; exact Fin.ext hi⟩
  refine ⟨π, σ, ⟨a, by omega⟩, fun h => ?_⟩
  -- the indicator lies in the Fourier step of dimension `a`
  have hx : multiplesIndicator (K := K) a b ∈ fourierFlag ζ σ ⟨a, by omega⟩ := by
    rw [multiplesIndicator_eq hζ ha hb0]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨m, ?_⟩)
    exact congrArg (fourierVector ζ) (hσ m)
  -- and vanishes at the coordinates `π j`, `j ≥ a b - a`
  have hz : multiplesIndicator (K := K) a b ∈ coordinateFlag π (a * b - a) := by
    refine mem_coordinateFlag.2 fun j hj => ?_
    simp only [multiplesIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨i, hi⟩
    have hib : i < b := by
      by_contra hc
      have := (π j).isLt
      rw [hi] at this
      nlinarith
    have : π j = π (Fin.castLE hba' ⟨i, hib⟩) := by
      rw [hπ]; exact Fin.ext (by simp [hi, mul_comm])
    have hj' := congrArg Fin.val (π.injective this)
    simp only [Fin.val_castLE] at hj'
    have : b ≤ a * b - a := by
      have : a * (b - 1) = a * b - a := by rw [Nat.mul_sub_one]
      have : b ≤ a * (b - 1) := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      omega
    omega
  have := (h.le ⟨hx, hz⟩ : _ ∈ (⊥ : Submodule K _))
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, by positivity⟩
  simp [multiplesIndicator] at this

end Composite

/-! ### Borel subgroups through the two tori -/

/-- A primitive `n`-th root of unity in an algebraically closed field of characteristic zero. -/
theorem exists_isPrimitiveRoot_of_isAlgClosed [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : n ≠ 0) :
    ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have : NeZero (n : K) := ⟨Nat.cast_ne_zero.2 hn⟩
  exact HasEnoughRootsOfUnity.prim

/-- **Flags through tori in apposition.** Over an algebraically closed field of characteristic
zero and for `n ≥ 2`, every complete flag stable under a weighted cyclic shift with nonzero
weights is in general position with every coordinate flag if and only if `n` is prime. -/
theorem inf_coordinateFlag_eq_bot_iff_prime [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    (∀ c : Fin n → K, (∀ i, c i ≠ 0) → ∀ π : Equiv.Perm (Fin n),
      ∀ V : Fin (n + 1) → Submodule K (Fin n → K), IsCompleteFlag V →
        (∀ k, ∀ v ∈ V k, weightedCyclicShift n c *ᵥ v ∈ V k) →
          ∀ k : Fin (n + 1), V k ⊓ coordinateFlag π (n - k) = ⊥) ↔ n.Prime := by
  constructor
  · intro H
    by_contra hp
    set p := n.minFac
    have hp2 : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
    have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
    have hpa : p ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    obtain ⟨a, b, hb, hba, rfl⟩ : ∃ a b, 2 ≤ b ∧ b ≤ a ∧ n = a * b :=
      ⟨n / p, p, hp2, hpa, (Nat.div_mul_cancel n.minFac_dvd).symm⟩
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed (K := K) (n := a * b)
      (Nat.mul_ne_zero (by omega) (by omega))
    obtain ⟨π, σ, k, hk⟩ := fourierFlag_inf_coordinateFlag_ne_bot hζ hb hba
    exact hk (H 1 (fun _ => one_ne_zero) π (fourierFlag ζ σ) (isCompleteFlag_fourierFlag hζ σ)
      (fun k _ hv => weightedCyclicShift_one_mulVec_mem_fourierFlag hζ σ k hv) k)
  · intro hp c hc π V hV hst k
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := Fact.mk hp
    obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_of_isAlgClosed (K := K) (n := m + 1) (by omega)
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, c i) (Nat.succ_pos m)
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    exact (Submodule.mem_bot K).2 (eq_zero_of_mem_of_prime c hω hlam hc π (V k) k
      (by have := k.isLt; omega)
      (hV.2 k) (hst k) v hv1 (mem_coordinateFlag.1 hv2))

/-- **Borel subgroups through tori in apposition.** Over an algebraically closed field of
characteristic zero and for `n ≥ 2`, every Borel subgroup of `GL_n` through the diagonal torus
(the stabiliser of a coordinate flag) is opposite to every Borel subgroup through the centraliser
`T'` of a weighted cyclic shift with nonzero weights (the stabiliser of a complete flag
containing `T'`), for all weights, if and only if `n` is prime. -/
theorem areOppositeBorels_of_cyclicTorus_le_iff_prime [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) :
    (∀ c : Fin n → K, (∀ i, c i ≠ 0) → ∀ π : Equiv.Perm (Fin n),
      ∀ V : Fin (n + 1) → Submodule K (Fin n → K), IsCompleteFlag V →
        cyclicTorus c ≤ flagStabilizer V →
          AreOppositeBorels (flagStabilizer fun k : Fin (n + 1) => coordinateFlag π k)
            (flagStabilizer V)) ↔ n.Prime := by
  rw [← inf_coordinateFlag_eq_bot_iff_prime (K := K) hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine forall₂_congr fun c hc => forall_congr' fun π => forall_congr' fun V => ?_
  refine forall_congr' fun hV => ?_
  rw [cyclicTorus_le_flagStabilizer_iff c hc, areOppositeBorels_coordinateFlag_iff hV]

end Matrix.GeneralLinearGroup
