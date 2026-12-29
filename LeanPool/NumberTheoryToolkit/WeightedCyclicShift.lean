/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import LeanPool.NumberTheoryToolkit.OppositeBorels
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The weighted cyclic shift and the Borel subgroups through its centraliser

For weights `c : Fin n → K`, the weighted cyclic shift `E = Σ_{i < n-1} cᵢ E_{i,i+1} +
c_{n-1} E_{n-1,0}` (`Matrix.weightedCyclicShift`) is Kostant's cyclic element of `𝔤𝔩_n`: the sum
of the root vectors of the simple roots and of the lowest root. When every `cᵢ ≠ 0`, `Eⁿ` is the
scalar `Π cᵢ`, and over an algebraically closed field of characteristic zero `E` is regular
semisimple; its centraliser `T'` (`GeneralLinearGroup.cyclicTorus`) is a maximal torus, in
apposition to the diagonal torus `T` in Kostant's sense. This file shows that the Borel
subgroups through `T'` are the stabilisers of the `E`-stable complete flags, and that each of
them is opposite to the upper triangular Borel subgroup, the one that defines `E`.

## Main statements

* `Matrix.eq_zero_of_mem_of_weightedCyclicShift_mulVec_mem`: a vector of a `k`-dimensional
  `E`-stable subspace vanishing on the last `k` coordinates is zero. The inverse of `E` shifts the
  coordinates up by one, so such a vector would give `k + 1` independent vectors of the subspace.
* `Matrix.GeneralLinearGroup.cyclicTorus_le_flagStabilizer_iff`: the stabiliser of a family of
  subspaces contains `T'` if and only if each subspace is `E`-stable. The vector `e₀` is cyclic
  for `E`, so a matrix commuting with `E` is a polynomial in `E`.
* `Matrix.GeneralLinearGroup.isOppositeUpperBorel_of_cyclicTorus_le`: every complete flag
  stabiliser containing `T'` is opposite to the upper triangular subgroup. This is the
  matrix-model version of [Hua's fixed-Borel theorem][hua], Theorem 2.1 in type A.

Adapted from GrothendieckArchivesProofs (Kostant's question as transmitted by Grothendieck, folder
123; hexagon:2612.01515, AI-produced and checked by no person): the [stable
flags][opposite] and the [Borel subgroups through the torus][borel], over `ℂ` there.

[hua]: https://hexagonmath.org/pdf/2611.01016v2
[opposite]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/4b3486bb4992dd7c799e2f1fa0aadcf2411817ae/Grothendieck/RepresentationTheory/Folder123KostantOpposite.lean
[borel]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/4b3486bb4992dd7c799e2f1fa0aadcf2411817ae/Grothendieck/RepresentationTheory/Folder123KostantBorel.lean
-/

@[expose] public section

open Module Polynomial

namespace Matrix

variable {K : Type*} [Field K]

/-- The weighted cyclic shift: its entry `(i, j)` is `c i` when `j ≡ i + 1 (mod n)` and `0`
otherwise, so that `(E x)ᵢ = cᵢ x_{i+1}`. -/
def weightedCyclicShift (n : ℕ) (c : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if (j : ℕ) = ((i : ℕ) + 1) % n then c i else 0

variable {m : ℕ} (c : Fin (m + 1) → K)

/-- `(E x)ᵢ = cᵢ x_{i+1}`, indices mod `m + 1`. -/
theorem weightedCyclicShift_mulVec_apply (x : Fin (m + 1) → K) (i : Fin (m + 1)) :
    (weightedCyclicShift (m + 1) c *ᵥ x) i = c i * x (i + 1) := by
  have key : ∀ j : Fin (m + 1), ((j : ℕ) = ((i : ℕ) + 1) % (m + 1)) ↔ j = i + 1 := by
    intro j
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [mulVec, dotProduct, weightedCyclicShift, of_apply, key, ite_mul, zero_mul]
  simp

/-- The inverse of the weighted cyclic shift: shift the coordinates up by one (mod `m + 1`),
dividing by the weights. -/
noncomputable def weightedCyclicUnshift (x : Fin (m + 1) → K) : Fin (m + 1) → K :=
  fun j => x (j - 1) / c (j - 1)

theorem weightedCyclicUnshift_mulVec (hc : ∀ i, c i ≠ 0) (x : Fin (m + 1) → K) :
    weightedCyclicUnshift c (weightedCyclicShift (m + 1) c *ᵥ x) = x := by
  funext j
  simp only [weightedCyclicUnshift, weightedCyclicShift_mulVec_apply, sub_add_cancel]
  exact mul_div_cancel_left₀ (x j) (hc _)

/-- An `E`-stable subspace is stable under the inverse shift: `E` is injective, so bijective on
it. -/
theorem weightedCyclicUnshift_mem (hc : ∀ i, c i ≠ 0) (W : Submodule K (Fin (m + 1) → K))
    (hE : ∀ v ∈ W, weightedCyclicShift (m + 1) c *ᵥ v ∈ W) {w : Fin (m + 1) → K} (hw : w ∈ W) :
    weightedCyclicUnshift c w ∈ W := by
  let f : W →ₗ[K] W := ((weightedCyclicShift (m + 1) c).mulVecLin).restrict
    (fun v hv => by simpa using hE v hv)
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg (fun z : W => weightedCyclicUnshift c (z : Fin (m + 1) → K)) hab
    simp only [f, LinearMap.coe_restrict_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      weightedCyclicUnshift_mulVec c hc] at h
    exact Subtype.ext h
  obtain ⟨w', hw'⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨w, hw⟩
  have h : weightedCyclicShift (m + 1) c *ᵥ (w' : Fin (m + 1) → K) = w := by
    simpa [f] using congrArg Subtype.val hw'
  rw [← h, weightedCyclicUnshift_mulVec c hc]
  exact w'.property

/-- The iterated inverse shifts of a vector whose last nonzero coordinate is `q` have their last
nonzero coordinate at `q + r`. -/
theorem weightedCyclicUnshift_iterate_shape (hc : ∀ i, c i ≠ 0) {v : Fin (m + 1) → K}
    {q : Fin (m + 1)} (hq : v q ≠ 0) (hv : ∀ j : Fin (m + 1), (q : ℕ) < j → v j = 0) (r : ℕ)
    (hr : (q : ℕ) + r ≤ m) :
    (∀ j : Fin (m + 1), (q : ℕ) + r < j → (weightedCyclicUnshift c)^[r] v j = 0) ∧
      (∀ j : Fin (m + 1), (j : ℕ) = q + r → (weightedCyclicUnshift c)^[r] v j ≠ 0) := by
  induction r with
  | zero =>
    refine ⟨fun j hj => hv j (by simpa using hj), fun j hj => ?_⟩
    have : j = q := Fin.ext (by simpa using hj)
    simpa [this] using hq
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hsub : ∀ j : Fin (m + 1), (q : ℕ) + r < j → ((j - 1 : Fin (m + 1)) : ℕ) = j - 1 := by
      intro j hj
      rw [Fin.coe_sub_one]
      split_ifs with h
      · subst h
        simp at hj
      · rfl
    rw [Function.iterate_succ_apply']
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · change _ / _ = 0
      rw [ih1 _ (by rw [hsub j (by omega)]; omega), zero_div]
    · exact div_ne_zero (ih2 _ (by rw [hsub j (by omega)]; omega)) (hc _)

/-- **Stable subspaces meet the standard flag trivially.** A vector of a `k`-dimensional
`E`-stable subspace whose coordinates of index `≥ m + 1 - k` vanish is zero. -/
theorem eq_zero_of_mem_of_weightedCyclicShift_mulVec_mem (hc : ∀ i, c i ≠ 0)
    (W : Submodule K (Fin (m + 1) → K)) (k : ℕ) (hW : finrank K W = k)
    (hE : ∀ v ∈ W, weightedCyclicShift (m + 1) c *ᵥ v ∈ W) (v : Fin (m + 1) → K) (hv : v ∈ W)
    (h0 : ∀ j : Fin (m + 1), m + 1 - k ≤ (j : ℕ) → v j = 0) : v = 0 := by
  classical
  by_contra hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => v j ≠ 0)
    (fun j : Fin (m + 1) => (j : ℕ)) ⟨j₀, by simp [hj₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hqmax
  have hpk : (q : ℕ) + k ≤ m := by
    by_contra h
    exact hq (h0 q (by omega))
  have hv_above : ∀ j : Fin (m + 1), (q : ℕ) < j → v j = 0 := by
    intro j hj
    by_contra h
    have := hqmax j h
    omega
  let w : ℕ → Fin (m + 1) → K := fun r => (weightedCyclicUnshift c)^[r] v
  have hw_mem : ∀ r, w r ∈ W := by
    intro r
    induction r with
    | zero => simpa [w] using hv
    | succ r ih =>
      simp only [w, Function.iterate_succ_apply']
      exact weightedCyclicUnshift_mem c hc W hE ih
  have hw_shape : ∀ r, (q : ℕ) + r ≤ m →
      (∀ j : Fin (m + 1), (q : ℕ) + r < j → w r j = 0) ∧
        (∀ j : Fin (m + 1), (j : ℕ) = q + r → w r j ≠ 0) :=
    weightedCyclicUnshift_iterate_shape c hc hq hv_above
  have hli : LinearIndependent K (fun r : Fin (k + 1) => w r) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hgne
    push Not at hgne
    obtain ⟨r₁, hr₁⟩ := hgne
    obtain ⟨r₀, hr₀, hr₀max⟩ := Finset.exists_max_image (Finset.univ.filter fun r => g r ≠ 0)
      (fun r : Fin (k + 1) => (r : ℕ)) ⟨r₁, by simp [hr₁]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₀ hr₀max
    have hr₀k := r₀.isLt
    have h := congrFun hg ⟨q + r₀, by omega⟩
    rw [Finset.sum_apply, Finset.sum_eq_single r₀] at h
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      exact mul_ne_zero hr₀ ((hw_shape r₀ (by omega)).2 _ rfl) h
    · intro r _ hr
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hgr : g r = 0
      · simp [hgr]
      · have h1 := hr₀max r hgr
        have h2 : (r : ℕ) < r₀ := lt_of_le_of_ne h1 (fun h => hr (Fin.ext h))
        have hrk := r.isLt
        rw [(hw_shape r (by omega)).1 _ (by simp only; omega), mul_zero]
    · simp
  have hspan : Submodule.span K (Set.range fun r : Fin (k + 1) => w r) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact hw_mem r
  have h := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, hW, Fintype.card_fin] at h
  omega

open Fin.NatCast in
/-- `E e_x = c_{x-1} e_{x-1}`. -/
theorem weightedCyclicShift_mulVec_single (x : Fin (m + 1)) :
    weightedCyclicShift (m + 1) c *ᵥ Pi.single x 1 = c (x - 1) • Pi.single (x - 1) 1 := by
  funext i
  rw [weightedCyclicShift_mulVec_apply]
  by_cases h : i = x - 1
  · subst h; simp
  · have h' : i + 1 ≠ x := fun h' => h (by rw [← h', add_sub_cancel_right])
    simp [h, h']

open Fin.NatCast in
/-- `e₀` is a cyclic vector of `E`: an `E`-stable subspace containing `e₀` is everything. -/
theorem eq_top_of_single_zero_mem (hc : ∀ i, c i ≠ 0) (S : Submodule K (Fin (m + 1) → K))
    (h0 : Pi.single 0 1 ∈ S) (hS : ∀ v ∈ S, weightedCyclicShift (m + 1) c *ᵥ v ∈ S) :
    S = ⊤ := by
  have key : ∀ r : ℕ, Pi.single (-(r : Fin (m + 1))) 1 ∈ S := by
    intro r
    induction r with
    | zero => simpa using h0
    | succ r ih =>
      have h1 := S.smul_mem (c (-(r : Fin (m + 1)) - 1))⁻¹ (hS _ ih)
      rw [weightedCyclicShift_mulVec_single, smul_smul, inv_mul_cancel₀ (hc _), one_smul] at h1
      convert h1 using 2
      rw [Nat.cast_succ, neg_add']
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine S.sum_mem fun j _ => ?_
  rw [GeneralLinearGroup.single_eq_smul_single_one]
  refine S.smul_mem _ ?_
  have := key ((-j : Fin (m + 1)) : ℕ)
  rwa [Fin.cast_val_eq_self, neg_neg] at this

theorem isUnit_weightedCyclicShift (hc : ∀ i, c i ≠ 0) :
    IsUnit (weightedCyclicShift (m + 1) c) :=
  mulVec_injective_iff_isUnit.1 fun x y h => by
    have := congrArg (weightedCyclicUnshift c) h
    rwa [weightedCyclicUnshift_mulVec c hc, weightedCyclicUnshift_mulVec c hc] at this

/-- A matrix commuting with `E` is a polynomial in `E`. -/
theorem exists_eq_aeval_of_commute (hc : ∀ i, c i ≠ 0) {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hg : g * weightedCyclicShift (m + 1) c = weightedCyclicShift (m + 1) c * g) :
    ∃ p : K[X], g = aeval (weightedCyclicShift (m + 1) c) p := by
  have hcomm : ∀ p : K[X], aeval (weightedCyclicShift (m + 1) c) p * weightedCyclicShift (m + 1) c =
      weightedCyclicShift (m + 1) c * aeval (weightedCyclicShift (m + 1) c) p := fun p => by
    simpa using
      ((Commute.all p X).map (aeval (weightedCyclicShift (m + 1) c) : K[X] →ₐ[K] _)).eq
  let S : Submodule K (Fin (m + 1) → K) :=
    { carrier := {x | ∃ p : K[X], aeval (weightedCyclicShift (m + 1) c) p *ᵥ Pi.single 0 1 = x}
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by rw [map_add, add_mulVec]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro a _ ⟨p, rfl⟩
        exact ⟨a • p, by rw [map_smul, smul_mulVec]⟩ }
  have hS : S = ⊤ := eq_top_of_single_zero_mem c hc S ⟨1, by rw [map_one, one_mulVec]⟩
    fun v ⟨p, hp⟩ => ⟨X * p, by rw [← hp, map_mul, aeval_X, mulVec_mulVec]⟩
  obtain ⟨p, hp⟩ : g *ᵥ Pi.single 0 1 ∈ S := hS ▸ Submodule.mem_top
  refine ⟨p, ?_⟩
  have hker : LinearMap.ker (g - aeval (weightedCyclicShift (m + 1) c) p).mulVecLin = ⊤ := by
    refine eq_top_of_single_zero_mem c hc _ ?_ fun v hv => ?_
    · simp [hp]
    · simp only [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero] at hv ⊢
      rw [mulVec_mulVec, hg, ← mulVec_mulVec, hv, mulVec_mulVec, ← hcomm, ← mulVec_mulVec]
  have h0 := LinearMap.ker_eq_top.1 hker
  exact sub_eq_zero.mp (Matrix.mulVecLin_injective (h0.trans Matrix.mulVecLin_zero.symm))

/-- A polynomial in `E` preserves every `E`-stable subspace. -/
theorem aeval_weightedCyclicShift_mulVec_mem (W : Submodule K (Fin (m + 1) → K))
    (hW : ∀ v ∈ W, weightedCyclicShift (m + 1) c *ᵥ v ∈ W) (p : K[X]) :
    ∀ v ∈ W, aeval (weightedCyclicShift (m + 1) c) p *ᵥ v ∈ W := by
  have hpow : ∀ k : ℕ, ∀ v ∈ W, weightedCyclicShift (m + 1) c ^ k *ᵥ v ∈ W := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v hv
      rw [pow_succ', ← mulVec_mulVec]
      exact hW _ (ih v hv)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro v hv
    rw [map_add, add_mulVec]
    exact W.add_mem (hp v hv) (hq v hv)
  | monomial k a =>
    intro v hv
    rw [aeval_monomial, ← Algebra.smul_def, smul_mulVec]
    exact W.smul_mem a (hpow k v hv)

namespace GeneralLinearGroup

/-- The centraliser `T'` of the weighted cyclic shift `E` in `GL_n(K)`: a maximal torus when
every `cᵢ ≠ 0` and `K` is algebraically closed of characteristic zero. -/
def cyclicTorus {n : ℕ} (c : Fin n → K) : Subgroup (GL (Fin n) K) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) K) * weightedCyclicShift n c =
    weightedCyclicShift n c * (g : Matrix (Fin n) (Fin n) K)}
  mul_mem' {a _} ha hb := (Commute.mul_left (a := (a : Matrix (Fin n) (Fin n) K)) ha hb).eq
  one_mem' := (Commute.one_left (weightedCyclicShift n c)).eq
  inv_mem' {g} hg := (Commute.units_inv_left (u := g) (a := weightedCyclicShift n c) hg).eq

/-- **Borel subgroups through `T'`.** For all `cᵢ ≠ 0`, the stabiliser of a family of subspaces
contains `T'` if and only if each subspace is stable under `E`. -/
theorem cyclicTorus_le_flagStabilizer_iff (hc : ∀ i, c i ≠ 0) {ι : Type*}
    (V : ι → Submodule K (Fin (m + 1) → K)) :
    cyclicTorus c ≤ flagStabilizer V ↔
      ∀ k, ∀ v ∈ V k, weightedCyclicShift (m + 1) c *ᵥ v ∈ V k := by
  constructor
  · intro h k v hv
    let u := (isUnit_weightedCyclicShift c hc).unit
    have hu : u ∈ cyclicTorus c := by
      change (u : Matrix (Fin (m + 1)) (Fin (m + 1)) K) * _ = _ * u
      rw [IsUnit.unit_spec]
    simpa [u] using mem_flagStabilizer_iff.1 (h hu) k v hv
  · intro h g hg
    obtain ⟨p, hp⟩ := exists_eq_aeval_of_commute c hc hg
    rw [mem_flagStabilizer_iff]
    intro k v hv
    rw [hp]
    exact aeval_weightedCyclicShift_mulVec_mem c (V k) (h k) p v hv

/-- **Borel subgroups through `T'` are opposite to the upper triangular Borel.** For all
`cᵢ ≠ 0`, the stabiliser of a complete flag containing `T'` is opposite to the upper triangular
Borel subgroup. -/
theorem isOppositeUpperBorel_of_cyclicTorus_le (hc : ∀ i, c i ≠ 0)
    {V : Fin (m + 1 + 1) → Submodule K (Fin (m + 1) → K)} (hV : IsCompleteFlag V)
    (hT : cyclicTorus c ≤ flagStabilizer V) : IsOppositeUpperBorel (flagStabilizer V) := by
  rw [isOppositeUpperBorel_flagStabilizer_iff hV]
  have hst := (cyclicTorus_le_flagStabilizer_iff c hc V).1 hT
  intro k
  rw [eq_bot_iff]
  rintro v ⟨hv1, hv2⟩
  exact (Submodule.mem_bot K).2 (eq_zero_of_mem_of_weightedCyclicShift_mulVec_mem c hc (V k) k
    (hV.2 k) (hst k) v hv1 (mem_standardFlag.1 hv2))

end GeneralLinearGroup

end Matrix
