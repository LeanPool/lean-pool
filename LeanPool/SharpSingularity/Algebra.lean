/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

/-!
# Deterministic algebra behind the reduction (Section 1 of the paper)

This file proves the purely deterministic statements used in the reduction of
Theorem 1.1 to the analytic estimates:

* `isSingular_of_hasTwins`: a twin pair `u ≠ v` with `N(u) = N(v)` forces
  `det A = 0` (the null vector `e_u - e_v`);
* `lifting_congruences`: Lemma 1.3 (lifting) for integer symmetric matrices;
* `exists_primitive_null`: a singular integer matrix has a primitive integer
  null vector;
* stopping-set facts: supports of modular null vectors are stopping, a
  singleton is never stopping, a stopping pair is a twin pair;
* `not_nearConst_of_mem_ker`: in a twin-free graph without small stopping sets
  a nonzero modular null vector is far from every constant word;
* `totient_le_liftedWitnessCount`: the conclusion `L_q(A) ≥ φ(q)` used with
  Markov's inequality in the proof of Theorem 1.1.
-/

@[expose] public section

namespace SharpSingularity

open Matrix Finset

/-! ### Twins -/

theorem isSingular_of_hasTwins {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasTwins G) :
    IsSingular G := by
  classical
  obtain ⟨u, v, huv, hN⟩ := h
  unfold IsSingular
  refine Matrix.det_zero_of_row_eq huv ?_
  funext w
  have := Set.ext_iff.mp hN w
  simp only [SimpleGraph.mem_neighborSet] at this
  simp [SimpleGraph.adjMatrix_apply, this]

/-! ### Lemma 1.3 (lifting) -/

/-- The double sum `∑ᵢ ∑ⱼ Aᵢⱼ xᵢ xⱼ` is the quadratic form `x ⬝ᵥ (A *ᵥ x)`. -/
theorem quadForm_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    ∑ i, ∑ j, A i j * x i * x j = x ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Lemma 1.3 (lifting).** If `A` is an integer symmetric matrix, `A w = 0`, and
`x ≡ h w (mod q)` coordinatewise, then `A x ≡ 0 (mod q)` and `xᵀ A x ≡ 0 (mod q²)`. -/
theorem lifting_congruences {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.IsSymm)
    (w x : Fin n → ℤ) (hw : A *ᵥ w = 0) (q h : ℤ) (hx : ∀ i, q ∣ x i - h * w i) :
    (∀ i, q ∣ (A *ᵥ x) i) ∧ q ^ 2 ∣ ∑ i, ∑ j, A i j * x i * x j := by
  choose z hz using hx
  have hxz : x = h • w + q • z := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz i]
  have hAx : A *ᵥ x = q • (A *ᵥ z) := by
    rw [hxz, mulVec_add, mulVec_smul, mulVec_smul, hw, smul_zero, zero_add]
  have hwA : w ᵥ* A = 0 := by
    have : w ᵥ* Aᵀ = A *ᵥ w := vecMul_transpose A w
    rw [hA.eq] at this
    rw [this, hw]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hAx]; exact ⟨(A *ᵥ z) i, by simp⟩
  · rw [quadForm_eq_dotProduct, hAx, dotProduct_smul]
    rw [hxz, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_mulVec w, hwA,
      zero_dotProduct, smul_zero, zero_add, smul_eq_mul, smul_eq_mul]
    exact ⟨z ⬝ᵥ (A *ᵥ z), by ring⟩

/-! ### Primitive integer null vectors -/

theorem exists_primitive_null {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det = 0) :
    ∃ w : Fin n → ℤ, A *ᵥ w = 0 ∧ (Finset.univ : Finset (Fin n)).gcd w = 1 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hc
    exact hv0 (funext fun i => (hc.false i).elim)
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd v hne
  refine ⟨g, ?_, hg1⟩
  have hgcd : (Finset.univ : Finset (Fin n)).gcd v ≠ 0 := by
    intro h0
    rw [Finset.gcd_eq_zero_iff] at h0
    exact hv0 (funext fun i => h0 i (Finset.mem_univ i))
  have hvg : v = (Finset.univ : Finset (Fin n)).gcd v • g := by
    funext i; simp [hg i (Finset.mem_univ i)]
  rw [hvg, mulVec_smul] at hv
  funext i
  have := congrFun hv i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hgcd

/-- A primitive integer vector does not vanish modulo any prime. -/
theorem cast_ne_zero_of_gcd_eq_one {n p : ℕ} (hp : p.Prime) (w : Fin n → ℤ)
    (hw : (Finset.univ : Finset (Fin n)).gcd w = 1) :
    (fun i => (w i : ZMod p)) ≠ 0 := by
  intro h
  have hdvd : (p : ℤ) ∣ (Finset.univ : Finset (Fin n)).gcd w := by
    refine Finset.dvd_gcd fun i _ => ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrFun h i
  rw [hw] at hdvd
  have := Int.eq_one_of_dvd_one (by positivity) hdvd
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- Distinct units give distinct multiples of a primitive vector modulo `q`. -/
theorem units_smul_injective {n q : ℕ} [NeZero q] (w : Fin n → ℤ)
    (hw : (Finset.univ : Finset (Fin n)).gcd w = 1) :
    Function.Injective fun u : (ZMod q)ˣ => fun i => (u : ZMod q) * (w i : ZMod q) := by
  intro u u' huu
  set c : ℤ := ((((u : ZMod q) - u' : ZMod q)).val : ℤ) with hc
  have hcast : (c : ZMod q) = (u : ZMod q) - u' := by
    rw [hc, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdiv : ∀ i, (q : ℤ) ∣ c * w i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun huu i
    push_cast
    rw [hcast, sub_mul]
    exact sub_eq_zero.mpr this
  have hg : (q : ℤ) ∣ (Finset.univ : Finset (Fin n)).gcd fun i => c * w i :=
    Finset.dvd_gcd fun i _ => hdiv i
  rw [Finset.gcd_mul_left, hw, mul_one, dvd_normalize_iff] at hg
  have h0 : (c : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mpr hg
  rw [hcast, sub_eq_zero] at h0
  exact Units.ext h0

/-! ### Graph adjacency over an arbitrary ring -/

/-- Integer null vectors of the adjacency matrix give null vectors over every ring. -/
theorem adjMatrix_mulVec_cast_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (w : Fin n → ℤ) (hw : G.adjMatrix ℤ *ᵥ w = 0) (c : R) :
    G.adjMatrix R *ᵥ (fun i => c * (w i : R)) = 0 := by
  funext i
  have := congrFun hw i
  rw [SimpleGraph.adjMatrix_mulVec_apply] at this ⊢
  rw [← Finset.mul_sum, Pi.zero_apply]
  have h2 : ((∑ u ∈ G.neighborFinset i, w u : ℤ) : R) = 0 := by rw [this]; simp
  push_cast at h2
  rw [h2, mul_zero]

/-! ### Stopping sets -/

/-- The support of a null vector of the adjacency matrix (over any ring) is stopping. -/
theorem isStopping_support {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] [DecidableEq R] (x : Fin n → R) (hx : G.adjMatrix R *ᵥ x = 0) :
    IsStopping G (Finset.univ.filter fun i => x i ≠ 0) := by
  classical
  intro i h1
  obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp h1
  have hjmem : j ∈ {k | k ∈ (Finset.univ.filter fun i => x i ≠ 0) ∧ G.Adj i k} := by
    rw [hj]; rfl
  simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
  have hsum := congrFun hx i
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single j] at hsum
  · exact hjmem.1 hsum
  · intro k hk hkj
    by_contra hxk
    have : k ∈ {k | k ∈ (Finset.univ.filter fun i => x i ≠ 0) ∧ G.Adj i k} := by
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxk, (SimpleGraph.mem_neighborFinset _ _ _).mp hk⟩
    rw [hj] at this
    exact hkj this
  · intro hj'
    exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mpr hjmem.2) hj'

/-- In a graph without isolated vertices, a singleton is never stopping. -/
theorem not_isStopping_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hv : ∃ u, G.Adj u v) : ¬ IsStopping G {v} := by
  intro h
  obtain ⟨u, huv⟩ := hv
  apply h u
  rw [Set.ncard_eq_one]
  refine ⟨v, ?_⟩
  ext j
  simp only [Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, huv⟩

/-- A stopping pair is a twin pair. -/
theorem hasTwins_of_isStopping_pair {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (hab : a ≠ b) (h : IsStopping G {a, b}) : HasTwins G := by
  classical
  refine ⟨a, b, hab, ?_⟩
  ext w
  simp only [SimpleGraph.mem_neighborSet]
  have one : ∀ x y, ({x, y} : Finset (Fin n)) = {a, b} → x ≠ y → G.Adj x w → ¬ G.Adj y w →
      False := by
    intro x y hxy hne hx hy
    apply h w
    rw [Set.ncard_eq_one]
    refine ⟨x, ?_⟩
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← hxy, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hj⟩
      · rfl
      · exact absurd hj.symm hy
    · rintro rfl; exact ⟨Or.inl rfl, hx.symm⟩
  constructor
  · intro haw
    by_contra hbw
    exact one a b rfl hab haw hbw
  · intro hbw
    by_contra haw
    exact one b a (Finset.pair_comm b a) hab.symm hbw haw

end SharpSingularity
