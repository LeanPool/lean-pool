/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Euclidean Subfields, Rational Balls, and `F`-Loci in `ℝⁿ`

Helper library for our clean-room Ball-Guided Euclidean-Subfield Kunen proof of `CH → Erdos1127`:

- `EuclidSubfield`: subfield of `ℝ` closed under square roots of nonnegative elements (hence
  automatically containing all real roots of nonzero degree `≤ 2` polynomials over `F`).
- `euclidClosure`: countable Euclidean closure of any countable set `S ⊆ ℝ`.
- `exists_quad_indep_tuple`: diagonal-quadratic independent tuples in any open box over a
  countable Euclidean subfield `K`.
- `RatBall n` and `ballEnum n`: rational open balls with every ball repeated infinitely often.
- `Locus n F`: flat affine subspaces and sub-spheres defined over `F` with orthonormal `F`-bases,
  minimal `F`-locus `minLocus F x`, density of `L ∩ Fⁿ`, non-isosceles triples in `B ∩ L ∩ Fⁿ`,
  and generic points `exists_generic_in_ball` inside `B ∩ L`.
-/

@[expose] public section

open scoped BigOperators Cardinal

namespace Erdos1127

/-! ### 1. Dot Product and Squared Distance on `Fin n → ℝ` -/

/-- Squared Euclidean distance on `Fin n → ℝ`. -/
def sqDist {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - y i) ^ 2

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

lemma sqDist_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqDist_comm {n : ℕ} (x y : Fin n → ℝ) : sqDist x y = sqDist y x := by
  unfold sqDist
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sqDist_self {n : ℕ} (x : Fin n → ℝ) : sqDist x x = 0 := by
  simp [sqDist]

lemma sqDist_eq_zero_iff {n : ℕ} {x y : Fin n → ℝ} : sqDist x y = 0 ↔ x = y := by
  unfold sqDist
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - y i))]
  constructor
  · intro h
    funext i
    have hsub : x i - y i = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · intro h i _
    rw [h, sub_self, sq_eq_zero_iff]

lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dot_self_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} : dot x x = 0 ↔ x = 0 := by
  have h : dot x x = sqDist x 0 := by
    unfold dot sqDist
    refine Finset.sum_congr rfl fun i _ => by simp [sq]
  rw [h, sqDist_eq_zero_iff]

lemma dot_add_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x + y) z = dot x z + dot y z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [add_mul]

lemma dot_add_right {n : ℕ} (x y z : Fin n → ℝ) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y x, dot_comm z x]

lemma dot_sub_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x - y) z = dot x z - dot y z := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [sub_mul]

lemma dot_sub_right {n : ℕ} (x y z : Fin n → ℝ) : dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm y x, dot_comm z x]

lemma dot_smul_left {n : ℕ} (r : ℝ) (x y : Fin n → ℝ) : dot (r • x) y = r * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

lemma dot_smul_right {n : ℕ} (r : ℝ) (x y : Fin n → ℝ) : dot x (r • y) = r * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (y : Fin n → ℝ) :
    dot (∑ i ∈ s, f i) y = ∑ i ∈ s, dot (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [dot]
  | insert a s ha ih => rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

lemma dot_sum_right {n : ℕ} {ι : Type*} (x : Fin n → ℝ) (s : Finset ι) (f : ι → Fin n → ℝ) :
    dot x (∑ i ∈ s, f i) = ∑ i ∈ s, dot x (f i) := by
  rw [dot_comm, dot_sum_left]
  refine Finset.sum_congr rfl fun i _ => dot_comm _ _

lemma sqDist_eq_dot_sub {n : ℕ} (x y : Fin n → ℝ) : sqDist x y = dot (x - y) (x - y) := by
  unfold sqDist dot
  refine Finset.sum_congr rfl fun i _ => by simp [sq]

lemma sqDist_pythagoras {n : ℕ} {x y z : Fin n → ℝ} (horth : dot (x - y) (y - z) = 0) :
    sqDist x z = sqDist x y + sqDist y z := by
  rw [sqDist_eq_dot_sub x z, sqDist_eq_dot_sub x y, sqDist_eq_dot_sub y z]
  have h : x - z = (x - y) + (y - z) := by ext i; simp
  rw [h, dot_add_left, dot_add_right, dot_add_right, horth, dot_comm (y - z) (x - y), horth]
  simp only [add_zero, zero_add]

lemma euclidean_dist_eq_sqrt_sqDist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = Real.sqrt (sqDist x.ofLp y.ofLp) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  unfold sqDist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]

lemma sqDist_triangle_bound {n : ℕ} (x y z : Fin n → ℝ) :
    Real.sqrt (sqDist x z) ≤ Real.sqrt (sqDist x y) + Real.sqrt (sqDist y z) := by
  simpa only [euclidean_dist_eq_sqrt_sqDist] using
    dist_triangle (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)

/-! ### 2. Euclidean Subfields and Quadratic Independence -/

/-- A subfield of `ℝ` closed under square roots of nonnegative elements. -/
structure EuclidSubfield where
  /-- The underlying subfield of the real numbers. -/
  carrier : Subfield ℝ
  sqrt_mem : ∀ {a : ℝ}, a ∈ carrier → 0 ≤ a → Real.sqrt a ∈ carrier

noncomputable instance : SetLike EuclidSubfield ℝ where
  coe F := (F.carrier : Set ℝ)
  coe_injective F G h := by
    cases F; cases G; congr 1
    exact SetLike.coe_injective h

noncomputable instance : PartialOrder EuclidSubfield :=
  PartialOrder.lift (fun F : EuclidSubfield => (F : Set ℝ)) SetLike.coe_injective

lemma EuclidSubfield.le_iff {F G : EuclidSubfield} : F ≤ G ↔ ∀ x : ℝ, x ∈ F → x ∈ G :=
  Iff.rfl

lemma EuclidSubfield.zero_mem (F : EuclidSubfield) : (0 : ℝ) ∈ F := F.carrier.zero_mem
lemma EuclidSubfield.one_mem (F : EuclidSubfield) : (1 : ℝ) ∈ F := F.carrier.one_mem
lemma EuclidSubfield.add_mem (F : EuclidSubfield) {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) :
    a + b ∈ F := F.carrier.add_mem ha hb
lemma EuclidSubfield.neg_mem (F : EuclidSubfield) {a : ℝ} (ha : a ∈ F) : -a ∈ F :=
  F.carrier.neg_mem ha
lemma EuclidSubfield.sub_mem (F : EuclidSubfield) {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) :
    a - b ∈ F := F.carrier.sub_mem ha hb
lemma EuclidSubfield.mul_mem (F : EuclidSubfield) {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) :
    a * b ∈ F := F.carrier.mul_mem ha hb
lemma EuclidSubfield.inv_mem (F : EuclidSubfield) {a : ℝ} (ha : a ∈ F) : a⁻¹ ∈ F :=
  F.carrier.inv_mem ha
lemma EuclidSubfield.div_mem (F : EuclidSubfield) {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) :
    a / b ∈ F := F.carrier.div_mem ha hb
lemma EuclidSubfield.ratCast_mem (F : EuclidSubfield) (q : ℚ) : (q : ℝ) ∈ F := by
  rw [Rat.cast_def]
  exact F.div_mem (intCast_mem F.carrier q.num) (natCast_mem F.carrier q.den)
lemma EuclidSubfield.sum_mem (F : EuclidSubfield) {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ∈ F) : (∑ i ∈ s, f i) ∈ F :=
  F.carrier.sum_mem hf

/-- Membership of a vector in `Fⁿ`. -/
def VecIn {n : ℕ} (F : EuclidSubfield) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, v i ∈ F

lemma VecIn.mono {n : ℕ} {F G : EuclidSubfield} (hFG : F ≤ G) {v : Fin n → ℝ}
    (hv : VecIn F v) : VecIn G v := fun i => hFG (hv i)

lemma VecIn.zero {n : ℕ} (F : EuclidSubfield) : VecIn F (0 : Fin n → ℝ) := fun _ => F.zero_mem

lemma VecIn.add {n : ℕ} {F : EuclidSubfield} {u v : Fin n → ℝ}
    (hu : VecIn F u) (hv : VecIn F v) : VecIn F (u + v) := fun i => F.add_mem (hu i) (hv i)

lemma VecIn.sub {n : ℕ} {F : EuclidSubfield} {u v : Fin n → ℝ}
    (hu : VecIn F u) (hv : VecIn F v) : VecIn F (u - v) := fun i => F.sub_mem (hu i) (hv i)

lemma VecIn.smul {n : ℕ} {F : EuclidSubfield} {r : ℝ} {v : Fin n → ℝ}
    (hr : r ∈ F) (hv : VecIn F v) : VecIn F (r • v) := fun i => F.mul_mem hr (hv i)

lemma VecIn.sum {n : ℕ} {F : EuclidSubfield} {ι : Type*} (s : Finset ι) {f : ι → Fin n → ℝ}
    (hf : ∀ j ∈ s, VecIn F (f j)) : VecIn F (∑ j ∈ s, f j) := fun i => by
  rw [Finset.sum_apply]
  exact F.sum_mem s fun j hj => hf j hj i

lemma VecIn.dot_mem {n : ℕ} {F : EuclidSubfield} {u v : Fin n → ℝ}
    (hu : VecIn F u) (hv : VecIn F v) : dot u v ∈ F :=
  F.sum_mem Finset.univ fun i _ => F.mul_mem (hu i) (hv i)

lemma VecIn.sqDist_mem {n : ℕ} {F : EuclidSubfield} {u v : Fin n → ℝ}
    (hu : VecIn F u) (hv : VecIn F v) : sqDist u v ∈ F := by
  rw [sqDist_eq_dot_sub]
  exact (hu.sub hv).dot_mem (hu.sub hv)

/-- Every real root of a nonzero linear or quadratic equation over a Euclidean subfield `F`
already belongs to `F`. -/
lemma EuclidSubfield.quad_root_mem (F : EuclidSubfield) {a b c x : ℝ}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (h0 : a * x ^ 2 + b * x + c = 0) : x ∈ F := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, zero_add] at h0
    by_cases hb0 : b = 0
    · subst hb0
      simp only [zero_mul, zero_add] at h0
      rcases hne with h | h | h
      · exact (h rfl).elim
      · exact (h rfl).elim
      · exact (h h0).elim
    · have hx : x = -c / b := by
        field_simp [hb0]
        linarith
      rw [hx]
      exact F.div_mem (F.neg_mem hc) hb
  · have hdisc_eq : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
      calc (2 * a * x + b) ^ 2
          = 4 * a * (a * x ^ 2 + b * x + c) + (b ^ 2 - 4 * a * c) := by ring
        _ = b ^ 2 - 4 * a * c := by rw [h0]; ring
    have hdisc_nn : 0 ≤ b ^ 2 - 4 * a * c := by rw [← hdisc_eq]; exact sq_nonneg _
    have hdisc_mem : b ^ 2 - 4 * a * c ∈ F := by
      have h4 : (4 : ℝ) ∈ F := by simpa using F.ratCast_mem 4
      have hb2 : b ^ 2 ∈ F := by rw [sq]; exact F.mul_mem hb hb
      exact F.sub_mem hb2 (F.mul_mem (F.mul_mem h4 ha) hc)
    have hsqrt_mem : Real.sqrt (b ^ 2 - 4 * a * c) ∈ F := F.sqrt_mem hdisc_mem hdisc_nn
    have hsq : (2 * a * x + b) ^ 2 = (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
      rw [hdisc_eq, Real.sq_sqrt hdisc_nn]
    have hpm : 2 * a * x + b = Real.sqrt (b ^ 2 - 4 * a * c) ∨
        2 * a * x + b = -Real.sqrt (b ^ 2 - 4 * a * c) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have h2a_mem : 2 * a ∈ F := F.mul_mem (by simpa using F.ratCast_mem 2) ha
    have h2a_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha0
    rcases hpm with hp | hm
    · have hx : x = (Real.sqrt (b ^ 2 - 4 * a * c) - b) / (2 * a) := by
        field_simp [h2a_ne]; linarith
      rw [hx]
      exact F.div_mem (F.sub_mem hsqrt_mem hb) h2a_mem
    · have hx : x = (-Real.sqrt (b ^ 2 - 4 * a * c) - b) / (2 * a) := by
        field_simp [h2a_ne]; linarith
      rw [hx]
      exact F.div_mem (F.sub_mem (F.neg_mem hsqrt_mem) hb) h2a_mem

/-- One-step closure adding `0, 1`, field operations, and square roots. -/
noncomputable def euclidStep (S : Set ℝ) : Set ℝ :=
  S ∪ {0, 1} ∪
  (fun p : ℝ × ℝ => p.1 + p.2) '' (S ×ˢ S) ∪
  (fun x : ℝ => -x) '' S ∪
  (fun p : ℝ × ℝ => p.1 * p.2) '' (S ×ˢ S) ∪
  (fun x : ℝ => x⁻¹) '' S ∪
  Real.sqrt '' S

lemma subset_euclidStep (S : Set ℝ) : S ⊆ euclidStep S := fun _ hx =>
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))

lemma euclidStep_countable {S : Set ℝ} (hS : S.Countable) : (euclidStep S).Countable := by
  unfold euclidStep
  have hprod : (S ×ˢ S).Countable := hS.prod hS
  exact ((((((hS.union (Set.to_countable _)).union (hprod.image _)).union (hS.image _)).union
    (hprod.image _)).union (hS.image _)).union (hS.image _))

lemma euclidStep_iter_mono (S : Set ℝ) {m k : ℕ} (hmk : m ≤ k) :
    euclidStep^[m] S ⊆ euclidStep^[k] S := by
  induction hmk with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_euclidStep _)

/-- The smallest Euclidean subfield of `ℝ` containing `S`. -/
noncomputable def euclidClosure (S : Set ℝ) : EuclidSubfield where
  carrier :=
    { carrier := ⋃ m : ℕ, euclidStep^[m] S
      zero_mem' := Set.mem_iUnion.mpr ⟨1, by
        simp only [Function.iterate_one, euclidStep]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))⟩
      one_mem' := Set.mem_iUnion.mpr ⟨1, by
        simp only [Function.iterate_one, euclidStep]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))))⟩
      add_mem' := by
        intro a b ha hb
        rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
        refine Set.mem_iUnion.mpr ⟨max m k + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨(a, b), ⟨euclidStep_iter_mono S (le_max_left m k) hm,
            euclidStep_iter_mono S (le_max_right m k) hk⟩, rfl⟩))))
      neg_mem' := by
        intro a ha
        rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hm, rfl⟩)))
      mul_mem' := by
        intro a b ha hb
        rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
        refine Set.mem_iUnion.mpr ⟨max m k + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inr
          ⟨(a, b), ⟨euclidStep_iter_mono S (le_max_left m k) hm,
            euclidStep_iter_mono S (le_max_right m k) hk⟩, rfl⟩))
      inv_mem' := by
        intro a ha
        rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inr ⟨a, hm, rfl⟩) }
  sqrt_mem := by
    intro a ha _
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr ⟨a, hm, rfl⟩

lemma subset_euclidClosure (S : Set ℝ) : S ⊆ (euclidClosure S : Set ℝ) :=
  fun _ hx => Set.mem_iUnion.mpr ⟨0, hx⟩

lemma euclidClosure_le_of_subset {S : Set ℝ} {F : EuclidSubfield} (hSF : S ⊆ (F : Set ℝ)) :
    euclidClosure S ≤ F := by
  have hstep : ∀ m : ℕ, euclidStep^[m] S ⊆ (F : Set ℝ) := by
    intro m
    induction m with
    | zero => exact hSF
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rcases hx with (((((h | h) | h) | h) | h) | h) | h
      · exact ih h
      · rcases h with rfl | rfl
        · exact F.zero_mem
        · exact F.one_mem
      · rcases h with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact F.add_mem (ih ha) (ih hb)
      · rcases h with ⟨a, ha, rfl⟩
        exact F.neg_mem (ih ha)
      · rcases h with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact F.mul_mem (ih ha) (ih hb)
      · rcases h with ⟨a, ha, rfl⟩
        exact F.inv_mem (ih ha)
      · rcases h with ⟨a, ha, rfl⟩
        by_cases h0 : 0 ≤ a
        · exact F.sqrt_mem (ih ha) h0
        · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0)]
          exact F.zero_mem
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
  exact hstep m hm

lemma euclidClosure_countable {S : Set ℝ} (hS : S.Countable) :
    (euclidClosure S : Set ℝ).Countable := by
  refine Set.countable_iUnion fun m => ?_
  induction m with
  | zero => exact hS
  | succ m ih => rw [Function.iterate_succ_apply']; exact euclidStep_countable ih

/-- Every nonempty open interval `(a, b)` in `ℝ` contains an element outside any countable set. -/
lemma exists_mem_Ioo_not_mem_countable {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S.Countable) :
    ∃ t ∈ Set.Ioo a b, t ∉ S := by
  by_contra! h
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hS.mono h))

/-- Recursively choose `t : Fin k → ℝ` (`k ≥ 1`) inside a nonempty open box satisfying
diagonal-quadratic independence over a countable Euclidean subfield `K`. -/
lemma exists_quad_indep_tuple (K : EuclidSubfield) (hK : (K : Set ℝ).Countable)
    {k : ℕ} (hk : 1 ≤ k) (lo hi : Fin k → ℝ) (hlo : ∀ i, lo i < hi i) :
    ∃ t : Fin k → ℝ, (∀ i, t i ∈ Set.Ioo (lo i) (hi i)) ∧
      ∀ (a c₀ : ℝ) (b : Fin k → ℝ), a ∈ K → c₀ ∈ K → (∀ i, b i ∈ K) →
        a * (∑ i : Fin k, (t i) ^ 2) + (∑ i : Fin k, b i * t i) + c₀ = 0 →
        a = 0 ∧ (∀ i, b i = 0) ∧ c₀ = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    clear hk
    induction m generalizing K with
    | zero =>
      obtain ⟨t0, ht0_mem, ht0_nmem⟩ := exists_mem_Ioo_not_mem_countable (hlo 0) hK
      refine ⟨fun _ => t0, fun i => by fin_cases i; exact ht0_mem,
        fun a c₀ b ha hc₀ hb h0 => ?_⟩
      have h0' : a * t0 ^ 2 + b 0 * t0 + c₀ = 0 := by
        simpa [Fin.sum_univ_one] using h0
      have htri : ¬ (a ≠ 0 ∨ b 0 ≠ 0 ∨ c₀ ≠ 0) := fun hne =>
        ht0_nmem (K.quad_root_mem ha (hb 0) hc₀ hne h0')
      push Not at htri
      exact ⟨htri.1, fun i => by fin_cases i; exact htri.2.1, htri.2.2⟩
    | succ m ih =>
      obtain ⟨t0, ht0_mem, ht0_nmem⟩ := exists_mem_Ioo_not_mem_countable (hlo 0) hK
      let K1 : EuclidSubfield := euclidClosure (insert t0 (K : Set ℝ))
      have hK_le_K1 : K ≤ K1 := fun x hx => subset_euclidClosure _ (Set.mem_insert_of_mem t0 hx)
      have ht0_K1 : t0 ∈ K1 := subset_euclidClosure _ (Set.mem_insert t0 _)
      have hK1_cnt : (K1 : Set ℝ).Countable := euclidClosure_countable (hK.insert t0)
      obtain ⟨tRest, htRest_mem, htRest_ind⟩ :=
        ih K1 hK1_cnt (fun i => lo i.succ) (fun i => hi i.succ) (fun i => hlo i.succ)
      let t : Fin (m + 2) → ℝ := Fin.cons t0 tRest
      refine ⟨t, fun i => Fin.cases ht0_mem htRest_mem i, fun a c₀ b ha hc₀ hb h0 => ?_⟩
      have hsum1 : ∑ i : Fin (m + 2), (t i) ^ 2 = t0 ^ 2 + ∑ i : Fin (m + 1), (tRest i) ^ 2 := by
        rw [Fin.sum_univ_succ]; simp [t]
      have hsum2 : ∑ i : Fin (m + 2), b i * t i = b 0 * t0 + ∑ i : Fin (m + 1), b i.succ * tRest i
        := by
        rw [Fin.sum_univ_succ]; simp [t]
      rw [hsum1, hsum2] at h0
      have hEq : a * (∑ i : Fin (m + 1), (tRest i) ^ 2) +
          (∑ i : Fin (m + 1), b i.succ * tRest i) + (a * t0 ^ 2 + b 0 * t0 + c₀) = 0 := by
        linear_combination h0
      have hconst_K1 : a * t0 ^ 2 + b 0 * t0 + c₀ ∈ K1 := by
        have ht02 : t0 ^ 2 ∈ K1 := by rw [sq]; exact K1.mul_mem ht0_K1 ht0_K1
        exact K1.add_mem (K1.add_mem (K1.mul_mem (hK_le_K1 ha) ht02)
          (K1.mul_mem (hK_le_K1 (hb 0)) ht0_K1)) (hK_le_K1 hc₀)
      obtain ⟨ha0, hbRest, hquad0⟩ := htRest_ind a (a * t0 ^ 2 + b 0 * t0 + c₀)
        (fun i => b i.succ) (hK_le_K1 ha) hconst_K1 (fun i => hK_le_K1 (hb i.succ)) hEq
      have htri : ¬ (a ≠ 0 ∨ b 0 ≠ 0 ∨ c₀ ≠ 0) := fun hne =>
        ht0_nmem (K.quad_root_mem ha (hb 0) hc₀ hne hquad0)
      push Not at htri
      refine ⟨ha0, fun i => Fin.cases htri.2.1 hbRest i, htri.2.2⟩

/-! ### 3. Orthonormal Bases Over a Euclidean Subfield -/

/-- An `F`-subspace of `ℝⁿ` consisting of vectors with coordinates in `F`. -/
structure FSubspace (n : ℕ) (F : EuclidSubfield) where
  /-- The vectors in the subspace. -/
  carrier : Set (Fin n → ℝ)
  vecIn : ∀ v ∈ carrier, VecIn F v
  zero_mem : (0 : Fin n → ℝ) ∈ carrier
  add_mem : ∀ {u v}, u ∈ carrier → v ∈ carrier → u + v ∈ carrier
  smul_mem : ∀ {r : ℝ} {v}, r ∈ F → v ∈ carrier → r • v ∈ carrier

lemma FSubspace.sub_mem {n : ℕ} {F : EuclidSubfield} (S : FSubspace n F)
    {u v : Fin n → ℝ} (hu : u ∈ S.carrier) (hv : v ∈ S.carrier) : u - v ∈ S.carrier := by
  have hneg : (-1 : ℝ) • v ∈ S.carrier := S.smul_mem (F.neg_mem F.one_mem) hv
  have heq : u - v = u + (-1 : ℝ) • v := by ext i; simp [sub_eq_add_neg]
  rw [heq]
  exact S.add_mem hu hneg

lemma FSubspace.sum_mem {n : ℕ} {F : EuclidSubfield} (S : FSubspace n F)
    {ι : Type*} (s : Finset ι) {f : ι → Fin n → ℝ} (hf : ∀ i ∈ s, f i ∈ S.carrier) :
    (∑ i ∈ s, f i) ∈ S.carrier := by
  classical
  induction s using Finset.induction with
  | empty => simpa using S.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact S.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Orthonormality predicate for `u : Fin m → Fin n → ℝ`. -/
def IsOrthonormal {n m : ℕ} (u : Fin m → Fin n → ℝ) : Prop :=
  ∀ i j : Fin m, dot (u i) (u j) = if i = j then 1 else 0

/-- Any orthonormal family in `ℝⁿ` has size `m ≤ n`. -/
lemma IsOrthonormal.le_dim {n m : ℕ} {u : Fin m → Fin n → ℝ} (hu : IsOrthonormal u) : m ≤ n := by
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hd : dot (∑ j : Fin m, c j • u j) (u i) = 0 := by rw [hc]; simp [dot]
    rw [dot_sum_left] at hd
    have hsimp : ∑ j : Fin m, dot (c j • u j) (u i) = c i := by
      calc ∑ j : Fin m, dot (c j • u j) (u i)
          = ∑ j : Fin m, if j = i then c j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [dot_smul_left, hu j i]
            split_ifs <;> ring
        _ = c i := by simp
    linarith
  have hcard := hlin.fintype_card_le_finrank
  simpa using hcard

/-- Every `F`-subspace `S` of `Fⁿ` admits an orthonormal basis in `S`. -/
lemma FSubspace.exists_orthonormal_basis {n : ℕ} {F : EuclidSubfield} (S : FSubspace n F) :
    ∃ (m : ℕ) (u : Fin m → Fin n → ℝ),
      m ≤ n ∧ (∀ j, u j ∈ S.carrier) ∧ IsOrthonormal u ∧
      ∀ w ∈ S.carrier, w = ∑ j : Fin m, dot w (u j) • u j := by
  let P : ℕ → Prop := fun m => ∃ u : Fin m → Fin n → ℝ, (∀ j, u j ∈ S.carrier) ∧ IsOrthonormal u
  have hP0 : P 0 := ⟨Fin.elim0, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  have hPbd : ∀ m, P m → m ≤ n := fun m ⟨_, _, hu⟩ => hu.le_dim
  -- Choose maximal `m ≤ n` satisfying `P m`.
  have hexMax : ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
    classical
    have hne : (Finset.filter (fun m => P m) (Finset.range (n + 1))).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hP0⟩⟩
    refine ⟨(Finset.filter (fun m => P m) (Finset.range (n + 1))).max' hne, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    · intro k hk
      exact Finset.le_max' _ k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbd k hk)), hk⟩)
  rcases hexMax with ⟨m, ⟨u, huS, huO⟩, hmax⟩
  refine ⟨m, u, huO.le_dim, huS, huO, fun w hw => ?_⟩
  let r : Fin n → ℝ := w - ∑ j : Fin m, dot w (u j) • u j
  have hrS : r ∈ S.carrier := by
    refine S.sub_mem hw (S.sum_mem Finset.univ fun j _ => ?_)
    exact S.smul_mem ((S.vecIn w hw).dot_mem (S.vecIn (u j) (huS j))) (huS j)
  have hr_orth : ∀ j : Fin m, dot r (u j) = 0 := by
    intro j
    simp only [r, dot_sub_left, dot_sum_left]
    have hsum : ∑ i : Fin m, dot (dot w (u i) • u i) (u j) = dot w (u j) := by
      calc ∑ i : Fin m, dot (dot w (u i) • u i) (u j)
          = ∑ i : Fin m, if i = j then dot w (u i) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dot_smul_left, huO i j]
            split_ifs <;> ring
        _ = dot w (u j) := by simp
    linarith
  by_contra hne
  have hr0 : r ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  have hnorm_pos : 0 < dot r r :=
    lt_of_le_of_ne (dot_self_nonneg r) (Ne.symm fun h0 => hr0 (dot_self_eq_zero_iff.mp h0))
  have hnorm_mem : dot r r ∈ F := (S.vecIn r hrS).dot_mem (S.vecIn r hrS)
  set s := Real.sqrt (dot r r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
  have hs_mem : s ∈ F := F.sqrt_mem hnorm_mem (le_of_lt hnorm_pos)
  let v : Fin n → ℝ := s⁻¹ • r
  have hvS : v ∈ S.carrier := S.smul_mem (F.inv_mem hs_mem) hrS
  have hv_norm : dot v v = 1 := by
    simp only [v, dot_smul_left, dot_smul_right]
    have hs2 : s * s = dot r r := Real.mul_self_sqrt (le_of_lt hnorm_pos)
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    field_simp [hsne]
    nlinarith
  have hv_orth : ∀ j : Fin m, dot v (u j) = 0 := fun j => by
    simp [v, dot_smul_left, hr_orth j]
  let u' : Fin (m + 1) → Fin n → ℝ := Fin.snoc u v
  have hPsucc : P (m + 1) := by
    refine ⟨u', fun j => ?_, fun i j => ?_⟩
    · cases j using Fin.lastCases with
      | last => simpa [u'] using hvS
      | cast k => simpa [u'] using huS k
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simpa [u'] using hv_norm
        | cast k =>
          have hne_lk : Fin.last m ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
          simp only [u', Fin.snoc_last, Fin.snoc_castSucc, hne_lk, ↓reduceIte]
          exact hv_orth k
      | cast k =>
        cases j using Fin.lastCases with
        | last =>
          simp only [u', Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
          rw [dot_comm]; exact hv_orth k
        | cast l =>
          simp only [u', Fin.snoc_castSucc, Fin.castSucc_inj]
          exact huO k l
  have hle := hmax (m + 1) hPsucc
  omega

/-- Complete an orthonormal family `u : Fin m → Fⁿ` to an orthonormal basis `(u, v)` of `ℝⁿ`
with all vectors in `Fⁿ`. -/
lemma exists_orthonormal_complement {n m : ℕ} {F : EuclidSubfield}
    {u : Fin m → Fin n → ℝ} (huF : ∀ j, VecIn F (u j)) (huO : IsOrthonormal u) :
    ∃ (d : ℕ) (v : Fin d → Fin n → ℝ),
      (∀ l, VecIn F (v l)) ∧ IsOrthonormal v ∧
      (∀ j l, dot (u j) (v l) = 0) ∧
      ∀ p : Fin n → ℝ, p = (∑ j : Fin m, dot p (u j) • u j) + (∑ l : Fin d, dot p (v l) • v l) := by
  let S : FSubspace n F :=
    { carrier := {w : Fin n → ℝ | VecIn F w ∧ ∀ j, dot w (u j) = 0}
      vecIn := fun _ hw => hw.1
      zero_mem := ⟨VecIn.zero F, fun _ => by simp [dot]⟩
      add_mem := fun ha hb => ⟨ha.1.add hb.1, fun j => by rw [dot_add_left, ha.2 j, hb.2 j,
        add_zero]⟩
      smul_mem := fun hr hv => ⟨hv.1.smul hr, fun j => by rw [dot_smul_left, hv.2 j, mul_zero]⟩ }
  obtain ⟨d, v, _, hvS, hvO, hvSpan⟩ := S.exists_orthonormal_basis
  have hvF : ∀ l, VecIn F (v l) := fun l => (hvS l).1
  have huv_orth : ∀ j l, dot (u j) (v l) = 0 := fun j l => by rw [dot_comm]; exact (hvS l).2 j
  -- Prove decomposition on standard basis vectors `e_k ∈ Fⁿ`, then extend by linearity to all `p
  -- : ℝⁿ`!
  have hstd : ∀ k : Fin n,
      Pi.single k (1 : ℝ) =
        (∑ j : Fin m, dot (Pi.single k (1 : ℝ)) (u j) • u j) +
        (∑ l : Fin d, dot (Pi.single k (1 : ℝ)) (v l) • v l) := by
    intro k
    let ek : Fin n → ℝ := Pi.single k 1
    have hekF : VecIn F ek := fun i => by
      by_cases hi : i = k
      · subst hi; simp [ek, F.one_mem]
      · simp [ek, Pi.single_eq_of_ne hi, F.zero_mem]
    let w : Fin n → ℝ := ek - ∑ j : Fin m, dot ek (u j) • u j
    have hwS : w ∈ S.carrier := by
      refine ⟨hekF.sub (VecIn.sum Finset.univ fun j _ => (huF j).smul (hekF.dot_mem (huF j))),
        fun j => ?_⟩
      simp only [w, dot_sub_left, dot_sum_left]
      have hsum : ∑ i : Fin m, dot (dot ek (u i) • u i) (u j) = dot ek (u j) := by
        calc ∑ i : Fin m, dot (dot ek (u i) • u i) (u j)
            = ∑ i : Fin m, if i = j then dot ek (u i) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [dot_smul_left, huO i j]; split_ifs <;> ring
          _ = dot ek (u j) := by simp
      linarith
    have hw_eq := hvSpan w hwS
    have hdot_w : ∀ l, dot w (v l) = dot ek (v l) := fun l => by
      simp only [w, dot_sub_left, dot_sum_left]
      have h0 : ∑ j : Fin m, dot (dot ek (u j) • u j) (v l) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [dot_smul_left, huv_orth j l, mul_zero]
      linarith
    have heq : w = ∑ l : Fin d, dot ek (v l) • v l := by
      rw [hw_eq]
      refine Finset.sum_congr rfl fun l _ => by rw [hdot_w l]
    exact eq_add_of_sub_eq' heq
  refine ⟨d, v, hvF, hvO, huv_orth, fun p => ?_⟩
  have hp_std : p = ∑ k : Fin n, p k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp_std]
  calc ∑ k : Fin n, p k • Pi.single k (1 : ℝ)
      = ∑ k : Fin n, p k • ((∑ j : Fin m, dot (Pi.single k 1) (u j) • u j) +
          (∑ l : Fin d, dot (Pi.single k 1) (v l) • v l)) := by
        refine Finset.sum_congr rfl fun k _ => by rw [← hstd k]
    _ = (∑ j : Fin m, dot p (u j) • u j) + (∑ l : Fin d, dot p (v l) • v l) := by
        ext i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ∑ k : Fin n, p k * (dot (Pi.single k 1) (u j) * u j i) =
              (∑ k : Fin n, p k * dot (Pi.single k 1) (u j)) * u j i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1]
          congr 1
          unfold dot
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Pi.single_apply]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          have h1 : ∑ k : Fin n, p k * (dot (Pi.single k 1) (v l) * v l i) =
              (∑ k : Fin n, p k * dot (Pi.single k 1) (v l)) * v l i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1]
          congr 1
          unfold dot
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Pi.single_apply]

/-! ### 4. Rational Open Balls and `F`-Loci -/

/-- A nonempty open rational ball in `ℝⁿ`. -/
structure RatBall (n : ℕ) where
  /-- The rational coordinates of the center. -/
  center : Fin n → ℚ
  /-- The rational radius. -/
  rad : ℚ
  rad_pos : 0 < rad

/-- Open ball carrier `B(center, rad)` in `Fin n → ℝ`. -/
def RatBall.carrier {n : ℕ} (B : RatBall n) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | sqDist x (fun i => (B.center i : ℝ)) < (B.rad : ℝ) ^ 2}

lemma RatBall.mem_iff {n : ℕ} (B : RatBall n) (x : Fin n → ℝ) :
    x ∈ B.carrier ↔ Real.sqrt (sqDist x (fun i => (B.center i : ℝ))) < (B.rad : ℝ) := by
  unfold RatBall.carrier
  simp only [Set.mem_ofPred_eq]
  have hrad : (0 : ℝ) < (B.rad : ℝ) := by exact_mod_cast B.rad_pos
  constructor
  · intro h
    rw [Real.sqrt_lt' hrad]
    exact h
  · intro h
    exact (Real.sqrt_lt' hrad).mp h

lemma RatBall.countable (n : ℕ) : Countable (RatBall n) := by
  let f : RatBall n → (Fin n → ℚ) × ℚ := fun B => (B.center, B.rad)
  have hf : Function.Injective f := by
    intro A B h
    cases A; cases B
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  exact Function.Injective.countable hf

lemma RatBall.nonempty (n : ℕ) : Nonempty (RatBall n) :=
  ⟨⟨0, 1, zero_lt_one⟩⟩

/-- Existence of a rational ball of arbitrarily small radius containing any point `x ∈ ℝⁿ`. -/
lemma exists_ratBall_containing {n : ℕ} (x : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : RatBall n, x ∈ B.carrier ∧ (B.rad : ℝ) < ε := by
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr0
  have hδ : 0 < (r : ℝ) / (n + 1 : ℝ) := by positivity
  have hcoord : ∀ i : Fin n, ∃ q : ℚ, |x i - (q : ℝ)| < (r : ℝ) / (n + 1 : ℝ) := fun i => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - (r : ℝ) / (n + 1 : ℝ) <
      x i + (r : ℝ) / (n + 1 : ℝ) by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let q : Fin n → ℚ := fun i => Classical.choose (hcoord i)
  have hq : ∀ i, |x i - (q i : ℝ)| < (r : ℝ) / (n + 1 : ℝ) := fun i =>
    Classical.choose_spec (hcoord i)
  refine ⟨⟨q, r, hr_pos⟩, ?_, hrε⟩
  change sqDist x (fun i => (q i : ℝ)) < (r : ℝ) ^ 2
  unfold sqDist
  have hterm : ∀ i : Fin n, (x i - (q i : ℝ)) ^ 2 ≤ ((r : ℝ) / (n + 1 : ℝ)) ^ 2 := fun i => by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (x i - (q i : ℝ)), hq i]) (le_of_lt (hq i))
  calc ∑ i : Fin n, (x i - (q i : ℝ)) ^ 2
      ≤ ∑ _i : Fin n, ((r : ℝ) / (n + 1 : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (n : ℝ) * ((r : ℝ) / (n + 1 : ℝ)) ^ 2 := by simp
    _ < (r : ℝ) ^ 2 := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
        rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hpos]
        have hn : (n : ℝ) < (n + 1 : ℝ) ^ 2 := by
          nlinarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
        rw [mul_comm ((r : ℝ) ^ 2)]
        exact mul_lt_mul_of_pos_right hn (sq_pos_of_pos hr0)

/-- Surjection `ℕ → RatBall n` hitting every rational ball infinitely often. -/
noncomputable def ballEnum (n : ℕ) : ℕ → RatBall n :=
  letI : Nonempty (RatBall n) := RatBall.nonempty n
  letI : Countable (RatBall n) := RatBall.countable n
  let e := Classical.choose (exists_surjective_nat (RatBall n))
  fun k => e (Nat.unpair k).1

lemma ballEnum_infinite_preimage (n : ℕ) (B : RatBall n) :
    {k : ℕ | ballEnum n k = B}.Infinite := by
  have : Nonempty (RatBall n) := RatBall.nonempty n
  have : Countable (RatBall n) := RatBall.countable n
  have hsurj := Classical.choose_spec (exists_surjective_nat (RatBall n))
  obtain ⟨m, hm⟩ := hsurj B
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => Nat.pair m j) ?_ ?_
  · intro a b hab
    have := congrArg (fun x => (Nat.unpair x).2) hab
    simpa [Nat.unpair_pair] using this
  · intro j
    change Classical.choose (exists_surjective_nat (RatBall n)) (Nat.unpair (Nat.pair m j)).1 = B
    simp [Nat.unpair_pair, hm]

/-- An `F`-locus in `ℝⁿ`: either a flat `F`-affine subspace (`radSq = none`, `dim ≥ 1`) or
a sub-sphere `A ∩ S(base, √R₀)` (`radSq = some R₀`, `dim ≥ 2`, `R₀ ∈ F`, `0 < R₀`). -/
structure Locus (n : ℕ) (F : EuclidSubfield) where
  /-- The dimension of the affine span. -/
  dim : ℕ
  /-- The center of the affine flat or subsphere. -/
  base : Fin n → ℝ
  base_mem : VecIn F base
  /-- An orthonormal basis of the subspace parallel to the affine span. -/
  basis : Fin dim → Fin n → ℝ
  basis_mem : ∀ i, VecIn F (basis i)
  basis_orth : IsOrthonormal basis
  /-- The squared radius for a subsphere, with none indicating an affine flat. -/
  radSq : Option ℝ
  dim_pos : 1 ≤ dim
  radSq_spec : ∀ R0, radSq = some R0 → R0 ∈ F ∧ 0 < R0 ∧ 2 ≤ dim

/-- Point set of an `F`-locus in `ℝⁿ`. -/
def Locus.carrier {n : ℕ} {F : EuclidSubfield} (L : Locus n F) : Set (Fin n → ℝ) :=
  match L.radSq with
  | none => {p : Fin n → ℝ | ∃ t : Fin L.dim → ℝ, p = L.base + ∑ i, t i • L.basis i}
  | some R0 => {p : Fin n → ℝ |
      (∃ t : Fin L.dim → ℝ, p = L.base + ∑ i, t i • L.basis i) ∧ sqDist p L.base = R0}

/-- Lift an `F`-locus along a subfield inclusion `F ≤ G`. -/
def Locus.lift {n : ℕ} {F G : EuclidSubfield} (hFG : F ≤ G) (L : Locus n F) : Locus n G where
  dim := L.dim
  base := L.base
  base_mem := L.base_mem.mono hFG
  basis := L.basis
  basis_mem := fun i => (L.basis_mem i).mono hFG
  basis_orth := L.basis_orth
  radSq := L.radSq
  dim_pos := L.dim_pos
  radSq_spec := fun R0 hR =>
    let ⟨h1, h2, h3⟩ := L.radSq_spec R0 hR
    ⟨hFG h1, h2, h3⟩

lemma Locus.lift_carrier {n : ℕ} {F G : EuclidSubfield} (hFG : F ≤ G) (L : Locus n F) :
    (L.lift hFG).carrier = L.carrier := by
  cases L with
  | mk dim base base_mem basis basis_mem basis_orth radSq dim_pos radSq_spec =>
    cases radSq <;> rfl

/-- Small-ball admissibility for a locus `L`: `B ∩ L ≠ ∅`, and if `L` is a sub-sphere of squared
radius `R0`, then `2 * B.rad < √R0` (which ensures `B` is disjoint from the axis of `L`). -/
def Locus.validBall {n : ℕ} {F : EuclidSubfield} (L : Locus n F) (B : RatBall n) : Prop :=
  (B.carrier ∩ L.carrier).Nonempty ∧
  ∀ R0, L.radSq = some R0 → 4 * (B.rad : ℝ) ^ 2 < R0

lemma Locus.lift_validBall {n : ℕ} {F G : EuclidSubfield} (hFG : F ≤ G) (L : Locus n F)
    (B : RatBall n) : (L.lift hFG).validBall B ↔ L.validBall B := by
  unfold Locus.validBall
  rw [Locus.lift_carrier]
  rfl

/-- Countability of `Locus n F` whenever `F` is countable. -/
lemma Locus.countable {n : ℕ} {F : EuclidSubfield} (hF : (F : Set ℝ).Countable) :
    Countable (Locus n F) := by
  have : Countable F := Set.countable_coe_iff.mpr hF
  let enc : Locus n F → Σ d : ℕ, (Fin n → F) × (Fin d → Fin n → F) × Option F := fun L =>
    ⟨L.dim, fun i => ⟨L.base i, L.base_mem i⟩,
     fun j i => ⟨L.basis j i, L.basis_mem j i⟩,
     match h : L.radSq with
     | none => none
     | some R0 => some ⟨R0, (L.radSq_spec R0 h).1⟩⟩
  have henc_inj : Function.Injective enc := by
    intro L1 L2 hEq
    cases L1 with | mk d1 b1 bm1 bs1 bsm1 bso1 r1 dp1 rs1 =>
    cases L2 with | mk d2 b2 bm2 bs2 bsm2 bso2 r2 dp2 rs2 =>
    simp only [enc, Sigma.mk.inj_iff] at hEq
    rcases hEq with ⟨rfl, hrest⟩
    have hrest' := eq_of_heq hrest
    simp only [Prod.mk.injEq] at hrest'
    rcases hrest' with ⟨hb, hbs, hr⟩
    have hb_eq : b1 = b2 := by
      funext i; exact congrArg Subtype.val (congrFun hb i)
    have hbs_eq : bs1 = bs2 := by
      funext j i; exact congrArg Subtype.val (congrFun (congrFun hbs j) i)
    have hr_eq : r1 = r2 := by
      cases r1 <;> cases r2
      · rfl
      · simp at hr
      · simp at hr
      · simp only [Option.some.injEq, Subtype.mk.injEq] at hr
        exact congrArg some hr
    subst hb_eq; subst hbs_eq; subst hr_eq
    rfl
  exact Function.Injective.countable henc_inj

/-- Squared distance from `L.base` for a linear combination `L.base + ∑ t_i basis_i`. -/
lemma Locus.sqDist_base_combo {n : ℕ} {F : EuclidSubfield} (L : Locus n F) (t : Fin L.dim → ℝ) :
    sqDist (L.base + ∑ i, t i • L.basis i) L.base = ∑ i : Fin L.dim, (t i) ^ 2 := by
  rw [sqDist_eq_dot_sub, add_sub_cancel_left, dot_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_sum_right]
  have h : ∑ j : Fin L.dim, dot (t i • L.basis i) (t j • L.basis j) = (t i) ^ 2 := by
    calc ∑ j : Fin L.dim, dot (t i • L.basis i) (t j • L.basis j)
        = ∑ j : Fin L.dim, if i = j then (t i) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dot_smul_left, dot_smul_right, L.basis_orth i j]
          split_ifs with hij
          · subst hij; ring
          · ring
      _ = (t i) ^ 2 := by simp
  exact h

/-- Every point `x ∈ L` on a sub-sphere `L` is at distance `≥ √R0` from any point `y` on the axis
(i.e. any `y` having equal distance to all points of `L`). -/
lemma Locus.axis_disjoint_of_validBall {n : ℕ} {F : EuclidSubfield} (L : Locus n F)
    {B : RatBall n} (hB : L.validBall B) {y : Fin n → ℝ} {R : ℝ}
    (hconst : ∀ p ∈ L.carrier, sqDist p y = R) : y ∉ B.carrier := by
  cases hR : L.radSq with
  | none =>
    -- A flat locus of dimension `≥ 1` is unbounded, so `sqDist p y` cannot be constant on it!
    let v0 : Fin n → ℝ := L.basis ⟨0, L.dim_pos⟩
    have hv0_norm : dot v0 v0 = 1 := by simpa [v0] using L.basis_orth ⟨0, L.dim_pos⟩ ⟨0, L.dim_pos⟩
    have hmem : ∀ s : ℝ, L.base + s • v0 ∈ L.carrier := fun s => by
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
      refine ⟨fun i => if i = ⟨0, L.dim_pos⟩ then s else 0, ?_⟩
      congr 1
      simp [v0]
    have h0' := hconst (L.base + (0 : ℝ) • v0) (hmem 0)
    have h1' := hconst (L.base + (1 : ℝ) • v0) (hmem 1)
    have hm1' := hconst (L.base + (-1 : ℝ) • v0) (hmem (-1))
    rw [sqDist_eq_dot_sub] at h0' h1' hm1'
    have hexp : ∀ s : ℝ, dot (L.base + s • v0 - y) (L.base + s • v0 - y) =
        dot (L.base - y) (L.base - y) + 2 * s * dot (L.base - y) v0 + s ^ 2 := fun s => by
      have hrew : L.base + s • v0 - y = (L.base - y) + s • v0 := by ext i; simp; ring
      rw [hrew, dot_add_left, dot_add_right, dot_add_right, dot_smul_right, dot_smul_left,
        dot_smul_right, dot_smul_left, dot_comm v0 (L.base - y), hv0_norm]
      ring
    rw [hexp 0] at h0'
    rw [hexp 1] at h1'
    rw [hexp (-1)] at hm1'
    linarith
  | some R0 =>
    obtain ⟨_, hR0_pos, hdim2⟩ := L.radSq_spec R0 hR
    have hrad_lt : 4 * (B.rad : ℝ) ^ 2 < R0 := hB.2 R0 hR
    -- First show `y - L.base` is orthogonal to every `L.basis i`!
    have horth : ∀ i : Fin L.dim, dot (L.base - y) (L.basis i) = 0 := by
      intro i
      set r := Real.sqrt R0
      have hr2 : r ^ 2 = R0 := Real.sq_sqrt (le_of_lt hR0_pos)
      have hmem_pm : ∀ s : ℝ, s ^ 2 = R0 → L.base + s • L.basis i ∈ L.carrier := fun s hs => by
        simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
        refine ⟨⟨fun j => if j = i then s else 0, by congr 1; simp⟩, ?_⟩
        rw [show L.base + s • L.basis i = L.base + ∑ j : Fin L.dim, (if j = i then s else 0) •
          L.basis j
          by congr 1; simp, L.sqDist_base_combo]
        simp [hs]
      have hp := hconst (L.base + r • L.basis i) (hmem_pm r hr2)
      have hm := hconst (L.base + (-r) • L.basis i) (hmem_pm (-r) (by linarith))
      rw [sqDist_eq_dot_sub] at hp hm
      have hexp : ∀ s : ℝ, dot (L.base + s • L.basis i - y) (L.base + s • L.basis i - y) =
          dot (L.base - y) (L.base - y) + 2 * s * dot (L.base - y) (L.basis i) + s ^ 2 :=
            fun s => by
        have hrew : L.base + s • L.basis i - y = (L.base - y) + s • L.basis i := by
          ext k; simp; ring
        have hbi : dot (L.basis i) (L.basis i) = 1 := by simpa using L.basis_orth i i
        rw [hrew, dot_add_left, dot_add_right, dot_add_right, dot_smul_right, dot_smul_left,
          dot_smul_right, dot_smul_left, dot_comm (L.basis i) (L.base - y), hbi]
        ring
      rw [hexp r] at hp
      rw [hexp (-r)] at hm
      have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR0_pos)
      have hmul : 4 * r * dot (L.base - y) (L.basis i) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h4r | h0
      · exact (mul_ne_zero four_ne_zero hr_ne h4r).elim
      · exact h0
    -- For any `w ∈ B ∩ L`, `sqDist w y ≥ R0`, whereas if `y ∈ B` then `sqDist w y < 4 * B.rad^2 <
    -- R0`!
    intro hyB
    rcases hB.1 with ⟨w, hwB, hwL⟩
    simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hwL
    rcases hwL with ⟨⟨t, rfl⟩, hw_sq⟩
    have hpyth : sqDist (L.base + ∑ i, t i • L.basis i) y =
        sqDist (L.base + ∑ i, t i • L.basis i) L.base + sqDist L.base y := by
      apply sqDist_pythagoras
      rw [add_sub_cancel_left, dot_sum_left]
      exact Finset.sum_eq_zero fun i _ => by
        rw [dot_smul_left, dot_comm, horth i, mul_zero]
    have hge : R0 ≤ sqDist (L.base + ∑ i, t i • L.basis i) y := by
      rw [hpyth, hw_sq]; linarith [sqDist_nonneg L.base y]
    -- Triangle inequality inside `B`:
    have hw_lt : Real.sqrt (sqDist (L.base + ∑ i, t i • L.basis i) (fun i => (B.center i : ℝ))) <
        (B.rad : ℝ) := (B.mem_iff _).mp hwB
    have hy_lt : Real.sqrt (sqDist (fun i => (B.center i : ℝ)) y) < (B.rad : ℝ) := by
      rw [sqDist_comm]; exact (B.mem_iff _).mp hyB
    have htri := sqDist_triangle_bound (L.base + ∑ i, t i • L.basis i) (fun i => (B.center i : ℝ)) y
    have hlt2 : Real.sqrt (sqDist (L.base + ∑ i, t i • L.basis i) y) < 2 * (B.rad : ℝ) :=
      by linarith
    have hsq_lt : sqDist (L.base + ∑ i, t i • L.basis i) y < 4 * (B.rad : ℝ) ^ 2 := by
      have hnn := sqDist_nonneg (L.base + ∑ i, t i • L.basis i) y
      have h2r_pos : 0 < 2 * (B.rad : ℝ) := by
        have : (0 : ℝ) < (B.rad : ℝ) := by exact_mod_cast B.rad_pos
        linarith
      have := (Real.sqrt_lt' h2r_pos).mp hlt2
      nlinarith
    linarith

/-! ### 5. Minimal `F`-Locus `minLocus F x` for `x ∉ Fⁿ` -/

/-- Minimal `F`-locus containing a point `x ∉ Fⁿ`, together with its universality property:
every `F`-hyperplane and every `F`-sphere through `x` contains `(minLocus F x).carrier`. -/
lemma exists_minLocus {n : ℕ} (F : EuclidSubfield) {x : Fin n → ℝ} (hx : ¬ VecIn F x) :
    ∃ L : Locus n F,
      x ∈ L.carrier ∧
      (∀ (a : Fin n → ℝ) (b : ℝ), VecIn F a → b ∈ F → dot a x = b →
        ∀ p ∈ L.carrier, dot a p = b) ∧
      (∀ (c : Fin n → ℝ) (R : ℝ), VecIn F c → R ∈ F → sqDist x c = R →
        ∀ p ∈ L.carrier, sqDist p c = R) := by
  let W : FSubspace n F :=
    { carrier := {w : Fin n → ℝ | VecIn F w ∧ dot w x ∈ F}
      vecIn := fun _ hw => hw.1
      zero_mem := ⟨VecIn.zero F, by simp [dot, F.zero_mem]⟩
      add_mem := fun ha hb => ⟨ha.1.add hb.1, by rw [dot_add_left]; exact F.add_mem ha.2 hb.2⟩
      smul_mem := fun hr hv => ⟨hv.1.smul hr, by rw [dot_smul_left]; exact F.mul_mem hr hv.2⟩ }
  obtain ⟨m, u, _, huW, huO, huSpan⟩ := W.exists_orthonormal_basis
  have huF : ∀ j, VecIn F (u j) := fun j => (huW j).1
  obtain ⟨d, v, hvF, hvO, huv_orth, hdecomp⟩ := exists_orthonormal_complement huF huO
  let a0 : Fin n → ℝ := ∑ j : Fin m, dot x (u j) • u j
  have ha0F : VecIn F a0 := VecIn.sum Finset.univ fun j _ =>
    (huF j).smul (by rw [dot_comm]; exact (huW j).2)
  have hx_eq : x = a0 + ∑ l : Fin d, dot x (v l) • v l := hdecomp x
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hx_a0 : x = a0 := by simpa using hx_eq
    exact hx (hx_a0 ▸ ha0F)
  -- Helper: any `F`-hyperplane through `x` holds on all `a0 + ∑ t_l v_l`.
  have hhyp : ∀ (a : Fin n → ℝ) (b : ℝ), VecIn F a → b ∈ F → dot a x = b →
      ∀ (t : Fin d → ℝ), dot a (a0 + ∑ l, t l • v l) = b := by
    intro a b haF hbF hax t
    have haW : a ∈ W.carrier := ⟨haF, hax ▸ hbF⟩
    have ha_span := huSpan a haW
    have hdot_v : ∀ l : Fin d, dot a (v l) = 0 := fun l => by
      rw [ha_span, dot_sum_left]
      exact Finset.sum_eq_zero fun j _ => by rw [dot_smul_left, huv_orth j l, mul_zero]
    rw [dot_add_right]
    have hsum0 : dot a (∑ l : Fin d, t l • v l) = 0 := by
      rw [dot_sum_right]
      exact Finset.sum_eq_zero fun l _ => by rw [dot_smul_right, hdot_v l, mul_zero]
    have hxa0 : dot a a0 = dot a x := by
      conv_rhs => rw [hx_eq, dot_add_right]
      have h0 : dot a (∑ l : Fin d, dot x (v l) • v l) = 0 := by
        rw [dot_sum_right]
        exact Finset.sum_eq_zero fun l _ => by rw [dot_smul_right, hdot_v l, mul_zero]
      linarith
    linarith
  by_cases hsph : ∃ (c : Fin n → ℝ), VecIn F c ∧ sqDist x c ∈ F
  · rcases hsph with ⟨c, hcF, hxcF⟩
    -- Project `c` onto `a0 + span v`:
    let c0 : Fin n → ℝ := a0 + ∑ l : Fin d, dot (c - a0) (v l) • v l
    have hc0F : VecIn F c0 := ha0F.add (VecIn.sum Finset.univ fun l _ =>
      (hvF l).smul ((hcF.sub ha0F).dot_mem (hvF l)))
    have hcc0_orth : ∀ l : Fin d, dot (c - c0) (v l) = 0 := fun l => by
      have hrew : c - c0 = (c - a0) - ∑ k : Fin d, dot (c - a0) (v k) • v k := by
        ext i; simp [c0]; ring
      rw [hrew, dot_sub_left, dot_sum_left]
      have hsum : ∑ k : Fin d, dot (dot (c - a0) (v k) • v k) (v l) = dot (c - a0) (v l) := by
        calc ∑ k : Fin d, dot (dot (c - a0) (v k) • v k) (v l)
            = ∑ k : Fin d, if k = l then dot (c - a0) (v k) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [dot_smul_left, hvO k l]; split_ifs <;> ring
          _ = dot (c - a0) (v l) := by simp
      linarith
    have hx_combo : x = c0 + ∑ l : Fin d, (dot x (v l) - dot (c - a0) (v l)) • v l := by
      conv_lhs => rw [hx_eq]
      simp only [c0, add_assoc]
      congr 1
      ext i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hpyth_x : sqDist x c = sqDist x c0 + sqDist c0 c := by
      apply sqDist_pythagoras
      have hsub : x - c0 = ∑ l : Fin d, (dot x (v l) - dot (c - a0) (v l)) • v l :=
        sub_eq_of_eq_add' hx_combo
      rw [hsub, dot_sum_left]
      exact Finset.sum_eq_zero fun l _ => by
        rw [dot_smul_left, show c0 - c = (-1 : ℝ) • (c - c0) by ext i; simp,
          dot_smul_right, dot_comm (v l), hcc0_orth l, mul_zero, mul_zero]
    set R0 := sqDist x c0
    have hR0F : R0 ∈ F := by
      have h : R0 = sqDist x c - sqDist c0 c := by linarith [hpyth_x]
      rw [h]
      exact F.sub_mem hxcF (hc0F.sqDist_mem hcF)
    have hR0_pos : 0 < R0 := lt_of_le_of_ne (sqDist_nonneg x c0)
      (Ne.symm fun h0 => hx ((sqDist_eq_zero_iff.mp h0) ▸ hc0F))
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      subst hd1
      set α := dot x (v 0) - dot (c - a0) (v 0)
      have hx1 : x = c0 + α • v 0 := by simpa [α] using hx_combo
      have hα2 : α ^ 2 = R0 := by
        have hv0 : dot (v 0) (v 0) = 1 := by simpa using hvO 0 0
        have h : sqDist x c0 = α ^ 2 := by
          rw [hx1, sqDist_eq_dot_sub, add_sub_cancel_left, dot_smul_left, dot_smul_right, hv0]
          ring
        exact h.symm
      have hαF : α ∈ F := by
        have hpm : α = Real.sqrt R0 ∨ α = -Real.sqrt R0 :=
          sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hα2, Real.sq_sqrt (le_of_lt hR0_pos)])
        rcases hpm with hαeq | hαeq
        · rw [hαeq]; exact F.sqrt_mem hR0F (le_of_lt hR0_pos)
        · rw [hαeq]; exact F.neg_mem (F.sqrt_mem hR0F (le_of_lt hR0_pos))
      exact hx (hx1 ▸ hc0F.add ((hvF 0).smul hαF))
    let L : Locus n F :=
      { dim := d
        base := c0
        base_mem := hc0F
        basis := v
        basis_mem := hvF
        basis_orth := hvO
        radSq := some R0
        dim_pos := hd_pos
        radSq_spec := fun R' hR' => by cases hR'; exact ⟨hR0F, hR0_pos, hd2⟩ }
    have hL_hyp : ∀ (a : Fin n → ℝ) (b : ℝ), VecIn F a → b ∈ F → dot a x = b →
        ∀ p ∈ L.carrier, dot a p = b := by
      intro a b haF hbF hax p hp
      simp only [Locus.carrier, L, Set.mem_ofPred_eq] at hp
      rcases hp with ⟨⟨t, rfl⟩, _⟩
      have hp_a0 : c0 + ∑ l, t l • v l = a0 + ∑ l, (dot (c - a0) (v l) + t l) • v l := by
        simp only [c0, add_assoc]
        congr 1
        ext i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hp_a0]
      exact hhyp a b haF hbF hax _
    refine ⟨L, ?_, hL_hyp, ?_⟩
    · simp only [Locus.carrier, L, Set.mem_ofPred_eq]
      exact ⟨⟨fun l => dot x (v l) - dot (c - a0) (v l), hx_combo⟩, rfl⟩
    · intro c' R' hc'F hR'F hxc' p hp
      have hdiff_eq : ∀ q : Fin n → ℝ,
          sqDist q c' - sqDist q c0 = 2 * dot (c0 - c') q + (dot c' c' - dot c0 c0) := fun q => by
        unfold sqDist dot
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp; ring
      have hlin_x : dot ((2 : ℝ) • (c0 - c')) x = (R' - R0) - (dot c' c' - dot c0 c0) := by
        have h1 := hdiff_eq x
        rw [hxc'] at h1
        rw [dot_smul_left]
        linarith
      have hlin_p := hL_hyp ((2 : ℝ) • (c0 - c')) ((R' - R0) - (dot c' c' - dot c0 c0))
        ((hc0F.sub hc'F).smul (by simpa using F.ratCast_mem 2))
        (F.sub_mem (F.sub_mem hR'F hR0F) (F.sub_mem (hc'F.dot_mem hc'F) (hc0F.dot_mem hc0F)))
        hlin_x p hp
      have hp_R0 : sqDist p c0 = R0 := by
        simp only [Locus.carrier, L, Set.mem_ofPred_eq] at hp
        exact hp.2
      have h2 := hdiff_eq p
      rw [dot_smul_left] at hlin_p
      linarith
  · -- Flat case: `x` lies on NO `F`-sphere!
    let L : Locus n F :=
      { dim := d
        base := a0
        base_mem := ha0F
        basis := v
        basis_mem := hvF
        basis_orth := hvO
        radSq := none
        dim_pos := hd_pos
        radSq_spec := fun _ h => by cases h }
    refine ⟨L, ?_, ?_, ?_⟩
    · simp only [Locus.carrier, L, Set.mem_ofPred_eq]
      exact ⟨fun l => dot x (v l), hx_eq⟩
    · intro a b haF hbF hax p hp
      simp only [Locus.carrier, L, Set.mem_ofPred_eq] at hp
      rcases hp with ⟨t, rfl⟩
      exact hhyp a b haF hbF hax t
    · intro c R hcF hRF hxc
      exact (hsph ⟨c, hcF, hxc ▸ hRF⟩).elim

/-! ### 6. Parametrization, Density, Non-Isosceles Triples, and Generic Points on `L` -/

/-- Rational/stereographic parametrization map `S^{d-1}` from `ℝ^{d-1}`. -/
noncomputable def stereoVec {d : ℕ} (t : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  let s : ℝ := ∑ i : Fin (d - 1), (t i) ^ 2
  fun j : Fin d =>
    if hj : j.val < d - 1 then
      (2 * t ⟨j.val, hj⟩) / (1 + s)
    else
      (1 - s) / (1 + s)

lemma stereoVec_sum_sq {d : ℕ} (hd : 2 ≤ d) (t : Fin (d - 1) → ℝ) :
    ∑ j : Fin d, (stereoVec t j) ^ 2 = 1 := by
  set s : ℝ := ∑ i : Fin (d - 1), (t i) ^ 2
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1s_pos : 0 < 1 + s := by linarith
  have hsplit : ∑ j : Fin d, (stereoVec t j) ^ 2 =
      (∑ i : Fin (d - 1), ((2 * t i) / (1 + s)) ^ 2) + ((1 - s) / (1 + s)) ^ 2 := by
    have hcard : d = (d - 1) + 1 := by omega
    let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr hcard.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (e i.castSucc).val < d - 1 := by simp [e]
      simp only [stereoVec, hi, ↓reduceDIte]
      have hidx : (⟨(e i.castSucc).val, hi⟩ : Fin (d - 1)) = i := Fin.ext (by simp [e])
      rw [hidx]
    · have hnl : ¬ ((e (Fin.last (d - 1))).val < d - 1) := by simp [e]
      simp only [stereoVec, hnl, ↓reduceDIte]
      rfl
  rw [hsplit]
  have hsum : ∑ i : Fin (d - 1), ((2 * t i) / (1 + s)) ^ 2 = (4 * s) / (1 + s) ^ 2 := by
    have h1 : ∀ i : Fin (d - 1), ((2 * t i) / (1 + s)) ^ 2 = (4 / (1 + s) ^ 2) * (t i) ^ 2 := by
      intro i; rw [div_pow, mul_pow]; ring
    simp_rw [h1, ← Finset.mul_sum]
    change 4 / (1 + s) ^ 2 * s = 4 * s / (1 + s) ^ 2
    ring
  rw [hsum, div_pow]
  have hne : (1 + s) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h1s_pos)
  field_simp [hne]
  ring

lemma stereoVec_continuous {d : ℕ} : Continuous (stereoVec (d := d)) := by
  apply continuous_pi
  intro j
  unfold stereoVec
  have hne : ∀ t : Fin (d - 1) → ℝ, 1 + ∑ i : Fin (d - 1), (t i) ^ 2 ≠ 0 := fun t => by
    have : 0 ≤ ∑ i : Fin (d - 1), (t i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  split_ifs with hj
  · fun_prop (disch := exact hne)
  · fun_prop (disch := exact hne)

/-- Any point on the unit sphere `S^{d-1}` except the south pole `(0, ..., 0, -1)` is in the image
of `stereoVec`. -/
lemma stereoVec_surj {d : ℕ} (hd : 2 ≤ d) {u : Fin d → ℝ}
    (hu : ∑ j : Fin d, (u j) ^ 2 = 1) (hne : u ⟨d - 1, by omega⟩ ≠ -1) :
    ∃ t : Fin (d - 1) → ℝ, stereoVec t = u := by
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  have hden : 1 + u lastIdx ≠ 0 := fun h0 => hne (by linarith)
  let t : Fin (d - 1) → ℝ := fun i => u ⟨i.val, by omega⟩ / (1 + u lastIdx)
  have hsplit_u : ∑ j : Fin d, (u j) ^ 2 =
      (∑ i : Fin (d - 1), (u ⟨i.val, by omega⟩) ^ 2) + (u lastIdx) ^ 2 := by
    have hcard : d = (d - 1) + 1 := by omega
    let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr hcard.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    rfl
  have hsum_t : ∑ i : Fin (d - 1), (t i) ^ 2 = (1 - u lastIdx) / (1 + u lastIdx) := by
    have h1 : ∑ i : Fin (d - 1), (t i) ^ 2 =
        (∑ i : Fin (d - 1), (u ⟨i.val, by omega⟩) ^ 2) / (1 + u lastIdx) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by simp [t, div_pow]
    rw [h1]
    have hnum : ∑ i : Fin (d - 1), (u ⟨i.val, by omega⟩) ^ 2 = 1 - (u lastIdx) ^ 2 := by linarith
    rw [hnum]
    field_simp [hden]
    ring
  have h1s : 1 + ∑ i : Fin (d - 1), (t i) ^ 2 = 2 / (1 + u lastIdx) := by
    rw [hsum_t]
    field_simp [hden]
    ring
  refine ⟨t, ?_⟩
  funext j
  unfold stereoVec
  split_ifs with hj
  · rw [h1s]
    simp only [t]
    field_simp [hden]
  · have hjeq : j = lastIdx := Fin.ext (by
      have hj1 : j.val < d := j.isLt
      change j.val = d - 1
      omega)
    subst hjeq
    rw [h1s, hsum_t]
    field_simp [hden]
    ring

/-- Openness of a rational ball `B.carrier`. -/
private lemma RatBall.isOpen {n : ℕ} (B : RatBall n) : IsOpen B.carrier := by
  unfold RatBall.carrier
  have hsq : Continuous (fun x : Fin n → ℝ => sqDist x (fun i => (B.center i : ℝ))) := by
    unfold sqDist
    fun_prop
  exact isOpen_lt hsq continuous_const

/-- For any sub-sphere locus `L` and ball `B` meeting `L`, the stereographic parametrization `Φ`
hits `B` at some parameter `s0`. -/
private lemma exists_stereo_in_ball {n : ℕ} {F : EuclidSubfield} (L : Locus n F)
    {R0 : ℝ} (hR : L.radSq = some R0) {B : RatBall n}
    (hBL : (B.carrier ∩ L.carrier).Nonempty) :
    let r := Real.sqrt R0
    ∃ s0 : Fin (L.dim - 1) → ℝ,
      L.base + ∑ j : Fin L.dim, (r * stereoVec s0 j) • L.basis j ∈ B.carrier := by
  obtain ⟨_, hR0_pos, hdim2⟩ := L.radSq_spec R0 hR
  set r := Real.sqrt R0
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hR0_pos
  have hr2 : r ^ 2 = R0 := Real.sq_sqrt (le_of_lt hR0_pos)
  rcases hBL with ⟨w0, hw0B, hw0L⟩
  simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hw0L
  rcases hw0L with ⟨⟨t0, rfl⟩, hw0_sq⟩
  let lastIdx : Fin L.dim := ⟨L.dim - 1, by omega⟩
  let Φ : (Fin (L.dim - 1) → ℝ) → Fin n → ℝ :=
    fun t => L.base + ∑ j : Fin L.dim, (r * stereoVec t j) • L.basis j
  let u0 : Fin L.dim → ℝ := fun j => t0 j / r
  have hu0_sq : ∑ j : Fin L.dim, (u0 j) ^ 2 = 1 := by
    have h1 : ∑ j : Fin L.dim, (t0 j) ^ 2 = R0 := by rw [← L.sqDist_base_combo t0]; exact hw0_sq
    have h2 : ∑ j : Fin L.dim, (u0 j) ^ 2 = (∑ j : Fin L.dim, (t0 j) ^ 2) / r ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by simp [u0, div_pow]
    rw [h2, h1, hr2, div_self (ne_of_gt hR0_pos)]
  by_cases hsp : u0 lastIdx = -1
  · -- `w0` is the south pole: perturb rationally in the `(0, lastIdx)` plane inside `B`!
    let γ : ℝ → Fin n → ℝ := fun θ =>
      L.base + (r * ((2 * θ) / (1 + θ ^ 2))) • L.basis ⟨0, by omega⟩ +
        (r * ((θ ^ 2 - 1) / (1 + θ ^ 2))) • L.basis lastIdx
    have hγ0 : γ 0 = L.base + ∑ j : Fin L.dim, t0 j • L.basis j := by
      have hrest : ∀ j : Fin L.dim, j ≠ lastIdx → t0 j = 0 := by
        intro j hj
        have hle : (u0 j) ^ 2 + (u0 lastIdx) ^ 2 ≤ ∑ k : Fin L.dim, (u0 k) ^ 2 := by
          have hsub : ({j, lastIdx} : Finset (Fin L.dim)) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (u0 k))
          simpa [Finset.sum_pair hj] using this
        rw [hsp, hu0_sq] at hle
        have hu0j : u0 j = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
        have := congrArg (· * r) hu0j
        simpa [u0, div_mul_cancel₀ _ (ne_of_gt hr_pos)] using this
      have hlast_t0 : t0 lastIdx = -r := by
        have := congrArg (· * r) hsp
        simpa [u0, div_mul_cancel₀ _ (ne_of_gt hr_pos)] using this
      simp only [γ, mul_zero, zero_smul, add_zero, sq, zero_sub, div_one, mul_neg, mul_one]
      congr 1
      rw [Finset.sum_eq_single lastIdx (fun j _ hj => by rw [hrest j hj, zero_smul])
        (fun h => (h (Finset.mem_univ _)).elim), hlast_t0]
    have hγ_cont : Continuous γ := by
      have hden : ∀ θ : ℝ, 1 + θ ^ 2 ≠ 0 := fun θ => by nlinarith [sq_nonneg θ]
      fun_prop (disch := exact hden)
    have hpre := B.isOpen.preimage hγ_cont
    rw [Metric.isOpen_iff] at hpre
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hpre 0 (by change γ 0 ∈ B.carrier; rwa [hγ0])
    have hδ_pos' : (0 : ℝ) < δ := hδ_pos
    set θ : ℝ := δ / 2 with hθ_def
    have hθ_pos : 0 < θ := by rw [hθ_def]; linarith
    have hθ_in : γ θ ∈ B.carrier := hδ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos, hθ_def]; linarith)
    let u1 : Fin L.dim → ℝ := fun j =>
      if j = ⟨0, by omega⟩ then (2 * θ) / (1 + θ ^ 2)
      else if j = lastIdx then (θ ^ 2 - 1) / (1 + θ ^ 2)
      else 0
    have h0ne : (⟨0, by omega⟩ : Fin L.dim) ≠ lastIdx := by
      intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
    have hden_ne : 1 + θ ^ 2 ≠ 0 := by nlinarith [sq_nonneg θ]
    have hu1_sq : ∑ j : Fin L.dim, (u1 j) ^ 2 = 1 := by
      have hsub : ({⟨0, by omega⟩, lastIdx} : Finset (Fin L.dim)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun j _ hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [u1, hj.1, hj.2])]
      rw [Finset.sum_pair h0ne]
      simp only [u1, ↓reduceIte, h0ne.symm]
      field_simp [hden_ne]; ring
    have hu1_ne : u1 lastIdx ≠ -1 := by
      simp only [u1, h0ne.symm, ↓reduceIte]
      intro hc
      have h1 : θ ^ 2 - 1 = -(1 + θ ^ 2) := by field_simp [hden_ne] at hc; linarith
      nlinarith
    obtain ⟨s0, hs0⟩ := stereoVec_surj hdim2 hu1_sq hu1_ne
    refine ⟨s0, ?_⟩
    have hΦs0 : Φ s0 = γ θ := by
      simp only [Φ, hs0, γ, add_assoc]
      congr 1
      have hsub : ({⟨0, by omega⟩, lastIdx} : Finset (Fin L.dim)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun j _ hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [u1, hj.1, hj.2])]
      rw [Finset.sum_pair h0ne]
      simp [u1, h0ne.symm]
    change Φ s0 ∈ B.carrier
    rwa [hΦs0]
  · obtain ⟨s0, hs0⟩ := stereoVec_surj hdim2 hu0_sq hsp
    refine ⟨s0, ?_⟩
    have hΦs0 : Φ s0 = L.base + ∑ j : Fin L.dim, t0 j • L.basis j := by
      simp only [Φ, hs0]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by
        simp [u0, mul_div_cancel₀ _ (ne_of_gt hr_pos)]
    change Φ s0 ∈ B.carrier
    rwa [hΦs0]

private lemma exists_generic_in_ball_sphere {n : ℕ} {F K : EuclidSubfield} (hFK : F ≤ K)
    (hK : (K : Set ℝ).Countable) (L : Locus n F) {B : RatBall n}
    {R0 : ℝ} (hR : L.radSq = some R0)
    (hBL : (B.carrier ∩ L.carrier).Nonempty) :
    ∃ p ∈ B.carrier ∩ L.carrier,
      ¬ VecIn K p ∧
      (∀ (a : Fin n → ℝ) (b : ℝ), VecIn K a → b ∈ K → dot a p = b →
        ∀ q ∈ L.carrier, dot a q = b) ∧
      (∀ (c : Fin n → ℝ) (R : ℝ), VecIn K c → R ∈ K → sqDist p c = R →
        ∀ q ∈ L.carrier, sqDist q c = R) := by
  rcases hBL with ⟨w0, hw0B, hw0L⟩
  obtain ⟨hR0F, hR0_pos, hdim2⟩ := L.radSq_spec R0 hR
  set r := Real.sqrt R0
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hR0_pos
  have hr_mem : r ∈ F := F.sqrt_mem hR0F (le_of_lt hR0_pos)
  have hr2 : r ^ 2 = R0 := Real.sq_sqrt (le_of_lt hR0_pos)
  let lastIdx : Fin L.dim := ⟨L.dim - 1, by omega⟩
  let Φ : (Fin (L.dim - 1) → ℝ) → Fin n → ℝ :=
    fun t => L.base + ∑ j : Fin L.dim, (r * stereoVec t j) • L.basis j
  have hΦ_mem : ∀ t, Φ t ∈ L.carrier := fun t => by
    simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
    refine ⟨⟨fun j => r * stereoVec t j, rfl⟩, ?_⟩
    rw [L.sqDist_base_combo]
    have h : ∑ j : Fin L.dim, (r * stereoVec t j) ^ 2 =
        r ^ 2 * ∑ j : Fin L.dim, (stereoVec t j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h, stereoVec_sum_sq hdim2 t, mul_one, hr2]
  have hΦ_cont : Continuous Φ := by
    have hsc : Continuous (stereoVec (d := L.dim)) := stereoVec_continuous
    unfold Φ; fun_prop
  obtain ⟨s0, hs0B⟩ := exists_stereo_in_ball L hR ⟨w0, hw0B, hw0L⟩
  have hpre_open : IsOpen (Φ ⁻¹' B.carrier) := B.isOpen.preimage hΦ_cont
  rw [Metric.isOpen_iff] at hpre_open
  obtain ⟨δ, hδ_pos, hball⟩ := hpre_open s0 hs0B
  obtain ⟨t, ht_box, ht_ind⟩ := exists_quad_indep_tuple K hK (by omega : 1 ≤ L.dim - 1)
    (fun i => s0 i - δ / 2) (fun i => s0 i + δ / 2) (fun i => by linarith)
  have ht_in : Φ t ∈ B.carrier := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    rw [Real.dist_eq, abs_lt]
    rcases ht_box i with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hhyp_K : ∀ (a : Fin n → ℝ) (b : ℝ), VecIn K a → b ∈ K → dot a (Φ t) = b →
      ∀ q ∈ L.carrier, dot a q = b := by
    intro a b haK hbK hap q hq
    set S := ∑ i : Fin (L.dim - 1), (t i) ^ 2
    have h1S_pos : 0 < 1 + S := by
      have : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hdot_expand : (1 + S) * dot a (Φ t) =
        (1 + S) * dot a L.base +
        r * ((∑ i : Fin (L.dim - 1), (2 * dot a (L.basis ⟨i.val, by omega⟩)) * t i) +
          dot a (L.basis lastIdx) * (1 - S)) := by
      have hdot1 : dot a (Φ t) = dot a L.base +
          ∑ j : Fin L.dim, (r * stereoVec t j) * dot a (L.basis j) := by
        simp only [Φ, dot_add_right, dot_sum_right]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [dot_smul_right]
      rw [hdot1, mul_add]
      congr 1
      have hsplit_j : ∑ j : Fin L.dim, (r * stereoVec t j) * dot a (L.basis j) =
          (∑ i : Fin (L.dim - 1),
            r * ((2 * t i) / (1 + S)) * dot a (L.basis ⟨i.val, by omega⟩)) +
          r * ((1 - S) / (1 + S)) * dot a (L.basis lastIdx) := by
        have hfin : ∀ (f : Fin L.dim → ℝ),
            ∑ j : Fin L.dim, f j =
              (∑ i : Fin (L.dim - 1), f ⟨i.val, by omega⟩) + f lastIdx := by
          intro f
          have hcard : L.dim = (L.dim - 1) + 1 := by omega
          let e : Fin ((L.dim - 1) + 1) ≃ Fin L.dim := finCongr hcard.symm
          rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
          rfl
        rw [hfin]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hi : i.val < L.dim - 1 := i.isLt
          simp [stereoVec, S, hi]
        · simp [stereoVec, S, lastIdx]
      rw [hsplit_j, mul_add, Finset.mul_sum]
      have hne : 1 + S ≠ 0 := ne_of_gt h1S_pos
      have hpart1 : ∑ i : Fin (L.dim - 1),
          (1 + S) * (r * (2 * t i / (1 + S)) * dot a (L.basis ⟨i.val, by omega⟩)) =
          r * ∑ i : Fin (L.dim - 1), (2 * dot a (L.basis ⟨i.val, by omega⟩)) * t i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hne]
      have hpart2 : (1 + S) * (r * ((1 - S) / (1 + S)) * dot a (L.basis lastIdx)) =
          r * (dot a (L.basis lastIdx) * (1 - S)) := by field_simp [hne]
      rw [hpart1, hpart2, ← mul_add]
    have h0 : (dot a L.base - r * dot a (L.basis lastIdx) - b) * S +
        (∑ i : Fin (L.dim - 1), (2 * r * dot a (L.basis ⟨i.val, by omega⟩)) * t i) +
        (dot a L.base + r * dot a (L.basis lastIdx) - b) = 0 := by
      have h1 : (1 + S) * dot a (Φ t) = (1 + S) * b := by rw [hap]
      have hsum2 : ∑ i : Fin (L.dim - 1), (2 * r * dot a (L.basis ⟨i.val, by omega⟩)) * t i =
          r * ∑ i : Fin (L.dim - 1), (2 * dot a (L.basis ⟨i.val, by omega⟩)) * t i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum2]
      linarith [hdot_expand, h1]
    have ha_base : dot a L.base ∈ K := haK.dot_mem (L.base_mem.mono hFK)
    have ha_last : dot a (L.basis lastIdx) ∈ K := haK.dot_mem ((L.basis_mem lastIdx).mono hFK)
    have hrK : r ∈ K := hFK hr_mem
    have ⟨hA, hBi, hC⟩ := ht_ind
      (dot a L.base - r * dot a (L.basis lastIdx) - b)
      (dot a L.base + r * dot a (L.basis lastIdx) - b)
      (fun i => 2 * r * dot a (L.basis ⟨i.val, by omega⟩))
      (K.sub_mem (K.sub_mem ha_base (K.mul_mem hrK ha_last)) hbK)
      (K.sub_mem (K.add_mem ha_base (K.mul_mem hrK ha_last)) hbK)
      (fun i => K.mul_mem (K.mul_mem (by simpa using K.ratCast_mem 2) hrK)
        (haK.dot_mem ((L.basis_mem _).mono hFK)))
      h0
    have hbase_eq : dot a L.base = b := by linarith
    have hlast_zero : dot a (L.basis lastIdx) = 0 := by
      have hmul : 2 * r * dot a (L.basis lastIdx) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (ne_of_gt hr_pos))
    have hall_zero : ∀ j : Fin L.dim, dot a (L.basis j) = 0 := fun j => by
      by_cases hj : j.val < L.dim - 1
      · have h := hBi ⟨j.val, hj⟩
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero (ne_of_gt hr_pos))
      · have hjeq : j = lastIdx := Fin.ext (by
          have hj1 : j.val < L.dim := j.isLt
          change j.val = L.dim - 1
          omega)
        rwa [hjeq]
    simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hq
    rcases hq with ⟨⟨w, rfl⟩, _⟩
    rw [dot_add_right, dot_sum_right]
    have hsum0 : ∑ j : Fin L.dim, dot a (w j • L.basis j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [dot_smul_right, hall_zero j, mul_zero]
    linarith
  refine ⟨Φ t, ⟨ht_in, hΦ_mem t⟩, ?_, hhyp_K, ?_⟩
  · intro hK_mem
    have hconst := hhyp_K (L.basis ⟨0, by omega⟩) (dot (L.basis ⟨0, by omega⟩) (Φ t))
      ((L.basis_mem _).mono hFK) (((L.basis_mem _).mono hFK).dot_mem hK_mem) rfl
    have hmem_pm : ∀ s : ℝ, s = r ∨ s = -r → L.base + s • L.basis ⟨0, by omega⟩ ∈ L.carrier := by
      intro s hs
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
      refine ⟨⟨fun j => if j = ⟨0, by omega⟩ then s else 0, by congr 1; simp⟩, ?_⟩
      rw [show L.base + s • L.basis ⟨0, by omega⟩ =
          L.base + ∑ j : Fin L.dim, (if j = ⟨0, by omega⟩ then s else 0) • L.basis j
          by congr 1; simp, L.sqDist_base_combo]
      rcases hs with rfl | rfl <;> simp [hr2]
    have hp1 := hconst _ (hmem_pm r (Or.inl rfl))
    have hm1 := hconst _ (hmem_pm (-r) (Or.inr rfl))
    have h00 : dot (L.basis ⟨0, by omega⟩) (L.basis ⟨0, by omega⟩) = 1 := by
      simpa using L.basis_orth ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [dot_add_right, dot_smul_right, h00, mul_one] at hp1 hm1
    linarith
  · intro c R' hcK hR'K hpc q hq
    have hdiff : ∀ p : Fin n → ℝ,
        sqDist p c - sqDist p L.base =
          dot ((2 : ℝ) • (L.base - c)) p + (dot c c - dot L.base L.base) := fun p => by
      unfold sqDist dot
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    have hpt_base : sqDist (Φ t) L.base = R0 := by
      have hm := hΦ_mem t
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hm
      exact hm.2
    have hq_base : sqDist q L.base = R0 := by
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hq
      exact hq.2
    have hlin_pt : dot ((2 : ℝ) • (L.base - c)) (Φ t) =
        (R' - R0) - (dot c c - dot L.base L.base) := by linarith [hdiff (Φ t)]
    have hlin_q := hhyp_K ((2 : ℝ) • (L.base - c)) ((R' - R0) - (dot c c - dot L.base L.base))
      (((L.base_mem.mono hFK).sub hcK).smul (by simpa using K.ratCast_mem 2))
      (K.sub_mem (K.sub_mem hR'K (hFK hR0F))
        (K.sub_mem (hcK.dot_mem hcK) ((L.base_mem.mono hFK).dot_mem (L.base_mem.mono hFK))))
      hlin_pt q hq
    have hdq := hdiff q
    linarith

/-- Every nonempty intersection `B ∩ L` contains a nonempty open box in the parametrization of `L`,
giving both density of `B ∩ L ∩ Fⁿ` and generic points over any countable `K ≥ F`. -/
lemma Locus.exists_generic_in_ball {n : ℕ} {F K : EuclidSubfield} (hFK : F ≤ K)
    (hK : (K : Set ℝ).Countable) (L : Locus n F) {B : RatBall n}
    (hBL : (B.carrier ∩ L.carrier).Nonempty) :
    ∃ p ∈ B.carrier ∩ L.carrier,
      ¬ VecIn K p ∧
      (∀ (a : Fin n → ℝ) (b : ℝ), VecIn K a → b ∈ K → dot a p = b →
        ∀ q ∈ L.carrier, dot a q = b) ∧
      (∀ (c : Fin n → ℝ) (R : ℝ), VecIn K c → R ∈ K → sqDist p c = R →
        ∀ q ∈ L.carrier, sqDist q c = R) := by
  rcases hBL with ⟨w0, hw0B, hw0L⟩
  cases hR : L.radSq with
  | none =>
    simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hw0L
    rcases hw0L with ⟨t0, rfl⟩
    let Φ : (Fin L.dim → ℝ) → Fin n → ℝ := fun t => L.base + ∑ i, t i • L.basis i
    have hΦ_cont : Continuous Φ := by
      unfold Φ; fun_prop
    have hpre_open : IsOpen (Φ ⁻¹' B.carrier) := B.isOpen.preimage hΦ_cont
    have ht0_pre : t0 ∈ Φ ⁻¹' B.carrier := hw0B
    rw [Metric.isOpen_iff] at hpre_open
    obtain ⟨δ, hδ_pos, hball⟩ := hpre_open t0 ht0_pre
    obtain ⟨t, ht_box, ht_ind⟩ := exists_quad_indep_tuple K hK L.dim_pos
      (fun i => t0 i - δ / 2) (fun i => t0 i + δ / 2) (fun i => by linarith)
    have ht_in : t ∈ Φ ⁻¹' B.carrier := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro i
      rw [Real.dist_eq, abs_lt]
      rcases ht_box i with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    refine ⟨Φ t, ⟨ht_in, by simp only [Locus.carrier, hR, Set.mem_ofPred_eq]; exact ⟨t, rfl⟩⟩,
      ?_, ?_, ?_⟩
    · -- `Φ t ∉ Kⁿ`: otherwise `dot (Φ t - L.base) (L.basis 0) = t 0 ∈ K`, contradicting `ht_ind`!
      intro hK_mem
      have h0 : (0 : ℝ) * (∑ i, (t i) ^ 2) +
          (∑ i : Fin L.dim, (if i = ⟨0, L.dim_pos⟩ then (1 : ℝ) else 0) * t i) +
          (-(t ⟨0, L.dim_pos⟩)) = 0 := by simp
      have ht0K : t ⟨0, L.dim_pos⟩ ∈ K := by
        have hd : dot (Φ t - L.base) (L.basis ⟨0, L.dim_pos⟩) = t ⟨0, L.dim_pos⟩ := by
          simp only [Φ, add_sub_cancel_left, dot_sum_left]
          calc ∑ i : Fin L.dim, dot (t i • L.basis i) (L.basis ⟨0, L.dim_pos⟩)
              = ∑ i : Fin L.dim, if i = ⟨0, L.dim_pos⟩ then t i else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [dot_smul_left, L.basis_orth i ⟨0, L.dim_pos⟩]; split_ifs <;> ring
            _ = t ⟨0, L.dim_pos⟩ := by simp
        rw [← hd]
        exact (hK_mem.sub (L.base_mem.mono hFK)).dot_mem ((L.basis_mem _).mono hFK)
      have ⟨_, hb, _⟩ := ht_ind 0 (-(t ⟨0, L.dim_pos⟩))
        (fun i => if i = ⟨0, L.dim_pos⟩ then 1 else 0)
        K.zero_mem (K.neg_mem ht0K)
        (fun i => by
          split_ifs
          · exact K.one_mem
          · exact K.zero_mem) h0
      have h10 := hb ⟨0, L.dim_pos⟩
      simp at h10
    · -- Hyperplane:
      intro a b haK hbK hap q hq
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hq
      rcases hq with ⟨s, rfl⟩
      have h0 : (0 : ℝ) * (∑ i, (t i) ^ 2) +
          (∑ i : Fin L.dim, dot a (L.basis i) * t i) + (dot a L.base - b) = 0 := by
        have : dot a (Φ t) = dot a L.base + ∑ i : Fin L.dim, dot a (L.basis i) * t i := by
          simp only [Φ, dot_add_right, dot_sum_right]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by rw [dot_smul_right]; ring
        linarith
      have ⟨_, hbi, hc0⟩ := ht_ind 0 (dot a L.base - b) (fun i => dot a (L.basis i))
        K.zero_mem (K.sub_mem (haK.dot_mem (L.base_mem.mono hFK)) hbK)
        (fun i => haK.dot_mem ((L.basis_mem i).mono hFK)) h0
      rw [dot_add_right, dot_sum_right]
      have hsum0 : ∑ i : Fin L.dim, dot a (s i • L.basis i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [dot_smul_right, hbi i, mul_zero]
      linarith
    · -- Sphere: impossible for flat locus (`a = 1 ≠ 0`)!
      intro c R hcK hRK hpc
      have hexp : sqDist (Φ t) c = (1 : ℝ) * (∑ i : Fin L.dim, (t i) ^ 2) +
          (∑ i : Fin L.dim, (2 * dot (L.base - c) (L.basis i)) * t i) + sqDist L.base c := by
        have hrew : Φ t - c = (L.base - c) + ∑ i, t i • L.basis i := by
          ext k; simp [Φ]; ring
        rw [sqDist_eq_dot_sub, hrew, dot_add_left, dot_add_right, dot_add_right,
          dot_comm (∑ i, t i • L.basis i) (L.base - c)]
        have hsq1 : dot (∑ i, t i • L.basis i) (∑ i, t i • L.basis i) =
            ∑ i : Fin L.dim, (t i) ^ 2 := by
          have := L.sqDist_base_combo t
          rwa [sqDist_eq_dot_sub, add_sub_cancel_left] at this
        have hlin1 : dot (L.base - c) (∑ i, t i • L.basis i) =
            ∑ i : Fin L.dim, dot (L.base - c) (L.basis i) * t i := by
          rw [dot_sum_right]
          refine Finset.sum_congr rfl fun i _ => by rw [dot_smul_right]; ring
        rw [hsq1, hlin1, ← sqDist_eq_dot_sub]
        have h2 : ∑ i : Fin L.dim, 2 * dot (L.base - c) (L.basis i) * t i =
            2 * ∑ i : Fin L.dim, dot (L.base - c) (L.basis i) * t i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2]; ring
      have h0 : (1 : ℝ) * (∑ i : Fin L.dim, (t i) ^ 2) +
          (∑ i : Fin L.dim, (2 * dot (L.base - c) (L.basis i)) * t i) + (sqDist L.base c - R) =
            0 := by
        linarith
      have ⟨h10, _, _⟩ := ht_ind 1 (sqDist L.base c - R)
        (fun i => 2 * dot (L.base - c) (L.basis i))
        K.one_mem (K.sub_mem ((L.base_mem.mono hFK).sqDist_mem hcK) hRK)
        (fun i => K.mul_mem (by simpa using K.ratCast_mem 2)
          (((L.base_mem.mono hFK).sub hcK).dot_mem ((L.basis_mem i).mono hFK))) h0
      exact (one_ne_zero h10).elim
  | some R0 => exact exists_generic_in_ball_sphere hFK hK L hR ⟨w0, hw0B, hw0L⟩

/-- Any quadratic equation `A * q^2 + B * q + C = 0` that fails at some `q0` has at most 2
  solutions. -/
private lemma finite_quad_solutions {A B C : ℝ} {q0 : ℚ}
    (hne : A * (q0 : ℝ) ^ 2 + B * (q0 : ℝ) + C ≠ 0) :
    Set.Finite {q : ℚ | A * (q : ℝ) ^ 2 + B * (q : ℝ) + C = 0} := by
  by_cases hA : A = 0
  · subst hA
    simp only [zero_mul, zero_add] at hne ⊢
    by_cases hB : B = 0
    · subst hB
      simp only [zero_mul, zero_add] at hne ⊢
      have hempty : {q : ℚ | C = 0} = ∅ := by ext q; simp [hne]
      rw [hempty]; exact Set.finite_empty
    · refine Set.Subsingleton.finite fun q1 hq1 q2 hq2 => ?_
      have h1 : B * ((q1 : ℝ) - (q2 : ℝ)) = 0 := by linarith [show B * (q1 : ℝ) + C = 0 from hq1,
        show B * (q2 : ℝ) + C = 0 from hq2]
      have h2 : (q1 : ℝ) = (q2 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hB)
      exact_mod_cast h2
  · have hsub : {q : ℚ | A * (q : ℝ) ^ 2 + B * (q : ℝ) + C = 0} ⊆
        {q : ℚ | 2 * A * (q : ℝ) + B = Real.sqrt (B ^ 2 - 4 * A * C) ∨
                 2 * A * (q : ℝ) + B = -Real.sqrt (B ^ 2 - 4 * A * C)} := by
      intro q hq
      have hq' : A * (q : ℝ) ^ 2 + B * (q : ℝ) + C = 0 := hq
      have hsq : (2 * A * (q : ℝ) + B) ^ 2 = B ^ 2 - 4 * A * C := by
        calc (2 * A * (q : ℝ) + B) ^ 2
            = 4 * A * (A * (q : ℝ) ^ 2 + B * (q : ℝ) + C) + (B ^ 2 - 4 * A * C) := by ring
          _ = B ^ 2 - 4 * A * C := by rw [hq']; ring
      have hnn : 0 ≤ B ^ 2 - 4 * A * C := by rw [← hsq]; exact sq_nonneg _
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq, Real.sq_sqrt hnn])
    refine Set.Finite.subset ?_ hsub
    rw [Set.ofPred_or]
    refine Set.Finite.union ?_ ?_
    · refine Set.Subsingleton.finite fun q1 hq1 q2 hq2 => ?_
      have h1 : 2 * A * ((q1 : ℝ) - (q2 : ℝ)) = 0 := by
        linarith [show 2 * A * (q1 : ℝ) + B = Real.sqrt (B ^ 2 - 4 * A * C) from hq1,
          show 2 * A * (q2 : ℝ) + B = Real.sqrt (B ^ 2 - 4 * A * C) from hq2]
      have h2 : (q1 : ℝ) = (q2 : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hA))
      exact_mod_cast h2
    · refine Set.Subsingleton.finite fun q1 hq1 q2 hq2 => ?_
      have h1 : 2 * A * ((q1 : ℝ) - (q2 : ℝ)) = 0 := by
        linarith [show 2 * A * (q1 : ℝ) + B = -Real.sqrt (B ^ 2 - 4 * A * C) from hq1,
          show 2 * A * (q2 : ℝ) + B = -Real.sqrt (B ^ 2 - 4 * A * C) from hq2]
      have h2 : (q1 : ℝ) = (q2 : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hA))
      exact_mod_cast h2

/-- Every nonempty open interval `(a, b)` in `ℝ` contains infinitely many rationals. -/
private lemma infinite_rat_in_Ioo {a b : ℝ} (hab : a < b) :
    {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S : Finset ℚ := hfin.toFinset
  by_cases hne : S.Nonempty
  · set m := S.min' hne
    have hm : a < (m : ℝ) := (hfin.mem_toFinset.mp (Finset.min'_mem S hne)).1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hm
    have hq_mem : q ∈ S := hfin.mem_toFinset.mpr
      ⟨hq1, lt_trans hq2 (hfin.mem_toFinset.mp (Finset.min'_mem S hne)).2⟩
    have hle : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast Finset.min'_le S q hq_mem
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
    exact hne ⟨q, hfin.mem_toFinset.mpr ⟨hq1, hq2⟩⟩

/-- Classical stereographic distance identity on `S^{d-1}`. -/
private lemma stereoVec_sqDist {d : ℕ} (hd : 2 ≤ d) (t t' : Fin (d - 1) → ℝ) :
    sqDist (stereoVec (d := d) t) (stereoVec (d := d) t') =
      4 * sqDist t t' / ((1 + ∑ i, (t i) ^ 2) * (1 + ∑ i, (t' i) ^ 2)) := by
  set s := ∑ i : Fin (d - 1), (t i) ^ 2
  set s' := ∑ i : Fin (d - 1), (t' i) ^ 2
  have hs_pos : 0 < 1 + s := by
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (t i)
    linarith
  have hs'_pos : 0 < 1 + s' := by
    have hs : 0 ≤ s' := Finset.sum_nonneg fun i _ => sq_nonneg (t' i)
    linarith
  have h1 : sqDist (stereoVec (d := d) t) (stereoVec (d := d) t') =
      2 - 2 * dot (stereoVec (d := d) t) (stereoVec (d := d) t') := by
    have ha := stereoVec_sum_sq hd t
    have hb := stereoVec_sum_sq hd t'
    unfold sqDist dot
    have hrew : ∑ j : Fin d, (stereoVec (d := d) t j - stereoVec (d := d) t' j) ^ 2 =
        (∑ j : Fin d, (stereoVec (d := d) t j) ^ 2) + (∑ j : Fin d, (stereoVec (d := d) t' j) ^ 2) -
        2 * ∑ j : Fin d, stereoVec (d := d) t j * stereoVec (d := d) t' j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, ha, hb]; ring
  rw [h1]
  have hdot : dot (stereoVec (d := d) t) (stereoVec (d := d) t') =
      (4 * dot t t' + (1 - s) * (1 - s')) / ((1 + s) * (1 + s')) := by
    unfold dot
    have hcard : d = (d - 1) + 1 := by omega
    let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr hcard.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    have hpart1 : ∑ i : Fin (d - 1), stereoVec t (e i.castSucc) * stereoVec t' (e i.castSucc) =
        (4 * ∑ i : Fin (d - 1), t i * t' i) / ((1 + s) * (1 + s')) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (e i.castSucc).val < d - 1 := by simp [e]
      simp only [stereoVec, hi, ↓reduceDIte]
      have hidx : (⟨(e i.castSucc).val, hi⟩ : Fin (d - 1)) = i := Fin.ext (by simp [e])
      rw [hidx]
      change (2 * t i) / (1 + s) * ((2 * t' i) / (1 + s')) = 4 * (t i * t' i) / ((1 + s) * (1 + s'))
      rw [div_mul_div_comm]; ring
    have hpart2 : stereoVec t (e (Fin.last (d - 1))) * stereoVec t' (e (Fin.last (d - 1))) =
        ((1 - s) * (1 - s')) / ((1 + s) * (1 + s')) := by
      have hnl : ¬ ((e (Fin.last (d - 1))).val < d - 1) := by simp [e]
      simp only [stereoVec, hnl, ↓reduceDIte]
      change (1 - s) / (1 + s) * ((1 - s') / (1 + s')) = (1 - s) * (1 - s') / ((1 + s) * (1 + s'))
      rw [div_mul_div_comm]
    rw [hpart1, hpart2, ← add_div]
  rw [hdot]
  have hsq : sqDist t t' = s + s' - 2 * dot t t' := by
    unfold sqDist dot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsq]
  have hne : (1 + s) * (1 + s') ≠ 0 := mul_ne_zero (ne_of_gt hs_pos) (ne_of_gt hs'_pos)
  field_simp [hne]
  ring

private lemma exists_non_isosceles_triple_sphere {n : ℕ} {F : EuclidSubfield}
    (L : Locus n F) {R0 : ℝ} (hR : L.radSq = some R0)
    {B : RatBall n} (hBL : (B.carrier ∩ L.carrier).Nonempty)
    (D : Finset (Fin n → ℝ)) :
    ∃ p1 p2 p3 : Fin n → ℝ,
      p1 ∈ B.carrier ∧ p2 ∈ B.carrier ∧ p3 ∈ B.carrier ∧
      p1 ∈ L.carrier ∧ p2 ∈ L.carrier ∧ p3 ∈ L.carrier ∧
      VecIn F p1 ∧ VecIn F p2 ∧ VecIn F p3 ∧
      p1 ∉ D ∧ p2 ∉ D ∧ p3 ∉ D ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      sqDist p1 p2 ≠ sqDist p1 p3 ∧ sqDist p1 p2 ≠ sqDist p2 p3 ∧ sqDist p1 p3 ≠ sqDist p2 p3 := by
  rcases hBL with ⟨w0, hw0B, hw0L⟩
  obtain ⟨hR0F, hR0_pos, hdim2⟩ := L.radSq_spec R0 hR
  set r := Real.sqrt R0
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hR0_pos
  have hr_mem : r ∈ F := F.sqrt_mem hR0F (le_of_lt hR0_pos)
  have hr2 : r ^ 2 = R0 := Real.sq_sqrt (le_of_lt hR0_pos)
  let Φ : (Fin (L.dim - 1) → ℝ) → Fin n → ℝ :=
    fun t => L.base + ∑ j : Fin L.dim, (r * stereoVec t j) • L.basis j
  have hΦ_mem : ∀ t, Φ t ∈ L.carrier := fun t => by
    simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
    refine ⟨⟨fun j => r * stereoVec t j, rfl⟩, ?_⟩
    rw [L.sqDist_base_combo]
    have h : ∑ j : Fin L.dim, (r * stereoVec t j) ^ 2 =
        r ^ 2 * ∑ j : Fin L.dim, (stereoVec t j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h, stereoVec_sum_sq hdim2 t, mul_one, hr2]
  have hΦ_cont : Continuous Φ := by
    have hsc : Continuous (stereoVec (d := L.dim)) := stereoVec_continuous
    unfold Φ; fun_prop
  obtain ⟨s0, hs0B⟩ := exists_stereo_in_ball L hR ⟨w0, hw0B, hw0L⟩
  have hpre := B.isOpen.preimage hΦ_cont
  rw [Metric.isOpen_iff] at hpre
  obtain ⟨δ, hδ_pos, hball⟩ := hpre s0 hs0B
  have hq_rat : ∀ i : Fin (L.dim - 1), ∃ q : ℚ, |(q : ℝ) - s0 i| < δ / 2 := fun i => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show s0 i - δ / 2 < s0 i + δ / 2 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let sRat : Fin (L.dim - 1) → ℚ := fun i => Classical.choose (hq_rat i)
  have hsRat : ∀ i, |(sRat i : ℝ) - s0 i| < δ / 2 := fun i => Classical.choose_spec (hq_rat i)
  let j0 : Fin (L.dim - 1) := ⟨0, by omega⟩
  let upd : ℚ → Fin (L.dim - 1) → ℝ := fun q i => if i = j0 then (q : ℝ) else (sRat i : ℝ)
  let ψ : ℚ → Fin n → ℝ := fun q => Φ (upd q)
  set c : ℝ := 1 + ∑ i ∈ Finset.univ.erase j0, ((sRat i : ℝ)) ^ 2
  have hc_pos : 0 < c := by
    have : 0 ≤ ∑ i ∈ Finset.univ.erase j0, ((sRat i : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hsum_upd : ∀ q : ℚ, 1 + ∑ i : Fin (L.dim - 1), (upd q i) ^ 2 = c + (q : ℝ) ^ 2 :=
    fun q => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
    have hrest : ∑ i ∈ Finset.univ.erase j0, (upd q i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j0, ((sRat i : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by simp [upd, Finset.ne_of_mem_erase hi]
    rw [hrest]
    simp only [upd, ↓reduceIte, c]
    ring
  have hsq_upd : ∀ q1 q2 : ℚ, sqDist (upd q1) (upd q2) = ((q1 : ℝ) - (q2 : ℝ)) ^ 2 :=
    fun q1 q2 => by
    unfold sqDist
    rw [Finset.sum_eq_single j0 (fun i _ hi => by simp [upd, hi]) (fun h => (h (Finset.mem_univ
      _)).elim)]
    simp [upd]
  have hψ_dist : ∀ q1 q2 : ℚ,
      sqDist (ψ q1) (ψ q2) =
        4 * R0 * ((q1 : ℝ) - (q2 : ℝ)) ^ 2 / ((c + (q1 : ℝ) ^ 2) * (c + (q2 : ℝ) ^ 2)) := by
    intro q1 q2
    have h1 : sqDist (ψ q1) (ψ q2) =
        R0 * sqDist (stereoVec (d := L.dim) (upd q1)) (stereoVec (d := L.dim) (upd q2)) := by
      have hsub : ψ q1 - ψ q2 =
          ∑ j : Fin L.dim, (r * (stereoVec (d := L.dim) (upd q1) j - stereoVec (d := L.dim)
            (upd q2) j)) • L.basis j := by
        simp only [ψ, Φ, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [← sub_smul, ← mul_sub]
      have h2 := L.sqDist_base_combo (fun j => r * (stereoVec (d := L.dim) (upd q1) j -
        stereoVec (d := L.dim) (upd q2) j))
      rw [sqDist_eq_dot_sub, add_sub_cancel_left] at h2
      rw [sqDist_eq_dot_sub, hsub, h2]
      unfold sqDist
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, hr2]
    rw [h1, stereoVec_sqDist hdim2, hsq_upd, hsum_upd, hsum_upd]
    ring
  have hψ_inj : Function.Injective ψ := fun q1 q2 hEq => by
    have h := hψ_dist q1 q2
    rw [hEq, sqDist_self] at h
    have hden_pos : 0 < (c + (q1 : ℝ) ^ 2) * (c + (q2 : ℝ) ^ 2) :=
      mul_pos (by nlinarith [sq_nonneg (q1 : ℝ)]) (by nlinarith [sq_nonneg (q2 : ℝ)])
    have hnum : 4 * R0 * ((q1 : ℝ) - (q2 : ℝ)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h.symm).resolve_right (ne_of_gt hden_pos)
    have hsq0 : ((q1 : ℝ) - (q2 : ℝ)) ^ 2 = 0 :=
      (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero four_ne_zero (ne_of_gt hR0_pos))
    exact_mod_cast (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hψ_F : ∀ q : ℚ, VecIn F (ψ q) := fun q => by
    refine L.base_mem.add (VecIn.sum Finset.univ fun j _ => (L.basis_mem j).smul ?_)
    refine F.mul_mem hr_mem ?_
    unfold stereoVec
    have hsum_F : ∑ i : Fin (L.dim - 1), (upd q i) ^ 2 ∈ F :=
      F.sum_mem Finset.univ fun i _ => by
        rw [sq]; simp only [upd]; split_ifs
        · exact F.mul_mem (F.ratCast_mem q) (F.ratCast_mem q)
        · exact F.mul_mem (F.ratCast_mem (sRat i)) (F.ratCast_mem (sRat i))
    split_ifs with hj
    · refine F.div_mem (F.mul_mem (by simpa using F.ratCast_mem 2) ?_) (F.add_mem F.one_mem
      hsum_F)
      simp only [upd]; split_ifs
      · exact F.ratCast_mem q
      · exact F.ratCast_mem (sRat ⟨j.val, hj⟩)
    · exact F.div_mem (F.sub_mem F.one_mem hsum_F) (F.add_mem F.one_mem hsum_F)
  have hB_of : ∀ q : ℚ, s0 j0 - δ / 2 < (q : ℝ) ∧ (q : ℝ) < s0 j0 + δ / 2 → ψ q ∈ B.carrier := by
    intro q hq
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    rw [Real.dist_eq]
    simp only [upd]
    split_ifs with hi
    · subst hi; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    · exact lt_trans (hsRat i) (by linarith)
  have hI_inf := infinite_rat_in_Ioo (show s0 j0 - δ / 2 < s0 j0 + δ / 2 by linarith)
  have hD_fin : {q : ℚ | ψ q ∈ D}.Finite := (D.finite_toSet).preimage hψ_inj.injOn
  obtain ⟨q1, hq1I, hq1D⟩ := (hI_inf.sdiff hD_fin).nonempty
  obtain ⟨q2, hq2I, hq2bad⟩ := (hI_inf.sdiff (hD_fin.union (Set.finite_singleton q1))).nonempty
  have hq2D : ψ q2 ∉ D := fun h => hq2bad (Or.inl h)
  have hq12 : q1 ≠ q2 := fun h => hq2bad (Or.inr h.symm)
  have hq12_real : (q1 : ℝ) ≠ (q2 : ℝ) := by exact_mod_cast hq12
  have hden_pos : ∀ q : ℚ, 0 < c + (q : ℝ) ^ 2 := fun q => by nlinarith [sq_nonneg (q : ℝ)]
  have hfin1 : {q3 : ℚ | sqDist (ψ q1) (ψ q2) = sqDist (ψ q1) (ψ q3)}.Finite := by
    set K := ((q1 : ℝ) - (q2 : ℝ)) ^ 2 / (c + (q2 : ℝ) ^ 2)
    have hK_pos : 0 < K := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hq12_real)) (hden_pos q2)
    have hsub : {q3 : ℚ | sqDist (ψ q1) (ψ q2) = sqDist (ψ q1) (ψ q3)} ⊆
        {q3 : ℚ | (1 - K) * (q3 : ℝ) ^ 2 + (-2 * (q1 : ℝ)) * (q3 : ℝ) + ((q1 : ℝ) ^ 2 - K * c) =
          0} := by
      intro q3 hEq0
      have hEq : sqDist (ψ q1) (ψ q2) = sqDist (ψ q1) (ψ q3) := hEq0
      rw [hψ_dist q1 q2, hψ_dist q1 q3] at hEq
      have hd1 : c + (q1 : ℝ) ^ 2 ≠ 0 := ne_of_gt (hden_pos q1)
      have hd2 : c + (q2 : ℝ) ^ 2 ≠ 0 := ne_of_gt (hden_pos q2)
      have hd3 : c + (q3 : ℝ) ^ 2 ≠ 0 := ne_of_gt (hden_pos q3)
      have hR0ne : R0 ≠ 0 := ne_of_gt hR0_pos
      field_simp [hd1, hd2, hd3, hR0ne] at hEq
      have hcross : ((q1 : ℝ) - (q3 : ℝ)) ^ 2 = K * (c + (q3 : ℝ) ^ 2) := by
        simp only [K]; field_simp [hd2]; linarith
      change (1 - K) * (q3 : ℝ) ^ 2 + (-2 * (q1 : ℝ)) * (q3 : ℝ) + ((q1 : ℝ) ^ 2 - K * c) = 0
      linarith
    refine Set.Finite.subset (finite_quad_solutions (q0 := q1) ?_) hsub
    have heval : (1 - K) * (q1 : ℝ) ^ 2 + (-2 * (q1 : ℝ)) * (q1 : ℝ) + ((q1 : ℝ) ^ 2 - K * c) =
        -K * (c + (q1 : ℝ) ^ 2) := by ring
    rw [heval]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hK_pos)) (ne_of_gt (hden_pos q1))
  have hfin2 : {q3 : ℚ | sqDist (ψ q1) (ψ q2) = sqDist (ψ q2) (ψ q3)}.Finite := by
    set K := ((q1 : ℝ) - (q2 : ℝ)) ^ 2 / (c + (q1 : ℝ) ^ 2)
    have hK_pos : 0 < K := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hq12_real)) (hden_pos q1)
    have hsub : {q3 : ℚ | sqDist (ψ q1) (ψ q2) = sqDist (ψ q2) (ψ q3)} ⊆
        {q3 : ℚ | (1 - K) * (q3 : ℝ) ^ 2 + (-2 * (q2 : ℝ)) * (q3 : ℝ) + ((q2 : ℝ) ^ 2 - K * c) =
          0} := by
      intro q3 hEq0
      have hEq : sqDist (ψ q1) (ψ q2) = sqDist (ψ q2) (ψ q3) := hEq0
      rw [hψ_dist q1 q2, hψ_dist q2 q3] at hEq
      have hd1 : c + (q1 : ℝ) ^ 2 ≠ 0 := ne_of_gt (hden_pos q1)
      have hd2 : c + (q2 : ℝ) ^ 2 ≠ 0 := ne_of_gt (hden_pos q2)
      have hd3 : c + (q3 : ℝ) ^ 2 ≠ 0 := ne_of_gt (hden_pos q3)
      have hR0ne : R0 ≠ 0 := ne_of_gt hR0_pos
      field_simp [hd1, hd2, hd3, hR0ne] at hEq
      have hcross : ((q2 : ℝ) - (q3 : ℝ)) ^ 2 = K * (c + (q3 : ℝ) ^ 2) := by
        simp only [K]; field_simp [hd1]; linarith
      change (1 - K) * (q3 : ℝ) ^ 2 + (-2 * (q2 : ℝ)) * (q3 : ℝ) + ((q2 : ℝ) ^ 2 - K * c) = 0
      linarith
    refine Set.Finite.subset (finite_quad_solutions (q0 := q2) ?_) hsub
    have heval : (1 - K) * (q2 : ℝ) ^ 2 + (-2 * (q2 : ℝ)) * (q2 : ℝ) + ((q2 : ℝ) ^ 2 - K * c) =
        -K * (c + (q2 : ℝ) ^ 2) := by ring
    rw [heval]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hK_pos)) (ne_of_gt (hden_pos q2))
  have hfin3 : {q3 : ℚ | sqDist (ψ q1) (ψ q3) = sqDist (ψ q2) (ψ q3)}.Finite := by
    set d1 := c + (q1 : ℝ) ^ 2
    set d2 := c + (q2 : ℝ) ^ 2
    have hsub : {q3 : ℚ | sqDist (ψ q1) (ψ q3) = sqDist (ψ q2) (ψ q3)} ⊆
        {q3 : ℚ | (d2 - d1) * (q3 : ℝ) ^ 2 + (2 * (d1 * (q2 : ℝ) - d2 * (q1 : ℝ))) * (q3 : ℝ) +
          (d2 * (q1 : ℝ) ^ 2 - d1 * (q2 : ℝ) ^ 2) = 0} := by
      intro q3 hEq0
      have hEq : sqDist (ψ q1) (ψ q3) = sqDist (ψ q2) (ψ q3) := hEq0
      rw [hψ_dist q1 q3, hψ_dist q2 q3] at hEq
      have hd1 : d1 ≠ 0 := ne_of_gt (hden_pos q1)
      have hd2 : d2 ≠ 0 := ne_of_gt (hden_pos q2)
      have hd3 : c + (q3 : ℝ) ^ 2 ≠ 0 := ne_of_gt (hden_pos q3)
      have hR0ne : R0 ≠ 0 := ne_of_gt hR0_pos
      field_simp [d1, d2, hd1, hd2, hd3, hR0ne] at hEq
      change (d2 - d1) * (q3 : ℝ) ^ 2 + (2 * (d1 * (q2 : ℝ) - d2 * (q1 : ℝ))) * (q3 : ℝ) +
        (d2 * (q1 : ℝ) ^ 2 - d1 * (q2 : ℝ) ^ 2) = 0
      linarith
    refine Set.Finite.subset (finite_quad_solutions (q0 := q1) ?_) hsub
    have heval : (d2 - d1) * (q1 : ℝ) ^ 2 + (2 * (d1 * (q2 : ℝ) - d2 * (q1 : ℝ))) * (q1 : ℝ) +
        (d2 * (q1 : ℝ) ^ 2 - d1 * (q2 : ℝ) ^ 2) = -d1 * ((q1 : ℝ) - (q2 : ℝ)) ^ 2 := by ring
    rw [heval]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (hden_pos q1)))
      (ne_of_gt (sq_pos_of_ne_zero (sub_ne_zero.mpr hq12_real)))
  let bad3 : Set ℚ := {q : ℚ | ψ q ∈ D} ∪ {q1, q2} ∪ hfin1.toFinset ∪ hfin2.toFinset ∪
    hfin3.toFinset
  have hbad3_fin : bad3.Finite :=
    ((((hD_fin.union (Set.toFinite _)).union (Finset.finite_toSet _)).union
      (Finset.finite_toSet _)).union (Finset.finite_toSet _))
  obtain ⟨q3, hq3I, hq3bad⟩ := (hI_inf.sdiff hbad3_fin).nonempty
  simp only [bad3, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or] at hq3bad
  rcases hq3bad with ⟨⟨⟨⟨hq3D, hq31, hq32⟩, hne1⟩, hne2⟩, hne3⟩
  refine ⟨ψ q1, ψ q2, ψ q3, hB_of q1 hq1I, hB_of q2 hq2I, hB_of q3 hq3I,
    hΦ_mem _, hΦ_mem _, hΦ_mem _, hψ_F q1, hψ_F q2, hψ_F q3,
    hq1D, hq2D, hq3D, fun h => hq12 (hψ_inj h), fun h => hq31 (hψ_inj h).symm,
    fun h => hq32 (hψ_inj h).symm, hne1, hne2, hne3⟩

/-- For any `F`-locus `L` and ball `B` with `B ∩ L ≠ ∅`, `(B ∩ L ∩ Fⁿ) \ D` contains a
non-isosceles triple `(p1, p2, p3)`. -/
lemma Locus.exists_non_isosceles_triple_in_F {n : ℕ} {F : EuclidSubfield}
    (L : Locus n F) {B : RatBall n} (hBL : (B.carrier ∩ L.carrier).Nonempty)
    (D : Finset (Fin n → ℝ)) :
    ∃ p1 p2 p3 : Fin n → ℝ,
      p1 ∈ B.carrier ∧ p2 ∈ B.carrier ∧ p3 ∈ B.carrier ∧
      p1 ∈ L.carrier ∧ p2 ∈ L.carrier ∧ p3 ∈ L.carrier ∧
      VecIn F p1 ∧ VecIn F p2 ∧ VecIn F p3 ∧
      p1 ∉ D ∧ p2 ∉ D ∧ p3 ∉ D ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      sqDist p1 p2 ≠ sqDist p1 p3 ∧ sqDist p1 p2 ≠ sqDist p2 p3 ∧ sqDist p1 p3 ≠ sqDist p2 p3 := by
  rcases hBL with ⟨w0, hw0B, hw0L⟩
  cases hR : L.radSq with
  | none =>
    simp only [Locus.carrier, hR, Set.mem_ofPred_eq] at hw0L
    rcases hw0L with ⟨t0, rfl⟩
    let Φ : (Fin L.dim → ℝ) → Fin n → ℝ := fun t => L.base + ∑ i, t i • L.basis i
    have hΦ_cont : Continuous Φ := by unfold Φ; fun_prop
    have hpre := B.isOpen.preimage hΦ_cont
    rw [Metric.isOpen_iff] at hpre
    obtain ⟨δ, hδ_pos, hball⟩ := hpre t0 hw0B
    have hq0 : ∀ i : Fin L.dim, ∃ q : ℚ, |(q : ℝ) - t0 i| < δ / 2 := fun i => by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show t0 i - δ / 2 < t0 i + δ / 2 by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    let s0 : Fin L.dim → ℚ := fun i => Classical.choose (hq0 i)
    have hs0 : ∀ i, |(s0 i : ℝ) - t0 i| < δ / 2 := fun i => Classical.choose_spec (hq0 i)
    let i0 : Fin L.dim := ⟨0, L.dim_pos⟩
    let p0 : Fin n → ℝ := Φ (fun i => (s0 i : ℝ))
    let v0 : Fin n → ℝ := L.basis i0
    have hv0_norm : dot v0 v0 = 1 := by simpa [v0] using L.basis_orth i0 i0
    have hp0B : p0 ∈ B.carrier := hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro i; rw [Real.dist_eq]; exact lt_trans (hs0 i) (by linarith))
    have hp0F : VecIn F p0 := L.base_mem.add (VecIn.sum Finset.univ fun i _ =>
      (L.basis_mem i).smul (F.ratCast_mem (s0 i)))
    let ψ : ℚ → Fin n → ℝ := fun q => p0 + (q : ℝ) • v0
    have hψ_dist : ∀ q1 q2 : ℚ, sqDist (ψ q1) (ψ q2) = ((q1 : ℝ) - (q2 : ℝ)) ^ 2 := fun q1 q2 => by
      rw [sqDist_eq_dot_sub]
      have hsub : ψ q1 - ψ q2 = ((q1 : ℝ) - (q2 : ℝ)) • v0 := by
        ext k; simp [ψ, sub_mul]
      rw [hsub, dot_smul_left, dot_smul_right, hv0_norm]; ring
    have hψ_inj : Function.Injective ψ := fun q1 q2 hEq => by
      have h := hψ_dist q1 q2
      rw [hEq, sqDist_self] at h
      have h0 : (q1 : ℝ) = (q2 : ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
      exact_mod_cast h0
    have hψ_L : ∀ q : ℚ, ψ q ∈ L.carrier ∧ VecIn F (ψ q) := fun q => by
      refine ⟨?_, hp0F.add ((L.basis_mem i0).smul (F.ratCast_mem q))⟩
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
      refine ⟨fun i => (s0 i : ℝ) + if i = i0 then (q : ℝ) else 0, ?_⟩
      simp only [ψ, p0, Φ, v0, add_assoc]
      congr 1
      ext k
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hψ_cont : Continuous (fun s : ℝ => p0 + s • v0) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre2 := B.isOpen.preimage hψ_cont
    rw [Metric.isOpen_iff] at hpre2
    obtain ⟨ε, hε_pos, hε_ball⟩ := hpre2 0 (by simpa using hp0B)
    have hI_inf := infinite_rat_in_Ioo (show -ε < ε by linarith)
    have hD_fin : {q : ℚ | ψ q ∈ D}.Finite := (D.finite_toSet).preimage hψ_inj.injOn
    obtain ⟨q1, hq1I, hq1D⟩ := (hI_inf.sdiff hD_fin).nonempty
    obtain ⟨q2, hq2I, hq2bad⟩ := (hI_inf.sdiff (hD_fin.union (Set.finite_singleton q1))).nonempty
    have hq2D : ψ q2 ∉ D := fun h => hq2bad (Or.inl h)
    have hq12 : q1 ≠ q2 := fun h => hq2bad (Or.inr h.symm)
    let bad3 : Set ℚ := {q : ℚ | ψ q ∈ D} ∪ {q1, q2, (q1 + q2) / 2, 2 * q1 - q2, 2 * q2 - q1}
    have hbad3_fin : bad3.Finite := hD_fin.union (Set.toFinite _)
    obtain ⟨q3, hq3I, hq3bad⟩ := (hI_inf.sdiff hbad3_fin).nonempty
    have hq3D : ψ q3 ∉ D := fun h => hq3bad (Or.inl h)
    have hq3_ne : q3 ≠ q1 ∧ q3 ≠ q2 ∧ q3 ≠ (q1 + q2) / 2 ∧ q3 ≠ 2 * q1 - q2 ∧ q3 ≠ 2 * q2 - q1 := by
      simp only [bad3, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq3bad
      exact ⟨hq3bad.2.1, hq3bad.2.2.1, hq3bad.2.2.2.1, hq3bad.2.2.2.2.1, hq3bad.2.2.2.2.2⟩
    have hB_of : ∀ q : ℚ, -ε < (q : ℝ) ∧ (q : ℝ) < ε → ψ q ∈ B.carrier := fun q hq =>
      hε_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hq)
    refine ⟨ψ q1, ψ q2, ψ q3, hB_of q1 hq1I, hB_of q2 hq2I, hB_of q3 hq3I,
      (hψ_L q1).1, (hψ_L q2).1, (hψ_L q3).1, (hψ_L q1).2, (hψ_L q2).2, (hψ_L q3).2,
      hq1D, hq2D, hq3D, fun h => hq12 (hψ_inj h), fun h => hq3_ne.1 (hψ_inj h).symm,
      fun h => hq3_ne.2.1 (hψ_inj h).symm, ?_, ?_, ?_⟩
    · rw [hψ_dist, hψ_dist]
      intro hEq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hEq with h | h
      · exact hq3_ne.2.1 (by exact_mod_cast (show (q3 : ℝ) = (q2 : ℝ) by linarith))
      · exact hq3_ne.2.2.2.1 (by
          have : (q3 : ℝ) = ((2 * q1 - q2 : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this)
    · rw [hψ_dist, hψ_dist]
      intro hEq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hEq with h | h
      · exact hq3_ne.2.2.2.2 (by
          have : (q3 : ℝ) = ((2 * q2 - q1 : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this)
      · exact hq3_ne.1 (by exact_mod_cast (show (q3 : ℝ) = (q1 : ℝ) by linarith))
    · rw [hψ_dist, hψ_dist]
      intro hEq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hEq with h | h
      · exact hq12 (by exact_mod_cast (show (q1 : ℝ) = (q2 : ℝ) by linarith))
      · exact hq3_ne.2.2.1 (by
          have : (q3 : ℝ) = (((q1 + q2) / 2 : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this)
  | some R0 => exact exists_non_isosceles_triple_sphere L hR ⟨w0, hw0B, hw0L⟩ D

end Erdos1127
