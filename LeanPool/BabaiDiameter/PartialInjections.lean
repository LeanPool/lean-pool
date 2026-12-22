/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.TupleWeights

/-! # Integrating a variable shared by at least two factors

Cauchy–Schwarz on two of the factors suffices. All remaining factors
are bounded pointwise by their respective counting norms.
-/

@[expose] public section

namespace BabaiDiameter

-- PolyArrowIntegrate
section


namespace PolyDiam.Arrow
open Finset Real Function
noncomputable section

variable {K V L : Type} [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- The filtered set `univ.filter (fun y => ∀ j, j ∉ A → y j = z j)` used by `Arrow`. -/
def box (A : Finset K) (z : K → V) : Finset (K → V) :=
  univ.filter (fun y => ∀ j, j ∉ A → y j = z j)

lemma box_mem {z y : K → V} {A : Finset K} :
    y ∈ box A z ↔ ∀ j, j ∉ A → y j = z j := by simp [box]

lemma box_empty (z : K → V) : box ∅ z = {z} := by
  ext y
  simp [box_mem, funext_iff]

lemma box_full (z : K → V) : box univ z = univ := by
  ext y
  simp [box_mem]

lemma box_update (A : Finset K) (z : K → V) (j : K) (hj : j ∈ A) (f : (K → V) → ℝ) :
    (∑ y ∈ box A z, f y) = ∑ y ∈ box (A.erase j) z, ∑ a, f (update y j a) := by
  let q (x : (K → V) × V) := f (update x.1 j x.2)
  rw [← sum_product _ _ q]
  refine sum_bij' (fun y _ => (update y j (z j), y j)) (fun x _ => update x.1 j x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_product.mpr ⟨box_mem.mpr ?_, mem_univ _⟩
    intro k hk
    by_cases h : k = j
    · subst k; simp
    exact (update_of_ne h _ _).trans
      (box_mem.mp hy k (fun he => hk (mem_erase.mpr ⟨h, he⟩)))
  · intro x hx
    refine box_mem.mpr ?_
    intro k hk
    have he : k ≠ j := fun h => hk (h.symm ▸ hj)
    exact (update_of_ne he _ _).trans
      (box_mem.mp (mem_product.mp hx).1 k (fun hm => hk (mem_erase.mp hm).2))
  · intro y _
    simp only [update_idem, update_eq_self]
  · rintro ⟨y, a⟩ h
    have ht := box_mem.mp (mem_product.mp h).1 j (notMem_erase _ _)
    change y j = z j at ht
    simp only [update_idem, update_self,← ht, update_eq_self]
  · intro y _
    simp only [q, update_idem, update_eq_self]

/-- The uniform condition `∀ y z, (∀ i ∈ A, y i = z i) → f y = f z`. -/
def reads (A : Finset K) (f : (K → V) → ℝ) : Prop :=
  ∀ y z, (∀ i ∈ A, y i = z i) → f y = f z

/-- The reduce at given by `if j ∈ A then √(∑ a, f (update y j a) ^ 2) else f y`. -/
def reduceAt (j : K) (A : Finset K) (f : (K → V) → ℝ) (y : K → V) : ℝ :=
  if j ∈ A then √(∑ a, f (update y j a) ^ 2) else f y

variable {A : Finset K} {f : (K → V) → ℝ}

omit [Fintype K] [DecidableEq V] in
lemma reads.reduce (hf : reads A f) (j : K) : reads (A.erase j) (reduceAt j A f) := by
  intro y z h
  unfold reduceAt
  by_cases hj : j ∈ A
  · rw [ite_eq_left hj, ite_eq_left hj]
    congr 1
    refine sum_congr rfl fun a _ => congrArg (fun x : ℝ => x ^ 2) (hf _ _ ?_)
    intro k hk
    by_cases he : k = j
    · subst k; simp
    simp only [update_of_ne he, h k (mem_erase.mpr ⟨he, hk⟩)]
  · rw [ite_eq_right hj, ite_eq_right hj]
    rw [erase_eq_of_notMem hj] at h
    exact hf y z h

omit [Fintype K] [DecidableEq V] in
lemma reduce_nn (hn : ∀ y, 0 ≤ f y) (j : K) (y : K → V) :
    0 ≤ reduceAt j A f y := by
  unfold reduceAt
  split
  · exact sqrt_nonneg _
  · exact hn _

omit [Fintype K] [DecidableEq V] in
lemma reads.major (hf : reads A f) (j : K) (y : K → V) (a : V) :
    f (update y j a) ≤ reduceAt j A f y := by
  unfold reduceAt
  split
  · exact le_sqrt_of_sq_le (single_le_sum (f:=fun b => f (update y j b) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a))
  · rename_i hj
    exact le_of_eq (hf _ _ (fun k hk => update_of_ne (by rintro rfl; exact hj hk) _ _))

lemma reduce_energy (z : K → V) (j : K) :
    (∑ y ∈ box (A.erase j) z, reduceAt j A f y ^ 2) =
      ∑ y ∈ box A z, f y ^ 2 := by
  by_cases hj : j ∈ A
  · rw [box_update A z j hj (fun y => f y ^ 2)]
    refine sum_congr rfl fun y _ => ?_
    exact (congrArg (fun x : ℝ => x ^ 2) (ite_eq_left hj : reduceAt j A f y = _)).trans
      (sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  · simp only [reduceAt, hj,↓reduceIte, erase_eq_of_notMem hj]

omit [Fintype K] [DecidableEq V] [DecidableEq L] in
lemma integrate (f : L → (K → V) → ℝ) (S : L → Finset K) (j : K)
    (a b : L) (hab : a ≠ b) (ha : j ∈ S a) (hb : j ∈ S b)
    (hf : ∀ i, reads (S i) (f i)) (hn : ∀ i y, 0 ≤ f i y) (y : K → V) :
    ∑ v, (∏ i, f i (update y j v)) ≤ ∏ i, reduceAt j (S i) (f i) y := by
  classical
  let T := (univ.erase a).erase b
  let g i := reduceAt j (S i) (f i) y
  let u i (v : V) := f i (update y j v)
  have hcs : (∑ v, u b v * u a v) ≤ g b * g a := by
    simp only [g, reduceAt, hb, ha,↓reduceIte]
    rw [← sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ (u b) (u a))
  have eq (F : L → ℝ) : (∏ i, F i) = (∏ i ∈ T, F i) * (F b * F a) := by
    rw [← mul_assoc, prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
      prod_erase_mul _ _ (mem_univ a)]
  rw [eq g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcs
    (prod_nonneg fun i _ => reduce_nn (hn i) _ _))
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [eq (fun i => u i v)]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun i _ => hn i _) (fun i _ => (hf i).major j y v))
    (mul_nonneg (hn b _) (hn a _))

end
end PolyDiam.Arrow

end

-- PolyArrowCover
section

/-! # The counting norm inequality for overlapping rows

Each coordinate of the assignment must be used in at least two
different rows. No assumptions about the other intersections are needed.
-/
namespace PolyDiam.Arrow
open Finset Real Function
noncomputable section

variable {K V L I : Type} [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

omit [DecidableEq L] in
theorem double_cover (z : K → V) (A : Finset K) (f : L → (K → V) → ℝ)
    (S : L → Finset K) (hs : ∀ i, S i ⊆ A)
    (hc : ∀ j ∈ A, ∃ a b, a ≠ b ∧ j ∈ S a ∧ j ∈ S b)
    (hf : ∀ i, reads (S i) (f i)) (hn : ∀ i y, 0 ≤ f i y)
    (he : ∀ i, (∑ y ∈ box (S i) z, f i y ^ 2) ≤ 1) :
    ∑ y ∈ box A z, (∏ i, f i y) ≤ 1 := by
  classical
  induction A using Finset.induction_on generalizing S f with
  | empty =>
    rw [box_empty, sum_singleton]
    refine prod_le_one₀ (fun i _ => hn i _) (fun i _ => ?_)
    have h := he i
    rw [subset_empty.mp (hs i), box_empty, sum_singleton] at h
    exact (le_sqrt_of_sq_le h).trans_eq sqrt_one
  | @insert j A hj ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := hc j (mem_insert_self _ _)
    let g i := reduceAt j (S i) (f i)
    let T i := (S i).erase j
    have hT (i) : T i ⊆ A := by
      intro k hk
      exact (mem_insert.mp (hs i (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    have hA (k) (hk : k ∈ A) : ∃ a b, a ≠ b ∧ k ∈ T a ∧ k ∈ T b := by
      have hne : k ≠ j := by rintro rfl; contradiction
      obtain ⟨a, b, hab, ha, hb⟩ := hc _ (mem_insert_of_mem hk)
      exact ⟨a, b, hab, mem_erase.mpr ⟨hne, ha⟩, mem_erase.mpr ⟨hne, hb⟩⟩
    rw [box_update _ z j (mem_insert_self j A), erase_insert hj]
    exact (sum_le_sum (fun y _ => integrate f S j a b hab ha hb hf hn y)).trans
      (ih g T hT hA (fun i => (hf i).reduce _)
        (fun i => reduce_nn (hn i) _) (fun i => (reduce_energy z _).trans_le (he i)))

lemma transfer_le {α β : Type} (A : Finset α) (B : Finset β)
    (p : α → β) (f : α → ℝ) (g : β → ℝ)
    (hp : ∀ x ∈ A, p x ∈ B) (hi : Set.InjOn p ↑A)
    (he : ∀ x ∈ A, f x = g (p x)) (hg : ∀ y, 0 ≤ g y) :
    ∑ x ∈ A, f x ≤ ∑ y ∈ B, g y := by
  classical
  have h : A.image p ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hp x hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hg y))
  rw [sum_image hi]
  exact (sum_congr rfl he).le

lemma row_norm (p : I → K) (u : (I → V) → ℝ) (z : K → V)
    (hu : (∑ x, u x ^ 2) ≤ 1) :
    (∑ y ∈ box (univ.image p) z, |u (y ∘ p)| ^ 2) ≤ 1 := by
  refine le_trans (transfer_le _ _ (fun y => y ∘ p) _ (fun x => u x ^ 2)
    (fun _ _ => mem_univ _) ?_ (fun _ _ => sq_abs _) (fun _ => sq_nonneg _)) hu
  intro y hy y' hy' he
  funext k
  by_cases h : k ∈ univ.image p
  · obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact congrFun he i
  exact (box_mem.mp hy k h).trans (box_mem.mp hy' k h).symm

/-- The product over `i` of `u (fun j => z (i, j))`. -/
def tensor (u : (I → V) → ℝ) (z : L × I → V) := ∏ i, u (fun j => z (i, j))

omit [DecidableEq L] in
theorem tensor_cover (z : K → V) (e : L × I → K) (u : (I → V) → ℝ)
    (hu : (∑ x, u x ^ 2) ≤ 1)
    (hc : ∀ j ∈ univ.image e, ∃ a b, a ≠ b ∧
      j ∈ univ.image (fun i => e (a, i)) ∧ j ∈ univ.image (fun i => e (b, i))) :
    ∑ y ∈ box (univ.image e) z, |tensor u (y ∘ e)| ≤ 1 := by
  classical
  let p (i : L) (j : I) := e (i, j)
  let f i (y : K → V) := |u (y ∘ p i)|
  let S i := univ.image (p i)
  have hs (i) : S i ⊆ univ.image e := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  have hf (i) : reads (S i) (f i) := by
    intro y y' h
    have he : y ∘ p i = y' ∘ p i := funext fun j => h _ (mem_image_of_mem _ (mem_univ j))
    unfold f
    rw [he]
  simp only [tensor, Finset.abs_prod]
  exact double_cover z _ f S hs hc hf (fun _ _ => abs_nonneg _) (fun i => row_norm (p i) u z hu)

end
end PolyDiam.Arrow

end

-- PolyArrowPatterns
section

/-! # Exact equality patterns and the singleton cancellation

When a position carries a private label, omit all restrictions at
that position and use the zero sum. Only the patterns in which
this position reuses an existing label remain.
-/
namespace PolyDiam.Arrow
open Finset Function
noncomputable section

variable {K V W : Type}

open scoped Classical in
/-- The uniform condition `∀ a b, x a = x b ↔ y a = y b`. -/
def Same (x : K → V) (y : K → W) := ∀ a b, x a = x b ↔ y a = y b

open scoped Classical in
lemma Same.symm {x : K → V} {y : K → W} (h : Same x y) : Same y x :=
  fun a b => (h a b).symm

open scoped Classical in
lemma Same.trans {T : Type} {x : K → V} {y : K → W} {z : K → T}
    (h : Same x y) (h' : Same y z) : Same x z :=
  fun a b => (h a b).trans (h' a b)

open scoped Classical in
/-- The uniform condition `∀ a, a ≠ j → e j ≠ e a`. -/
def Apart (e : K → K) (j : K) := ∀ a, a ≠ j → e j ≠ e a

open scoped Classical in
/-- The uniform condition `∀ a b, a ≠ j → b ≠ j → (z a = z b ↔ e a = e b)`. -/
def Free (z : K → V) (e : K → K) (j : K) :=
  ∀ a b, a ≠ j → b ≠ j → (z a = z b ↔ e a = e b)

variable [DecidableEq K] {z : K → V} {e : K → K} {j t : K}

open scoped Classical in
lemma Free.update_iff (a : V) : Free (update z j a) e j ↔ Free z e j := by
  unfold Free
  exact forall_congr' fun i => forall_congr' fun k =>
    forall_congr' fun hi => forall_congr' fun hk => by
      rw [update_of_ne hi, update_of_ne hk]

open scoped Classical in
lemma merged_free (h : Same z (update e j t)) : Free z e j := by
  intro i k hi hk
  simpa only [update_of_ne hi, update_of_ne hk] using h i k

omit [DecidableEq K] in
open scoped Classical in
lemma Free.exact_or_repeat (he : Apart e j) (h : Free z e j) (hn : ¬ Same z e) :
    ∃ i, i ≠ j ∧ z j = z i := by
  by_contra! hc
  apply hn
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b; simp
    simp only [hc _ hb, he _ hb]
  by_cases hb : b = j
  · subst b
    simp only [(hc _ ha).symm, (he _ ha).symm]
  exact h _ _ ha hb

open scoped Classical in
lemma Free.merged (h : Free z e j) {i : K} (hi : i ≠ j) (hz : z j = z i) :
    Same z (update e j (e i)) := by
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b; simp
    rw [update_self, update_of_ne hb, hz]
    exact h _ _ hi hb
  by_cases hb : b = j
  · subst b
    rw [update_self, update_of_ne ha, hz]
    exact h _ _ ha hi
  rw [update_of_ne ha, update_of_ne hb]
  exact h _ _ ha hb

variable [Fintype K]

open scoped Classical in
/-- The remaining given by `(univ.erase j).image e`. -/
def remaining (e : K → K) (j : K) : Finset K := (univ.erase j).image e

open scoped Classical in
lemma previous (ht : t ∈ remaining e j) : ∃ i, i ≠ j ∧ e i = t := by
  simpa [remaining] using ht

open scoped Classical in
lemma remaining_missing (he : Apart e j) : e j ∉ remaining e j := by
  intro h
  obtain ⟨i, hi, hi'⟩ := previous h
  exact he i hi hi'.symm

open scoped Classical in
lemma old_size (he : Apart e j) :
    (univ.image e).card = (remaining e j).card + 1 := by
  have hh : univ.image e = insert (e j) (remaining e j) := by
    rw [remaining,← image_insert, insert_erase (mem_univ _)]
  rw [hh, card_insert_of_notMem (remaining_missing he)]

open scoped Classical in
lemma new_image (ht : t ∈ remaining e j) :
    univ.image (update e j t) = remaining e j := by
  have hh : (univ.erase j).image (update e j t) = remaining e j :=
    image_congr fun i hi => update_of_ne (mem_erase.mp hi).1 _ _
  calc
    _ = (insert j (univ.erase j)).image (update e j t) := by rw [insert_erase (mem_univ _)]
    _ = _ := by rw [image_insert, hh, update_self, insert_eq_of_mem ht]

open scoped Classical in
lemma merged_only (ht : t ∈ remaining e j) (hz : Same z (update e j t)) (hz' : Same z e) :
    t = e j := by
  obtain ⟨i, hi, rfl⟩ := previous ht
  apply (hz' i j).mp
  apply (hz i j).mpr
  rw [update_of_ne hi, update_self]

open scoped Classical in
lemma merged_unique {t' : K} (ht : t ∈ remaining e j) (hz : Same z (update e j t))
    (hz' : Same z (update e j t')) : t = t' := by
  obtain ⟨i, hi, rfl⟩ := previous ht
  have h := (hz.symm.trans hz') i j
  rw [update_of_ne hi, update_self, update_of_ne hi, update_self] at h
  exact h.mp rfl

open scoped Classical in
lemma split_private (he : Apart e j) (z : K → V) (b : ℝ) :
    (if Free z e j then b else 0) =
      (if Same z e then b else 0) +
        ∑ t ∈ remaining e j, if Same z (update e j t) then b else 0 := by
  by_cases hz : Same z e
  · have hf : Free z e j := fun i k _ _ => hz i k
    rw [ite_eq_left hz, ite_eq_left hf, sum_eq_zero, add_zero]
    intro t ht
    exact ite_eq_right (fun h => remaining_missing he ((merged_only ht h hz) ▸ ht))
  rw [ite_eq_right hz, zero_add]
  by_cases hf : Free z e j
  · obtain ⟨i, hi, hi'⟩ := hf.exact_or_repeat he hz
    have ht : e i ∈ remaining e j := mem_image_of_mem _ (mem_erase.mpr ⟨hi, mem_univ _⟩)
    have hx := hf.merged hi hi'
    rw [ite_eq_left hf, sum_eq_single_of_mem _ ht, ite_eq_left hx]
    intro t ht' hne
    exact ite_eq_right (fun h => hne (merged_unique ht' h hx))
  rw [ite_eq_right hf, sum_eq_zero]
  intro t _
  exact ite_eq_right (fun h => hf (merged_free h))

variable [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The sum over `z` of `if Same z e then f z else 0`. -/
def piece (e : K → K) (f : (K → V) → ℝ) := ∑ z, if Same z e then f z else 0

omit [DecidableEq V] in
open scoped Classical in
lemma free_zero [Nonempty V] (j : K) (e : K → K) (f : (K → V) → ℝ)
    (hf : ∀ z, ∑ a, f (update z j a) = 0) :
    ∑ z, (if Free z e j then f z else 0) = 0 := by
  classical
  let y : K → V := fun _ => Classical.arbitrary V
  rw [← box_full y, box_update _ _ j (mem_univ _)]
  apply sum_eq_zero
  intro z _
  simp only [Free.update_iff]
  by_cases h : Free z e j
  · simp only [h,↓reduceIte, hf]
  simp only [h,↓reduceIte, sum_const_zero]

omit [DecidableEq V] in
open scoped Classical in
theorem piece_recurrence [Nonempty V] (he : Apart e j) (f : (K → V) → ℝ)
    (hf : ∀ z, ∑ a, f (update z j a) = 0) :
    piece e f = - ∑ t ∈ remaining e j, piece (update e j t) f := by
  classical
  have hz := free_zero j e f hf
  simp_rw [split_private he] at hz
  rw [sum_add_distrib, sum_comm (s:=univ) (t:=remaining e j)] at hz
  exact eq_neg_of_add_eq_zero_left hz

end
end PolyDiam.Arrow

end

-- PolyArrowTensor
section

/-! # Harmonic tensor sums on one equality pattern

Successively merge private positions until each label occurs in two
or more rows. Dropping distinctness at that point is harmless, by
the counting norm inequality.
-/
namespace PolyDiam.Arrow
open Finset Function HarmonicFill
noncomputable section

variable {K V L I : Type} [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq V] in
open scoped Classical in
lemma tensor_harmonic {u : (I → V) → ℝ} (hu : Harmonic u) :
    Harmonic (fun z : L × I → V => tensor u z) := by
  rintro ⟨a, j⟩ z
  have he (x : V) : tensor u (update z (a, j) x) =
      (∏ i ∈ univ.erase a, u (fun k => z (i, k))) * u (update (fun k => z (a, k)) j x) := by
    unfold tensor
    rw [← prod_erase_mul _ _ (mem_univ a)]
    congr 1
    · refine prod_congr rfl fun i hi => congrArg u (funext fun k => ?_)
      exact update_of_ne (fun h => (mem_erase.mp hi).1 (congrArg Prod.fst h)) _ _
    · refine congrArg u (funext fun k => ?_)
      by_cases hk : k = j
      · subst k; simp
      simp [hk]
  simp_rw [he]
  rw [← mul_sum, hu j, mul_zero]

open scoped Classical in
lemma extend_pattern [Nonempty K] (e : K → K) (z y : K → V) (hz : Same z e) :
    ∃ b ∈ box (univ.image e) y, b ∘ e = z := by
  let b (i : K) := if i ∈ univ.image e then z (invFun e i) else y i
  refine ⟨b, box_mem.mpr (fun j hj => ite_eq_right hj),?_⟩
  funext j
  change b (e j) = z j
  rw [show b (e j) = z (invFun e (e j)) from ite_eq_left (mem_image_of_mem e (mem_univ j))]
  exact (hz _ _).mpr (invFun_eq ⟨j, rfl⟩)

open scoped Classical in
lemma abs_piece [Nonempty K] (e : K → K) (f : (K → V) → ℝ) (y : K → V) :
    |piece e f| ≤ ∑ b ∈ box (univ.image e) y, |f (b ∘ e)| := by
  let A := univ.filter (fun z : K → V => Same z e)
  have h (z : K → V) : ∃ b, z ∈ A → b ∈ box (univ.image e) y ∧ b ∘ e = z := by
    by_cases hz : z ∈ A
    · obtain ⟨b, hb, hb'⟩ := extend_pattern e z y (mem_filter.mp hz).2
      exact ⟨b, fun _ => ⟨hb, hb'⟩⟩
    exact ⟨y, fun he => (hz he).elim⟩
  choose b hb using h
  rw [piece,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans
    (transfer_le A _ b _ _ (fun z hz => (hb z hz).1) ?_ ?_ (fun _ => abs_nonneg _))
  · intro z hz z' hz' he
    exact (hb z hz).2.symm.trans ((congrArg (fun x => x ∘ e) he).trans (hb z' hz').2)
  · intro z hz
    rw [(hb z hz).2]

omit [Fintype L] [DecidableEq V] [Fintype V] [DecidableEq L] [Fintype I] [DecidableEq I] in
open scoped Classical in
lemma repeated_row {e : L × I → L × I} (a : L)
    (ha : ¬ Injective (fun i => e (a, i))) {u : (I → V) → ℝ}
    (hu : ∀ x, ¬ Injective x → u x = 0) (z : L × I → V) :
    u (fun i => (z ∘ e) (a, i)) = 0 := by
  apply hu
  exact fun h => ha fun _ _ hij => h (congrArg z hij)

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
lemma covered_labels {e : L × I → L × I} (he : ∀ j, ¬ Apart e j)
    (hi : ∀ a, Injective (fun i => e (a, i))) :
    ∀ j ∈ univ.image e, ∃ a b, a ≠ b ∧
      j ∈ univ.image (fun i => e (a, i)) ∧ j ∈ univ.image (fun i => e (b, i)) := by
  intro j hj
  obtain ⟨⟨a, i⟩, _, rfl⟩ := mem_image.mp hj
  have h := he (a, i)
  unfold Apart at h
  push Not at h
  obtain ⟨⟨b, k⟩, hne, hk⟩ := h
  refine ⟨a, b,?_, mem_image_of_mem _ (mem_univ i), mem_image.mpr ⟨k, mem_univ _, hk.symm⟩⟩
  rintro rfl
  exact hne (congrArg (Prod.mk a) (hi a hk).symm)

omit [DecidableEq V] in
open scoped Classical in
theorem dense_pattern [Nonempty V] [Nonempty L] [Nonempty I]
    {e : L × I → L × I} (he : ∀ j, ¬ Apart e j)
    {u : (I → V) → ℝ} (hu : ∀ x, ¬ Injective x → u x = 0)
    (ht : (∑ x, u x ^ 2) ≤ 1) :
    |piece e (tensor u)| ≤ 1 := by
  classical
  let y : L × I → V := fun _ => Classical.arbitrary V
  refine (abs_piece e _ y).trans ?_
  by_cases hi : ∀ a, Injective (fun i => e (a, i))
  · exact tensor_cover y e u ht (covered_labels he hi)
  push Not at hi
  obtain ⟨a, ha⟩ := hi
  refine le_trans (le_of_eq (sum_eq_zero ?_)) zero_le_one
  intro z _
  rw [tensor, prod_eq_zero (mem_univ a) (repeated_row a ha hu z), abs_zero]

omit [DecidableEq V] in
open scoped Classical in
theorem pattern_bound [Nonempty V] [Nonempty L] [Nonempty I]
    {u : (I → V) → ℝ} (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1) (e : L × I → L × I) :
    |piece e (tensor u)| ≤ (Fintype.card (L × I) : ℝ) ^ (univ.image e).card := by
  classical
  let D := (Fintype.card (L × I) : ℝ)
  have hd : 1 ≤ D := by unfold D; exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card (L × I))
  have main (m : ℕ) : ∀ e : L × I →L × I, (univ.image e).card = m →
      |piece e (tensor u)| ≤ D ^ m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro e he
      by_cases hy : ∀ j, ¬ Apart e j
      · exact (dense_pattern hy hu ht).trans (one_le_pow₀ hd)
      push Not at hy
      obtain ⟨j, hj⟩ := hy
      have hm := he.symm.trans (old_size hj)
      have h₁ : (remaining e j).card < m := by omega
      rw [piece_recurrence hj (tensor u) (tensor_harmonic hz j), abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans
        (sum_le_sum (fun t ht => ih _ h₁ _ (congrArg card (new_image ht)))) ?_)
      rw [sum_const, nsmul_eq_mul, hm, pow_succ']
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  exact main _ e rfl

end
end PolyDiam.Arrow

end

-- PolyArrowKernel
section

/-! # Invariant coefficients of the harmonic tensor

The orbit of a list is determined by its equality pattern. Give each
pattern a canonical map from positions to positions. The number of
maps is already a sufficient upper bound.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv HarmonicFill
noncomputable section
variable {K V L I : Type} [Nonempty K]

open scoped Classical in
/-- The key given by `Classical.epsilon fun j => z j = z i`. -/
def key (z : K → V) (i : K) := Classical.epsilon fun j => z j = z i

open scoped Classical in
lemma key_image (z : K → V) (i : K) : z (key z i) = z i :=
  Classical.epsilon_spec (p:=fun j => z j = z i) ⟨i, rfl⟩

open scoped Classical in
lemma key_same (z : K → V) : Same z (key z) := by
  intro a b
  constructor
  · intro h; unfold key; rw [h]
  · intro h; exact (key_image z a).symm.trans ((congrArg z h).trans (key_image z b))

open scoped Classical in
lemma same_key {z t : K → V} (h : Same z t) : key z = key t := by
  funext i
  unfold key
  exact congrArg Classical.epsilon (funext fun j => propext (h j i))

variable [Fintype V] [DecidableEq V]
omit [DecidableEq V] [Fintype V] in
open scoped Classical in
theorem Same.perm [Finite V] {z t : K → V} (h : Same z t) :
    ∃ g : Perm V, ∀ i, g (z i) = t i := by
  let := Fintype.ofFinite V
  let S := Set.range z
  let p : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let q : S ↪ V := ⟨fun x => t (invFun z x.val), by
    intro a b he
    apply Subtype.ext
    exact (invFun_eq a.property).symm.trans
      (((h _ _).mpr he).trans (invFun_eq b.property))⟩
  obtain ⟨g, hg⟩ := ExtendTuples.extend p q
  refine ⟨g, fun i => (hg ⟨z i, ⟨i, rfl⟩⟩).trans ?_⟩
  exact (h _ _).mp (invFun_eq ⟨i, rfl⟩)

variable [Fintype K] [DecidableEq K]

open scoped Classical in
/-- The sum over `z` of `if key z = e then g z else 0`. -/
def orbitSum (e : K → K) (g : (K → V) → ℝ) :=
  ∑ z, if key z = e then g z else 0

omit [DecidableEq V] in
open scoped Classical in
lemma stratify (g : (K → V) → ℝ) :
    ∑ z, g z = ∑ e, orbitSum e g := by
  unfold orbitSum
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ,↓reduceIte]

omit [DecidableEq V] in
open scoped Classical in
lemma orbit_value (f g : (K → V) → ℝ) (t : K → V)
    (hg : ∀ z t, Same z t → g z = g t) :
    orbitSum (key t) (fun z => f z * g z) = piece (key t) f * g t := by
  rw [orbitSum, piece, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : key z = key t
  · have hz := (show Same z (key t) from h ▸ key_same z)
    rw [ite_eq_left h, ite_eq_left hz, hg z t (hz.trans (key_same t).symm)]
  have hh : ¬ Same z (key t) := fun he => h (same_key (he.trans (key_same t).symm))
  rw [ite_eq_right h, ite_eq_right hh, zero_mul]

omit [DecidableEq V] in
open scoped Classical in
lemma invariant_sum {B F : ℝ} (hb : 0 ≤ B) (hf : 0 ≤ F)
    (f g : (K → V) → ℝ)
    (h₁ : ∀ e, |piece e f| ≤ F) (hg : ∀ z t, Same z t → g z = g t)
    (h₂ : ∀ z, |g z| ≤ B) :
    |∑ z, f z * g z| ≤ (Fintype.card K : ℝ) ^ Fintype.card K * (F * B) := by
  rw [stratify]
  have h (e : K → K) : |orbitSum e (fun z => f z * g z)| ≤ F * B := by
    by_cases hx : ∃ z : K → V, key z = e
    · obtain ⟨z, rfl⟩ := hx
      rw [orbit_value f g z hg, abs_mul]
      exact mul_le_mul (h₁ _) (h₂ z) (abs_nonneg _) hf
    push Not at hx
    simp only [orbitSum, hx,↓reduceIte, sum_const_zero, abs_zero]
    exact mul_nonneg hf hb
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => h e).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]

variable [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

omit [DecidableEq V] in
open scoped Classical in
theorem tensor_estimate [Nonempty V] [Nonempty L] [Nonempty I]
    {B : ℝ} (hb : 0 ≤ B) {u : (I → V) → ℝ}
    (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (g : (L × I → V) → ℝ)
    (hg : ∀ z t, Same z t → g z = g t) (hB : ∀ z, |g z| ≤ B) :
    |∑ z, tensor u z * g z| ≤
      (Fintype.card (L × I) : ℝ) ^ (2 * Fintype.card (L × I)) * B := by
  classical
  have h₀ : (1 : ℝ) ≤ Fintype.card (L × I) := by
    exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card (L × I))
  rw [two_mul, pow_add, mul_assoc]
  exact invariant_sum hb (by positivity) _ _ (fun e => (pattern_bound hu hz ht e).trans
    (pow_le_pow_right₀ h₀ (card_le_univ _))) hg hB

end
end PolyDiam.Arrow

end

-- PolyArrowEdges
section

/-! # Collections of disjoint arrows

A partial injection is a relation with at most one successor and
one predecessor per label. Given two injective lists, we can always
extract a third of their arrows with no shared endpoint.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
noncomputable section
variable {V I : Type}

open scoped Classical in
/-- The partial data used by `Arrow`, carrying `next`, `prev`. -/
structure Partial (w : V → V → Prop) : Prop where
  next : ∀ {x y z}, w x y → w x z → y = z
  prev : ∀ {x y z}, w x z → w y z → x = y

open scoped Classical in
/-- The uniform condition `∀ i, w (p (x i)) (p (y i))`. -/
def Meets (w : V → V → Prop) (x y : I → V) (p : Perm V) :=
  ∀ i, w (p (x i)) (p (y i))

open scoped Classical in
/-- The event given by `if P then 1 else 0`. -/
def event (P : Prop) : ℝ := if P then 1 else 0

open scoped Classical in
lemma event_yes {P : Prop} (h : P) : event P = 1 := ite_eq_left h
open scoped Classical in
lemma event_no {P : Prop} (h : ¬ P) : event P = 0 := ite_eq_right h
open scoped Classical in
lemma event_nn (P : Prop) : 0 ≤ event P := by unfold event; split <;> norm_num
open scoped Classical in
lemma event_one (P : Prop) : event P ≤ 1 := by unfold event; split <;> norm_num
open scoped Classical in
lemma event_mono {P Q : Prop} (h : P → Q) : event P ≤ event Q := by
  by_cases hp : P
  · rw [event_yes hp, event_yes (h hp)]
  rw [event_no hp]; exact event_nn _

open scoped Classical in
lemma event_count {T : Type} (S : Finset T) (P : T → Prop) [DecidablePred P] :
    (∑ i ∈ S, event (P i)) = (S.filter P).card := by
  calc
    _ = ∑ i ∈ S, if P i then (1 : ℝ) else 0 :=
      sum_congr rfl fun _ _ => by unfold event; split <;> simp_all
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

open scoped Classical in
/-- The uniform condition `∀ a ∈ D, ∀ b ∈ D, a ≠ b → x a ≠ y b`. -/
def Separated (x y : I → V) (D : Finset I) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → x a ≠ y b

open scoped Classical in
lemma Separated.mono {x y : I → V} {D T : Finset I} (h : Separated x y D)
    (hs : T ⊆ D) : Separated x y T :=
  fun a ha b hb hab => h a (hs ha) b (hs hb) hab

variable [DecidableEq I] [DecidableEq V] {x y : I → V}

omit [DecidableEq I] in
open scoped Classical in
lemma fibre_at_most_one (hx : Injective x) (D : Finset I) (v : V) :
    (D.filter fun a => x a = v).card ≤ 1 := by
  refine card_le_one.mpr ?_
  exact fun _ hi _ hj => hx ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

omit [DecidableEq I] [DecidableEq V] in
open scoped Classical in
theorem extract_edges (hx : Injective x) (hy : Injective y) (D : Finset I) :
    ∃ T ⊆ D, Separated x y T ∧ D.card ≤ 3 * T.card := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases he : D.Nonempty
    · obtain ⟨a, ha⟩ := he
      let T := D.filter fun b => b ≠ a ∧ x b ≠ y a ∧ y b ≠ x a
      have hn : a ∉ T := by simp [T]
      have ht : T ⊆ D := filter_subset _ _
      obtain ⟨U, hu, hs, hc⟩ := ih _ ((ssubset_iff_of_subset ht).mpr ⟨a, ha, hn⟩)
      refine ⟨insert a U, insert_subset ha (hu.trans ht),?_,?_⟩
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl|hi'
        · rcases mem_insert.mp hj with rfl|hj'
          · exact (hij rfl).elim
          exact ((mem_filter.mp (hu hj')).2.2.2).symm
        rcases mem_insert.mp hj with rfl|hj'
        · exact (mem_filter.mp (hu hi')).2.2.1
        exact hs _ hi' _ hj' hij
      · let F := D.filter fun b => x b = y a
        let G := D.filter fun b => y b = x a
        have hF : F.card ≤ 1 := fibre_at_most_one hx _ _
        have hG : G.card ≤ 1 := fibre_at_most_one hy _ _
        have hsub : D ⊆ T ∪ (F ∪ G) ∪ {a} := by
          intro b hb
          by_cases h : b = a
          · exact mem_union_right _ (mem_singleton.mpr h)
          refine mem_union_left _ ?_
          by_cases h₁ : x b = y a
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hb, h₁⟩))
          by_cases h₂ : y b = x a
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hb, h₂⟩))
          exact mem_union_left _ (mem_filter.mpr ⟨hb, h, h₁, h₂⟩)
        have hh := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_singleton] at hh
        have h₁ := card_union_le T (F ∪ G)
        have h₂ := card_union_le F G
        rw [card_insert_of_notMem (fun h => hn (hu h))]
        omega
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅, Subset.rfl, by simp [Separated], by simp⟩

variable [Fintype V]

open scoped Classical in
/-- The filtered set `univ.filter fun v => w v v` used by `Arrow`. -/
def fixedSet (w : V → V → Prop) := univ.filter fun v => w v v
open scoped Classical in
/-- The remote given by `(D.image x ∪ D.image y)ᶜ`. -/
def remote (x y : I → V) (D : Finset I) := (D.image x ∪ D.image y)ᶜ
open scoped Classical in
/-- The uniform condition `∀ i ∈ D, w (p (x i)) (p (y i))`. -/
def Holds (w : V → V → Prop) (x y : I → V) (D : Finset I) (p : Perm V) :=
  ∀ i ∈ D, w (p (x i)) (p (y i))

omit [DecidableEq I] in
open scoped Classical in
lemma remote_card (x y : I → V) (D : Finset I) :
    Fintype.card V ≤ (remote x y D).card + 2 * D.card := by
  have h := (card_union_le (D.image x) (D.image y)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [remote, card_compl]
  omega

omit [DecidableEq I] in
open scoped Classical in
lemma remote_away {D : Finset I} {v : V} (hv : v ∈ remote x y D) {i : I} (hi : i ∈ D) :
    x i ≠ v ∧ y i ≠ v := by
  have hh := mem_compl.mp hv
  exact ⟨fun h => hh (mem_union_left _ (mem_image.mpr ⟨i, hi, h⟩)),
    fun h => hh (mem_union_right _ (mem_image.mpr ⟨i, hi, h⟩))⟩

end
end PolyDiam.Arrow

end

-- PolyArrowSwitch
section

/-! # Counting arrows by transposing one endpoint

Swap the selected target with a point outside all the arrows. For
a nonloop there is at most one choice that works, and for a loop
there are at most as many choices as fixed labels. This replaces
a conditional sampling argument.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The average given by `(Prob.unif V).E f`. -/
def avg (f : Perm V → ℝ) := (Prob.unif V).E f

open scoped Classical in
lemma avg_mono {f g : Perm V → ℝ} (h : ∀ p, f p ≤ g p) : avg f ≤ avg g :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) ((Prob.unif V).nonneg p)

open scoped Classical in
lemma avg_const (a : ℝ) : avg (V:=V) (fun _ => a) = a := (Prob.unif V).E_const a

open scoped Classical in
lemma avg_nn {f : Perm V → ℝ} (h : ∀ p, 0 ≤ f p) : 0 ≤ avg f :=
  (avg_const _).symm.le.trans (avg_mono h)

open scoped Classical in
lemma avg_add (f g : Perm V → ℝ) :
    avg (fun p => f p + g p) = avg f + avg g := by
  simp only [avg, Prob.E, mul_add, sum_add_distrib]

open scoped Classical in
lemma avg_mul (a : ℝ) (f : Perm V → ℝ) :
    avg (fun p => a * f p) = a * avg f := (Prob.unif V).E_mul a f

open scoped Classical in
lemma avg_sum (s : Finset I) (f : I → Perm V → ℝ) :
    avg (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, Prob.E, mul_sum]
  rw [sum_comm]

open scoped Classical in
lemma avg_right (g : Perm V) (f : Perm V → ℝ) :
    avg (fun p => f (p * g)) = avg f :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

open scoped Classical in
lemma avg_switch (s : Finset V) (a : V) (f : Perm V → ℝ) :
    avg (fun p => ∑ t ∈ s, f (p * swap a t)) = (s.card : ℝ) * avg f := by
  rw [avg_sum s (fun t p => f (p * swap a t))]
  simp only [avg_right, sum_const, nsmul_eq_mul]

variable {w : V → V → Prop} {x y : I → V} {D : Finset I} {i : I}
    {p : Perm V} {C : ℕ} [DecidableEq I]

open scoped Classical in
lemma holds_erase (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) {t : V} (ht : t ∈ remote x y D)
    (h : Holds w x y D (p * swap (y i) t)) : Holds w x y (D.erase i) p := by
  intro j hj
  obtain ⟨hne, hj'⟩ := mem_erase.mp hj
  obtain ⟨ha, hb⟩ := remote_away ht hj'
  have he := h j hj'
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne (hs j hj' i hi hne) ha,
    swap_apply_of_ne_of_ne (hy.ne hne) hb] at he
  exact he

omit [DecidableEq I] in
open scoped Classical in
lemma count_switch (hw : Partial w) (hi : i ∈ D)
    (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) (p : Perm V) :
    ((remote x y D).filter (fun t => Holds w x y D (p * swap (y i) t))).card ≤ C := by
  split at hc
  · rename_i he
    refine le_trans (card_le_card_of_injOn p ?_ p.injective.injOn) hc
    intro t ht
    have ha := (mem_filter.mp ht).2 i hi
    rw [he, Perm.mul_apply, swap_apply_left] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha⟩
  · rename_i he
    have h₁ (t : V) (ht : t ∈ remote x y D)
        (hh : Holds w x y D (p * swap (y i) t)) : w (p (x i)) (p t) := by
      have ha := hh i hi
      rw [Perm.mul_apply, Perm.mul_apply,
        swap_apply_of_ne_of_ne he (remote_away ht hi).1, swap_apply_left] at ha
      exact ha
    refine le_trans (card_le_one.mpr ?_) hc
    intro a ha b hb
    exact p.injective (hw.next (h₁ a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      (h₁ b (mem_filter.mp hb).1 (mem_filter.mp hb).2))

open scoped Classical in
lemma switch_price (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C)
    (p : Perm V) :
    (∑ t ∈ remote x y D, event (Holds w x y D (p * swap (y i) t))) ≤
      C * event (Holds w x y (D.erase i) p) := by
  by_cases h : Holds w x y (D.erase i) p
  · rw [event_yes h, mul_one, event_count]
    exact Nat.cast_le.mpr (count_switch hw hi hc p)
  rw [event_no h, mul_zero, sum_eq_zero]
  exact fun t ht => event_no (fun h' => h (holds_erase hy hs hi ht h'))

open scoped Classical in
/-- The incidence given by `avg fun p => event (Holds w x y D p)`. -/
def incidence (w : V → V → Prop) (x y : I → V) (D : Finset I) :=
  avg fun p => event (Holds w x y D p)

open scoped Classical in
theorem remove_edge (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) :
    (remote x y D).card * incidence w x y D ≤
      C * incidence w x y (D.erase i) := by
  unfold incidence
  rw [← avg_switch _ (y i),← avg_mul]
  exact avg_mono (switch_price hw hy hs hi hc)

end
end PolyDiam.Arrow

end

-- PolyArrowProbability
section

/-! # Bounds for many loops and for many nonloop arrows

The input need only be one of the two lists in each copy of the
matrix coefficient. At least half of its positions are loops, or at
least a sixth give disjoint nonloop arrows.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {w : V → V → Prop} {x y : I → V} {D : Finset I} {n C : ℕ} {A B : ℝ}

omit [DecidableEq I] in
open scoped Classical in
lemma remote_size (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V)
    (x y : I → V) (D : Finset I) :
    (n : ℝ) ≤ 4 * ((remote x y D).card : ℝ) := by
  have h := remote_card x y D
  have hc := card_le_univ D
  exact_mod_cast (show n ≤ 4 * (remote x y D).card by omega)

omit [DecidableEq I] in
open scoped Classical in
lemma incidence_bound (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hc : ∀ i ∈ D, if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) :
    incidence w x y D ≤ (4 * (C : ℝ) / n) ^ D.card := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero]
    exact (avg_mono (fun _ => event_one _)).trans_eq (avg_const _)
  | insert i D hi ih =>
    have hsub : D ⊆ insert i D := subset_insert _ _
    have ha := remove_edge hw hy hs (mem_insert_self _ _) (hc i (mem_insert_self _ _))
    rw [erase_insert hi] at ha
    have hb := ih (hs.mono hsub) (fun j hj => hc j (hsub hj))
    have h₀ : 0 ≤ incidence w x y (insert i D) := avg_nn fun _ => event_nn _
    have ht := mul_le_mul_of_nonneg_right (remote_size hn x y (insert i D)) h₀
    have h : (n : ℝ) * incidence w x y (insert i D) ≤
        4 * ((C : ℝ) * (4 * (C : ℝ) / n) ^ D.card) := by
      rw [mul_assoc] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left (ha.trans
        (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) (by norm_num))
    rw [card_insert_of_notMem hi, pow_succ', div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      mul_comm _ (n : ℝ), mul_assoc 4]
    exact h

open scoped Classical in
/--
The filtered set `Fintype.card I ≤ 2 * (univ.filter (fun i => x i = y i)).card` used by
`Arrow`.
-/
def Large (x y : I → V) :=
  Fintype.card I ≤ 2 * (univ.filter (fun i => x i = y i)).card

open scoped Classical in
/-- The existence condition `∃ D : Finset I, Fintype.card I ≤ 2 * D.card ∧ Holds w x x D p`. -/
def ManyLoops (w : V → V → Prop) (x : I → V) (p : Perm V) :=
  ∃ D : Finset I, Fintype.card I ≤ 2 * D.card ∧ Holds w x x D p

omit [Fintype V] [DecidableEq I] in
open scoped Classical in
lemma Large.loops {p : Perm V} (h : Large x y) (hm : Meets w x y p) : ManyLoops w x p := by
  refine ⟨univ.filter (fun i => x i = y i), h,?_⟩
  intro i hi
  simpa only [(mem_filter.mp hi).2] using hm i

omit [Fintype V] [DecidableEq I] in
open scoped Classical in
lemma Large.loops' {p : Perm V} (h : Large x y) (hm : Meets w x y p) : ManyLoops w y p := by
  refine ⟨univ.filter (fun i => x i = y i), h,?_⟩
  intro i hi
  simpa only [(mem_filter.mp hi).2] using hm i

omit [DecidableEq I] in
open scoped Classical in
theorem many_loops (hw : Partial w) (hx : Injective x)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (ha : 0 ≤ A) (hc : ∀ m : ℕ, Fintype.card I ≤ 2 * m →
      (4 * ((fixedSet w).card : ℝ) / n) ^ m ≤ A) :
    avg (fun p => event (ManyLoops w x p)) ≤ 2 ^ Fintype.card I * A := by
  classical
  let T := (univ : Finset I).powerset.filter (fun D => Fintype.card I ≤ 2 * D.card)
  have hT : T.card ≤ 2 ^ Fintype.card I := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_powerset, card_univ]
  have hp (p : Perm V) :
      event (ManyLoops w x p) ≤ ∑ D ∈ T, event (Holds w x x D p) := by
    by_cases h : ManyLoops w x p
    · rw [event_yes h]
      obtain ⟨D, hd, hh⟩ := h
      have h₁ : D ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hd⟩
      exact (event_yes hh).symm.le.trans (single_le_sum
        (f:=fun R => event (Holds w x x R p)) (fun _ _ => event_nn _) h₁)
    rw [event_no h]
    exact sum_nonneg fun _ _ => event_nn _
  refine (avg_mono hp).trans ?_
  rw [avg_sum T (fun D p => event (Holds w x x D p))]
  have ht (D : Finset I) (hd : D ∈ T) : incidence w x x D ≤ A := by
    have hs : Separated x x D := fun _ _ _ _ h => hx.ne h
    exact (incidence_bound hw hx hs hn hn' (fun _ _ => by simp)).trans
      (hc _ (mem_filter.mp hd).2)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) ha

omit [DecidableEq I] in
open scoped Classical in
theorem few_loops (hw : Partial w) (hx : Injective x) (hy : Injective y)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hc : ∀ m : ℕ, Fintype.card I ≤ 6 * m → (4 / (n : ℝ)) ^ m ≤ B)
    (h : ¬ Large x y) :
    avg (fun p => event (Meets w x y p)) ≤ B := by
  classical
  let D := univ.filter fun i => ¬ x i = y i
  obtain ⟨T, ht, hs, hd⟩ := extract_edges hx hy D
  have hm : Fintype.card I ≤ 6 * T.card := by
    have hh := card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
    rw [card_univ] at hh
    unfold Large at h
    unfold D at hd
    omega
  have ht' (i) (hi : i ∈ T) : if x i = y i then (fixedSet w).card ≤ 1 else 1 ≤ 1 := by
    rw [ite_eq_right (mem_filter.mp (ht hi)).2]
  have hh := incidence_bound hw hy hs hn hn' ht'
  rw [Nat.cast_one, mul_one] at hh
  refine le_trans ?_ (hh.trans (hc _ hm))
  exact avg_mono (fun _ => event_mono (fun h i _ => h i))

end
end PolyDiam.Arrow

end

-- PolyArrowHeavy
section

/-! # The part with many loops

The matrix of any single partial injection has row and column sums
at most one. On the part with many loops, a row or column can be
used only if its list sees many fixed points of the conjugate.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
noncomputable section

variable {V I T : Type} {w : V → V → Prop} {m : T → T → Prop}

open scoped Classical in
lemma Partial.list (hw : Partial w) (p : Perm V) :
    Partial (fun x y : I → V => Meets w x y p) where
  next h h' := funext fun i => p.injective (hw.next (h i) (h' i))
  prev h h' := funext fun i => p.injective (hw.prev (h i) (h' i))

open scoped Classical in
lemma Partial.sub (hm : Partial m) {q : T → T → Prop} (h : ∀ x y, q x y → m x y) :
    Partial q where
  next a b := hm.next (h _ _ a) (h _ _ b)
  prev a b := hm.prev (h _ _ a) (h _ _ b)

variable [Fintype T]

open scoped Classical in
lemma sum_hits (A : T → Prop) (P : Prop) (h : ∀ a b, A a → A b → a = b) (hp : ∀ a, A a → P) :
    (∑ a, event (A a)) ≤ event P := by
  by_cases hh : P
  · rw [event_yes hh, event_count]
    have hu : (univ.filter A).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb => h _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact_mod_cast hu
  rw [event_no hh, sum_eq_zero]
  exact fun a _ => event_no (fun ha => hh (hp a ha))

open scoped Classical in
theorem transport (hm : Partial m) (P : T → Prop) (hp : ∀ x y, m x y → P x ∧ P y)
    (u : T → ℝ) :
    |∑ x, ∑ y, u x * u y * event (m x y)| ≤ ∑ x, u x ^ 2 * event (P x) := by
  have ha : (∑ x, ∑ y, u x ^ 2 * event (m x y)) ≤ ∑ x, u x ^ 2 * event (P x) := by
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_hits _ _ (fun _ _ a b => hm.next a b) (fun y h => (hp x y h).1)) (sq_nonneg _)
  have hb : (∑ x, ∑ y, u y ^ 2 * event (m x y)) ≤ ∑ x, u x ^ 2 * event (P x) := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_hits _ _ (fun _ _ a b => hm.prev a b) (fun x h => (hp x y h).2)) (sq_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun y _ => (show |u x * u y * event (m x y)| ≤
      (u x ^ 2 * event (m x y) + u y ^ 2 * event (m x y)) / 2 from ?_))) ?_
  · rw [abs_mul, abs_of_nonneg (event_nn _),← add_mul,← div_mul_eq_mul_div, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (|u x|-|u y|), sq_abs (u x), sq_abs (u y)]) (event_nn _)
  · simp only [← sum_div, sum_add_distrib]
    linarith only [ha, hb]

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

open scoped Classical in
/-- The sum over `x` of `∑ y, u x * u y * event (Meets w x y p)`. -/
def coeff (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p)

open scoped Classical in
/-- The sum over `x` of `∑ y, u x * u y * event (Meets w x y p ∧ Large x y)`. -/
def heavy (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p ∧ Large x y)

open scoped Classical in
/--
The sum over `x` of `∑ y, u x * u y * event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧
Injective y)`.
-/
def light (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧ Injective y)

variable {u : (I → V) → ℝ}

open scoped Classical in
lemma split_coeff (hu : ∀ x, ¬ Injective x → u x = 0) (w : V → V → Prop) (p : Perm V) :
    coeff w u p = heavy w u p + light w u p := by
  rw [coeff, heavy, light,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : Injective x
  · by_cases hy : Injective y
    · by_cases h : Large x y <;> simp [event, h, hx, hy]
    simp [hu y hy]
  simp [hu x hx]

omit [DecidableEq V] in
open scoped Classical in
lemma coeff_le_one (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1) (p : Perm V) :
    |coeff w u p| ≤ 1 := by
  have h := transport (hw.list p) (fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩) u
  exact h.trans
    (show (∑ x, u x ^ 2 * event True) ≤ 1 by simpa only [event_yes trivial, mul_one] using ht)

open scoped Classical in
lemma heavy_price (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1) (p : Perm V) :
    heavy w u p * coeff w u p ≤ ∑ x, u x ^ 2 * event (ManyLoops w x p) := by
  have h : Partial (fun x y : I → V => Meets w x y p ∧ Large x y) :=
    (hw.list p).sub (fun _ _ h => h.1)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (coeff_le_one hw ht p)).trans
    (transport h _ (fun _ _ h => ⟨h.2.loops h.1, h.2.loops' h.1⟩) u)

open scoped Classical in
theorem heavy_avg {A : ℝ} (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hu : ∀ x, ¬ Injective x → u x = 0) (ha : 0 ≤ A)
    (h : ∀ x : I → V, Injective x → avg (fun p => event (ManyLoops w x p)) ≤ A) :
    avg (fun p => heavy w u p * coeff w u p) ≤ A := by
  refine (avg_mono (heavy_price hw ht)).trans ?_
  rw [avg_sum _ (fun x p => u x ^ 2 * event (ManyLoops w x p))]
  refine le_trans ?_ (show (∑ x, u x ^ 2 * A) ≤ A from by
    rw [← sum_mul]; exact mul_le_of_le_one_left ha ht)
  refine sum_le_sum fun x _ => ?_
  rw [avg_mul]
  by_cases hx : Injective x
  · exact mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)
  simp only [hu _ hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, le_refl]

end
end PolyDiam.Arrow

end

-- PolyArrowLight
section

/-! # Expansion into four rows

The part having few loops on the first pair has small coefficients
on every equality pattern, regardless of what happens on the second
pair. The summation over assignments uses harmonic cancellation.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill
noncomputable section

variable {V I : Type}

open scoped Classical in
/-- The quad functions of type `(Bool × Bool) × I → V`. -/
abbrev Quad (I V : Type) := (Bool × Bool) × I → V

open scoped Classical in
/-- The line given by `z ((a, b), i)`. -/
def line (z : Quad I V) (a b : Bool) (i : I) := z ((a, b), i)

open scoped Classical in
/-- The pack data in the arrow construction. -/
def pack : (((I → V) × (I → V)) × ((I → V) × (I → V))) ≃ Quad I V where
  toFun x o := cond o.1.1 (cond o.1.2 (x.1.1 o.2) (x.1.2 o.2))
    (cond o.1.2 (x.2.1 o.2) (x.2.2 o.2))
  invFun z := ((line z true true, line z true false), (line z false true, line z false false))
  left_inv x := rfl
  right_inv z := by
    funext o
    rcases o with ⟨⟨_|_, _|_⟩, i⟩ <;> rfl

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {w : V → V → Prop} {u : (I → V) → ℝ}

open scoped Classical in
/-- The test given by `event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧ Injective y)`. -/
def test (w : V → V → Prop) (p : Perm V) (x y : I → V) :=
  event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧ Injective y)

open scoped Classical in
/-- The numerical twice used in the arrow estimate. -/
def twice (w : V → V → Prop) (z : Quad I V) (p : Perm V) :=
  test w p (line z true true) (line z true false) *
    event (Meets w (line z false true) (line z false false) p)

open scoped Classical in
theorem light_expand (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :
    light w u p * coeff w u p = ∑ z : Quad I V, tensor u z * twice w z p := by
  rw [← pack.sum_comp]
  simp only [light, coeff, sum_mul]
  simp only [mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
  rw [tensor, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change u x * u y * test w p x y * (u v * u t * event (Meets w v t p)) =
    (u x * u y * (u v * u t)) * (test w p x y * event (Meets w v t p))
  ring

omit [Fintype V] [DecidableEq I] in
open scoped Classical in
lemma large_comp (g : Perm V) (x y : I → V) : Large (g ∘ x) (g ∘ y) ↔ Large x y := by
  simp [Large]

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
open scoped Classical in
lemma inj_comp (g : Perm V) (x : I → V) : Injective (g ∘ x) ↔ Injective x :=
  ⟨fun h _ _ he => h (congrArg g he), g.injective.comp⟩

omit [Fintype V] [DecidableEq I] in
open scoped Classical in
lemma twice_comp (w : V → V → Prop) (g : Perm V) (z : Quad I V) (p : Perm V) :
    twice w (g ∘ z) p = twice w z (p * g) := by
  have h (a b) : line (g ∘ z) a b = g ∘ line z a b := rfl
  simp only [twice, test, h, large_comp, inj_comp]
  rfl

omit [DecidableEq I] in
open scoped Classical in
lemma same_avg [Nonempty I] (w : V → V → Prop) (z t : Quad I V) (h : Same z t) :
    avg (twice w z) = avg (twice w t) := by
  obtain ⟨g, hg⟩ := h.perm
  rw [show t = g ∘ z from (funext hg).symm,← avg_right g (twice w z)]
  exact congrArg avg (funext fun p => (twice_comp w g z p).symm)

omit [DecidableEq I] in
open scoped Classical in
lemma avg_test_bound {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) (x y : I → V) :
    avg (fun p => test w p x y) ≤ B := by
  by_cases h : ¬ Large x y ∧ Injective x ∧ Injective y
  · exact (avg_mono (fun _ => event_mono (fun he => he.1))).trans (hf x y h.2.1 h.2.2 h.1)
  refine le_trans ?_ hb
  rw [← avg_const (V:=V) 0]
  exact avg_mono (fun _ => (event_no (fun he => h he.2)).le)

omit [DecidableEq I] in
open scoped Classical in
lemma twice_bound {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) (z : Quad I V) :
    |avg (twice w z)| ≤ B := by
  have h₀ : 0 ≤ avg (twice w z) := avg_nn (fun _ => mul_nonneg (event_nn _) (event_nn _))
  rw [abs_of_nonneg h₀]
  refine le_trans ?_ (avg_test_bound hb hf (line z true true) (line z true false))
  exact avg_mono (fun _ => mul_le_of_le_one_right (event_nn _) (event_one _))

open scoped Classical in
theorem light_avg [Nonempty V] [Nonempty I] {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, ¬ Injective x → u x = 0) (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) :
    avg (fun p => light w u p * coeff w u p) ≤
      (4 * (Fintype.card I : ℝ)) ^ (8 * Fintype.card I) * B := by
  simp_rw [light_expand]
  rw [avg_sum _ (fun z p => tensor u z * twice w z p)]
  simp_rw [avg_mul]
  have h := tensor_estimate hb hu hz ht _ (same_avg w) (twice_bound hb hf)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    show 2 * (2 * 2 * Fintype.card I) = 8 * Fintype.card I by omega, Nat.cast_mul,
    show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num] at h
  exact (le_abs_self _).trans h

end
end PolyDiam.Arrow

end

-- PolyArrowPrices
section

/-! # The two error terms for a partial injection

The loop error uses a power of n^(-τ). All costs depending on the
number of equality patterns are charged to the nonloop error.
-/
namespace PolyDiam.Arrow
open Real
noncomputable section

variable {n τ : ℝ} {s m : ℕ}

lemma four_le (hn : 0 < n) {a : ℝ} (h : 3 ≤ a * log n) : 4 ≤ n ^ a := by
  rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos hn _), log_rpow hn]
  exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by linarith only [h])

lemma loop_rate (hn : 1 ≤ n) (hl : 100 ≤ τ * log n)
    {F : ℝ} (hf : F ≤ n ^ (1 - τ)) :
    4 * F / n ≤ n ^ (-τ / 2) := by
  have hn' := zero_lt_one.trans_le hn
  have hc : 4 ≤ n ^ (τ / 2) := four_le hn' (by linarith only [hl])
  rw [div_le_iff₀ hn']
  refine (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (rpow_nonneg hn'.le _)).trans_eq ?_
  rw [← rpow_add hn', show τ / 2 + (1-τ) = -τ / 2 + 1 by ring, rpow_add hn', rpow_one]

lemma edge_rate (hn : 1 ≤ n) (hl : 10000 ≤ log n) :
    4 / n ≤ n ^ (-(1 : ℝ) / 2) := by
  have h₀ := zero_lt_one.trans_le hn
  rw [div_le_iff₀ h₀]
  have hc : 4 ≤ n ^ (1 / 2 : ℝ) := four_le h₀ (by linarith only [hl])
  exact hc.trans_eq (by rw [show (1 : ℝ) / 2 = -1 / 2 + 1 by ring, rpow_add h₀, rpow_one])

lemma loop_product (hn : 1 ≤ n) (ht : 0 < τ) (hl : 100 ≤ τ * log n)
    {F : ℝ} (hf : F ≤ n ^ (1 - τ)) (hf' : 0 ≤ F) (hm : s ≤ 2 * m) :
    (4 * F / n) ^ m ≤ n ^ (-τ * (s : ℝ) / 4) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : (s : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm
  refine (pow_le_pow_left₀ (by positivity) (loop_rate hn hl hf) m).trans ?_
  rw [← rpow_mul_natCast hn'.le]
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_le_mul_of_nonneg_left hm' ht.le])

lemma edge_product (hn : 1 ≤ n) (hl : 10000 ≤ log n) (hm : s ≤ 6 * m) :
    (4 / n) ^ m ≤ n ^ (-(s : ℝ) / 12) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : (s : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hm
  refine (pow_le_pow_left₀ (by positivity) (edge_rate hn hl) m).trans ?_
  rw [← rpow_mul_natCast hn'.le]
  exact rpow_le_rpow_of_exponent_le hn (by linarith only [hm'])

lemma loop_total (hn : 1 ≤ n) (ht : 0 < τ) (hl : 100 ≤ τ * log n) (s : ℕ) :
    2 ^ s * n ^ (-τ * (s : ℝ) / 4) ≤ n ^ (-τ * (s : ℝ) / 16) := by
  have hn' := zero_lt_one.trans_le hn
  have hh : 2 ≤ n ^ (τ / 8) := (by norm_num : (2 : ℝ) ≤ 4).trans
    (four_le hn' (by linarith only [hl]))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh s)
    (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_mul_natCast hn'.le,← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) s)])

lemma tensor_total (hn : 1 ≤ n) (ht : τ ≤ 1) (hl : 10000 ≤ log n)
    (hs : (s : ℝ) ≤ n ^ ((1 : ℝ) / 10000)) :
    (4 * (s : ℝ)) ^ (8 * s) * n ^ (-(s : ℝ) / 12) ≤ n ^ (-τ * (s : ℝ) / 16) := by
  have hn' := zero_lt_one.trans_le hn
  have hh : 4 ≤ n ^ ((9 : ℝ) / 10000) := four_le hn' (by linarith only [hl])
  have hx : 4 * (s : ℝ) ≤ n ^ ((1 : ℝ) / 1000) := by
    refine (mul_le_mul hh hs (Nat.cast_nonneg _) (rpow_nonneg hn'.le _)).trans_eq ?_
    rw [← rpow_add hn']; norm_num
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx (8 * s))
    (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_mul_natCast hn'.le,← rpow_add hn', Nat.cast_mul, Nat.cast_ofNat]
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) s),
      Nat.cast_nonneg (α:=ℝ) s])

lemma total_price (hn : 1 ≤ n) (ht : 0 < τ) (ht' : τ ≤ 1) (hl : 10000 ≤ log n)
    (hl' : 100 ≤ τ * log n) (hs : 1 ≤ s) (hs' : (s : ℝ) ≤ n ^ ((1 : ℝ) / 10000)) :
    2 ^ s * n ^ (-τ * (s : ℝ) / 4) + (4 * (s : ℝ)) ^ (8 * s) * n ^ (-(s : ℝ) / 12) ≤
      n ^ (-τ * (s : ℝ) / 1000) := by
  have hn' := zero_lt_one.trans_le hn
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hh : 2 ≤ n ^ (τ * (s : ℝ) / 32) := by
    refine (by norm_num : (2 : ℝ) ≤ 4).trans (four_le hn' ?_)
    linarith only [hl', mul_le_mul_of_nonneg_left hs₁ (by linarith only [hl'] : 0 ≤ τ * log n)]
  refine (add_le_add (loop_total hn ht hl' s) (tensor_total hn ht' hl hs')).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hh (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) s)])

end
end PolyDiam.Arrow

end

-- PolyArrowBound
section

/-! # The partial-injection estimate

This is the estimate of A21–22 for a real harmonic function on
ordered lists, extended by zero on repeated entries. No lower bound
on the number of arrows of the partial injection is used.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill Real
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {w : V → V → Prop} {u : (I → V) → ℝ} {n s : ℕ} {τ : ℝ}

open scoped Classical in
theorem second_moment [Nonempty I] [Nonempty V]
    (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ∀ m : ℕ, Fintype.card I ≤ 2 * m → (4 * ((fixedSet w).card : ℝ) / n) ^ m ≤ A)
    (hd : ∀ m : ℕ, Fintype.card I ≤ 6 * m → (4 / (n : ℝ)) ^ m ≤ B) :
    avg (fun p => coeff w u p ^ 2) ≤
      2 ^ Fintype.card I * A + (4 * (Fintype.card I : ℝ)) ^ (8 * Fintype.card I) * B := by
  have he (p : Perm V) : coeff w u p ^ 2 =
      heavy w u p * coeff w u p + light w u p * coeff w u p := by
    rw [sq,← add_mul,← split_coeff hu]
  simp_rw [he]
  rw [avg_add]
  exact add_le_add (heavy_avg hw ht hu (by positivity)
    (fun _ hx => many_loops hw hx hn hn' ha hc))
    (light_avg hb hu hz ht (fun _ _ hx hy => few_loops hw hx hy hn hn' hd))

open scoped Classical in
theorem partial_injection_raw (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log n) (hl' : 100 ≤ τ * log n)
    (hs : 1 ≤ Fintype.card I) (hs' : (Fintype.card I : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10000))
    (hf : ((fixedSet w).card : ℝ) ≤ (n : ℝ) ^ (1 - τ)) :
    avg (fun p => coeff w u p ^ 2) ≤ (n : ℝ) ^ (-τ * (Fintype.card I : ℝ) / 1000) := by
  let : Nonempty I := Fintype.card_pos_iff.mp hs
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  refine le_trans ?_ (total_price h₁ hτ hτ' hl hl' hs hs')
  exact second_moment hw hu hz ht hn hn' (by positivity) (by positivity)
    (fun _ h => loop_product h₁ hτ hl' hf (Nat.cast_nonneg _) h)
    (fun _ h => edge_product h₁ hl h)

end
end PolyDiam.Arrow

end

-- PolyArrowScale
section

/-! # The homogeneous estimate for an unnormalised row -/
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill Real ManyStep
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {n s : ℕ} {τ : ℝ}
    {w : V → V → Prop} {u : Row V s}

omit [DecidableEq V] in
open scoped Classical in
lemma energy_scale (u : Row V s) (a : ℝ) :
    energy (fun x => a * u x) = a ^ 2 * energy u := by
  simp only [energy, mul_pow, mul_sum]

omit [DecidableEq V] in
open scoped Classical in
lemma coeff_scale (u : Row V s) (w : V → V → Prop) (p : Perm V) (a : ℝ) :
    coeff w (fun x => a * u x) p = a ^ 2 * coeff w u p := by
  simp only [coeff, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
open scoped Classical in
lemma entry_energy (u : Row V s) (x : Fin s → V) : u x ^ 2 ≤ energy u :=
  single_le_sum (f:=fun y => u y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)

open scoped Classical in
theorem homogeneous {B : ℝ} (hz : Harmonic u) (hu : ∀ x, ¬ Injective x → u x = 0)
    (h : ∀ v : Row V s, Harmonic v → (∀ x, ¬ Injective x → v x = 0) →
      energy v ≤ 1 → avg (fun p => coeff w v p ^ 2) ≤ B) :
    avg (fun p => coeff w u p ^ 2) ≤ B * energy u ^ 2 := by
  by_cases ht : 0 < energy u
  · let a := (√(energy u))⁻¹
    let v : Row V s := fun x => a * u x
    have ha : a ^ 2 = (energy u)⁻¹ := by unfold a; rw [inv_pow, sq_sqrt ht.le]
    have hv : Harmonic v := by
      intro j z
      simp only [v,← mul_sum, hz j, mul_zero]
    have hh (x : Fin s → V) (hx : ¬ Injective x) : v x = 0 := by
      unfold v; rw [hu x hx, mul_zero]
    have hv' : energy v = 1 := by
      unfold v
      rw [energy_scale, ha, inv_mul_cancel₀ ht.ne']
    have he := h v hv hh hv'.le
    simp only [v, coeff_scale, mul_pow, ha, avg_mul, inv_pow] at he
    rw [inv_mul_le_iff₀ (by positivity), mul_comm] at he
    exact he
  have hx : energy u = 0 := le_antisymm (le_of_not_gt ht)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have he (x) : u x = 0 := by
    have hh := (entry_energy u x).trans hx.le
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  simp [coeff, he, avg_const, hx]

open scoped Classical in
theorem scaled_injection (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (hn : n + 8 * s ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log n) (hl' : 100 ≤ τ * log n)
    (hs : 1 ≤ s) (hs' : (s : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10000))
    (hf : ((fixedSet w).card : ℝ) ≤ (n : ℝ) ^ (1 - τ)) :
    avg (fun p => coeff w u p ^ 2) ≤ (n : ℝ) ^ (-τ * (s : ℝ) / 1000) * energy u ^ 2 := by
  refine homogeneous hz hu ?_
  intro v hv hv' ht
  have hh := partial_injection_raw hw hv' hv ht (by rwa [Fintype.card_fin]) hn'
    hτ hτ' hl hl' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hf
  rwa [Fintype.card_fin] at hh

end
end PolyDiam.Arrow

end

-- PolyArrowAmbient
section

/-! # An ambient permutation and a partially revealed prefix

The suffix relabelling is uniform on the complement of the prefix.
The comparison permutation may move prefix labels, so we keep
only the arrows whose two endpoints are in the required complement.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law Real ManyStep LowDegree MatrixTransfer PrefixMixing
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}
  {P : Tuple V i} {u : Row V s} {τ : ℝ}

open scoped Classical in
/-- The arrows given by `w (g x.val) = g y.val`. -/
def arrows (P : Tuple V i) (g w : Perm V) (x y : ↥(Complement.outside P)) :=
  w (g x.val) = g y.val

open scoped Classical in
lemma arrows_partial (P : Tuple V i) (g w : Perm V) : Partial (arrows P g w) where
  next a b := Subtype.ext (g.injective (a.symm.trans b))
  prev a b := Subtype.ext (g.injective (w.injective (a.trans b.symm)))

open scoped Classical in
lemma arrows_fixed (P : Tuple V i) (g w : Perm V) :
    (fixedSet (arrows P g w)).card ≤ fixed w := by
  refine card_le_card_of_injOn (fun x : ↥(Complement.outside P) => g x.val) ?_
    (g.injective.comp Subtype.val_injective).injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

open scoped Classical in
lemma restrict_sum (hu : harmonic prefixRow P u) (f : Row V s)
    (hf : ∀ z, u z = 0 → f z = 0) :
    (∑ z, f z) = ∑ z : Fin s → ↥(Complement.outside P), f (fun j => (z j).val) := by
  let lift (z : Fin s → ↥(Complement.outside P)) := fun j => (z j).val
  have hi : Injective lift := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  have he : (∑ z ∈ univ.image lift, f z) = ∑ z, f (lift z) := sum_image hi.injOn
  refine (sum_subset (subset_univ _) ?_).symm.trans he
  intro x _ hx
  apply hf
  apply hu.1
  intro h
  let y (j : Fin s) : ↥(Complement.outside P) := ⟨x j, Complement.mem_outside.mpr (h.2 j)⟩
  exact hx (mem_image.mpr ⟨y, mem_univ _, rfl⟩)

open scoped Classical in
lemma restrict_energy (hu : harmonic prefixRow P u) :
    energy u = energy (Complement.restrict P u) :=
  restrict_sum hu (fun z => u z ^ 2) (fun z hz => by rw [hz]; norm_num)

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
lemma arrow_entry (g w : Perm V) (x y : Fin s → V) :
    (∀ j, w (g (x j)) = g (y j)) ↔ postperm (Fin s) (g⁻¹ * w * g) x = y := by
  rw [funext_iff]
  exact forall_congr' fun j => (g.symm_apply_eq).symm

open scoped Classical in
lemma ambient_coeff (hu : harmonic prefixRow P u) (g w : Perm V)
    (p : Perm ↥(Complement.outside P)) :
    corr u u ((g * Perm.ofSubtype p)⁻¹ * w * (g * Perm.ofSubtype p)) =
      coeff (arrows P g w) (Complement.restrict P u) p := by
  let a := g * Perm.ofSubtype p
  let d := a⁻¹ * w * a
  have he (x : Fin s → ↥(Complement.outside P)) (j : Fin s) :
      a (x j).val = g (p (x j)).val := by
    rw [show a = g * Perm.ofSubtype p from rfl, Perm.mul_apply,
      Perm.ofSubtype_apply_of_mem _ (x j).property]
  let lift (z : Fin s → ↥(Complement.outside P)) := fun j => (z j).val
  have hm (x y : Fin s → ↥(Complement.outside P)) :
      Meets (arrows P g w) x y p ↔ postperm (Fin s) d (lift x) = lift y := by
    rw [← arrow_entry a w]
    unfold lift
    simp only [he]
    rfl
  rw [corr, restrict_sum hu _ (fun z hz => by rw [hz, zero_mul]), coeff]
  refine sum_congr rfl fun x _ => ?_
  let f (y : Fin s → V) := u (lift x) * u y * event (postperm (Fin s) d (lift x) = y)
  have hh : (∑ y, f y) = u (lift x) * u (postperm (Fin s) d (lift x)) := by
    simp only [f, event, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,↓reduceIte]
  refine hh.symm.trans ((restrict_sum hu f (fun z hz => by simp [f, hz])).trans ?_)
  refine sum_congr rfl fun y _ => ?_
  rw [hm]
  rfl

open scoped Classical in
theorem ambient (hu : harmonic prefixRow P u) (g w : Perm V)
    (hn : Fintype.card V + 8 * s ≤ 4 * (Fintype.card V - i)) (hn' : 0 < Fintype.card V)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log (Fintype.card V))
    (hl' : 100 ≤ τ * log (Fintype.card V))
    (hs : 1 ≤ s) (hs' : (s : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 10000))
    (hf : (fixed w : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - τ)) :
    (Prob.unif ↥(Complement.outside P)).E (fun p =>
      corr u u ((g * Perm.ofSubtype p)⁻¹ * w * (g * Perm.ofSubtype p)) ^ 2) ≤
      (Fintype.card V : ℝ) ^ (-τ * (s : ℝ) / 1000) * energy u ^ 2 := by
  have hv : ∀ x, ¬ Injective x → Complement.restrict P u x = 0 :=
    fun x hx => Classical.byContradiction fun h => hx (Complement.support hu x h)
  simp_rw [ambient_coeff hu]
  rw [restrict_energy hu]
  exact scaled_injection (arrows_partial P g w) hv (Complement.harmonic hu)
    (by rwa [Complement.card]) hn' hτ hτ' hl hl' hs hs'
    ((Nat.cast_le.mpr (arrows_fixed P g w)).trans hf)

end
end PolyDiam.Arrow

end

end BabaiDiameter

namespace BabaiDiameter

-- PolyConditionalMoment.lean
section

-- PolyDeferredTest
section

/-! # Comparing the two experiments, A24–25 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}

/-- The uniform condition on test bound used in the deferred argument. -/
def TestBound (p : Prob V) (E : Finset V) (b m : ℕ) (δ : ℝ) : Prop :=
  ∀ (R : Tuple V b) (B : Finset V), B.card ≤ m → (∀ j, R j ∉ B) →
    ∀ F : Perm V → Perm V → ℝ, (∀ h g, |F h g| ≤ 1) →
    (∀ h g g' : Perm V, (∀ x ∈ B, g x = g' x) → F h g = F h g') →
    |p.E (fun h => p.E (fun g => ManyStep.gate (E.image h) (onTuple b g R) * F h g)) -
      p.E (fun h => (Prob.unif V).E (fun g => ManyStep.gate (E.image h) (onTuple b g R) * F h g))| ≤
      rho b E * δ

/-- The uniform condition on comparison used in the deferred argument. -/
def Comparison (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (σ : Prob X) (k : ℕ) (E : Finset X),
    let n := Fintype.card X
    n₀ ≤ n → 100000000 ≤ log n → mark n ≤ k → (k : ℝ) ≤ PolyDiam.gate n →
      Precise σ k → (n : ℝ) ^ ((49 : ℝ) / 100) ≤ E.card →
      TestBound σ E (k / 4) (k - k / 4 + 4 * (k / 100000)) ((n : ℝ) ^ (-(k : ℝ) / 100))

end
end PolyDiam.Deferred

end

-- PolyDeferredCS
section

/-! # Cauchy estimates for finite expectations -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]

/-- Pass a pointwise quadratic estimate through a finite expectation. -/
lemma average_sq (μ : Mean X) (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x) ^ 2 ≤ u x * v x) :
    (μ.E f) ^ 2 ≤ μ.E u * μ.E v := by
  let a (x : X) := √(μ.w x * u x)
  let b (x : X) := √(μ.w x * v x)
  have ha (x) : a x ^ 2 = μ.w x * u x := sq_sqrt (mul_nonneg (μ.nn _) (hu _))
  have hb (x) : b x ^ 2 = μ.w x * v x := sq_sqrt (mul_nonneg (μ.nn _) (hv _))
  have ht : |μ.E f| ≤ ∑ x, a x * b x := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rw [sq_abs, mul_pow, mul_pow, ha, hb]
    have hh := mul_le_mul_of_nonneg_left (hf x) (sq_nonneg (μ.w x))
    exact hh.trans_eq (by ring)
  have hh := sum_mul_sq_le_sq_mul_sq univ a b
  simp_rw [ha, hb] at hh
  exact (sq_abs (μ.E f)).symm.trans_le
    ((pow_le_pow_left₀ (abs_nonneg _) ht 2).trans hh)

lemma average_fourth (μ : Mean X) (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x) ^ 4 ≤ (u x) ^ 2 * v x) :
    (μ.E f) ^ 4 ≤ (μ.E u) ^ 2 * μ.E v := by
  have bound (x) : f x ^ 2 ≤ u x * √(v x) := by
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hu _) (sqrt_nonneg _))).mp
    rw [mul_pow, sq_sqrt (hv _),← pow_mul]
    exact hf _
  have h := average_sq μ f u _ hu (fun _ => sqrt_nonneg _) bound
  have hs := μ.squares (fun x => √(v x))
  simp_rw [sq_sqrt (hv _)] at hs
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

lemma mean_products (μ : Mean X) (a b : X → ℝ) :
    (μ.E fun x => a x * b x) ^ 2 ≤ (μ.E fun x => a x ^ 2) * μ.E (fun x => b x ^ 2) :=
  average_sq μ _ _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow ..).le)

lemma sum_sq (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x) ^ 2 ≤ u x * v x) :
    (∑ x, f x) ^ 2 ≤ (∑ x, u x) * ∑ x, v x := by
  cases isEmpty_or_nonempty X with
  | inl h => simp [sum_of_isEmpty]
  | inr h =>
    have h₀ := average_sq Mean.uniform f u v hu hv hf
    rw [Mean.all, Mean.all, Mean.all, div_pow, div_mul_div_comm,← _root_.sq] at h₀
    exact (div_le_div_iff_of_pos_right (by positivity)).mp h₀

end
end PolyDiam.Deferred

end

-- PolyDraw
section

/-! # A uniform draw within a fibre -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y]

/-- The filtered set `univ.filter fun y => r y = r x` used by `Deferred`. -/
def pool (r : X → I) (x : X) := univ.filter fun y => r y = r x

lemma own (r : X → I) (x : X) : x ∈ pool r x := mem_filter.mpr ⟨mem_univ _, rfl⟩

lemma pos_pool (r : X → I) (x : X) : 0 < ((pool r x).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, own _ _⟩)

lemma pool_eq {r : X → I} {x y : X} (h : r y = r x) : pool r y = pool r x := by
  simp only [pool, h]

/-- The numerical draw used in the deferred estimate. -/
def draw (r : X → I) (x : X) : Mean X where
  w y := if r y = r x then ((pool r x).card : ℝ)⁻¹ else 0
  nn _ := by split <;> positivity
  total := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (pos_pool r x).ne'

lemma draw_E (r : X → I) (x : X) (f : X → ℝ) :
    (draw r x).E f = ((pool r x).card : ℝ)⁻¹ * ∑ y ∈ pool r x, f y := by
  simp only [Mean.E, draw, ite_mul, zero_mul,← sum_filter,← mul_sum, pool]

lemma draw_only {r : X → I} {x y : X} (h : (draw r x).w y ≠ 0) : r y = r x :=
  by_contra fun e => h (ite_eq_right e)

lemma draw_same {r : X → I} {x y : X} (h : r y = r x) : draw r y = draw r x := by
  unfold draw
  congr 1
  funext z
  simp only [h, pool_eq h]

lemma draw_symm (r : X → I) (x y : X) : (draw r x).w y = (draw r y).w x := by
  by_cases h : r y = r x
  · simp only [draw, h, pool_eq h,↓reduceIte]
  · simp only [draw, h, Ne.symm h,↓reduceIte]

lemma reroll [Nonempty X] (r : X → I) (f : X → ℝ) :
    Mean.uniform.E (fun x => (draw r x).E f) = Mean.uniform.E f := by
  rw [Mean.all, Mean.all]
  apply congrArg (· / (Fintype.card X : ℝ))
  unfold Mean.E
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [fun y => draw_symm r y x]
  rw [← sum_mul, (draw r x).total, one_mul]

/-- The refine by given by `(r x, c x)`. -/
def refineBy (r : X → I) (c : X → Y) (x : X) := (r x, c x)

lemma pool_finer (r : X → I) (c : X → Y) (x y : X) (hy : y ∈ pool r x) :
    pool (refineBy r c) y = (pool r x).filter fun z => c z = c y := by
  rw [← pool_eq (mem_filter.mp hy).2]
  ext z
  simp [pool, refineBy]

omit [Fintype X] in
lemma class_sum (A : Finset X) (c : X → Y) :
    ∑ x ∈ A, (((A.filter fun z => c z = c x).card : ℝ))⁻¹ = (A.image c).card := by
  rw [← sum_fiberwise_of_maps_to (t:=A.image c) (g:=c) (fun x hx => mem_image_of_mem c hx)]
  rw [show ((A.image c).card : ℝ) = ∑ _ ∈ A.image c, (1 : ℝ) by simp]
  apply sum_congr rfl
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hp : (0 : ℝ) < (A.filter fun z => c z = c x).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)
  rw [sum_congr rfl (fun z hz => by
    rw [(mem_filter.mp hz).2] : ∀ z ∈ A.filter (fun z => c z = c x),
      (((A.filter fun u => c u = c z).card : ℝ))⁻¹ = (((A.filter fun u => c u = c x).card : ℝ))⁻¹)]
  rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

end
end PolyDiam.Deferred

end

-- PolyReveal
section

/-! # The cost of revealing extra information -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y]
variable (r : X → I) (c : X → Y)

/-- The ratio given by `(pool r x).card * ((pool (refineBy r c) x).card : ℝ)⁻¹`. -/
def ratio (x : X) : ℝ :=
  (pool r x).card * ((pool (refineBy r c) x).card : ℝ)⁻¹

/-- The weight given by `if c y = c x then ratio r c x else 0`. -/
def weight (x y : X) := if c y = c x then ratio r c x else 0

lemma refine_draw (x : X) (f : X → ℝ) :
    (draw r x).E (fun y => weight r c x y * f y) = (draw (refineBy r c) x).E f := by
  unfold Mean.E
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc]
  apply congrArg (· * f y)
  by_cases h : r y = r x
  · by_cases he : c y = c x
    · have h₁ := pos_pool r x
      simp only [draw, weight, h, he,↓reduceIte, ratio, inv_mul_cancel_left₀ h₁.ne']
      simp [refineBy, h, he]
    · simp [draw, refineBy, weight, h, he]
  · simp [draw, h, refineBy]

lemma weight_sq (x : X) :
    (draw r x).E (fun y => weight r c x y ^ 2) = ratio r c x := by
  have e (y) : weight r c x y ^ 2 = weight r c x y * ratio r c x := by
    unfold weight
    split <;> ring
  simp_rw [e]
  rw [refine_draw, Mean.const]

lemma ratio_mean (x : X) :
    (draw r x).E (ratio r c) = ((pool r x).image c).card := by
  rw [draw_E,← class_sum]
  have h (y) (hy : y ∈ pool r x) : ratio r c y =
      (pool r x).card * (((pool r x).filter fun z => c z = c y).card : ℝ)⁻¹ := by
    rw [ratio, pool_eq (mem_filter.mp hy).2, pool_finer r c x y hy]
  rw [sum_congr rfl h,← mul_sum, inv_mul_cancel_left₀ (pos_pool r x).ne']

variable [Nonempty X]

/-- After the record r, the number of possibilities for c pays for forgetting
the equality of c on the two samples. -/
lemma forget {K : ℝ} (hl : ∀ x, (((pool r x).image c).card : ℝ) ≤ K)
    (F : X → X → ℝ) :
    (Mean.uniform.E (fun x => (draw (refineBy r c) x).E (F x))) ^ 2 ≤
      K * Mean.uniform.E (fun x => (draw r x).E (fun y => F x y ^ 2)) := by
  let μ : Mean (X × X) := Mean.uniform.pair (draw r)
  have h := mean_products μ (fun z => weight r c z.1 z.2) (fun z => F z.1 z.2)
  simp only [μ, Mean.pair_E, refine_draw, weight_sq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Mean.nonneg _ fun _ =>
    Mean.nonneg _ fun _ => sq_nonneg _))
  rw [← reroll r]
  exact Mean.bounded _ fun x => (ratio_mean r c x).trans_le (hl x)

end
end PolyDiam.Deferred

end

-- PolyFourth
section

/-! # A fourth moment bound after revealing a short list of outputs -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y] [Fintype Z] [Nonempty X]

/-- The conditional given by `(draw r x).E fun y => v y z`. -/
def conditional (r : X → I) (v : X → Z → ℝ) (x : X) (z : Z) :=
  (draw r x).E fun y => v y z

lemma conditional_test (r : X → I) (v u : X → Z → ℝ)
    (hu : ∀ x y, r y = r x → u y = u x) :
    Mean.uniform.E (fun x => ∑ z, conditional r v x z * u x z) =
    Mean.uniform.E (fun x => ∑ z, v x z * u x z) := by
  conv_rhs => rw [← reroll r]
  apply Mean.congr
  intro x
  rw [Mean.through]
  apply sum_congr rfl
  intro z _
  rw [conditional,← Mean.right]
  apply le_antisymm
  · exact Mean.mono_on _ fun y hy => by rw [hu x y (draw_only hy)]
  · exact Mean.mono_on _ fun y hy => by rw [hu x y (draw_only hy)]

lemma conditional_energy (r : X → I) (v : X → Z → ℝ) :
    Mean.uniform.E (fun x => ∑ z, (conditional r v x z) ^ 2) =
    Mean.uniform.E (fun x => (draw r x).E fun y => ∑ z, v x z * v y z) := by
  simp_rw [_root_.sq]
  rw [conditional_test r v (conditional r v) (fun x y h => by funext z; rw [conditional,
    conditional, draw_same h])]
  apply Mean.congr
  intro x
  rw [Mean.through]
  exact sum_congr rfl fun _ _ => (Mean.left ..).symm

theorem fourth (r : X → I) (c : X → Y) (v : X → Z → ℝ) (u : Y → Z → ℝ)
    {K : ℝ} (hl : ∀ x, (((pool r x).image c).card : ℝ) ≤ K) :
    (Mean.uniform.E (fun x => ∑ z, v x z * u (c x) z)) ^ 4 ≤
      (Mean.uniform.E (fun x => ∑ z, u (c x) z ^ 2)) ^ 2 *
      (K * Mean.uniform.E (fun x => (draw r x).E fun y => (∑ z, v x z * v y z) ^ 2)) := by
  let T := refineBy r c
  let a := conditional T v
  have he : ∀ x y, T y = T x → u (c y) = u (c x) :=
    fun _ _ hh => congrArg u (congrArg Prod.snd hh)
  have h := average_sq Mean.uniform (fun x => ∑ z, a x z * u (c x) z)
    (fun x => ∑ z, a x z ^ 2) (fun x => ∑ z, u (c x) z ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun x => sum_mul_sq_le_sq_mul_sq univ _ _)
  rw [show 4 = 2 * 2 by rfl, pow_mul,← conditional_test T v (fun x => u (c x)) he]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow, mul_comm, conditional_energy]
  exact mul_le_mul_of_nonneg_left (forget r c hl (fun x y => ∑ z, v x z * v y z)) (sq_nonneg _)

end
end PolyDiam.Deferred

end

-- PolyObserve
section

/-! # Information retained by the record on page A23 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}

/-- The split data used by `Deferred`, carrying `size`, `inside`, `apart`, `hide`, `cover`. -/
structure Split (P : Tuple V i) (R : Tuple V b) (B : Finset V) : Prop where
  size : B.card = i-b
  inside : ∀ x ∈ B, ∃ j, P j = x
  apart : ∀ j, R j ∉ B
  hide : ∀ j, ∃ l, P l = R j
  cover : ∀ j, P j ∈ B ∨ ∃ l, R l = P j

omit [Fintype V] [DecidableEq V] in
lemma split_prefix (P : Tuple V i) (hb : b ≤ i) :
    ∃ (R : Tuple V b) (B : Finset V), Split P R B := by
  classical
  let R := (Fin.castLEEmb hb).trans P
  let B := (univ.image P) \ (univ.image R)
  have f (j : Fin b) : ∃ l, P l = R j := ⟨Fin.castLE hb j, rfl⟩
  have sub : univ.image R ⊆ univ.image P := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ ((Fin.castLEEmb hb) j))
  refine ⟨R, B,?_,?_,?_, f,?_⟩
  · simp only [B, card_sdiff_of_subset sub, card_image_of_injective _ P.injective,
      card_image_of_injective _ R.injective, card_univ, Fintype.card_fin]
  · intro x hx
    simpa using (mem_sdiff.mp hx).1
  · intro j h
    exact (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))
  · intro j
    by_cases hx : P j ∈ univ.image R
    · right; simpa using hx
    exact Or.inl (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), hx⟩)

/-- The sample given by `↥(ball S W) × ↥A`. -/
abbrev Sample (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) :=
  ↥(ball S W) × ↥A

/-- The word given by `x.1.val`. -/
def word (x : Sample S W A) := x.1.val

/-- The code given by `word x * h * x.2.val⁻¹`. -/
def code (h : Perm V) (x : Sample S W A) := word x * h * x.2.val⁻¹

/-- The recursion key given by `(code h x, fun y => word x (g y))`. -/
def recKey (B : Finset V) (g h : Perm V) (x : Sample S W A) : Perm V × (↥B → V) :=
  (code h x, fun y => word x (g y))

/-- The output given by `onTuple i (word x * g) P`. -/
def output (P : Tuple V i) (g : Perm V) (x : Sample S W A) :=
  onTuple i (word x * g) P

lemma code_word {x y : Sample S W A} (he : code h y = code h x) (hw : word y = word x) :
    y = x := by
  unfold code at he
  rw [hw] at he
  exact Prod.ext (Subtype.ext hw) (Subtype.ext (inv_injective (mul_left_cancel he)))

lemma code_eval (x : Sample S W A) (g h : Perm V) (v : V) :
    code h x (x.2.val (h⁻¹ (g v))) = word x (g v) := by
  simp [code, Perm.mul_apply]

lemma on_record {x y : Sample S W A} (e : recKey B g h y = recKey B g h x)
    {z : V} (hz : z ∈ B) : word y (g z) = word x (g z) :=
  congrFun (congrArg Prod.snd e) ⟨z, hz⟩

lemma directions {x y : Sample S W A} (hp : Split P R B)
    (e : recKey B g h y = recKey B g h x)
    (he : ∀ j, word y (g (R j)) = word x (g (R j))) :
    output P g y = output P g x := by
  apply Function.Embedding.ext
  intro j
  change word y (g (P j)) = word x (g (P j))
  rcases hp.cover j with hz|⟨l, hl⟩
  · exact on_record e hz
  rw [← hl, he]

end
end PolyDiam.Deferred

end

-- PolyLabel
section

/-! # The outputs left open by a record are few -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}

lemma pool_labels (hp : Split P R B)
    (he : ∀ j, (onTuple b g R) j ∈ E.image h)
    {L : ℝ} (hl : ∀ z ∈ E, ((A.image fun a => a z).card : ℝ) ≤ L)
    (x : Sample S W A) :
    (((pool (recKey B g h) x).image (output P g)).card : ℝ) ≤ L ^ b := by
  choose f hf using hp.hide
  let φ (Q : Tuple V i) (j : Fin b) := (code h x)⁻¹ (Q (f j))
  let T (j : Fin b) := A.image fun a => a (h⁻¹ (g (R j)))
  have hm (j) : h⁻¹ (g (R j)) ∈ E := by
    obtain ⟨z, hz, hz'⟩ := mem_image.mp (he j)
    change h z = g (R j) at hz'
    rw [← hz']; simpa using hz
  have hh (y : Sample S W A) (hy : y ∈ pool (recKey B g h) x) (j : Fin b) :
      φ (output P g y) j = y.2.val (h⁻¹ (g (R j))) := by
    have hcode : code h y = code h x := congrArg Prod.fst (mem_filter.mp hy).2
    change (code h x).symm (word y (g (P (f j)))) = _
    rw [← hcode, hf,← code_eval y g h (R j), Equiv.symm_apply_apply]
  have sub : ((pool (recKey B g h) x).image (output P g)).card ≤
      (Fintype.piFinset T).card := by
    apply card_le_card_of_injOn φ
    · intro Q hQ
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hQ
      exact Fintype.mem_piFinset.mpr fun j => mem_image.mpr ⟨_, y.2.property, (hh y hy j).symm⟩
    intro Q hQ Q' hQ' e
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hQ
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hQ'
    apply directions hp ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    intro j
    have eq := (code h x).symm.injective (congrFun e j)
    change word y (g (P (f j))) = word z (g (P (f j))) at eq
    rwa [hf] at eq
  rw [Fintype.card_piFinset] at sub
  refine (Nat.cast_le.mpr sub).trans ?_
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _ : Fin b, L := by
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hl _ (hm j))
    _ = _ := by simp

lemma records_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W)
    (hh : h ∈ ball S W) (B : Finset V) (g : Perm V) :
    (univ.image (recKey (S:=S) (W:=W) (A:=A) B g h)).card ≤
      (ball S (30 * W)).card * (Fintype.card V) ^ B.card := by
  have hc : univ.image (recKey (S:=S) (W:=W) (A:=A) B g h) ⊆
      ball S (30 * W) ×ˢ (univ : Finset (↥B → V)) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    have hx : word x ∈ ball S W := x.1.property
    have hy : x.2.val ∈ ball S W := ha x.2.property
    exact mem_product.mpr ⟨ball_mono (by omega : W + W + W ≤ 30 * W)
      (WordBall.mul_mem (WordBall.mul_mem hx hh) (WordBall.inv_mem hs hy)), mem_univ _⟩
  simpa only [card_product, card_univ, Fintype.card_fun, Fintype.card_coe] using card_le_card hc

end
end PolyDiam.Deferred

end

-- PolySecond
section

/-! # The conditional second moment, A23 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma average_word (f : Perm V → ℝ) :
    Mean.uniform.E (fun x : Sample S W A => f (word x)) =
      (Mean.law (Five.ballLaw S W)).E f := by
  rw [Mean.all]
  simp only [Sample, word, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,← mul_sum,
    Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, Mean.E, Mean.law, Five.ballLaw,
    ite_mul, zero_mul,← sum_filter, filter_mem_eq_inter, univ_inter,← mul_sum]
  rw [show (∑ x : ↥(ball S W), f x.val) = ∑ x ∈ ball S W, f x from Finset.sum_attach _ _]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=↥A))
  rw [Fintype.card_coe] at hp
  have hn : 0 < ((ball S W).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, one_mem S W⟩)
  field_simp

/-- The quotient given by `(word y)⁻¹ * word x`. -/
def quotient (x y : Sample S W A) := (word y)⁻¹ * word x

/-- The numerical second used in the deferred estimate. -/
def second (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) [Nonempty ↥A]
    (B : Finset V) (v : Row V s) (h g : Perm V) :=
  Mean.uniform.E fun x : Sample S W A =>
    (draw (recKey B g h) x).E fun y =>
      (corr v v (g⁻¹ * quotient x y * g)) ^ 2

/--
The work row given by `(Mean.law (Five.ballLaw S W)).E fun d => corr v (u (onTuple i (d * g)
P)) (d * g)`.
-/
def workRow (S : Finset (Perm V)) (W : ℕ) (g : Perm V) (P : Tuple V i)
    (v : Row V s) (u : Rows V i s) :=
  (Mean.law (Five.ballLaw S W)).E fun d =>
    corr v (u (onTuple i (d * g) P)) (d * g)

/--
The output cost given by `(Mean.law (Five.ballLaw S W)).E fun d => energy (u (onTuple i (d *
g) P))`.
-/
def outputCost (S : Finset (Perm V)) (W : ℕ) (g : Perm V)
    (P : Tuple V i) (u : Rows V i s) :=
  (Mean.law (Five.ballLaw S W)).E fun d => energy (u (onTuple i (d * g) P))

lemma second_nn (v : Row V s) :
    0 ≤ second S W A B v h g :=
  Mean.nonneg _ fun _ => Mean.nonneg _ fun _ => sq_nonneg _

lemma output_nn (u : Rows V i s) :
    0 ≤ outputCost S W g P u :=
  Mean.nonneg _ fun _ => sum_nonneg fun _ _ => sq_nonneg _

lemma pay (hp : Split P R B)
    (he : ∀ j, (onTuple b g R) j ∈ E.image h)
    {L : ℝ} (hl : ∀ z ∈ E, ((A.image fun a => a z).card : ℝ) ≤ L)
    (v : Row V s) (u : Rows V i s) :
    workRow S W g P v u ^ 4 ≤
      outputCost S W g P u ^ 2 * (L ^ b * second S W A B v h g) := by
  let a (x : Sample S W A) (z : Fin s → V) := v (postperm (Fin s) (word x * g)⁻¹ z)
  have aux (x : Sample S W A) :
      (∑ z, a x z * u (output P g x) z) =
        corr v (u (output P g x)) (word x * g) := by
    have h1 : postperm (Fin s) (1 : Perm V) = 1 := Equiv.ext fun _ => rfl
    simpa only [one_mul, h1, Perm.one_apply] using (corr_shift v (u (output P g x)) 1 (word x *
      g)).symm
  have aux' (x y : Sample S W A) :
      (∑ z, a x z * a y z) = corr v v (g⁻¹ * quotient x y * g) := by
    rw [show g⁻¹ * quotient x y * g = (word y * g)⁻¹ * (word x * g) by
      simp only [quotient, mul_inv_rev, mul_assoc]]
    exact (corr_shift v v (word y * g)⁻¹ (word x * g)).symm
  have hh := fourth (recKey B g h) (output P g) a u (pool_labels hp he hl)
  simp_rw [aux, aux'] at hh
  unfold workRow outputCost
  rw [← average_word (A:=A),← average_word (A:=A)]
  exact hh

end
end PolyDiam.Deferred

end

-- PolyGated
section

/-! # Averaging over the auxiliary permutation -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

/-- The numerical gated used in the deferred estimate. -/
def gated (p q : Prob V) (E : Finset V) (R : Tuple V b)
    (F : Perm V → Perm V → ℝ) :=
  (Mean.law p).E fun h => (Mean.law q).E fun g =>
    ManyStep.gate (E.image h) (onTuple b g R) * F h g

lemma reverse_mass (p : Prob V) (P Q : Tuple V b) : p.reverse.imageMass P Q = p.imageMass Q P := by
  symm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
  have hiff : onTuple b g⁻¹ P = Q ↔ onTuple b g Q = P :=
    ((onTuple b g).symm_apply_eq).trans eq_comm
  simp only [Equiv.inv_apply, Prob.reverse, inv_inv, hiff]

lemma input_mass (hp : Five.Close p b ((1 : ℝ) / 2)) (E : Finset V) (R : Tuple V b) :
    rho b E / 2 ≤ (Mean.law p).E (fun h => ManyStep.gate (E.image h) R) := by
  have hn : (0 : ℝ) < Fintype.card (Tuple V b) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨R⟩)
  simp only [Family.gate_image]
  rw [← reverse_E p (fun g => ManyStep.gate E (onTuple b g R)), Mean.expectation,
    Prob.E_image p.reverse R (ManyStep.gate E),← unif_gate E R, Mean.expectation,
    Prob.E_unif R (ManyStep.gate E), sum_div]
  apply sum_le_sum
  intro Q _
  rw [reverse_mass, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (gate_range _ _).1
  have hh := (abs_le.mp (hp Q R)).1
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
  linarith only [hh]

lemma average_pay (hp : Split P R B) (he : b ≤ E.card)
    (hc : Five.Close p b ((1 : ℝ) / 2))
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ z ∈ E, ((A.image fun a => a z).card : ℝ) ≤ L)
    (v : Row V s) (u : Rows V i s) :
    ((Mean.law p).E fun g => workRow S W g P v u) ^ 4 ≤
      ((Mean.law p).E fun g => outputCost S W g P u) ^ 2 *
        ((2 * L ^ b / rho b E) * gated p p E R (second S W A B v)) := by
  let μ := Mean.law p
  let F (g h : Perm V) := ManyStep.gate (E.image h) (onTuple b g R)
  let H (g : Perm V) := μ.E fun h => F g h * second S W A B v h g
  have hρ := rho_pos E he
  have hx : gated p p E R (second S W A B v) = μ.E H := μ.swap μ _
  rw [hx,← Mean.left]
  refine average_fourth μ _ _ _ (fun g => output_nn _) (fun g =>
    mul_nonneg (by positivity) (μ.nonneg fun h => mul_nonneg (gate_range _ _).1 (second_nn _))) ?_
  intro g
  let w := workRow S W g P v u
  let C := outputCost S W g P u
  have hpt (h : Perm V) :
      F g h * w ^ 4 ≤ (C ^ 2 * L ^ b) * (F g h * second S W A B v h g) := by
    unfold F ManyStep.gate
    split
    · rename_i hh
      rw [one_mul, one_mul, mul_assoc]
      exact pay hp hh hl v u
    · simp
  have ht := μ.mono hpt
  rw [Mean.right, Mean.left] at ht
  have hy : rho b E / 2 * w ^ 4 ≤ (C ^ 2 * L ^ b) * H g :=
    (mul_le_mul_of_nonneg_right (input_mass hc E (onTuple b g R)) (by positivity)).trans ht
  change w ^ 4 ≤ C ^ 2 * (2 * L ^ b / rho b E * H g)
  apply (mul_le_mul_iff_right₀ (half_pos hρ)).mp
  exact hy.trans_eq (by field_simp)

end
end PolyDiam.Deferred

end

-- PolyRows
section

/-! # Putting all rows under the same law -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma form_E (p : Prob V) (S : Finset (Perm V)) (W : ℕ) (v u : Rows V i s) :
    form i s (p.thenP (Five.ballLaw S W)) v u =
      ∑ P, (Mean.law p).E fun g => workRow S W g P (v P) u := by
  rw [ManyStep.form, Prob.E_thenP]
  change (Mean.law p).E (fun g => (Mean.law (Five.ballLaw S W)).E
    (fun d => ∑ P, corr (v P) (u (onTuple i (d * g) P)) (d * g))) = _
  simp_rw [Mean.through]
  rfl

lemma output_total (p : Prob V) (S : Finset (Perm V)) (W : ℕ) (u : Rows V i s) :
    (∑ P, (Mean.law p).E fun g => outputCost S W g P u) =
    ∑ P, energy (u P) := by
  simp only [outputCost,← Mean.through]
  have he (d g : Perm V) :
      (∑ P, energy (u (onTuple i (d * g) P))) = ∑ P, energy (u P) :=
    Equiv.sum_comp (onTuple i (d * g)) (fun P => energy (u P))
  simp only [he, Mean.const]

theorem row_bound (hb : b ≤ i) (he : b ≤ E.card) (hc : Five.Close p b ((1 : ℝ) / 2))
    {L δ : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (hl : ∀ z ∈ E, ((A.image fun a => a z).card : ℝ) ≤ L)
    (hsec : ∀ (P : Tuple V i) (R : Tuple V b) (B : Finset V), Split P R B →
      ∀ v : Row V s, harmonic prefixRow P v →
      2 * L ^ b / rho b E * gated p p E R (second S W A B v) ≤ δ ^ 4 * energy v ^ 2) :
    RowBound i s (p.thenP (Five.ballLaw S W)) δ := by
  intro v u hh hv hu
  let X (P : Tuple V i) := (Mean.law p).E fun g => workRow S W g P (v P) u
  let Y (P : Tuple V i) := (Mean.law p).E fun g => outputCost S W g P u
  have hy (P) : 0 ≤ Y P := Mean.nonneg _ fun _ => output_nn _
  have hz (P) : 0 ≤ energy (v P) := sum_nonneg fun _ _ => sq_nonneg _
  have hxy (P) : (X P) ^ 2 ≤ Y P * (δ ^ 2 * energy (v P)) := by
    obtain ⟨R, B, hs⟩ := split_prefix P hb
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hy P) (mul_nonneg (sq_nonneg _) (hz P)))).mp
    rw [← pow_mul, mul_pow, mul_pow,← pow_mul]
    exact (average_pay hs he hc hL hl (v P) u).trans
      (mul_le_mul_of_nonneg_left (hsec P R B hs _ (hh P)) (sq_nonneg _))
  apply (sq_le_sq₀ (abs_nonneg _) hd).mp
  rw [sq_abs, form_E]
  refine (sum_sq X Y _ hy (fun P => mul_nonneg (sq_nonneg _) (hz P)) hxy).trans ?_
  have hu' : ∑ P, Y P ≤ 1 := (output_total p S W u).trans_le hu
  have hv' : ∑ P, δ ^ 2 * energy (v P) ≤ δ ^ 2 := by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) hv
  exact le_trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hz _)) hu') hv'

end
end PolyDiam.Deferred

end

-- PolyFour
section

/-! # The four suffix lists on page A24 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

/-- The pair functions of type `(Fin s → V) × (Fin s → V)`. -/
abbrev Pair (V : Type) (s : ℕ) := (Fin s → V) × (Fin s → V)
/-- The four given by `Pair V s × Pair V s`. -/
abbrev Four (V : Type) (s : ℕ) := Pair V s × Pair V s

/-- The pair term given by `v x.1 * v x.2`. -/
def pairTerm (v : Row V s) (x : Pair V s) := v x.1 * v x.2
/-- The factor given by `pairTerm v x.1 * pairTerm v x.2`. -/
def factor (v : Row V s) (x : Four V s) := pairTerm v x.1 * pairTerm v x.2

/-- The fits given by `if postperm (Fin s) a x.1 = x.2 then 1 else 0`. -/
def fits (a : Perm V) (x : Pair V s) : ℝ :=
  if postperm (Fin s) a x.1 = x.2 then 1 else 0

/-- The both given by `fits a x.1 * fits a x.2`. -/
def both (a : Perm V) (x : Four V s) := fits a x.1 * fits a x.2

lemma corr_pairs (v : Row V s) (a : Perm V) :
    corr v v a = ∑ x, pairTerm v x * fits a x := by
  rw [Fintype.sum_prod_type]
  simp only [pairTerm, fits, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,↓reduceIte]
  rfl

lemma corr_four (v : Row V s) (a : Perm V) :
    corr v v a ^ 2 = ∑ x, factor v x * both a x := by
  rw [corr_pairs, _root_.sq, sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by unfold factor both; dsimp; ring

/-- The numerical decision used in the deferred estimate. -/
def decision (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) [Nonempty ↥A]
    (B : Finset V) (z : Four V s) (h g : Perm V) :=
  Mean.uniform.E fun x : Sample S W A =>
    (draw (recKey B g h) x).E fun y => both (g⁻¹ * quotient x y * g) z

lemma decision_unit (z : Four V s) :
    |decision S W A B z h g| ≤ 1 := by
  refine (Mean.abs_le _ _).trans (Mean.bounded _ fun _ => ?_)
  refine (Mean.abs_le _ _).trans (Mean.bounded _ fun _ => ?_)
  unfold both fits
  split <;> split <;> norm_num

lemma second_four (v : Row V s) :
    second S W A B v h g = ∑ z, factor v z * decision S W A B z h g := by
  simp only [second, corr_four, Mean.through, Mean.left, decision]

lemma gated_four (v : Row V s) (q : Prob V) :
    gated p q E R (second S W A B v) =
      ∑ z, factor v z * gated p q E R (decision S W A B z) := by
  simp only [gated, second_four, mul_sum, Mean.through]
  apply sum_congr rfl
  intro z _
  rw [← Mean.left]
  apply Mean.congr
  intro h
  rw [← Mean.left]
  apply Mean.congr
  intro g
  ring

omit [DecidableEq V] in
lemma factor_sum (v : Row V s) :
    (∑ z, |factor v z|) ≤ (Fintype.card V : ℝ) ^ (2 * s) * energy v ^ 2 := by
  have h₁ : (∑ z, |v z|) ^ 2 ≤ (Fintype.card V : ℝ) ^ s * energy v := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin s → V => (1 : ℝ)) (fun z => |v z|)
    simpa [Fintype.card_fun, energy] using hh
  have h₂ : ∑ z, |pairTerm v z| = (∑ z, |v z|) ^ 2 := by
    rw [Fintype.sum_prod_type, _root_.sq]
    simp only [pairTerm, abs_mul,← mul_sum,← sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [factor, abs_mul,← mul_sum,← sum_mul, h₂]
  rw [← _root_.sq, mul_comm 2 s, pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h₁ 2

end
end PolyDiam.Deferred

end

-- PolySeen
section

/-! # What a term in the second moment reads -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

/-- The coords given by `univ.image x.1 ∪ univ.image x.2`. -/
def coords (x : Pair V s) := univ.image x.1 ∪ univ.image x.2

/-- The seen given by `B ∪ (coords x.1 ∪ coords x.2)`. -/
def seen (B : Finset V) (x : Four V s) := B ∪ (coords x.1 ∪ coords x.2)

omit [Fintype V] in
lemma coords_le (x : Pair V s) : (coords x).card ≤ s + s := by
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add (by simpa using (card_image_le (f:=x.1) (s:=univ)))
    (by simpa using (card_image_le (f:=x.2) (s:=univ)))

omit [Fintype V] in
lemma seen_le (x : Four V s) : (seen B x).card ≤ B.card + 4 * s := by
  have h := (card_union_le _ _).trans (Nat.add_le_add (coords_le x.1) (coords_le x.2))
  exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (by omega :
    (coords x.1 ∪ coords x.2).card ≤ 4 * s))

omit [Fintype V] [DecidableEq V] in
lemma fits_iff (a g : Perm V) (x : Pair V s) :
    postperm (Fin s) (g⁻¹ * a * g) x.1 = x.2 ↔ ∀ l, a (g (x.1 l)) = g (x.2 l) := by
  rw [funext_iff]
  exact forall_congr' fun _ => g.symm_apply_eq

omit [Fintype V] in
lemma fits_congr (a g g' : Perm V) (x : Pair V s)
    (e : ∀ y ∈ coords x, g y = g' y) :
    fits (g⁻¹ * a * g) x = fits (g'⁻¹ * a * g') x := by
  unfold fits
  have e₁ (l) := e _ (mem_union.mpr (Or.inl (mem_image_of_mem x.1 (mem_univ l))))
  have e₂ (l) := e _ (mem_union.mpr (Or.inr (mem_image_of_mem x.2 (mem_univ l))))
  simp only [fits_iff, e₁, e₂]

omit [Nonempty ↥A] in
lemma rec_congr {g' : Perm V} (e : ∀ y ∈ B, g y = g' y) :
    recKey (S:=S) (W:=W) (A:=A) B g h = recKey B g' h := by
  funext x
  exact Prod.ext rfl (funext fun y => congrArg (word x) (e _ y.property))

lemma decision_congr (z : Four V s) (h g g' : Perm V)
    (e : ∀ y ∈ seen B z, g y = g' y) :
    decision S W A B z h g = decision S W A B z h g' := by
  have e₀ : ∀ y ∈ B, g y = g' y := fun y hy => e y (mem_union_left _ hy)
  have e₁ : ∀ y ∈ coords z.1, g y = g' y :=
    fun y hy => e y (mem_union_right _ (mem_union_left _ hy))
  have e₂ : ∀ y ∈ coords z.2, g y = g' y :=
    fun y hy => e y (mem_union_right _ (mem_union_right _ hy))
  simp only [decision, rec_congr e₀, both, fits_congr _ g g' z.1 e₁, fits_congr _ g g' z.2 e₂]

lemma fresh_pair (hp : Split P R B) (v : Row V s) (hv : harmonic prefixRow P v)
    (z : Pair V s) (hz : pairTerm v z ≠ 0) (j : Fin b) : R j ∉ coords z := by
  obtain ⟨l, hl⟩ := hp.hide j
  have h (x : Fin s → V) (hx : v x ≠ 0) : R j ∉ univ.image x := by
    have hval : valid (prefixRow P) x := by_contra fun h => hx (hv.1 x h)
    intro hr
    obtain ⟨a, _, ha⟩ := mem_image.mp hr
    exact hval.2 a l (ha.trans hl.symm)
  exact fun he => (mem_union.mp he).elim (h _ (left_ne_zero_of_mul hz))
    (h _ (right_ne_zero_of_mul hz))

lemma fresh_seen (hp : Split P R B) (v : Row V s) (hv : harmonic prefixRow P v)
    (z : Four V s) (hz : factor v z ≠ 0) (j : Fin b) : R j ∉ seen B z := by
  intro he
  rcases mem_union.mp he with h|h
  · exact hp.apart j h
  exact (mem_union.mp h).elim (fresh_pair hp v hv _ (left_ne_zero_of_mul hz) j)
    (fresh_pair hp v hv _ (right_ne_zero_of_mul hz) j)

end
end PolyDiam.Deferred

end

-- PolyTest
section

/-! # Reduction to bounded tests on the observed positions -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

theorem comparison {m : ℕ} {δ : ℝ} (hp : Split P R B)
    (hm : i - b + 4 * s ≤ m) (hd : 0 ≤ δ) (ht : TestBound p E b m δ)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    gated p p E R (second S W A B v) ≤
      gated p (Prob.unif V) E R (second S W A B v) +
      (Fintype.card V : ℝ) ^ (2 * s) * energy v ^ 2 * (rho b E * δ) := by
  have he : 0 ≤ rho b E * δ := mul_nonneg (rho_nn _) hd
  rw [gated_four, gated_four,← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_sum v) he)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  by_cases hz : factor v z = 0
  · simp [hz]
  have hu : (seen B z).card ≤ m := (seen_le _).trans (by rwa [hp.size])
  have hx := ht R (seen B z) hu (fresh_seen hp v hv z hz) (decision S W A B z)
    (fun _ _ => decision_unit _) (decision_congr z)
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end
end PolyDiam.Deferred

end

-- PolyIdentity
section

/-! # The probability of a repeated word on page A26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma draw_self (r : Sample S W A → Perm V × (↥B → V)) :
    Mean.uniform.E (fun x => (draw r x).E fun y => if x = y then (1 : ℝ) else 0) =
    (univ.image r).card / ((ball S W).card * (A.card : ℝ)) := by
  rw [Mean.all]
  have he (x) : (draw r x).E (fun y => if x = y then (1 : ℝ) else 0) =
      ((pool r x).card : ℝ)⁻¹ := by
    rw [draw_E]
    simp [own]
  simp_rw [he]
  rw [show (∑ x, ((pool r x).card : ℝ)⁻¹) = ((univ.image r).card : ℝ) from class_sum univ r]
  simp only [Sample, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]

/-- The numerical diagonal used in the deferred estimate. -/
def diagonal (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V))
    (m : ℕ) : ℝ :=
  ((ball S (30 * W)).card : ℝ) * (Fintype.card V : ℝ) ^ m / ((ball S W).card * (A.card : ℝ))

lemma identity_bound (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W) (hh : h ∈ ball S W) :
    Mean.uniform.E (fun x : Sample S W A => (draw (recKey B g h) x).E fun y =>
      if x = y then (1 : ℝ) else 0) ≤ diagonal S W A B.card := by
  rw [draw_self]
  exact div_le_div_of_nonneg_right (by exact_mod_cast records_count hs ha hh B g) (by positivity)

end
end PolyDiam.Deferred

end

end

-- PolyConditionalMixing.lean
section

-- PolyReference
section

/-! # Uniform relabelling on the complement of a prefix -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

/-- The room data used by `Deferred`, carrying `slots`, `pos`, `logN`, `tauLog`, `lower`. -/
structure Room (n i s : ℕ) : Prop where
  slots : n + 8 * s ≤ 4 * (n-i)
  pos : 0 < n
  logN : 10000 ≤ log n
  tauLog : 100 ≤ tau * log n
  lower : 1 ≤ s
  upper : (s : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10000)

/-- The saving given by `(n : ℝ) ^ (-tau * (s : ℝ) / 1000)`. -/
def saving (n s : ℕ) := (n : ℝ) ^ (-tau * (s : ℝ) / 1000)

lemma move_on (P : Tuple V i) (a : Perm ↥(Complement.outside P)) (j : Fin i) :
    (Perm.ofSubtype a) (P j) = P j :=
  Perm.ofSubtype_apply_of_not_mem a (fun he => Complement.mem_outside.mp he j rfl)

lemma move_gate (hp : Split P R B) (a : Perm ↥(Complement.outside P)) (g : Perm V) :
    onTuple b (g * Perm.ofSubtype a) R = onTuple b g R := by
  apply Function.Embedding.ext
  intro j
  change g (Perm.ofSubtype a (R j)) = g (R j)
  obtain ⟨l, hl⟩ := hp.hide j
  rw [← hl, move_on]

omit [Nonempty ↥A] in
lemma move_key (hp : Split P R B) (a : Perm ↥(Complement.outside P)) (g h : Perm V) :
    recKey (S:=S) (W:=W) (A:=A) B (g * Perm.ofSubtype a) h = recKey B g h := by
  apply rec_congr
  intro x hx
  obtain ⟨j, rfl⟩ := hp.inside x hx
  rw [Perm.mul_apply, move_on]

omit [Nonempty ↥A] in
lemma reference_pair (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30 * W))
    (v : Row V s) (hv : harmonic prefixRow P v) (g : Perm V)
    (x y : Sample S W A) (he : code h y = code h x) :
    (Mean.law (Prob.unif ↥(Complement.outside P))).E (fun a =>
      corr v v ((g * Perm.ofSubtype a)⁻¹ * quotient x y * (g * Perm.ofSubtype a)) ^ 2) ≤
    ((if x = y then (1 : ℝ) else 0) + saving (Fintype.card V) s) * energy v ^ 2 := by
  by_cases e : x = y
  · subst y
    have hi : postperm (Fin s) (1 : Perm V) = 1 := Equiv.ext fun _ => rfl
    simp only [quotient, inv_mul_cancel, mul_one, corr, hi, Perm.one_apply,← _root_.sq, Mean.const,
      ↓reduceIte]
    have hsaving : 0 ≤ saving (Fintype.card V) s := by
      unfold saving
      positivity
    exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right hsaving)
  have hm := WordBall.quotient_mem hs (a:=word x) (b:=word y) x.1.property y.1.property
  have hn : quotient x y ≠ 1 := by
    intro hz
    have hy : word y = word x := inv_mul_eq_one.mp hz
    exact e (code_word he hy).symm
  have hu : (fixed (quotient x y) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1-tau) :=
    le_of_not_ge fun hall => hf ⟨_, ball_mono (by omega : 2 * W ≤ 30 * W) hm, hn, hall⟩
  rw [ite_eq_right e, zero_add]
  exact Arrow.ambient hv g _ hr.slots hr.pos (by norm_num [tau]) (by norm_num [tau])
    hr.logN hr.tauLog hr.lower hr.upper hu

lemma reference_fibre (hp : Split P R B) (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30 * W))
    (ha : A ⊆ ball S W) (hh : h ∈ ball S W)
    (v : Row V s) (hv : harmonic prefixRow P v) (g : Perm V) :
    (Mean.law (Prob.unif ↥(Complement.outside P))).E (fun a =>
      second S W A B v h (g * Perm.ofSubtype a)) ≤
    (diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2 := by
  let H (x y : Sample S W A) :=
    ((if x = y then (1 : ℝ) else 0) + saving (Fintype.card V) s) * energy v ^ 2
  simp only [second, move_key hp]
  rw [Mean.swap]
  apply le_trans (b:=Mean.uniform.E fun x => (draw (recKey B g h) x).E (H x))
  · apply Mean.mono
    intro x
    rw [Mean.swap]
    apply Mean.mono_on
    intro y hy
    exact reference_pair hr hs hf v hv g x y (congrArg Prod.fst (draw_only hy))
  · simp only [H, Mean.right, Mean.add, Mean.const]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (identity_bound hs ha hh) _) (sq_nonneg _)

end
end PolyDiam.Deferred

end

-- PolyReferenceMean
section

/-! # Averaging over the reference experiment -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma unif_shift (a : Perm V) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E (fun g => F (g * a)) = (Mean.law (Prob.unif V)).E F :=
  Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl

lemma insert_shift (P : Tuple V i) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E F =
    (Mean.law (Prob.unif V)).E fun g =>
      (Mean.law (Prob.unif ↥(Complement.outside P))).E fun a => F (g * Perm.ofSubtype a) := by
  rw [Mean.swap]
  simp_rw [unif_shift, Mean.const]

theorem reference_mean (hp : Split P R B) (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30 * W))
    (ha : A ⊆ ball S W) (hw : p.Supported S W)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    gated p (Prob.unif V) E R (second S W A B v) ≤
    rho b E * ((diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2) := by
  let C := (diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2
  unfold gated
  conv_rhs => rw [← (Mean.law p).const (rho b E * C)]
  apply Mean.mono_on
  intro h hh
  rw [insert_shift P]
  refine le_trans (b:=(Mean.law (Prob.unif V)).E fun g =>
    ManyStep.gate (E.image h) (onTuple b g R) * C) ?_ ?_
  · apply Mean.mono
    intro g
    simp only [move_gate hp]
    rw [Mean.left]
    exact mul_le_mul_of_nonneg_left (reference_fibre hp hr hs hf ha (hw _ hh) v hv g)
      (gate_range _ _).1
  rw [Mean.right, unif_gate, Family.rho_image]

end
end PolyDiam.Deferred

end

-- PolyDiagonal
section

/-! # No stronger preliminary volume estimate is needed in A26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}

variable {m n : ℕ} {T ρ : ℝ}

lemma diagonal_price (hn : 1 ≤ (n : ℝ)) (hρ : ρ ≤ (1 : ℝ) / 1000)
    (hT : (1 - 1 / 100000000) * (k : ℝ) ≤ T) (hm : (m : ℝ) ≤ 4 / 5 * (k : ℝ)) :
    ((n : ℝ) ^ T) ^ (1 + ρ) * (n : ℝ) ^ m / ((n : ℝ) ^ T * ((n : ℝ) ^ T) ^ ((99 : ℝ) / 100)) ≤
      (n : ℝ) ^ (-(k : ℝ) / 10) := by
  have hp := zero_lt_one.trans_le hn
  have ht : 0 ≤ T := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1-1 / 100000000)
    (Nat.cast_nonneg _)).trans hT
  rw [← rpow_mul hp.le,← rpow_mul hp.le,← rpow_natCast (n : ℝ) m,
    ← rpow_add hp,← rpow_add hp,← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [hm, hT, mul_le_mul_of_nonneg_left hρ ht, Nat.cast_nonneg (α:=ℝ) k]

lemma diagonal_small (h : Frame S)
    (hk : 100000000 ≤ k) (hkn : 2 * k ≤ Fintype.card V) (hp : ExactAt S W k)
    (hρ : ρ ≤ (1 : ℝ) / 1000)
    (hg : ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ))
    (ha : ((ball S W).card : ℝ) ^ ((99 : ℝ) / 100) ≤ A.card)
    (hm : m ≤ k - k / 4) :
    diagonal S W A m ≤ (Fintype.card V : ℝ) ^ (-(k : ℝ) / 10) := by
  let n := Fintype.card V
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) h.nine_le)
  have hb : 0 < ((ball S W).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_, one_mem S W⟩)
  have he : (n : ℝ) ^ (exponent S W) = ((ball S W).card : ℝ) := by
    have hl : 0 < log n := h.pos
    change (n : ℝ) ^ (log (ball S W).card / log n) = _
    rw [rpow_def_of_pos (zero_lt_one.trans_le hn), mul_div_cancel₀ _ hl.ne', exp_log hb]
  have hm' : (m : ℝ) ≤ 4 / 5 * (k : ℝ) := by
    have hi : 5 * (m : ℝ) ≤ 4 * k := by exact_mod_cast (show 5 * m ≤ 4 * k by omega)
    linarith only [hi]
  have ht := hp.volume h (by omega) le_rfl hkn
  have hw := diagonal_price hn hρ ht hm'
  rw [he] at hw
  refine le_trans ?_ hw
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hg (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left ha hb.le)

/-- The rate given by `(n : ℝ) ^ (-tau * (s : ℝ) / 8000)`. -/
def rate (n s : ℕ) : ℝ := (n : ℝ) ^ (-tau * (s : ℝ) / 8000)
/-- The list size given by `(n : ℝ) ^ ((1 : ℝ) / 10 ^ 180)`. -/
def listSize (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 10 ^ 180)

lemma other_costs (hn : 1 ≤ (n : ℝ)) (hs : 100000 * s ≤ k) :
    (n : ℝ) ^ (-(k : ℝ) / 10) ≤ saving n s ∧
    (n : ℝ) ^ (2 * s) * (n : ℝ) ^ (-(k : ℝ) / 100) ≤ saving n s := by
  have h₁ : 100000 * (s : ℝ) ≤ k := by exact_mod_cast hs
  rw [← rpow_natCast (n : ℝ) (2 * s),← rpow_add (zero_lt_one.trans_le hn)]
  push_cast
  unfold saving tau
  constructor <;> apply rpow_le_rpow_of_exponent_le hn <;>
    linarith only [h₁, Nat.cast_nonneg (α:=ℝ) s]

end
end PolyDiam.Deferred

end

-- PolyRate
section

/-! # A constant number of copies suffices in A26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}

variable {n : ℕ}

lemma all_costs (hn : 1 ≤ (n : ℝ)) (hL : 100000 ≤ tau * log n)
    (hs : 1 ≤ s) (hb : b ≤ 200000 * s) :
    6 * (listSize n) ^ b * saving n s ≤ rate n s ^ 4 := by
  have hp := zero_lt_one.trans_le hn
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm : 6 ≤ (n : ℝ) ^ (tau * s / 4000) := by
    rw [rpow_def_of_pos hp]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) s),
      hs']) (add_one_le_exp _)
  have hb' : (b : ℝ) ≤ 200000 * s := by exact_mod_cast hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (show 0 ≤ listSize n ^ b by unfold listSize; positivity))
    (show 0 ≤ saving n s by unfold saving; positivity)).trans ?_
  unfold saving rate listSize
  rw [← rpow_mul_natCast hp.le,← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hn
  push_cast
  unfold tau
  linarith only [hb', hs']

/-- The copies given by `10 ^ 175`. -/
def copies : ℕ := 10 ^ 175

lemma rate_ge (hn : 1 ≤ (n : ℝ)) (hs : s ≤ k) :
    (n : ℝ) ^ (-100 * (k : ℝ)) ≤ rate n s := by
  apply rpow_le_rpow_of_exponent_le hn
  unfold tau
  linarith only [show (s : ℝ) ≤ k by exact_mod_cast hs, Nat.cast_nonneg (α:=ℝ) s]

lemma power_rate (hn : 1 ≤ (n : ℝ)) (hs : k ≤ 200000 * s) :
    (rate n s) ^ copies * (n : ℝ) ^ (k + s) ≤ (n : ℝ) ^ (-100 * ((k + s : ℕ) : ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have hk : (k : ℝ) ≤ 200000 * s := by exact_mod_cast hs
  unfold rate
  rw [← rpow_mul_natCast hp.le,← rpow_natCast (n : ℝ) (k + s),← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hn
  unfold tau copies
  push_cast
  linarith only [hk, Nat.cast_nonneg (α:=ℝ) s]

lemma pay_all {u x d e m w q t L Y : ℝ} (hw : 0 < w) (hl : 0 ≤ L)
    (h₁ : u ≤ x + m * Y ^ 2 * (w * e)) (h₂ : x ≤ w * ((d + q) * Y ^ 2))
    (h₃ : d ≤ q) (h₄ : m * e ≤ q) (h₅ : 6 * L * q ≤ t ^ 4) :
    2 * L / w * u ≤ t ^ 4 * Y ^ 2 := by
  have hh : u ≤ 3 * q * Y ^ 2 * w := by
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_right h₃ (show 0 ≤ Y ^ 2 * w by positivity),
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ Y ^ 2 * w by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (div_nonneg (by positivity) hw.le)).trans
  rw [show 2 * L / w * (3 * q * Y ^ 2 * w) = 6 * L * q * Y ^ 2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)

end
end PolyDiam.Deferred

end

-- PolyRoom
section

/-! # Room for the hidden positions and suffix -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}

theorem room_n (h : Frame S) (hk : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V)) :
    12 * k ≤ Fintype.card V := by
  let n := Fintype.card V
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  have hl : 100000000 ≤ log n := h.large
  have hu : 12 * PolyDiam.gate n ≤ n := by
    rw [PolyDiam.gate]
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_mul (by norm_num) (by positivity), log_rpow hp]
    linarith only [hl, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
  exact_mod_cast (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 12)).trans hu

lemma room (h : Frame S) (hL : 100000 ≤ tau * log (Fintype.card V))
    (hk : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (hi : i ≤ k) (hs : 1 ≤ s) (hs' : s ≤ k) :
    Room (Fintype.card V) i s := by
  have h₁ := room_n h hk
  exact ⟨by omega, by omega, by linarith only [h.large], by linarith only [hL],
    hs, (Nat.cast_le.mpr hs').trans hk⟩

lemma half_close (h : Frame S) (hp : Precise p k) (hk : 1 ≤ k) (hb : b ≤ k) :
    Five.Close p b ((1 : ℝ) / 2) := by
  intro x y
  refine (hp b hb x y).trans ?_
  have hn : 2 ≤ (Fintype.card V : ℝ) := by exact_mod_cast (le_trans (by decide : 2 ≤ 9) h.nine_le)
  refine le_trans (b:=(Fintype.card V : ℝ) ^ (-(1 : ℝ))) ?_ ?_
  · apply rpow_le_rpow_of_exponent_le (by linarith only [hn])
    linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  rw [rpow_neg (by positivity), rpow_one, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hn

lemma uniform_support (S : Finset (Perm V)) (W : ℕ) :
    (Five.ballLaw S W).Supported S W := by
  intro g hg
  by_contra he
  exact hg (ite_eq_right he)

lemma restore {q : Prob V} (hs : k ≤ 200000 * s) (hs' : s ≤ k)
    (hkn : k + s ≤ Fintype.card V) (hn : 1 ≤ (Fintype.card V : ℝ))
    (hp : Precise p k) (hw : p.Supported S W) (hq : q.Supported S W)
    (hh : ∀ j, k < j → j ≤ k + s → ∃ i t, i + t = j ∧ 1 ≤ t ∧
      RowBound i t (p.thenP q) (rate (Fintype.card V) s)) :
    ExactAt S ((2 * copies) * W) (k + s) := by
  have ht : 0 ≤ rate (Fintype.card V) s := by unfold rate; positivity
  have hu := ((precise_prefix hp).thenP q).weaken (rate_ge hn hs')
  have h := extend_general ht hu hh (by omega)
  rw [show 2 * copies * W = copies * (W + W) by ring]
  exact h.power ht (hw.thenP hq) hkn copies (by unfold copies; decide) (power_rate hn hs)

end
end PolyDiam.Deferred

end

-- PolyLonger
section

/-! # Revealing the last positions, A23–26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
variable {c : ℕ} {ρ : ℝ}

theorem longer_row (h : Sparse S U W k c ρ) (hρ : ρ ≤ (1 : ℝ) / 1000)
    (hL : 100000 ≤ tau * log (Fintype.card V))
    (ha : A ⊆ ball S W) (ha' : ((ball S W).card : ℝ) ^ ((99 : ℝ) / 100) ≤ A.card)
    (hl : ∀ y ∈ E, ((A.image fun a => a y).card : ℝ) ≤ listSize (Fintype.card V))
    (he : k / 4 ≤ E.card) (hp : Precise p k) (hw : p.Supported S W)
    (ht : TestBound p E (k / 4) (k - k / 4 + 4 * (k / 100000)) ((Fintype.card V : ℝ) ^ (-(k : ℝ) /
      100)))
    (hi : k / 4 ≤ i) (hi' : i ≤ k) :
    RowBound i (k / 100000) (p.thenP (Five.ballLaw S W)) (rate (Fintype.card V) (k / 100000)) := by
  let n := Fintype.card V
  let s := k / 100000
  have hf := h.frame
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) hf.nine_le)
  have hk := (mark_large hf).trans h.lower
  have hkn := room_n hf h.upper
  have hr := room hf hL h.upper hi' (by omega : 1 ≤ k / 100000) (by omega)
  have hd : 0 ≤ rate n s := by unfold rate; positivity
  have hl' : 0 ≤ listSize n := by unfold listSize; positivity
  apply row_bound hi he (half_close hf hp (by omega) (by omega)) hl' hd hl
  intro P R B hb v hv
  have h₁ := comparison (S:=S) (W:=W) (A:=A) hb (by omega : i-k / 4 + 4 * (k / 100000) ≤
    k-k / 4 + 4 * (k / 100000))
    (by positivity : 0 ≤ (n : ℝ) ^ (-(k : ℝ) / 100)) ht v hv
  have h₂ := reference_mean (E:=E) hb hr hf.symm h.few ha hw v hv
  obtain ⟨hu, h₄⟩ := other_costs hn (by unfold s; omega : 100000 * s ≤ k)
  have h₃ := (diagonal_small (m:=B.card) hf hk (by omega) h.precision hρ h.growth ha'
    (by rw [hb.size]; omega)).trans hu
  exact pay_all (rho_pos E he) (by unfold listSize; positivity) h₁ h₂ h₃ h₄
    (all_costs hn hL (by unfold s; omega : 1 ≤ s) (by unfold s; omega : k / 4 ≤ 200000 * s))

theorem longer (h : Sparse S U W k c ρ) (hρ : ρ ≤ (1 : ℝ) / 1000)
    (hL : 100000 ≤ tau * log (Fintype.card V))
    (ha : A ⊆ ball S W) (ha' : ((ball S W).card : ℝ) ^ ((99 : ℝ) / 100) ≤ A.card)
    (hl : ∀ y ∈ E, ((A.image fun a => a y).card : ℝ) ≤ listSize (Fintype.card V))
    (he : (Fintype.card V : ℝ) ^ ((49 : ℝ) / 100) ≤ E.card)
    (hp : Precise p k) (hw : p.Supported S W)
    (ht : TestBound p E (k / 4) (k - k / 4 + 4 * (k / 100000)) ((Fintype.card V : ℝ) ^ (-(k : ℝ) /
      100))) :
    ExactAt S ((2 * copies) * W) (k + k / 100000) := by
  have hf := h.frame
  have hn : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) hf.nine_le)
  have hk := (mark_large hf).trans h.lower
  have hkn := room_n hf h.upper
  have he' : k / 4 ≤ E.card := by
    have hh : PolyDiam.gate (Fintype.card V) ≤ (Fintype.card V : ℝ) ^ ((49 : ℝ) / 100) :=
      rpow_le_rpow_of_exponent_le hn (by norm_num)
    exact le_trans (Nat.div_le_self _ _) (Nat.cast_le (α:=ℝ) |>.mp (h.upper.trans (hh.trans he)))
  apply restore (by omega) (by omega) (by omega) hn hp hw (uniform_support S W)
  intro j hj hj'
  exact ⟨j-k / 100000, k / 100000, by omega, by omega,
    longer_row h hρ hL ha ha' hl he' hp hw ht (by omega) (by omega)⟩

end
end PolyDiam.Deferred

end

end

end BabaiDiameter
