/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Rooted.LeafSum

/-! Actual labeled tree products have an exact parent-directed form.
Combining the finite Penrose bound, uniform rows, and the true m! label
normalization yields a geometric anchored connected-coefficient bound. -/

@[expose] public section

namespace C183Rooted
noncomputable section
universe u

open Classical Finset C183Coeff C183Penrose in
/-- All the vertex indices in `Fin (m + 1)` except the root index zero. -/
def nonrootIndices (m : ℕ) : Finset (Fin (m+1)) := univ.erase 0

open Classical Finset C183Coeff C183Penrose in
theorem nonroot_index_iff (m : ℕ) (i : Fin (m + 1)) : i∈nonrootIndices m ↔ i≠0 := by
  simp [nonrootIndices]

open Classical Finset C183Coeff C183Penrose in
theorem nonroot_card (m : ℕ) : (nonrootIndices m).card=m := by
  unfold nonrootIndices
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

open Classical Finset C183Coeff C183Penrose in
/-- Order the two vertex indices so that the smaller index comes first. -/
def sortEndpoints {n : ℕ} (i j : Fin n) : IndexEdge n := if i<j then (i,j) else (j,i)

open Classical Finset C183Coeff C183Penrose in
theorem sorted_same_endpoints {n : ℕ} {i j a b : Fin n}
    (h : sortEndpoints i j = sortEndpoints a b) :
    (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  unfold sortEndpoints at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> tauto

open Classical Finset C183Coeff C183Penrose in
theorem native_sorted_adj {n : ℕ} {T : Edges n} (sub : T ⊆ indexEdges n)
    {i j : Fin n} (ad : (edgeGraph T).Adj i j) : sortEndpoints i j∈T := by
  unfold sortEndpoints
  by_cases lt : i<j
  · rw [ite_eq_left lt]
    exact ad.2.elim id (fun back=>(lt_asymm lt (mem_filter.mp (sub back)).2).elim)
  · rw [ite_eq_right lt]
    exact ad.2.elim (fun back=>(lt ((mem_filter.mp (sub back)).2)).elim) id

open Classical Finset C183Coeff C183Penrose in
theorem parent_edge_image_is_tree {m : ℕ} (T : ↥(treeSets (m + 1))) :
    (nonrootIndices m).image (fun i=>sortEndpoints ((nativeTreeCode T).parent i) i)=T.val := by
  have sub := mem_powerset.mp (mem_filter.mp T.property).1
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    apply native_sorted_adj sub
    exact ((nativeTreeCode T).exactAdj _ i).mpr
      (Or.inr ⟨(nonroot_index_iff m i).mp hi,rfl⟩)
  · intro h
    obtain ⟨i,j⟩ := e
    have lt : i<j := (mem_filter.mp (sub h)).2
    have ad : (edgeGraph T.val).Adj i j := ⟨ne_of_lt lt,Or.inl h⟩
    rcases ((nativeTreeCode T).exactAdj i j).mp ad with ⟨nr,pr⟩|⟨nr,pr⟩
    · exact mem_image.mpr ⟨i,(nonroot_index_iff m i).mpr nr,by simp [sortEndpoints,
        pr,not_lt_of_gt lt]⟩
    · exact mem_image.mpr ⟨j,(nonroot_index_iff m j).mpr nr,by simp [sortEndpoints,pr,lt]⟩

open Classical Finset C183Coeff C183Penrose in
theorem parent_edge_image_injective {m : ℕ} (T : ↥(treeSets (m + 1))) :
    Set.InjOn (fun i=>sortEndpoints ((nativeTreeCode T).parent i) i)
      (↑(nonrootIndices m) : Set (Fin (m+1))) := by
  intro i hi j hj eq
  rcases sorted_same_endpoints eq with h|h
  · exact h.2
  · have a := (nativeTreeCode T).decreases i ((nonroot_index_iff m i).mp hi)
    have b := (nativeTreeCode T).decreases j ((nonroot_index_iff m j).mp hj)
    rw [h.1] at a
    rw [h.2.symm] at b
    omega

variable {A : Type u} [Fintype A]

open Classical Finset C183Coeff C183Penrose in
/-- The absolute edge factor times the activity of the child label. -/
def attachment (f : A → A → ℝ) (v : A → ℝ) (a b : A) : ℝ := |f a b| *v b

open Classical Finset C183Coeff C183Penrose in
omit [Fintype A] in
theorem labeled_tree_weight_is_parent_product (f : A → A → ℝ) (v : A → ℝ)
    (fsym : ∀ a b, f a b = f b a) {m : ℕ} (T : ↥(treeSets (m + 1)))
    (z : A) (ys : ↥(nonrootIndices m) → A) :
    (∏ e∈T.val,|f (extendLabels (nonrootIndices m) z ys e.1)
                     (extendLabels (nonrootIndices m) z ys e.2)|)*
      ∏ i∈nonrootIndices m,v (extendLabels (nonrootIndices m) z ys i)=
        parentProduct (attachment f v) (nativeTreeCode T).parent (nonrootIndices m) z ys := by
  let lab := extendLabels (nonrootIndices m) z ys
  change (∏ e∈T.val,|f (lab e.1) (lab e.2)|)*_ = _
  have eq := congrArg (fun U : Edges (m+1) => ∏ e∈U,|f (lab e.1) (lab e.2)|)
    (parent_edge_image_is_tree T)
  rw [←eq,prod_image (parent_edge_image_injective T)]
  unfold parentProduct attachment
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold sortEndpoints
  split
  · rfl
  · change |f (lab i) (lab ((nativeTreeCode T).parent i))| *v (lab i)=_
    rw [fsym (lab i) (lab ((nativeTreeCode T).parent i))]

open Classical Finset C183Coeff C183Penrose in
/-- The factorial-normalized absolute connected coefficient with root label `z` and nonroot
weights `v`. -/
def rootedAbsoluteCoefficient (f : A → A → ℝ) (v : A → ℝ) (z : A) (m : ℕ) : ℝ :=
  (∑ ys : ↥(nonrootIndices m)→A,
    |∑ G : WholeConnected (m+1),∏ e∈G.val,
        f (extendLabels (nonrootIndices m) z ys e.1) (extendLabels (nonrootIndices m) z ys e.2)| *
      ∏ i∈nonrootIndices m,v (extendLabels (nonrootIndices m) z ys i))/(Nat.factorial m:ℝ)

open Classical Finset C183Coeff C183Penrose in
theorem rooted_absolute_coefficient_nonneg (f : A → A → ℝ) (v : A → ℝ)
    (vn : ∀ b, 0 ≤ v b) (z : A) (m : ℕ) :
    0≤rootedAbsoluteCoefficient f v z m := by
  unfold rootedAbsoluteCoefficient
  apply div_nonneg _ (by positivity)
  exact sum_nonneg (fun _ _=>mul_nonneg (abs_nonneg _) (prod_nonneg (fun _ _=>vn _)))

open Classical Finset C183Coeff C183Penrose in
theorem rooted_factorial_tree_row_bound (f : A → A → ℝ) (v : A → ℝ)
    (fsym : ∀ a b, f a b = f b a) (fc : ∀ a b, |1 + f a b| ≤ 1) (vn : ∀ b, 0 ≤ v b)
    {ρ : ℝ} (ρn : 0 ≤ ρ) (row : ∀ a, ∑ b : A, attachment f v a b ≤ ρ) (z : A) (m : ℕ) :
    rootedAbsoluteCoefficient f v z m≤Real.exp 1*(Real.exp 1*ρ)^m := by
  let S := nonrootIndices m
  let W (ys : ↥S→A) := ∏ i∈S,v (extendLabels S z ys i)
  let F (ys : ↥S→A) (e : IndexEdge (m+1)) := f (extendLabels S z ys e.1) (extendLabels S z ys e.2)
  have first (ys : ↥S→A) :
      |∑ G : WholeConnected (m+1),∏ e∈G.val,F ys e| *W ys≤
        ∑ T∈treeSets (m+1),(∏ e∈T,|F ys e|)*W ys := by
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right
      (signed_connected_spanning_tree_bound (Nat.zero_lt_succ _) (F ys) (fun e _=>fc _ _))
    exact prod_nonneg (fun _ _=>vn _)
  have tree (T : ↥(treeSets (m+1))) :
      (∑ ys : ↥S→A,(∏ e∈T.val,|F ys e|)*W ys)≤ρ^m := by
    have h := parent_label_mass_pays_row_power (attachment f v)
      (fun a b=>mul_nonneg (abs_nonneg _) (vn _)) ρn row
      (nativeTreeCode T).parent (nativeTreeCode T).depth S z
      (fun i hi=>(nativeTreeCode T).decreases i ((nonroot_index_iff m i).mp hi))
    change _≤ρ^(nonrootIndices m).card at h
    rw [nonroot_card] at h
    convert h using 1
    apply sum_congr rfl
    intro ys _
    exact labeled_tree_weight_is_parent_product f v fsym T z ys
  have sumTotal :
      (∑ ys : ↥S→A,|∑ G : WholeConnected (m+1),∏ e∈G.val,F ys e| *W ys)≤
        ((m+1:ℕ):ℝ)^m*ρ^m := by
    calc
      _≤∑ ys : ↥S→A,∑ T∈treeSets (m+1),(∏ e∈T,|F ys e|)*W ys :=
        sum_le_sum fun ys _=>first ys
      _=∑ T∈treeSets (m+1),∑ ys : ↥S→A,(∏ e∈T,|F ys e|)*W ys := sum_comm
      _≤∑ _T∈treeSets (m+1),ρ^m := sum_le_sum (fun T hT=>tree ⟨T,hT⟩)
      _=((treeSets (m+1)).card:ℝ)*ρ^m := by simp [nsmul_eq_mul]
      _≤_ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast native_labeled_tree_count m) (by positivity)
  change ((∑ ys : ↥S→A,|∑ G : WholeConnected (m+1),∏ e∈G.val,F ys e| *W ys)/(Nat.factorial m:ℝ))≤_
  calc
    _≤(((m+1:ℕ):ℝ)^m*ρ^m)/(Nat.factorial m:ℝ) :=
      div_le_div_of_nonneg_right sumTotal (by positivity)
    _=(((m+1:ℕ):ℝ)^m/(Nat.factorial m:ℝ))*ρ^m := by ring
    _≤Real.exp ((m+1:ℕ):ℝ)*ρ^m :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) m) (by positivity)
    _=_ := by
      have ex : Real.exp (m:ℝ)=(Real.exp (1:ℝ))^m := by
        simpa only [mul_one] using (Real.exp_natCast_mul m (1:ℝ))
      rw [Nat.cast_add,Nat.cast_one,Real.exp_add,ex,mul_pow]
      ring

end
end C183Rooted
