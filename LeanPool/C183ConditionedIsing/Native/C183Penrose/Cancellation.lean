/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Penrose.Intervals

/-! Exact signed Penrose finite coefficient cancellation for the native
occurrence-index graph. Optional edges sum as (1+f), while true acyclic
spanning cores appear at most once. -/

@[expose] public section

namespace C183Penrose
noncomputable section

open Classical Finset C183Coeff in
theorem powerset_signed_split {n : ℕ} (S : Edges n) {e : IndexEdge n} (ne : e ∉ S)
    (g : Edges n → ℝ) :
    (∑ H∈(insert e S).powerset,g H)=
      (∑ H∈S.powerset,g H)+∑ H∈S.powerset,g (insert e H) := by
  rw [powerset_insert,sum_union]
  · congr 1
    rw [sum_image]
    intro X x Y y eq
    have x' : e∉X := fun q=>ne (mem_powerset.mp x q)
    have y' : e∉Y := fun q=>ne (mem_powerset.mp y q)
    have p := congrArg (fun H : Edges n=>H.erase e) eq
    simpa only [erase_insert x',erase_insert y'] using p
  · apply disjoint_left.mpr
    intro H hX hY
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hY
    exact ne (mem_powerset.mp hX (mem_insert_self _ _))

open Classical Finset C183Coeff in
/-- The product of weights in `S` if adding those edges to `K` connects all vertices, and zero
otherwise. -/
def graphTerm {n : ℕ} (f : IndexEdge n → ℝ) (K S : Edges n) : ℝ :=
  if fullyJoined (K∪S) then ∏ e∈S,f e else 0

open Classical Finset C183Coeff in
/-- The interval weight when `K` and the core connect all vertices, with factor `1 + f e` for each
optional edge. -/
def intervalTerm {n : ℕ} (f : IndexEdge n → ℝ) (K : Edges n) (c : Cell n) : ℝ :=
  if fullyJoined (K∪c.1) then (∏ e∈c.1,f e)*(∏ e∈c.2,(1+f e)) else 0

open Classical Finset C183Coeff in
theorem closed_insert_graph_term {n : ℕ} (f : IndexEdge n → ℝ) (K S : Edges n)
    (e : IndexEdge n) (miss : e ∉ S) (close : reach K e.1 e.2) :
    graphTerm f K (insert e S)=f e*graphTerm f K S := by
  have closed : fullyJoined (K∪insert e S) ↔ fullyJoined (K∪S) := by
    unfold fullyJoined
    rw [Finset.union_insert]
    exact forall_congr' (fun i=>forall_congr' (close_insert_preserves_reach close i))
  unfold graphTerm
  rw [closed,prod_insert miss]
  split <;> simp

open Classical Finset C183Coeff in
theorem open_insert_graph_term {n : ℕ} (f : IndexEdge n → ℝ) (K S : Edges n)
    (e : IndexEdge n) (miss : e ∉ S) :
    graphTerm f K (insert e S)=f e*graphTerm f (insert e K) S := by
  unfold graphTerm
  rw [Finset.union_insert,Finset.insert_union,prod_insert miss]
  split <;> simp

open Classical Finset C183Coeff in
theorem optional_interval_factor {n : ℕ} (f : IndexEdge n → ℝ) (K : Edges n)
    (e : IndexEdge n) (c : Cell n) (miss : e ∉ c.2) :
    intervalTerm f K (addOptional e c)=(1+f e)*intervalTerm f K c := by
  unfold intervalTerm addOptional
  simp only
  rw [prod_insert miss]
  split <;> ring

open Classical Finset C183Coeff in
theorem forced_interval_factor {n : ℕ} (f : IndexEdge n → ℝ) (K : Edges n)
    (e : IndexEdge n) (c : Cell n) (miss : e ∉ c.1) :
    intervalTerm f K (addCore e c)=f e*intervalTerm f (insert e K) c := by
  unfold intervalTerm addCore
  simp only
  rw [Finset.union_insert,Finset.insert_union,prod_insert miss]
  split <;> ring

open Classical Finset C183Coeff in
theorem optional_shift_inj {n : ℕ} (es : List (IndexEdge n)) (K : Edges n)
    {e : IndexEdge n} (miss : e ∉ es.toFinset) :
    Set.InjOn (addOptional e) (↑(cells es K) : Set (Cell n)) := by
  intro S hs T ht eq
  apply Prod.ext
  · have q := congrArg (fun c : Cell n=>c.1) eq
    exact q
  · have q := congrArg (fun c : Cell n=>c.2.erase e) eq
    change (insert e S.2).erase e=(insert e T.2).erase e at q
    rw [erase_insert (fun h=>miss ((cell_both_in_remaining es K hs).2 h)),
      erase_insert (fun h=>miss ((cell_both_in_remaining es K ht).2 h))] at q
    exact q

open Classical Finset C183Coeff in
theorem forced_shift_inj {n : ℕ} (es : List (IndexEdge n)) (K : Edges n)
    {e : IndexEdge n} (miss : e ∉ es.toFinset) :
    Set.InjOn (addCore e) (↑(cells es K) : Set (Cell n)) := by
  intro S hs T ht eq
  apply Prod.ext
  · have q := congrArg (fun c : Cell n=>c.1.erase e) eq
    change (insert e S.1).erase e=(insert e T.1).erase e at q
    rw [erase_insert (fun h=>miss ((cell_both_in_remaining es K hs).1 h)),
      erase_insert (fun h=>miss ((cell_both_in_remaining es K ht).1 h))] at q
    exact q
  · have q := congrArg (fun c : Cell n=>c.2) eq
    exact q

open Classical Finset C183Coeff in
theorem signed_penrose_interval_expansion {n : ℕ} (f : IndexEdge n → ℝ)
    (ls : List (IndexEdge n)) (K : Edges n) (nd : ls.Nodup) :
    (∑ S∈ls.toFinset.powerset,graphTerm f K S)=
      ∑ c∈cells ls K,intervalTerm f K c := by
  induction ls generalizing K with
  | nil => simp [cells,graphTerm,intervalTerm]
  | cons e es ih =>
    have miss : e∉es.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have nd' := (List.nodup_cons.mp nd).2
    rw [List.toFinset_cons,powerset_signed_split _ miss]
    by_cases close : reach K e.1 e.2
    · rw [cells,ite_eq_left close,sum_image (optional_shift_inj es K miss)]
      have p : (∑ S∈es.toFinset.powerset,graphTerm f K (insert e S))=
          f e*∑ S∈es.toFinset.powerset,graphTerm f K S := by
        rw [mul_sum]
        apply sum_congr rfl
        exact fun S hs=>closed_insert_graph_term f K S e (fun h=>miss (mem_powerset.mp hs h)) close
      have q : (∑ c∈cells es K,intervalTerm f K (addOptional e c))=
          (1+f e)*∑ c∈cells es K,intervalTerm f K c := by
        rw [mul_sum]
        apply sum_congr rfl
        exact fun c hc=>optional_interval_factor f K e c
          (fun h=>miss ((cell_both_in_remaining es K hc).2 h))
      rw [p,q,ih K nd']
      ring
    · rw [cells,ite_eq_right close,sum_union]
      · rw [sum_image (forced_shift_inj es (insert e K) miss),ih K nd']
        congr 1
        have p : (∑ S∈es.toFinset.powerset,graphTerm f K (insert e S))=
            f e*∑ S∈es.toFinset.powerset,graphTerm f (insert e K) S := by
          rw [mul_sum]
          apply sum_congr rfl
          exact fun S hs=>open_insert_graph_term f K S e (fun h=>miss (mem_powerset.mp hs h))
        have q : (∑ c∈cells es (insert e K),intervalTerm f K (addCore e c))=
            f e*∑ c∈cells es (insert e K),intervalTerm f (insert e K) c := by
          rw [mul_sum]
          apply sum_congr rfl
          exact fun c hc=>forced_interval_factor f K e c
            (fun h=>miss ((cell_both_in_remaining es _ hc).1 h))
        rw [p,q,ih (insert e K) nd']
      · apply disjoint_left.mpr
        intro c h h'
        obtain ⟨d,hd,rfl⟩ := mem_image.mp h'
        exact miss ((cell_both_in_remaining es K h).1 (mem_insert_self _ _))

open Classical Finset C183Coeff in
/-- All subsets of the index edges that form spanning trees on the labeled vertices. -/
def treeSets (n : ℕ) : Finset (Edges n) :=
  (indexEdges n).powerset.filter (fun E=>(edgeGraph E).IsTree)

open Classical Finset C183Coeff in
theorem interval_connected_core_is_spanning_tree {n : ℕ} (positive : 0 < n)
    {c : Cell n} (hc : c ∈ cells (indexEdges n).toList ∅) (joined : fullyJoined c.1) :
    c.1∈treeSets n := by
  have sub := (cell_both_in_remaining (indexEdges n).toList ∅ hc).1
  rw [Finset.toList_toFinset] at sub
  have ac := cell_core_graph_acyclic (indexEdges n).toList (∅ : Edges n)
    (by rw [edge_graph_empty]; exact SimpleGraph.isAcyclic_bot) hc
  rw [empty_union] at ac
  have cn : (edgeGraph c.1).Connected :=
    (SimpleGraph.connected_iff _).mpr ⟨fun i j=>(edge_graph_reachable _ _ _).mpr (joined i j),
      ⟨⟨0,positive⟩⟩⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr sub,⟨cn,ac⟩⟩

open Classical Finset C183Coeff in
theorem signed_connected_spanning_tree_bound {n : ℕ} (positive : 0 < n)
    (f : IndexEdge n → ℝ) (contract : ∀ e ∈ indexEdges n, |1 + f e| ≤ 1) :
    |∑ G : WholeConnected n,∏ e∈G.val,f e|≤
      ∑ T∈treeSets n,∏ e∈T,|f e| := by
  let ls := (indexEdges n).toList
  let C := (cells ls (∅ : Edges n)).filter (fun c=>fullyJoined c.1)
  have input : (∑ G : WholeConnected n,∏ e∈G.val,f e)=
      ∑ S∈ls.toFinset.powerset,graphTerm f ∅ S := by
    rw [Finset.toList_toFinset]
    have q : (∑ S∈((indexEdges n).powerset.filter fullyJoined),∏ e∈S,f e)=
        ∑ G : WholeConnected n,∏ e∈G.val,f e := by
      apply sum_subtype
      intro S
      simp [fullyJoined,reach]
    rw [←q,sum_filter]
    simp [graphTerm]
  have exactSum := signed_penrose_interval_expansion f ls (∅ : Edges n) (indexEdges n).nodup_toList
  have output : (∑ c∈cells ls (∅ : Edges n),intervalTerm f ∅ c)=
      ∑ c∈C,(∏ e∈c.1,f e)*∏ e∈c.2,(1+f e) := by
    unfold C
    rw [sum_filter]
    simp [intervalTerm]
  have bp (c : Cell n) (hc : c∈C) :
      |(∏ e∈c.1,f e)*∏ e∈c.2,(1+f e)|≤∏ e∈c.1,|f e| := by
    obtain ⟨h,_⟩ := mem_filter.mp hc
    have sub := (cell_both_in_remaining ls ∅ h).2
    rw [Finset.toList_toFinset] at sub
    have opt : |∏ e∈c.2,(1+f e)|≤1 := by
      rw [Finset.abs_prod]
      calc
        _≤∏ e∈c.2,(1:ℝ)  :=
          Finset.prod_le_prod₀ (fun e _=>abs_nonneg _) (fun e he=>contract e (sub he))
        _=1 := prod_const_one
    rw [abs_mul,Finset.abs_prod]
    exact (mul_le_mul_of_nonneg_left opt (by positivity)).trans_eq (mul_one _)
  have inj : Set.InjOn Prod.fst (↑C : Set (Cell n)) :=
    (cells_core_injective ls ∅ (indexEdges n).nodup_toList).mono (filter_subset _ _)
  have sub : C.image Prod.fst⊆treeSets n := by
    intro T hT
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hT
    exact interval_connected_core_is_spanning_tree positive (mem_filter.mp hc).1
      (mem_filter.mp hc).2
  rw [input,exactSum,output]
  calc
    _≤∑ c∈C,|(∏ e∈c.1,f e)*∏ e∈c.2,(1+f e)| := abs_sum_le_sum_abs _ _
    _≤∑ c∈C,∏ e∈c.1,|f e| := sum_le_sum bp
    _=∑ T∈C.image Prod.fst,∏ e∈T,|f e| := (sum_image (f:=fun T : Edges n=>∏ e∈T,|f e|) inj).symm
    _≤_ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)

variable {L : ℕ} [NeZero L]

open Classical Finset C183Coeff in
theorem native_signed_mayer_connected_tree_majorant
    {B : C183Dipole.Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ}
    (positive : 0 < n) (xs : AtomSequence B r n) :
    |∑ G : WholeConnected n,∏ e∈G.val,nativeEdgeMayer xs e|≤
      ∑ T∈treeSets n,∏ e∈T,|nativeEdgeMayer xs e| := by
  apply signed_connected_spanning_tree_bound positive
  intro e _
  rcases C183Compat.physical_pair_mayer_values (xs e.1).val.1 (xs e.2).val.1
      (xs e.1).val.2 (xs e.2).val.2 with h|h|h <;>
    change |1+(C183Compat.physicalPairFactor _ _ _ _-1)|≤(1:ℝ) <;> norm_num [h]

end
end C183Penrose
