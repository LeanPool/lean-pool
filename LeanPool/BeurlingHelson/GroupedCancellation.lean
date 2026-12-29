/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-! # Alternating-sum cancellation for greedy scans -/

@[expose] public section
namespace FourierBank

open Finset BigOperators
namespace FourierGrouped

theorem subcube_alternating_sum {α : Type*} [DecidableEq α] (S T : Finset α) (hst : S ⊆ T) :
    (∑ A ∈ T.powerset.filter (fun A => S⊆A), (-1:ℤ)^A.card) =
      if S=T then (-1:ℤ)^S.card else 0 := by
  classical
  have bij :
    (∑ A ∈ (T\S).powerset, (-1:ℤ)^(S.card+A.card)) =
      (∑ A ∈ T.powerset.filter (fun A => S⊆A), (-1:ℤ)^A.card) := by
    apply Finset.sum_bij (fun A _ => S∪A)
    · intro A hA
      rw [Finset.mem_powerset] at hA
      rw [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨Finset.union_subset hst (hA.trans Finset.sdiff_subset),Finset.subset_union_left⟩
    · intro A hA B hB he
      rw [Finset.mem_powerset] at hA hB
      have hdA : Disjoint S A := by
        rw [Finset.disjoint_left]
        intro x hx hxA
        exact (Finset.mem_sdiff.mp (hA hxA)).2 hx
      have hdB : Disjoint S B := by
        rw [Finset.disjoint_left]
        intro x hx hxB
        exact (Finset.mem_sdiff.mp (hB hxB)).2 hx
      have hh := congrArg (fun C : Finset α => C\S) he
      simpa only [Finset.union_sdiff_cancel_left hdA, Finset.union_sdiff_cancel_left hdB] using hh
    · intro A hA
      rw [Finset.mem_filter,Finset.mem_powerset] at hA
      refine ⟨A\S,Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff_left _ hA.1),Finset.union_sdiff_of_subset hA.2⟩
    · intro A hA
      rw [Finset.mem_powerset] at hA
      have hdA : Disjoint S A := by
        rw [Finset.disjoint_left]
        intro x hx hxA
        exact (Finset.mem_sdiff.mp (hA hxA)).2 hx
      rw [Finset.card_union_of_disjoint hdA]
  rw [←bij]
  simp only [pow_add, ←Finset.mul_sum,Finset.sum_powerset_neg_one_pow_card]
  by_cases h : S=T
  · subst T
    simp
  · have hne : T\S ≠ ∅ := by
      intro hh
      exact h (Finset.Subset.antisymm hst (Finset.sdiff_eq_empty_iff_subset.mp hh))
    simp [h,hne]

theorem subcube_coeff_abs_le_one {α : Type*} [DecidableEq α] (S T : Finset α) (hst : S ⊆ T) :
    |∑ A ∈ T.powerset.filter (fun A => S⊆A), (-1:ℤ)^A.card|≤1 := by
  rw [subcube_alternating_sum S T hst]
  split <;> simp

variable {α : Type*} [DecidableEq α]
variable (test : Finset α → α → Bool)

/-- The greedy scan of a list, inserting `i` into `K` when `i` is in `A` and passes `test K i`. -/
def scan : List α → Finset α → Finset α → Finset α
  | [], _, K => K
  | i::L, A, K => scan L A (if i∈A ∧ test K i = true then insert i K else K)

/-- The set of listed indices that pass the test against the current kept set during the scan of
`A`. -/
def triggers : List α → Finset α → Finset α → Finset α
  | [], _, _ => ∅
  | i::L, A, K =>
    let K' := if i∈A ∧ test K i = true then insert i K else K
    let C := triggers L A K'
    if test K i = true then insert i C else C

theorem triggers_subset (L : List α) (A K : Finset α) :
    triggers test L A K ⊆ L.toFinset := by
  induction L generalizing K with
  | nil => simp [triggers]
  | cons i L ih =>
    simp only [triggers,List.toFinset_cons]
    split <;> exact (by
      first
      | exact Finset.insert_subset_insert _ (ih _)
      | exact (ih _).trans (Finset.subset_insert _ _))

theorem scan_mem_outside (L : List α) (A K : Finset α) (i : α) (hi : i ∉ L) :
    i∈scan test L A K ↔ i∈K := by
  induction L generalizing K with
  | nil => rfl
  | cons j L ih =>
    have hij : i≠j := by
      intro e
      apply hi
      simp [e]
    have hit : i∉L := by simpa [List.mem_cons,hij] using hi
    simp only [scan]
    rw [ih _ hit]
    split <;> simp [hij]

/-- The fiber of the actual greedy scan is determined by membership on
the tests triggered along one reference trajectory. -/
theorem scan_fiber (L : List α) (hL : L.Nodup) (A B K : Finset α)
    (hK : Disjoint K L.toFinset) :
    scan test L A K = scan test L B K ↔
      A∩triggers test L A K = B∩triggers test L A K := by
  induction L generalizing K with
  | nil => simp [scan,triggers]
  | cons i L ih =>
    have hnot : i∉L := (List.nodup_cons.mp hL).1
    have ht : L.Nodup := (List.nodup_cons.mp hL).2
    have hnotK : i∉K := by
      intro h
      exact Finset.disjoint_left.mp hK h (by simp)
    have hKt : Disjoint K L.toFinset := hK.mono_right (by simp)
    have hKit : Disjoint (insert i K) L.toFinset := by
      rw [Finset.disjoint_left]
      intro j hj hjL
      rcases Finset.mem_insert.mp hj with e | hjK
      · subst j
        exact hnot (List.mem_toFinset.mp hjL)
      · exact Finset.disjoint_left.mp hKt hjK hjL
    by_cases hP : test K i = true
    · by_cases ha : i∈A <;> by_cases hb : i∈B
      · simp only [scan,triggers,hP,ha,hb,true_and,ite_true]
        have hC : i∉triggers test L A (insert i K) := fun hi =>
          hnot (List.mem_toFinset.mp (triggers_subset test L A _ hi))
        rw [ih ht _ hKit]
        constructor
        · intro h
          ext j
          by_cases e : j=i
          · subst j; simp [ha,hb]
          · have hh := Finset.ext_iff.mp h j
            simpa [Finset.mem_insert,e,Finset.mem_inter] using hh
        · intro h
          ext j
          by_cases e : j=i
          · subst j; simp [hC]
          · have hh := Finset.ext_iff.mp h j
            simpa [Finset.mem_insert,e,Finset.mem_inter] using hh
      · simp only [scan,triggers,hP,ha,hb,true_and,ite_true,false_and,ite_false]
        constructor
        · intro he
          have hm : i∈scan test L A (insert i K) := (scan_mem_outside test L A _ i hnot).2 (by simp)
          rw [he,scan_mem_outside test L B K i hnot] at hm
          exact (hnotK hm).elim
        · intro he
          have hm : i∈A∩insert i (triggers test L A (insert i K)) := by simp [ha]
          rw [he] at hm
          simp [hb] at hm
      · simp only [scan,triggers,hP,ha,hb,true_and,ite_true,false_and,ite_false]
        constructor
        · intro he
          have hm : i∈scan test L B (insert i K) := (scan_mem_outside test L B _ i hnot).2 (by simp)
          rw [←he,scan_mem_outside test L A K i hnot] at hm
          exact (hnotK hm).elim
        · intro he
          have hm : i∈B∩insert i (triggers test L A K) := by simp [hb]
          rw [←he] at hm
          simp [ha] at hm
      · simp only [scan,triggers,hP,ha,hb,ite_true,false_and,ite_false]
        have hC : i∉triggers test L A K := fun hi =>
          hnot (List.mem_toFinset.mp (triggers_subset test L A _ hi))
        rw [ih ht _ hKt]
        constructor
        · intro h
          ext j
          by_cases e : j=i
          · subst j; simp [ha,hb]
          · have hh := Finset.ext_iff.mp h j
            simpa [Finset.mem_insert,e,Finset.mem_inter] using hh
        · intro h
          ext j
          by_cases e : j=i
          · subst j; simp [hC]
          · have hh := Finset.ext_iff.mp h j
            simpa [Finset.mem_insert,e,Finset.mem_inter] using hh
    · simpa [scan,triggers,hP] using ih ht _ hKt

theorem inter_fiber_bounds (U A C B : Finset α) (hB : B ⊆ U) :
    A∩C=B∩C ↔ A∩C⊆B ∧ B⊆U\(C\A) := by
  constructor
  · intro he
    constructor
    · rw [he]
      exact Finset.inter_subset_left
    · intro x hx
      refine Finset.mem_sdiff.mpr ⟨hB hx,?_⟩
      intro hbad
      have hc := (Finset.mem_sdiff.mp hbad).1
      have hxc : x∈B∩C := Finset.mem_inter.mpr ⟨hx,hc⟩
      rw [←he] at hxc
      exact (Finset.mem_sdiff.mp hbad).2 (Finset.mem_inter.mp hxc).1
  · rintro ⟨hS,hT⟩
    ext x
    constructor
    · intro hx
      exact Finset.mem_inter.mpr ⟨hS hx,(Finset.mem_inter.mp hx).2⟩
    · intro hx
      have hc := (Finset.mem_inter.mp hx).2
      have hb := (Finset.mem_inter.mp hx).1
      have ht := (Finset.mem_sdiff.mp (hT hb)).2
      have ha : x∈A := by
        by_contra hh
        exact ht (Finset.mem_sdiff.mpr ⟨hc,hh⟩)
      exact Finset.mem_inter.mpr ⟨ha,hc⟩

/-- The actual greedy output fiber is an interval in the Boolean lattice. -/
theorem actual_scan_fiber_subcube (L : List α) (hL : L.Nodup) (A : Finset α)
    (hA : A ⊆ L.toFinset) :
    ∃ S T : Finset α, S⊆T ∧ T⊆L.toFinset ∧
      (∀ B, B⊆L.toFinset → (scan test L A ∅=scan test L B ∅ ↔ S⊆B ∧ B⊆T)) := by
  let C := triggers test L A ∅
  let S := A∩C
  let T := L.toFinset\(C\A)
  have hST : S⊆T := by
    intro x hx
    have ha := (Finset.mem_inter.mp hx).1
    have hc := (Finset.mem_inter.mp hx).2
    exact Finset.mem_sdiff.mpr ⟨hA ha,fun hh => (Finset.mem_sdiff.mp hh).2 ha⟩
  refine ⟨S,T,hST,Finset.sdiff_subset,?_⟩
  intro B hB
  rw [scan_fiber test L hL A B ∅ (by simp)]
  exact inter_fiber_bounds _ _ _ _ hB

theorem actual_scan_fiber_coeff (L : List α) (hL : L.Nodup) (A : Finset α)
    (hA : A ⊆ L.toFinset) :
    |∑ B∈L.toFinset.powerset.filter (fun B => scan test L A ∅=scan test L B ∅),
      (-1:ℤ)^B.card|≤1 := by
  obtain ⟨S,T,hST,hTU,hfiber⟩ := actual_scan_fiber_subcube test L hL A hA
  have he : L.toFinset.powerset.filter (fun B => scan test L A ∅=scan test L B ∅) =
      T.powerset.filter (fun B => S⊆B) := by
    ext B
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨hB,h⟩
      exact And.symm ((hfiber B hB).1 h)
    · rintro ⟨hB,hS⟩
      exact ⟨hB.trans hTU,(hfiber B (hB.trans hTU)).2 ⟨hS,hB⟩⟩
  rw [he]
  exact subcube_coeff_abs_le_one S T hST

theorem intersection_cube_coeff (U S T V W : Finset α) (hT : T ⊆ U) (_hW : W ⊆ U) :
    |∑ B∈U.powerset.filter (fun B => (S⊆B ∧ B⊆T) ∧ (V⊆B ∧ B⊆W)),
      (-1:ℤ)^B.card|≤1 := by
  classical
  by_cases h : S∪V⊆T∩W
  · have he : U.powerset.filter (fun B => (S⊆B ∧ B⊆T) ∧ (V⊆B ∧ B⊆W)) =
        (T∩W).powerset.filter (fun B => S∪V⊆B) := by
      ext B
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.union_subset_iff,
        Finset.subset_inter_iff]
      constructor
      · rintro ⟨_,⟨hS,hT⟩,hV,hW⟩
        exact ⟨⟨hT,hW⟩,hS,hV⟩
      · rintro ⟨⟨hbT,hbW⟩,hS,hV⟩
        exact ⟨hbT.trans hT,⟨hS,hbT⟩,hV,hbW⟩
    rw [he]
    exact subcube_coeff_abs_le_one _ _ h
  · have he : U.powerset.filter (fun B => (S⊆B ∧ B⊆T) ∧ (V⊆B ∧ B⊆W)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      rw [Finset.mem_filter,Finset.mem_powerset] at hB
      exact h ((Finset.union_subset hB.2.1.1 hB.2.2.1).trans
        (Finset.subset_inter hB.2.1.2 hB.2.2.2))
    rw [he]
    simp

theorem insert_cube_bounds (S T A : Finset α) (b : α) (h : b ∈ T) :
    (S⊆insert b A ∧ insert b A⊆T) ↔ (S\{b}⊆A ∧ A⊆T) := by
  constructor
  · rintro ⟨hs,ht⟩
    constructor
    · intro x hx
      have hnot := (Finset.mem_sdiff.mp hx).2
      have hh := Finset.mem_insert.mp (hs (Finset.mem_sdiff.mp hx).1)
      exact hh.resolve_left (by simpa using hnot)
    · exact Finset.subset_insert _ _ |>.trans ht
  · rintro ⟨hs,ht⟩
    constructor
    · intro x hx
      by_cases he : x=b
      · simp [he]
      · exact Finset.mem_insert_of_mem (hs (Finset.mem_sdiff.mpr ⟨hx,by simpa⟩))
    · exact Finset.insert_subset_iff.mpr ⟨h,ht⟩

/-- Alternating coefficient for two accepted sets, one after insertion of b.
The two cube constraints are checked on the restricted universe U. -/
theorem paired_scan_alternating_coeff (L : List α) (hL : L.Nodup)
    (A : Finset α) (hA : A ⊆ L.toFinset) (b : α) (hb : b ∈ L.toFinset) :
    |∑ B∈(L.toFinset.erase b).powerset.filter
      (fun B => scan test L A ∅=scan test L B ∅ ∧
        scan test L (insert b A) ∅=scan test L (insert b B) ∅),
      (-1:ℤ)^B.card|≤1 := by
  classical
  obtain ⟨S,T,hST,hTU,hf⟩ := actual_scan_fiber_subcube test L hL A hA
  have hA' : insert b A⊆L.toFinset := Finset.insert_subset_iff.mpr ⟨hb,hA⟩
  obtain ⟨V,W,hVW,hWU,hg⟩ := actual_scan_fiber_subcube test L hL (insert b A) hA'
  let U := L.toFinset.erase b
  have hU : U⊆L.toFinset := Finset.erase_subset _ _
  by_cases hbW : b∈W
  · have he : U.powerset.filter
        (fun B => scan test L A ∅=scan test L B ∅ ∧
          scan test L (insert b A) ∅=scan test L (insert b B) ∅) =
        U.powerset.filter (fun B => (S⊆B ∧ B⊆T∩U) ∧ (V\{b}⊆B ∧ B⊆W∩U)) := by
      ext B
      simp only [Finset.mem_filter,Finset.mem_powerset]
      constructor
      · rintro ⟨hB,h1,h2⟩
        have h1' := (hf B (hB.trans hU)).mp h1
        have h2' := (insert_cube_bounds V W B b hbW).mp
          ((hg (insert b B) (Finset.insert_subset_iff.mpr ⟨hb,hB.trans hU⟩)).mp h2)
        exact ⟨hB,⟨h1'.1,Finset.subset_inter h1'.2 hB⟩,h2'.1,Finset.subset_inter h2'.2 hB⟩
      · rintro ⟨hB,⟨hS,hT⟩,hV,hW⟩
        exact ⟨hB,(hf B (hB.trans hU)).mpr ⟨hS,hT.trans Finset.inter_subset_left⟩,
          (hg (insert b B) (Finset.insert_subset_iff.mpr ⟨hb,hB.trans hU⟩)).mpr
          ((insert_cube_bounds V W B b hbW).mpr ⟨hV,hW.trans Finset.inter_subset_left⟩)⟩
    change |∑ B∈U.powerset.filter _, (-1:ℤ)^B.card|≤1
    rw [he]
    exact intersection_cube_coeff U S (T∩U) (V\{b}) (W∩U)
      Finset.inter_subset_right Finset.inter_subset_right
  · have he : U.powerset.filter
        (fun B => scan test L A ∅=scan test L B ∅ ∧
          scan test L (insert b A) ∅=scan test L (insert b B) ∅) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      rw [Finset.mem_filter,Finset.mem_powerset] at hB
      have h2' := (hg (insert b B) (Finset.insert_subset_iff.mpr ⟨hb,hB.1.trans hU⟩)).mp hB.2.2
      exact hbW (h2'.2 (by simp))
    change |∑ B∈U.powerset.filter _, (-1:ℤ)^B.card|≤1
    rw [he]
    simp

theorem scan_monotone_start (L : List α) (A K : Finset α) :
    K⊆scan test L A K := by
  induction L generalizing K with
  | nil => simp [scan]
  | cons i L ih =>
    simp only [scan]
    split
    · exact (Finset.subset_insert _ _).trans (ih _)
    · exact ih _

theorem scan_empty_input (L : List α) (K : Finset α) :
    scan test L ∅ K=K := by
  induction L generalizing K with
  | nil => rfl
  | cons i L ih => simpa [scan] using ih K

theorem scan_nonempty_from_first (L : List α) (A : Finset α)
    (h : ∀ i, test ∅ i = true) (hne : (A ∩ L.toFinset).Nonempty) :
    (scan test L A ∅).Nonempty := by
  induction L with
  | nil => simp at hne
  | cons i L ih =>
    by_cases hA : i∈A
    · simp only [scan,hA,h i,true_and,ite_true]
      exact ⟨i,scan_monotone_start test L A (insert i ∅) (by simp)⟩
    · simp only [scan,hA,false_and,ite_false]
      apply ih
      obtain ⟨j,hj⟩ := hne
      have hja := (Finset.mem_inter.mp hj).1
      have hjL := (Finset.mem_inter.mp hj).2
      have hji : j≠i := by intro e; subst j; contradiction
      rw [List.toFinset_cons] at hjL
      exact ⟨j,Finset.mem_inter.mpr ⟨hja,(Finset.mem_insert.mp hjL).resolve_left hji⟩⟩

theorem scan_empty_exact (L : List α) (A : Finset α) (hA : A ⊆ L.toFinset)
    (h : ∀ i, test ∅ i = true) :
    scan test L A ∅=∅ ↔ A=∅ := by
  constructor
  · intro he
    by_contra hne
    have hpos : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos' : (A∩L.toFinset).Nonempty := by
      simpa only [Finset.inter_eq_left.mpr hA] using hpos
    have hs := scan_nonempty_from_first test L A h hpos'
    simp [he] at hs
  · intro he
    subst A
    exact scan_empty_input test L ∅

theorem empty_fiber_coefficient (L : List α) (h : ∀ i, test ∅ i = true) :
    (∑ B∈L.toFinset.powerset.filter (fun B => scan test L B ∅=∅),(-1:ℤ)^B.card)=1 := by
  have he : L.toFinset.powerset.filter (fun B => scan test L B ∅=∅) = {∅} := by
    ext B
    rw [Finset.mem_filter,Finset.mem_powerset,Finset.mem_singleton]
    constructor
    · rintro ⟨hB,he⟩
      exact (scan_empty_exact test L B hB h).mp he
    · intro he
      subst B
      simp [scan_empty_input]
  rw [he]
  simp

theorem scan_mass_card (L : List α) (hL : L.Nodup) (A K : Finset α)
    (hK : Disjoint K L.toFinset) (mass : Finset α → ℝ) (γ : ℝ)
    (hdrop : ∀ K i, i ∉ K → test K i = true → mass (insert i K) ≤ mass K - γ) :
    mass (scan test L A K)+γ*(scan test L A K).card ≤ mass K+γ*K.card := by
  induction L generalizing K with
  | nil => simp [scan]
  | cons i L ih =>
    have hnot : i∉L := (List.nodup_cons.mp hL).1
    have ht : L.Nodup := (List.nodup_cons.mp hL).2
    have hnotK : i∉K := fun hi => Finset.disjoint_left.mp hK hi (by simp)
    have hKt : Disjoint K L.toFinset := hK.mono_right (by simp)
    have hKit : Disjoint (insert i K) L.toFinset := by
      rw [Finset.disjoint_left]
      intro j hj hjL
      rcases Finset.mem_insert.mp hj with e | hjK
      · subst j
        exact hnot (List.mem_toFinset.mp hjL)
      · exact Finset.disjoint_left.mp hKt hjK hjL
    by_cases h : i∈A ∧ test K i = true
    · simp only [scan,h]
      apply (ih ht _ hKit).trans
      rw [Finset.card_insert_of_notMem hnotK,Nat.cast_add,Nat.cast_one]
      linarith [hdrop K i hnotK h.2]
    · simp only [scan,h]
      exact ih ht _ hKt

theorem scan_card_bound (L : List α) (hL : L.Nodup) (A : Finset α)
    (mass : Finset α → ℝ) (γ M : ℝ) (hγ : 0 < γ) (hm : ∀ K, 0 ≤ mass K)
    (hm0 : mass ∅ ≤ M)
    (hdrop : ∀ K i, i ∉ K → test K i = true → mass (insert i K) ≤ mass K - γ) :
    ((scan test L A ∅).card:ℝ)≤M/γ := by
  have hh := scan_mass_card test L hL A ∅ (by simp) mass γ hdrop
  simp at hh
  apply (le_div_iff₀ hγ).2
  linarith [hm (scan test L A ∅)]

end FourierGrouped

end FourierBank
