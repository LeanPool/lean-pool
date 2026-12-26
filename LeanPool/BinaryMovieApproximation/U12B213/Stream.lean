/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B209.RealizedMarks
public import Mathlib.Data.Int.Interval

/-! Exact full observed flip stream at literal epoch ranks. Changing
the center test charges only changed center ranks; extending a prefix
charges the new terminal rank of each newly complete packet. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B143 U12B176
open A62U12.Ideal (Epochs epochLaw ticks ticks_end)
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Grid indices in a half-open window where the word differs from the preceding site. -/
def Windowed (x : GridWord) (a b : ℤ) : Finset ℤ :=
  (Finset.Ioc a b).filter (changes x)

open scoped Classical in
/-- Sorted list of change indices from one through the specified upper rank. -/
def flips (x : GridWord) (m : ℕ) : List ℤ := (Windowed x 0 m).sort

open scoped Classical in
/-- Read an integer rank from the list, with zero as the out-of-range default. -/
def rankAt (L : List ℤ) (i : ℕ) := L.getD i 0
open scoped Classical in
/-- Extract the consecutive rank block with the prescribed margins around a center index. -/
def rankBlock (L : List ℤ) (l r i : ℕ) (j : Fin (l + r + 1)) := rankAt L (i-l+j.val)

open scoped Classical in
/-- The center has enough neighboring ranks, enters true, and its clock gaps satisfy the test. -/
def packetClaim (x : GridWord) (L : List ℤ) (l r : ℕ) (T : ℝ) (G : Set (Fin (l + r) → ℝ))
    (ω : Epochs) (i : ℕ) : Prop :=
  l ≤ i ∧ i+r < L.length ∧ x (rankAt L i)=true ∧
    ω∈packetEvent T G (rankBlock L l r i)

open scoped Classical in
/-- Eligible center indices whose packet test and additional rank cut both hold. -/
def kept (x : GridWord) (L : List ℤ) (l r : ℕ) (T : ℝ) (G : Set (Fin (l + r) → ℝ))
    (ω : Epochs) (cut : ℤ → Prop) : Finset ℕ :=
  (Finset.range L.length).filter (fun i=>packetClaim x L l r T G ω i ∧ cut (rankAt L i))

open scoped Classical in
/-- Count the centers retained by the packet test and rank cut. -/
def packets (x : GridWord) (L : List ℤ) (l r : ℕ) (T : ℝ) (G : Set (Fin (l + r) → ℝ))
    (ω : Epochs) (cut : ℤ → Prop) : ℝ := (kept x L l r T G ω cut).card

open scoped Classical in
/-- Select ranks whose deterministic grid time lies in the half-open test window. -/
def gridCut (h s u : ℝ) (j : ℤ) : Prop := (j:ℝ)*h∈Ioc s u
open scoped Classical in
/-- Select ranks whose realized clock time lies in the half-open test window. -/
def timeCut (T s u : ℝ) (ω : Epochs) (j : ℤ) : Prop := epochAt T ω j∈Ioc s u

open scoped Classical in
/-- Number of changes in the word at indices belonging to the given finite set. -/
def candidate (x : GridWord) (S : Finset ℤ) : ℝ := (S.filter (changes x)).card

open scoped Classical in
theorem flip_chunks (x : GridWord) {a b c : ℤ} (ab : a ≤ b) (bc : b ≤ c) :
    (Windowed x a c).sort=(Windowed x a b).sort++(Windowed x b c).sort := by
  let L := (Windowed x a b).sort (fun i j : ℤ=>i ≤ j)
  let R := (Windowed x b c).sort (fun i j : ℤ=>i ≤ j)
  have p : (L++R).Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨Finset.pairwise_sort _ _,Finset.pairwise_sort _ _,?_⟩
    intro i hi j hj
    have p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).1).2
    have q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).1).1
    exact p.trans q.le
  have nd : (L++R).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.sort_nodup _ _,Finset.sort_nodup _ _,?_⟩
    intro i hi j hj
    have p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).1).2
    have q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).1).1
    exact fun h=>q.not_ge (h ▸ p)
  have e : (L++R).toFinset=Windowed x a c := by
    ext i
    rw [List.mem_toFinset,List.mem_append]
    simp only [L,R,Finset.mem_sort,Windowed,Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨lo,h⟩,f⟩|⟨⟨h,up⟩,f⟩)
      · exact ⟨⟨lo,h.trans bc⟩,f⟩
      · exact ⟨⟨ab.trans_lt h,up⟩,f⟩
    · intro ht
      rcases le_or_gt i b with lo|hi
      · exact Or.inl ⟨⟨ht.1.1,lo⟩,ht.2⟩
      · exact Or.inr ⟨⟨hi,ht.1.2⟩,ht.2⟩
  have h := (List.toFinset_sort (r:=fun i j : ℤ=>i ≤ j) nd).mpr p
  rw [e] at h
  exact h

open scoped Classical in
theorem validOldBlock {L R : List ℤ} {i l r : ℕ}
    (start_old : l ≤ i) (end_old : i + r < L.length) :
    rankBlock (L++R) l r i=rankBlock L l r i := by
  funext j
  have b := j.isLt
  exact List.getD_append _ _ _ _ (by omega)

open scoped Classical in
theorem keeps_old_prefix (x : GridWord) (L R : List ℤ) (l r : ℕ) (T : ℝ)
    (G : Set (Fin (l + r) → ℝ)) (ω : Epochs) (cut : ℤ → Prop) :
    kept x L l r T G ω cut⊆kept x (L++R) l r T G ω cut := by
  intro i hi
  obtain ⟨il,⟨lc,rc,col,g⟩,u⟩:=Finset.mem_filter.mp hi
  have rank : rankAt (L++R) i=rankAt L i := List.getD_append _ _ _ _ (Finset.mem_range.mp il)
  have ir : i+r<(L++R).length := by simp only [List.length_append];omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨lc,ir,rank.symm ▸ col,
    (validOldBlock lc rc).symm ▸ g⟩,rank.symm ▸ u⟩

open scoped Classical in
theorem added_packet_bound (x : GridWord) (L R : List ℤ) (l r : ℕ) (T : ℝ)
    (G : Set (Fin (l + r) → ℝ)) (ω : Epochs) (cut : ℤ → Prop) :
    |packets x (L++R) l r T G ω cut-packets x L l r T G ω cut| ≤ (R.length:ℝ) := by
  let A := kept x L l r T G ω cut
  let B := kept x (L++R) l r T G ω cut
  have incl : A⊆B := keeps_old_prefix x L R l r T G ω cut
  have sub : B.card-A.card=(B\A).card := (Finset.card_sdiff_of_subset incl).symm
  have count : (B\A).card ≤ R.length := by
    let term (i : ↥(B\A)) : Fin R.length := ⟨i.val+r-L.length,by
      have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.property).1).2.1.2.1
      rw [List.length_append] at h
      have l : L.length ≤ i.val+r := by
        by_contra! h'
        have q := (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.property).1).2
        have rank : rankAt (L++R) i.val=rankAt L i.val := List.getD_append _ _ _ _ (by omega)
        exact (Finset.mem_sdiff.mp i.property).2
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨q.1.1,h',rank ▸ q.1.2.2.1,
            (validOldBlock q.1.1 h') ▸ q.1.2.2.2⟩,rank ▸ q.2⟩)
      omega⟩
    have rescue (i : ↥(B\A)) : L.length ≤ i.val+r := by
      by_contra! h'
      have q := (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.property).1).2
      have rank : rankAt (L++R) i.val=rankAt L i.val := List.getD_append _ _ _ _ (by omega)
      exact (Finset.mem_sdiff.mp i.property).2
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨q.1.1,h',rank ▸ q.1.2.2.1,
          (validOldBlock q.1.1 h') ▸ q.1.2.2.2⟩,rank ▸ q.2⟩)
    have inject : Function.Injective term := by
      intro i j h
      have hq := congrArg Fin.val h
      have a := rescue i
      have b := rescue j
      change i.val+r-L.length=j.val+r-L.length at hq
      exact Subtype.ext (by omega)
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective term inject
  have le : A.card ≤ B.card := Finset.card_le_card incl
  change |(B.card:ℝ)-(A.card:ℝ)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le)),←Nat.cast_sub le,sub]
  exact_mod_cast count

open scoped Classical in
theorem mismatched_cut_charge (x : GridWord) (L : List ℤ) (l r : ℕ) (T : ℝ)
    (G : Set (Fin (l + r) → ℝ)) (ω : Epochs) (cut cut' : ℤ → Prop) (S : Finset ℤ)
    (nodup : L.Nodup) (allFlip : ∀ j ∈ L, changes x j)
    (loc : ∀ j ∈ L,¬(cut j ↔ cut' j) → j ∈ S) :
    |packets x L l r T G ω cut-packets x L l r T G ω cut'| ≤ candidate x S := by
  let A := kept x L l r T G ω cut
  let B := kept x L l r T G ω cut'
  let D := S.filter (changes x)
  have cap (U V : Finset ℕ)
      (h : ∀ i∈U\V,i<L.length ∧ ¬(cut (rankAt L i) ↔ cut' (rankAt L i))) :
      (U\V).card ≤ D.card := by
    let g (i : ↥(U\V)) : D :=
      ⟨rankAt L i.val,by
        have k := h i i.property
        have m : rankAt L i.val∈L := by
          rw [rankAt,List.getD_eq_getElem _ _ k.1]
          exact List.getElem_mem _
        exact Finset.mem_filter.mpr ⟨loc _ m k.2,allFlip _ m⟩⟩
    have gi : Function.Injective g := by
      intro i j eq
      have q := congrArg Subtype.val eq
      have ki := (h i i.property).1
      have kj := (h j j.property).1
      change rankAt L i.val=rankAt L j.val at q
      simp only [rankAt,List.getD_eq_getElem _ _ ki,List.getD_eq_getElem _ _ kj] at q
      exact Subtype.ext ((List.Nodup.getElem_inj_iff nodup).mp q)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g gi
  have ab : (A\B).card ≤ D.card := cap A B (by
    intro i hi
    obtain ⟨h,v⟩:=Finset.mem_sdiff.mp hi
    obtain ⟨a,k,p⟩:=Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp a,fun eq=>v (Finset.mem_filter.mpr ⟨a,k,eq.mp p⟩)⟩)
  have ba : (B\A).card ≤ D.card := cap B A (by
    intro i hi
    obtain ⟨h,v⟩:=Finset.mem_sdiff.mp hi
    obtain ⟨a,k,p⟩:=Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp a,fun eq=>v (Finset.mem_filter.mpr ⟨a,k,eq.mpr p⟩)⟩)
  have u : A.card ≤ B.card+D.card := by
    calc
      A.card=(A\B).card+(A∩B).card := Finset.card_sdiff_add_card_inter _ _ |>.symm
      _ ≤ B.card+D.card := by
        have q := Finset.card_le_card (Finset.inter_subset_right (s₁:=A) (s₂:=B))
        omega
  have v : B.card ≤ A.card+D.card := by
    calc
      B.card=(B\A).card+(B∩A).card := Finset.card_sdiff_add_card_inter _ _ |>.symm
      _ ≤ A.card+D.card := by
        have q := Finset.card_le_card (Finset.inter_subset_right (s₁:=B) (s₂:=A))
        omega
  change |(A.card:ℝ)-(B.card:ℝ)| ≤ (D.card:ℝ)
  rw [abs_le]
  constructor
  · have q : (B.card:ℝ) ≤ (A.card:ℝ)+(D.card:ℝ) := by exact_mod_cast v
    linarith
  · have q : (A.card:ℝ) ≤ (B.card:ℝ)+(D.card:ℝ) := by exact_mod_cast u
    linarith

end
end U12B213
