/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCanonicalSquare
public import LeanPool.BeurlingHelson.FourierConcreteGates
public import LeanPool.BeurlingHelson.GroupedCancellation
public import Mathlib.Data.Finset.Dedup

/-! # Path independence of edge sums along insertion chains -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCanonicalChains
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- Repeated vertices contribute zero, so this can be used with any order
of a finite list. Only fresh insertion edges matter. -/
def stepAngle (a : Finset ι → ι → ℝ) (K : Finset ι) (i : ι) : ℝ :=
  if i∈K then 0 else a K i

/-- The sum of the step angles obtained by inserting the elements of the list one at a time into the
starting set. -/
def chainSum (a : Finset ι → ι → ℝ) : Finset ι→List ι→ℝ
  | _, [] => 0
  | K, i::L => stepAngle a K i + chainSum a (insert i K) L

/-- Any two fresh insertions between `B` and `T` give equal angle sums in either order. -/
def freshSquareOn (a : Finset ι → ι → ℝ) (B T : Finset ι) : Prop :=
  ∀ K i j, B⊆K → insert i (insert j K)⊆T → i∉K → j∉K → i≠j →
    a K i + a (insert i K) j = a K j + a (insert j K) i

theorem step_square (a : Finset ι → ι → ℝ) (B T : Finset ι)
    (h : freshSquareOn a B T) (K : Finset ι) (i j : ι)
    (hB : B ⊆ K) (hT : insert i (insert j K) ⊆ T) :
    stepAngle a K i + stepAngle a (insert i K) j =
      stepAngle a K j + stepAngle a (insert j K) i := by
  by_cases hi : i∈K
  · simp [stepAngle,hi,Finset.insert_eq_of_mem hi,Finset.mem_insert_of_mem hi]
  by_cases hj : j∈K
  · simp [stepAngle,hj,Finset.insert_eq_of_mem hj,Finset.mem_insert_of_mem hj]
  by_cases hij : i=j
  · subst j
    rfl
  · simpa [stepAngle,hi,hj,hij,Ne.symm hij] using h K i j hB hT hi hj hij

theorem chainSum_append (a : Finset ι → ι → ℝ) (K : Finset ι) (L N : List ι) :
    chainSum a K (L++N) = chainSum a K L + chainSum a (K∪L.toFinset) N := by
  induction L generalizing K with
  | nil => simp [chainSum]
  | cons i L ih =>
    simp only [List.cons_append,chainSum,ih,List.toFinset_cons]
    have h : insert i K ∪ L.toFinset = K∪insert i L.toFinset := by ext j;simp
    rw [h]
    ring

theorem chainSum_perm (a : Finset ι → ι → ℝ) (B T : Finset ι)
    (h : freshSquareOn a B T) (L N : List ι) (hp : L.Perm N)
    (K : Finset ι) (hB : B ⊆ K) (hK : K ⊆ T) (hL : L.toFinset ⊆ T) :
    chainSum a K L = chainSum a K N := by
  induction hp generalizing K with
  | nil => rfl
  | cons i hp ih =>
    simp only [chainSum]
    have hiT : i∈T := hL (by simp)
    have hiK : insert i K⊆T := Finset.insert_subset_iff.mpr ⟨hiT,hK⟩
    rw [ih (insert i K) (hB.trans (Finset.subset_insert _ _)) hiK
      (by exact (Finset.subset_insert i _).trans (by simpa only [List.toFinset_cons] using hL))]
  | swap i j L =>
    simp only [chainSum]
    have hiT : i∈T := hL (by simp)
    have hjT : j∈T := hL (by simp)
    have hh := step_square a B T h K j i hB
      (Finset.insert_subset_iff.mpr ⟨hjT,Finset.insert_subset_iff.mpr ⟨hiT,hK⟩⟩)
    rw [Finset.insert_comm i j K]
    linarith only [hh]
  | trans hp hq ih1 ih2 =>
    exact (ih1 K hB hK hL).trans (ih2 K hB hK (by
      rw [←List.toFinset_eq_of_perm _ _ hp]
      exact hL))

/-- Canonical value of a chain from K to T. -/
def chainTo (a : Finset ι → ι → ℝ) (K T : Finset ι) : ℝ :=
  chainSum a K (T\K).toList

theorem chainTo_eq_list (a : Finset ι → ι → ℝ) (B T K V : Finset ι)
    (h : freshSquareOn a B T) (hB : B ⊆ K) (hKV : K ⊆ V) (hVT : V ⊆ T)
    (L : List ι) (hL : L.Nodup) (heq : L.toFinset = V \ K) :
    chainSum a K L = chainTo a K V := by
  apply chainSum_perm a B T h L (V\K).toList
    (List.perm_of_nodup_nodup_toFinset_eq hL (Finset.nodup_toList _) (by simpa using heq))
    K hB (hKV.trans hVT)
  rw [heq]
  exact Finset.sdiff_subset.trans hVT

theorem chainTo_insert (a : Finset ι → ι → ℝ) (B T K V : Finset ι) (i : ι)
    (h : freshSquareOn a B T) (hB : B ⊆ K) (hKV : K ⊆ V) (hVT : insert i V ⊆ T)
    (hi : i ∉ V) :
    chainTo a K (insert i V) = chainTo a K V + a V i := by
  let L := (V\K).toList ++ [i]
  have hi' : i∉(V\K).toList := by
    simpa using (show i∉V\K from fun h=>hi (Finset.mem_sdiff.mp h).1)
  have hLn : L.Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _,List.nodup_singleton _,?_⟩
    intro j hj k hk hjk
    exact hi' (List.mem_singleton.mp hk ▸ hjk ▸ hj)
  have hLf : L.toFinset=insert i V\K := by
    have hik : i∉K := fun hh=>hi (hKV hh)
    ext j
    simp only [L,List.toFinset_append,Finset.toList_toFinset,List.toFinset_cons,
      List.toFinset_nil,insert_empty_eq,Finset.mem_union,Finset.mem_sdiff,
      Finset.mem_singleton,Finset.mem_insert]
    constructor
    · rintro (⟨hj,hjk⟩|rfl)
      · exact ⟨Or.inr hj,hjk⟩
      · exact ⟨Or.inl rfl,hik⟩
    · rintro ⟨rfl|hj,hjk⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨hj,hjk⟩
  rw [←chainTo_eq_list a B T K (insert i V) h hB (hKV.trans (Finset.subset_insert _ _)) hVT L hLn
      hLf]
  unfold L
  rw [chainSum_append]
  simp only [Finset.toList_toFinset,chainSum,add_zero]
  rw [Finset.union_sdiff_of_subset hKV]
  simp [stepAngle,hi,chainTo]

/-- The reals `x` and `y` differ by an integer multiple of `2π`. -/
def PhaseCong (x y : ℝ) : Prop := ∃ n : ℤ,x-y=2*Real.pi*(n:ℝ)

theorem phaseCong_add {x y u v : ℝ} (h1 : PhaseCong x y) (h2 : PhaseCong u v) :
    PhaseCong (x+u) (y+v) := by
  obtain ⟨n,hn⟩:=h1
  obtain ⟨m,hm⟩:=h2
  exact ⟨n+m,by push_cast; linarith [hn,hm]⟩

theorem phaseCong_sub {x y u v : ℝ} (h1 : PhaseCong x y) (h2 : PhaseCong u v) :
    PhaseCong (x-u) (y-v) := by
  obtain ⟨n,hn⟩:=h1
  obtain ⟨m,hm⟩:=h2
  exact ⟨n-m,by push_cast; linarith [hn,hm]⟩

theorem chainSum_congruent (a : Finset ι → ι → ℝ) (p : Finset ι → ℝ) (B T : Finset ι)
    (hphase : ∀ K i, B ⊆ K → insert i K ⊆ T → i ∉ K →
      PhaseCong (a K i) (p K - p (insert i K))) (K : Finset ι) (L : List ι)
    (hB : B ⊆ K) (hKT : K ⊆ T) (hLT : L.toFinset ⊆ T) :
    PhaseCong (chainSum a K L) (p K-p (K∪L.toFinset)) := by
  induction L generalizing K with
  | nil => exact ⟨0,by simp [chainSum]⟩
  | cons i L ih =>
    have hiT : i∈T := hLT (by simp)
    have hiK : insert i K⊆T := Finset.insert_subset_iff.mpr ⟨hiT,hKT⟩
    have htail := ih (insert i K) (hB.trans (Finset.subset_insert _ _)) hiK
      (by exact (Finset.subset_insert i _).trans (by simpa only [List.toFinset_cons] using hLT))
    have hstep : PhaseCong (stepAngle a K i) (p K-p (insert i K)) := by
      by_cases hi : i∈K
      · exact ⟨0,by simp [stepAngle,hi,Finset.insert_eq_of_mem hi]⟩
      · simpa [stepAngle,hi] using hphase K i hB hiK hi
    have hsum := phaseCong_add hstep htail
    have he : insert i K∪L.toFinset=K∪insert i L.toFinset := by ext j;simp
    have he' : (p K-p (insert i K))+(p (insert i K)-p (insert i K∪L.toFinset)) =
        p K-p (K∪(i::L).toFinset) := by rw [he,List.toFinset_cons]; ring
    rw [he'] at hsum
    exact hsum

theorem chainTo_congruent (a : Finset ι → ι → ℝ) (p : Finset ι → ℝ) (B T K V : Finset ι)
    (hphase : ∀ K i, B ⊆ K → insert i K ⊆ T → i ∉ K →
      PhaseCong (a K i) (p K - p (insert i K))) (hB : B ⊆ K) (hKV : K ⊆ V) (hVT : V ⊆ T) :
    PhaseCong (chainTo a K V) (p K-p V) := by
  have h := chainSum_congruent a p B T hphase K (V\K).toList hB (hKV.trans hVT)
    (by rw [Finset.toList_toFinset]; exact Finset.sdiff_subset.trans hVT)
  rw [Finset.toList_toFinset,Finset.union_sdiff_of_subset hKV] at h
  exact h

/-- The angle from `K0` along `L` without `b`, then the edge adding `b`, minus the chain angle from
`K1` to `L`. -/
def unionCorrection (a : Finset ι → ι → ℝ) (K0 K1 : Finset ι) (b : ι) (L : Finset ι) : ℝ :=
  chainTo a K0 (L.erase b) + a (L.erase b) b - chainTo a K1 L

theorem unionCorrection_congruent (a : Finset ι → ι → ℝ) (p : Finset ι → ℝ)
    (K0 K1 L : Finset ι) (b : ι)
    (hK0 : K0 ⊆ L.erase b) (hK1 : K1 ⊆ L)
    (hphase0 : ∀ K i, K0 ⊆ K → insert i K ⊆ L.erase b → i ∉ K →
      PhaseCong (a K i) (p K - p (insert i K)))
    (hphase1 : ∀ K i, K1 ⊆ K → insert i K ⊆ L → i ∉ K →
      PhaseCong (a K i) (p K - p (insert i K)))
    (hphaseb : PhaseCong (a (L.erase b) b) (p (L.erase b) - p L)) :
    PhaseCong (unionCorrection a K0 K1 b L) (p K0-p K1) := by
  have hh0 := chainTo_congruent a p K0 (L.erase b) K0 (L.erase b) hphase0 (by rfl) hK0 (by rfl)
  have hh1 := chainTo_congruent a p K1 L K1 L hphase1 (by rfl) hK1 (by rfl)
  have hh := phaseCong_sub (phaseCong_add hh0 hphaseb) hh1
  have he : (p K0-p (L.erase b))+(p (L.erase b)-p L)-(p K1-p L)=p K0-p K1 := by ring
  rw [he] at hh
  exact hh

/-- Adding one extra admissible element preserves the correction. The
square premise is exactly the skipped/gated square at the old base. -/
theorem unionCorrection_insert (a : Finset ι → ι → ℝ) (K0 K1 L : Finset ι) (b i : ι)
    (hK0 : K0 ⊆ L.erase b) (hK1 : K1 ⊆ L) (hb : b ∈ L) (hi : i ∉ L)
    (h0 : freshSquareOn a K0 ((insert i L).erase b))
    (h1 : freshSquareOn a K1 (insert i L))
    (hMix : a (L.erase b) i + a (insert i (L.erase b)) b =
       a (L.erase b) b + a L i) :
    unionCorrection a K0 K1 b (insert i L)=unionCorrection a K0 K1 b L := by
  have hib : i≠b := fun Eq=>hi (Eq ▸ hb)
  have he : (insert i L).erase b=insert i (L.erase b) := by
    ext j
    by_cases hj:j=i <;> simp [Finset.mem_erase,hj,hib]
  have hie : i∉L.erase b := fun H=>hi (Finset.mem_erase.mp H).2
  have hh0 := chainTo_insert a K0 ((insert i L).erase b) K0 (L.erase b) i h0
    (by rfl) hK0 (by rw [←he]) hie
  have hh1 := chainTo_insert a K1 (insert i L) K1 L i h1 (by rfl) hK1 (by rfl) hi
  unfold unionCorrection
  rw [he,hh0,hh1]
  linarith only [hMix]

theorem freshSquareOn_mono (a : Finset ι → ι → ℝ) (B T V : Finset ι)
    (h : freshSquareOn a B T) (hVT : V ⊆ T) : freshSquareOn a B V :=
  fun K i j hB hV hi hj hij=>h K i j hB (hV.trans hVT) hi hj hij

/-- Arbitrary admissible enlargement from a minimal union to a common union.
Only the relevant mixed squares are needed, not a global square property. -/
theorem unionCorrection_enlarge (a : Finset ι → ι → ℝ) (K0 K1 L U : Finset ι) (b : ι)
    (hK0 : K0 ⊆ L.erase b) (hK1 : K1 ⊆ L) (hb : b ∈ L) (hLU : L ⊆ U)
    (h0 : freshSquareOn a K0 (U.erase b)) (h1 : freshSquareOn a K1 U)
    (hMix : ∀ V i, L ⊆ V → insert i V ⊆ U → i ∉ V →
      a (V.erase b) i + a (insert i (V.erase b)) b = a (V.erase b) b + a V i) :
    unionCorrection a K0 K1 b U=unionCorrection a K0 K1 b L := by
  have haux (D : Finset ι) (hD : D⊆U\L) :
      unionCorrection a K0 K1 b (L∪D)=unionCorrection a K0 K1 b L := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert i D hi ih =>
      have hD' : D⊆U\L := (Finset.subset_insert _ _).trans hD
      have hi' : i∈U\L := hD (Finset.mem_insert_self _ _)
      have hiV : i∉L∪D := by simp [hi,(Finset.mem_sdiff.mp hi').2]
      have hVU : insert i (L∪D)⊆U := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hi').1,
        Finset.union_subset hLU (hD'.trans Finset.sdiff_subset)⟩
      have hVL : L⊆L∪D := Finset.subset_union_left
      have hV0 : K0⊆(L∪D).erase b := hK0.trans (Finset.erase_subset_erase _ hVL)
      have hV1 : K1⊆L∪D := hK1.trans hVL
      have hr := unionCorrection_insert a K0 K1 (L∪D) b i hV0 hV1 (hVL hb) hiV
        (freshSquareOn_mono a K0 (U.erase b) ((insert i (L∪D)).erase b) h0
            (Finset.erase_subset_erase _ hVU))
        (freshSquareOn_mono a K1 U (insert i (L∪D)) h1 hVU) (hMix (L∪D) i hVL hVU hiV)
      have he : L∪insert i D=insert i (L∪D) := by ext j;simp
      rw [he,hr]
      exact ih hD'
  have h := haux (U\L) (by rfl)
  simpa only [Finset.union_sdiff_of_subset hLU] using h

/-- The two common-union corrections cancel intermediate chains. The
only remaining comparison is the two gated edges on the common base. -/
theorem commonUnion_coherence (a : Finset ι → ι → ℝ)
    (K00 K10 K01 K11 U : Finset ι) (b c : ι)
    (hbc : b ≠ c) (hb : b ∈ U) (hc : c ∈ U)
    (hSquare : a (U.erase b |>.erase c) b + a (insert b (U.erase b |>.erase c)) c =
      a (U.erase b |>.erase c) c + a (insert c (U.erase b |>.erase c)) b) :
    unionCorrection a K00 K10 b (U.erase c) + unionCorrection a K10 K11 c U =
      unionCorrection a K00 K01 c (U.erase b) + unionCorrection a K01 K11 b U := by
  have he : (U.erase c).erase b=(U.erase b).erase c := by ext j; simp [Finset.mem_erase]; tauto
  have heb : insert b ((U.erase b).erase c)=U.erase c := by
    ext j
    by_cases hj:j=b
    · simp [hj,hbc,hb]
    · simp [hj,Finset.mem_erase]
  have hec : insert c ((U.erase b).erase c)=U.erase b := by
    ext j
    by_cases hj:j=c
    · simp [hj,Ne.symm hbc,hc]
    · simp [hj,Finset.mem_erase]
  rw [heb,hec] at hSquare
  unfold unionCorrection
  rw [he]
  linarith only [hSquare]

theorem chainSum_bound (a : Finset ι → ι → ℝ) (B T K : Finset ι) (L : List ι) (C : ℝ)
    (hC : 0 ≤ C) (hB : B ⊆ K) (hKT : K ⊆ T) (hLT : L.toFinset ⊆ T)
    (hEdge : ∀ V i, B ⊆ V → insert i V ⊆ T → i ∉ V → |a V i| ≤ C) :
    |chainSum a K L|≤(L.length:ℝ)*C := by
  induction L generalizing K with
  | nil => simp [chainSum]
  | cons i L ih =>
    have hiT : i∈T := hLT (by simp)
    have hiK : insert i K⊆T := Finset.insert_subset_iff.mpr ⟨hiT,hKT⟩
    have htail := ih (insert i K) (hB.trans (Finset.subset_insert _ _)) hiK
      (by exact (Finset.subset_insert i _).trans (by simpa only [List.toFinset_cons] using hLT))
    have hstep : |stepAngle a K i|≤C := by
      by_cases hi:i∈K
      · simp [stepAngle,hi,hC]
      · simpa [stepAngle,hi] using hEdge K i hB hiK hi
    simp only [chainSum,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add hstep htail).trans (by ring_nf; exact le_refl _))

theorem chainTo_bound (a : Finset ι → ι → ℝ) (B T K V : Finset ι) (C : ℝ)
    (hC : 0 ≤ C) (hB : B ⊆ K) (hKV : K ⊆ V) (hVT : V ⊆ T)
    (hEdge : ∀ U i, B ⊆ U → insert i U ⊆ T → i ∉ U → |a U i| ≤ C) :
    |chainTo a K V|≤((V\K).card:ℝ)*C := by
  simpa only [chainTo,Finset.length_toList] using
    chainSum_bound a B T K (V\K).toList C hC hB (hKV.trans hVT)
      (by rw [Finset.toList_toFinset];exact Finset.sdiff_subset.trans hVT) hEdge

theorem chainSum_continuousOn {Y : Type*} [TopologicalSpace Y] (a : Finset ι → ι → Y → ℝ)
    (G : Set Y) (B T K : Finset ι) (L : List ι)
    (hB : B ⊆ K) (hKT : K ⊆ T) (hLT : L.toFinset ⊆ T)
    (hEdge : ∀ U i, B ⊆ U → insert i U ⊆ T → i ∉ U → ContinuousOn (a U i) G) :
    ContinuousOn (fun x=>chainSum (fun U i=>a U i x) K L) G := by
  induction L generalizing K with
  | nil => exact continuousOn_const
  | cons i L ih =>
    have hiT : i∈T := hLT (by simp)
    have hiK : insert i K⊆T := Finset.insert_subset_iff.mpr ⟨hiT,hKT⟩
    have htail := ih (insert i K) (hB.trans (Finset.subset_insert _ _)) hiK
      (by exact (Finset.subset_insert i _).trans (by simpa only [List.toFinset_cons] using hLT))
    have hstep : ContinuousOn (fun x=>stepAngle (fun U i=>a U i x) K i) G := by
      by_cases hi:i∈K
      · simpa [stepAngle,hi] using (continuousOn_const : ContinuousOn (fun _ :Y=>(0:ℝ)) G)
      · simpa [stepAngle,hi] using hEdge K i hB hiK hi
    exact hstep.add htail

theorem chainTo_continuousOn {Y : Type*} [TopologicalSpace Y] (a : Finset ι → ι → Y → ℝ)
    (G : Set Y) (B T K V : Finset ι)
    (hB : B ⊆ K) (hKV : K ⊆ V) (hVT : V ⊆ T)
    (hEdge : ∀ U i, B ⊆ U → insert i U ⊆ T → i ∉ U → ContinuousOn (a U i) G) :
    ContinuousOn (fun x=>chainTo (fun U i=>a U i x) K V) G :=
  chainSum_continuousOn a G B T K (V\K).toList hB (hKV.trans hVT)
    (by rw [Finset.toList_toFinset];exact Finset.sdiff_subset.trans hVT) hEdge

end FourierCanonicalChains

end
end FourierBank
