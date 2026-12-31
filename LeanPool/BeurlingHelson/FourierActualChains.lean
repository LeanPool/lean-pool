/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCanonicalChains
public import LeanPool.BeurlingHelson.FourierActualScan
public import LeanPool.BeurlingHelson.FourierDiagonalProducts

/-! # Chains of Fourier masks and their edge angles -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierActualChains
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierConcreteGates FourierMaskList
open FourierSmoothGate FourierSmoothEdges FourierCanonicalEdge FourierActualScan
    FourierCanonicalChains
open FourierHitCover
open scoped BigOperators

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The shared analytic data of a finite correction problem. Actual gate
and base lower bounds are separately quantified on only the needed region. -/
structure ChainContext (L : List MaskRow) where
  /-- The measurable complex function of modulus at most one used in the masked Fourier transforms.
  -/
  θ : ℝ→ℂ
  /-- The real base weight by which all row masks are multiplied. -/
  base : ℝ→ℝ
  /-- The smoothing parameter used for the mask paths and edge angles. -/
  δ : ℝ
  /-- The threshold on the mass drop used to accept an index into the kept set. -/
  γ : ℝ
  θm : Measurable θ
  θbound : ∀ y,‖θ y‖≤1
  basem : Measurable base
  wmem : ∀ k : Fin L.length,Measurable (L.get k).mask
  basebound : unitBound base
  wbound : ∀ k : Fin L.length,unitBound (L.get k).mask
  δpos : 0<δ
  γbound : γ≤1/20

variable {L : List MaskRow}

/-- The subset of `A` accepted by the greedy scan with base weight `C.base` and threshold `C.γ`. -/
def kept (C : ChainContext L) (A : Finset (Fin L.length)) :=
  accepted ν C.base L C.γ A

/-- The edge angle of index `i` over the kept set `K`, evaluated at frequency `x`. -/
def angle (C : ChainContext L) (x : ℝ) (K : Finset (Fin L.length)) (i : Fin L.length) :=
  actualAngle ν C.θ C.base L K i C.δ x

/-- The masked Fourier transform at `x` with weight `rawMask C.base L K` has norm at least `3/4`. -/
def goodBase (C : ChainContext L) (x : ℝ) (K : Finset (Fin L.length)) : Prop :=
  3/4≤‖maskedFourier ν C.θ (fun y=>(rawMask C.base L K y:ℂ)) x‖

/-- The edge signal of mask `i` over `K` has norm greater than `9/10` for every path time `t ∈
[0,2]`. -/
def goodGate (C : ChainContext L) (x : ℝ) (K : Finset (Fin L.length)) (i : Fin L.length) : Prop :=
  ∀ t∈Set.Icc (0:ℝ) 2,9/10<‖edgeSignal ν C.θ (rawMask C.base L K) (L.get i).mask C.δ x t‖

/-- The masked Fourier transform stays nonzero on the whole square `[0,2]^2` of smoothing paths for
masks `i` and `j`. -/
def goodSquare (C : ChainContext L) (x : ℝ) (K : Finset (Fin L.length)) (i j : Fin L.length) :
    Prop :=
  ∀ r∈Set.Icc (0:ℝ) 2,∀ s∈Set.Icc (0:ℝ) 2,
    maskedFourier ν C.θ (fun y=>(rawMask C.base L K y*smoothPath (L.get i).mask C.δ r y*
      smoothPath (L.get j).mask C.δ s y:ℝ)) x≠0

omit [IsFiniteMeasure ν] in
theorem kept_subset (C : ChainContext L) (A : Finset (Fin L.length)) : kept ν C A⊆A :=
  accepted_subset ν C.base L C.γ A

theorem actualSkipped_fresh (C : ChainContext L) (x : ℝ)
    (A T : Finset (Fin L.length)) (hTA : T ⊆ A)
    (hgood : ∀ K, kept ν C A ⊆ K → K ⊆ T → goodBase ν C x K) :
    freshSquareOn (angle ν C x) (kept ν C A) T := by
  intro K i j hB hT hi hj _
  have hiT : i∈T := hT (by simp)
  have hjT : j∈T := hT (by simp)
  have hKT : K⊆T := (Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans hT)
  exact actualSkipped_double_coherence ν C.θ C.base L K i j C.δ C.γ x hi hj
    C.θm C.θbound C.basem C.wmem C.basebound C.wbound C.δpos C.γbound
    (actualSkipped_drop ν C.base L C.γ A K i hB (hTA hiT) hi C.basem C.wmem C.basebound C.wbound)
    (actualSkipped_drop ν C.base L C.γ A K j hB (hTA hjT) hj C.basem C.wmem C.basebound C.wbound)
    (hgood K hB hKT)

theorem actualSkipped_chain_order (C : ChainContext L) (x : ℝ)
    (A T K : Finset (Fin L.length)) (l n : List (Fin L.length)) (hp : l.Perm n)
    (hTA : T ⊆ A) (hK : kept ν C A ⊆ K) (hKT : K ⊆ T) (hLT : l.toFinset ⊆ T)
    (hgood : ∀ V, kept ν C A ⊆ V → V ⊆ T → goodBase ν C x V) :
    chainSum (angle ν C x) K l=chainSum (angle ν C x) K n :=
  chainSum_perm (angle ν C x) (kept ν C A) T (actualSkipped_fresh ν C x A T hTA hgood)
    l n hp K hK hKT hLT

theorem actualSkipped_edge_margin (C : ChainContext L) (x : ℝ)
    (A K : Finset (Fin L.length)) (i : Fin L.length)
    (hK : kept ν C A ⊆ K) (hi : i ∈ A) (hni : i ∉ K)
    (hg : goodBase ν C x K) :
    ∀ t∈Set.Icc (0:ℝ) 2,1/2≤‖edgeSignal ν C.θ (rawMask C.base L K) (L.get i).mask C.δ x t‖ :=
  fun t ht=>actualSkipped_path_good ν C.θ C.base L K i C.δ C.γ x t C.θm C.θbound
    C.basem C.wmem C.basebound C.wbound C.δpos C.γbound ht
    (actualSkipped_drop ν C.base L C.γ A K i hK hi hni C.basem C.wmem C.basebound C.wbound) hg

theorem actualAngle_congruent (C : ChainContext L) (x : ℝ) (K : Finset (Fin L.length))
    (i : Fin L.length) (hi : i ∉ K) (p : Finset (Fin L.length) → ℝ)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2, edgeSignal ν C.θ (rawMask C.base L K) (L.get i).mask C.δ x t ≠ 0)
    (ha : phaseExp (p K) = maskedFourier ν C.θ (fun y => (rawMask C.base L K y : ℂ)) x /
      (‖maskedFourier ν C.θ (fun y => (rawMask C.base L K y : ℂ)) x‖ : ℂ))
    (hb : phaseExp (p (insert i K)) = maskedFourier ν C.θ
        (fun y => (rawMask C.base L (insert i K) y : ℂ)) x /
      (‖maskedFourier ν C.θ (fun y => (rawMask C.base L (insert i K) y : ℂ)) x‖ : ℂ)) :
    PhaseCong (angle ν C x K i) (p K-p (insert i K)) := by
  unfold PhaseCong angle actualAngle
  apply actualEdge_angle_congruent ν C.θ (rawMask C.base L K) (L.get i).mask C.δ x _ _
    C.θm C.θbound (rawMask_measurable C.base L K C.basem C.wmem) (C.wmem i)
    (rawMask_bounds C.base L K C.basebound C.wbound) (C.wbound i) C.δpos hn ha
  simpa only [rawMask_insert C.base L K i hi] using hb

/-- The set containing `b` and the indices kept from `A` or from `insert b A`. -/
def localUnion (C : ChainContext L) (A : Finset (Fin L.length)) (b : Fin L.length) :=
  insert b (kept ν C A ∪ kept ν C (insert b A))

/-- The union correction of the angles comparing the kept sets of `A` and `insert b A` across the
added index `b`. -/
def actualCorrection (C : ChainContext L) (x : ℝ) (A : Finset (Fin L.length)) (b : Fin L.length) :=
  unionCorrection (angle ν C x) (kept ν C A) (kept ν C (insert b A)) b (localUnion ν C A b)

omit [IsFiniteMeasure ν] in
theorem localUnion_subset (C : ChainContext L) (A : Finset (Fin L.length)) (b : Fin L.length) :
    localUnion ν C A b ⊆ insert b A := by
  unfold localUnion
  apply Finset.insert_subset_iff.mpr ⟨by simp,Finset.union_subset
    ((kept_subset ν C A).trans (Finset.subset_insert _ _)) (kept_subset ν C (insert b A))⟩

omit [IsFiniteMeasure ν] in
theorem localUnion_old (C : ChainContext L) (A : Finset (Fin L.length)) (b : Fin L.length)
    (hb : b ∉ A) :
    kept ν C A⊆(localUnion ν C A b).erase b := by
  intro i hi
  apply Finset.mem_erase.mpr
  refine ⟨?_,?_⟩
  · intro he
    exact hb (kept_subset ν C A (he ▸ hi))
  · unfold localUnion
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)

omit [IsFiniteMeasure ν] in
theorem localUnion_new (C : ChainContext L) (A : Finset (Fin L.length)) (b : Fin L.length) :
    kept ν C (insert b A)⊆localUnion ν C A b := by
  unfold localUnion
  exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem actualCorrection_enlarge (C : ChainContext L) (x : ℝ)
    (A U : Finset (Fin L.length)) (b : Fin L.length)
    (hb : b ∉ A) (hLU : localUnion ν C A b ⊆ U) (hUA : U ⊆ insert b A)
    (hgood : ∀ V, V ⊆ U → goodBase ν C x V)
    (hgate : ∀ V, V ⊆ U.erase b → goodGate ν C x V b) :
    unionCorrection (angle ν C x) (kept ν C A) (kept ν C (insert b A)) b U=
      actualCorrection ν C x A b := by
  unfold actualCorrection
  have hbL : b∈localUnion ν C A b := by simp [localUnion]
  have hOld : U.erase b⊆A := by
    intro i hi
    have hh := hUA (Finset.mem_erase.mp hi).2
    rcases Finset.mem_insert.mp hh with he|ha
    · exact False.elim ((Finset.mem_erase.mp hi).1 he)
    · exact ha
  apply unionCorrection_enlarge (angle ν C x) (kept ν C A) (kept ν C (insert b A))
    (localUnion ν C A b) U b (localUnion_old ν C A b hb) (localUnion_new ν C A b) hbL hLU
    (actualSkipped_fresh ν C x A (U.erase b) hOld
        (fun V _ hV=>hgood V (hV.trans (Finset.erase_subset _ _))))
    (actualSkipped_fresh ν C x (insert b A) U hUA (fun V _ hV=>hgood V hV))
  intro V i hLV hVU hi
  have hV : V⊆U := (Finset.subset_insert _ _).trans hVU
  have hbV : b∈V := hLV hbL
  have hib : i≠b := fun e=>hi (e ▸ hbV)
  have hiA : i∈A := hOld (Finset.mem_erase.mpr ⟨hib,hVU (Finset.mem_insert_self _ _)⟩)
  have hK : kept ν C A⊆V.erase b :=
      (localUnion_old ν C A b hb).trans (Finset.erase_subset_erase _ hLV)
  have hdrop := actualSkipped_drop ν C.base L C.γ A (V.erase b) i hK hiA
    (fun e=>hi (Finset.mem_erase.mp e).2) C.basem C.wmem C.basebound C.wbound
  have hmix := actualSkipped_mixed_coherence ν C.θ C.base L (V.erase b) i b C.δ C.γ x
    (fun e=>hi (Finset.mem_erase.mp e).2) (by simp)
    C.θm C.θbound C.basem C.wmem C.basebound C.wbound C.δpos C.γbound hdrop
    (hgate _ (Finset.erase_subset_erase _ hV))
  rw [Finset.insert_erase hbV] at hmix
  exact hmix

/-- Common union of four accepted sets and two newly gated indices. -/
def commonUnion (C : ChainContext L) (A : Finset (Fin L.length)) (b c : Fin L.length) :=
  insert b (insert c (kept ν C A ∪ kept ν C (insert b A) ∪ kept ν C (insert c A) ∪
    kept ν C (insert b (insert c A))))

omit [IsFiniteMeasure ν] in
theorem commonUnion_subset (C : ChainContext L) (A : Finset (Fin L.length)) (b c : Fin L.length) :
    commonUnion ν C A b c⊆insert b (insert c A) := by
  unfold commonUnion
  apply Finset.insert_subset_iff.mpr ⟨by simp,Finset.insert_subset_iff.mpr ⟨by simp,?_⟩⟩
  exact Finset.union_subset
    (Finset.union_subset (Finset.union_subset
      ((kept_subset ν C A).trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
      ((kept_subset ν C (insert b A)).trans
          (by intro i hi; simp only [Finset.mem_insert] at hi ⊢; tauto)))
      ((kept_subset ν C (insert c A)).trans (Finset.subset_insert _ _)))
    (kept_subset ν C (insert b (insert c A)))

omit [IsFiniteMeasure ν] in
theorem commonUnion_contains (C : ChainContext L) (A : Finset (Fin L.length)) (b c : Fin L.length) :
    let U := commonUnion ν C A b c
    b∈U ∧ c∈U ∧ kept ν C A⊆U ∧ kept ν C (insert b A)⊆U ∧
      kept ν C (insert c A)⊆U ∧ kept ν C (insert b (insert c A))⊆U := by
  dsimp only [commonUnion]
  refine ⟨by simp,by simp,?_,?_,?_,?_⟩
  all_goals
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_union]
    tauto

omit [IsFiniteMeasure ν] in
theorem commonUnion_local (C : ChainContext L) (A : Finset (Fin L.length)) (b c : Fin L.length)
    (hbc : b ≠ c) (hb : b ∉ A) (hc : c ∉ A) :
    let U := commonUnion ν C A b c
    localUnion ν C A b⊆U.erase c ∧
      localUnion ν C A c⊆U.erase b ∧
      localUnion ν C (insert b A) c⊆U ∧
      localUnion ν C (insert c A) b⊆U := by
  obtain ⟨hbU,hcU,h00,h10,h01,h11⟩ := commonUnion_contains ν C A b c
  have he : insert c (insert b A)=insert b (insert c A) := Finset.insert_comm _ _ _
  have h1 : localUnion ν C A b⊆commonUnion ν C A b c :=
    Finset.insert_subset_iff.mpr ⟨hbU,Finset.union_subset h00 h10⟩
  have h2 : localUnion ν C A c⊆commonUnion ν C A b c :=
    Finset.insert_subset_iff.mpr ⟨hcU,Finset.union_subset h00 h01⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    refine Finset.mem_erase.mpr ⟨?_,h1 hi⟩
    intro eq
    have H := localUnion_subset ν C A b (eq ▸ hi)
    simp [Ne.symm hbc,hc] at H
  · intro i hi
    refine Finset.mem_erase.mpr ⟨?_,h2 hi⟩
    intro eq
    have H := localUnion_subset ν C A c (eq ▸ hi)
    simp [hbc,hb] at H
  · unfold localUnion
    rw [he]
    exact Finset.insert_subset_iff.mpr ⟨hcU,Finset.union_subset h10 h11⟩
  · exact Finset.insert_subset_iff.mpr ⟨hbU,Finset.union_subset h01 h11⟩

/-- Actual two-gate coherence at the true minimal unions. All local
mixed-square comparisons have been discharged through actualSkipped_drop,
actual skipped/mixed full-square geometry, and the real gated path bounds.
Only the indicated actual gated full-square nonvanishing is required at the
common base. -/
theorem actualCorrection_coherence (C : ChainContext L) (x : ℝ)
    (A : Finset (Fin L.length)) (b c : Fin L.length) (hbc : b ≠ c) (hb : b ∉ A) (hc : c ∉ A)
    (hgood : ∀ V, V ⊆ commonUnion ν C A b c → goodBase ν C x V)
    (hgateb : ∀ V, V ⊆ (commonUnion ν C A b c).erase b → goodGate ν C x V b)
    (hgatec : ∀ V, V ⊆ (commonUnion ν C A b c).erase c → goodGate ν C x V c)
    (hSquare : goodSquare ν C x ((commonUnion ν C A b c).erase b |>.erase c) b c) :
    actualCorrection ν C x A b + actualCorrection ν C x (insert b A) c =
      actualCorrection ν C x A c + actualCorrection ν C x (insert c A) b := by
  let U := commonUnion ν C A b c
  obtain ⟨hbU,hcU,_,_,_,_⟩ := commonUnion_contains ν C A b c
  obtain ⟨hL1,hL2,hL3,hL4⟩ := commonUnion_local ν C A b c hbc hb hc
  have hUA : U⊆insert b (insert c A) := commonUnion_subset ν C A b c
  have hUc : U.erase c⊆insert b A := by
    intro i hi
    have hh := hUA (Finset.mem_erase.mp hi).2
    rcases Finset.mem_insert.mp hh with he|ha
    · exact Finset.mem_insert.mpr (Or.inl he)
    · rcases Finset.mem_insert.mp ha with he|ha
      · exact False.elim ((Finset.mem_erase.mp hi).1 he)
      · exact Finset.mem_insert_of_mem ha
  have hUb : U.erase b⊆insert c A := by
    intro i hi
    rcases Finset.mem_insert.mp (hUA (Finset.mem_erase.mp hi).2) with he|ha
    · exact False.elim ((Finset.mem_erase.mp hi).1 he)
    · exact ha
  have h1 := actualCorrection_enlarge ν C x A (U.erase c) b hb hL1 hUc
    (fun V hV=>hgood V (hV.trans (Finset.erase_subset _ _)))
    (fun V hV=>hgateb V (hV.trans (Finset.erase_subset_erase _ (Finset.erase_subset _ _))))
  have h2 := actualCorrection_enlarge ν C x A (U.erase b) c hc hL2 hUb
    (fun V hV=>hgood V (hV.trans (Finset.erase_subset _ _)))
    (fun V hV=>hgatec V (hV.trans (Finset.erase_subset_erase _ (Finset.erase_subset _ _))))
  have h3 := actualCorrection_enlarge ν C x (insert b A) U c (by simp [Ne.symm hbc,hc])
    hL3 (by simpa only [Finset.insert_comm c b A] using hUA) hgood hgatec
  have h4 := actualCorrection_enlarge ν C x (insert c A) U b (by simp [hbc,hb]) hL4 hUA hgood hgateb
  have hs := actualSquare_angles ν C.θ C.base L (U.erase b |>.erase c) b c C.δ x
    (by simp) (by simp) C.θm C.θbound C.basem C.wmem C.basebound C.wbound C.δpos hSquare
  have h := commonUnion_coherence (angle ν C x) (kept ν C A) (kept ν C (insert b A))
    (kept ν C (insert c A)) (kept ν C (insert b (insert c A))) U b c hbc hbU hcU hs
  rw [Finset.insert_comm c b A] at h3
  rw [h1,h2,h3,h4] at h
  exact h

theorem actualCorrection_congruent (C : ChainContext L) (x : ℝ)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A) (p : Finset (Fin L.length) → ℝ)
    (hgood : ∀ V, V ⊆ localUnion ν C A b → goodBase ν C x V)
    (hgate : goodGate ν C x ((localUnion ν C A b).erase b) b)
    (harg : ∀ V, V ⊆ localUnion ν C A b → phaseExp (p V) = maskedFourier ν C.θ
      (fun y => (rawMask C.base L V y : ℂ)) x /
      (‖maskedFourier ν C.θ (fun y => (rawMask C.base L V y : ℂ)) x‖ : ℂ)) :
    PhaseCong (actualCorrection ν C x A b) (p (kept ν C A)-p (kept ν C (insert b A))) := by
  let U := localUnion ν C A b
  have hbU : b∈U := by simp [U,localUnion]
  have hUA : U⊆insert b A := localUnion_subset ν C A b
  have hU0 : U.erase b⊆A := by
    intro i hi
    rcases Finset.mem_insert.mp (hUA (Finset.mem_erase.mp hi).2) with he|ha
    · exact False.elim ((Finset.mem_erase.mp hi).1 he)
    · exact ha
  unfold actualCorrection
  apply unionCorrection_congruent (angle ν C x) p (kept ν C A) (kept ν C (insert b A)) U b
    (localUnion_old ν C A b hb) (localUnion_new ν C A b)
  · intro K i hK hT hi
    have hKT : K⊆U := ((Finset.subset_insert _ _).trans hT).trans (Finset.erase_subset _ _)
    have hiA : i∈A := hU0 (hT (Finset.mem_insert_self _ _))
    exact actualAngle_congruent ν C x K i hi p
      (fun t ht=>norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
        (actualSkipped_edge_margin ν C x A K i hK hiA hi (hgood K hKT) t ht)))
      (harg K hKT) (harg _ (hT.trans (Finset.erase_subset _ _)))
  · intro K i hK hT hi
    have hKT : K⊆U := (Finset.subset_insert _ _).trans hT
    have hiA : i∈insert b A := hUA (hT (Finset.mem_insert_self _ _))
    exact actualAngle_congruent ν C x K i hi p
      (fun t ht=>norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
        (actualSkipped_edge_margin ν C x (insert b A) K i hK hiA hi (hgood K hKT) t ht)))
      (harg K hKT) (harg _ hT)
  · have h := actualAngle_congruent ν C x (U.erase b) b (by simp) p
      (fun t ht=>norm_pos_iff.mp (lt_trans (by norm_num) (hgate t ht)))
      (harg _ (Finset.erase_subset _ _)) (harg _ (by rw [Finset.insert_erase hbU]))
    rwa [Finset.insert_erase hbU] at h

theorem angle_continuousOn (C : ChainContext L) (G : Set ℝ) (hG : IsOpen G)
    (K : Finset (Fin L.length)) (i : Fin L.length)
    (hn : ∀ x ∈ G, ∀ t ∈ Set.Icc (0 : ℝ) 2, edgeSignal ν C.θ (rawMask C.base L K) (L.get i).mask
        C.δ x t ≠ 0) :
    ContinuousOn (fun x=>angle ν C x K i) G :=
  actualEdge_angle_continuous ν C.θ (rawMask C.base L K) (L.get i).mask C.δ hG
    C.θm C.θbound (rawMask_measurable C.base L K C.basem C.wmem) (C.wmem i)
    (rawMask_bounds C.base L K C.basebound C.wbound) (C.wbound i) C.δpos hn

theorem actualCorrection_continuousOn (C : ChainContext L) (G : Set ℝ) (hG : IsOpen G)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A)
    (hgood : ∀ x ∈ G, ∀ V, V ⊆ localUnion ν C A b → goodBase ν C x V)
    (hgate : ∀ x ∈ G, goodGate ν C x ((localUnion ν C A b).erase b) b) :
    ContinuousOn (fun x=>actualCorrection ν C x A b) G := by
  let U := localUnion ν C A b
  let a := fun K i x=>angle ν C x K i
  have hUA : U⊆insert b A := localUnion_subset ν C A b
  have hU0 : U.erase b⊆A := by
    intro i hi
    rcases Finset.mem_insert.mp (hUA (Finset.mem_erase.mp hi).2) with he|ha
    · exact False.elim ((Finset.mem_erase.mp hi).1 he)
    · exact ha
  have hOld := chainTo_continuousOn a G (kept ν C A) (U.erase b) (kept ν C A) (U.erase b)
    (by rfl) (localUnion_old ν C A b hb) (by rfl) (fun K i hK hT hi=>by
      apply angle_continuousOn ν C G hG K i
      intro x hx t ht
      have hKT : K⊆U := ((Finset.subset_insert _ _).trans hT).trans (Finset.erase_subset _ _)
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (actualSkipped_edge_margin ν C x A K i
        hK (hU0 (hT (Finset.mem_insert_self _ _))) hi (hgood x hx K hKT) t ht)))
  have hNew := chainTo_continuousOn a G (kept ν C (insert b A)) U (kept ν C (insert b A)) U
    (by rfl) (localUnion_new ν C A b) (by rfl) (fun K i hK hT hi=>by
      apply angle_continuousOn ν C G hG K i
      intro x hx t ht
      have hKT : K⊆U := (Finset.subset_insert _ _).trans hT
      exact norm_pos_iff.mp
          (lt_of_lt_of_le (by norm_num) (actualSkipped_edge_margin ν C x (insert b A) K i
        hK (hUA (hT (Finset.mem_insert_self _ _))) hi (hgood x hx K hKT) t ht)))
  have hGated := angle_continuousOn ν C G hG (U.erase b) b
    (fun x hx t ht=>norm_pos_iff.mp (lt_trans (by norm_num) (hgate x hx t ht)))
  exact (hOld.add hGated).sub hNew

omit [IsFiniteMeasure ν] in
theorem localUnion_card (C : ChainContext L) (A : Finset (Fin L.length)) (b : Fin L.length)
    (h : ℕ) (hrank : ∀ V, (kept ν C V).card ≤ h) :
    (localUnion ν C A b).card≤2*h+1 := by
  unfold localUnion
  have hh := Finset.card_insert_le b (kept ν C A∪kept ν C (insert b A))
  have hu := Finset.card_union_le (kept ν C A) (kept ν C (insert b A))
  have ha:=hrank A
  have hd:=hrank (insert b A)
  omega

omit [IsFiniteMeasure ν] in
theorem commonUnion_card (C : ChainContext L) (A : Finset (Fin L.length)) (b c : Fin L.length)
    (h : ℕ) (hrank : ∀ V, (kept ν C V).card ≤ h) :
    (commonUnion ν C A b c).card≤4*h+2 := by
  let a := kept ν C A
  let d := kept ν C (insert b A)
  let e := kept ν C (insert c A)
  let f := kept ν C (insert b (insert c A))
  have ha : a.card≤h := hrank A
  have hd : d.card≤h := hrank (insert b A)
  have he : e.card≤h := hrank (insert c A)
  have hf : f.card≤h := hrank (insert b (insert c A))
  have h1 : (a∪d).card≤2*h := by have hu:=Finset.card_union_le a d; omega
  have h2 : (a∪d∪e).card≤3*h := by have hu:=Finset.card_union_le (a∪d) e; omega
  have h3 : (a∪d∪e∪f).card≤4*h := by have hu:=Finset.card_union_le (a∪d∪e) f; omega
  have h4 := Finset.card_insert_le c (a∪d∪e∪f)
  have h5 := Finset.card_insert_le b (insert c (a∪d∪e∪f))
  change (insert b (insert c (a∪d∪e∪f))).card≤_
  omega

/-- The quantity `4 * π * M * (1 - log (smoothEps C.δ))` bounding the cost of one edge. -/
def edgeCost (C : ChainContext L) (M : ℝ) : ℝ := 4*Real.pi*M*(1-Real.log (smoothEps C.δ))

theorem angle_bound (C : ChainContext L) (M x : ℝ) (K : Finset (Fin L.length)) (i : Fin L.length)
    (hM : 0 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2, 1 / 2 ≤ ‖edgeSignal ν C.θ (rawMask C.base L K) (L.get i).mask
        C.δ x t‖) :
    |angle ν C x K i|≤edgeCost C M :=
  actualEdge_angle_bound ν C.θ (rawMask C.base L K) (L.get i).mask C.δ M x hν hM
    C.θm C.θbound (rawMask_measurable C.base L K C.basem C.wmem) (C.wmem i)
    (rawMask_bounds C.base L K C.basebound C.wbound) (C.wbound i) C.δpos hn

theorem actualCorrection_bound (C : ChainContext L) (M x : ℝ) (A : Finset (Fin L.length))
    (b : Fin L.length)
    (hb : b ∉ A) (hM : 0 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hgood : ∀ V, V ⊆ localUnion ν C A b → goodBase ν C x V)
    (hgate : goodGate ν C x ((localUnion ν C A b).erase b) b) :
    |actualCorrection ν C x A b|≤
      (2*((localUnion ν C A b).card:ℝ)+1)*edgeCost C M := by
  let U := localUnion ν C A b
  let E := edgeCost C M
  have he : 0≤E := by
    unfold E edgeCost
    have hh := Real.log_nonpos (smoothEps_pos C.δ C.δpos).le (smoothEps_le_one C.δ C.δpos)
    exact mul_nonneg (by positivity) (by linarith)
  have hUA : U⊆insert b A := localUnion_subset ν C A b
  have hU0 : U.erase b⊆A := by
    intro i hi
    rcases Finset.mem_insert.mp (hUA (Finset.mem_erase.mp hi).2) with eq|ha
    · exact False.elim ((Finset.mem_erase.mp hi).1 eq)
    · exact ha
  have hOld := chainTo_bound (angle ν C x) (kept ν C A) (U.erase b) (kept ν C A) (U.erase b)
    E he (by rfl) (localUnion_old ν C A b hb) (by rfl) (fun K i hK hT hi=>by
      apply angle_bound ν C M x K i hM hν
      have hKT : K⊆U := ((Finset.subset_insert _ _).trans hT).trans (Finset.erase_subset _ _)
      exact actualSkipped_edge_margin ν C x A K i hK (hU0 (hT (Finset.mem_insert_self _ _))) hi
          (hgood K hKT))
  have hNew := chainTo_bound (angle ν C x) (kept ν C (insert b A)) U (kept ν C (insert b A)) U
    E he (by rfl) (localUnion_new ν C A b) (by rfl) (fun K i hK hT hi=>by
      apply angle_bound ν C M x K i hM hν
      have hKT : K⊆U := (Finset.subset_insert _ _).trans hT
      exact actualSkipped_edge_margin ν C x (insert b A) K i hK
          (hUA (hT (Finset.mem_insert_self _ _))) hi (hgood K hKT))
  have hb0 := angle_bound ν C M x (U.erase b) b hM hν
    (fun t ht=>le_trans (by norm_num) (hgate t ht).le)
  have hcard0 : ((U.erase b\kept ν C A).card:ℝ)≤U.card := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans (Finset.erase_subset _ _))
  have hcard1 : ((U\kept ν C (insert b A)).card:ℝ)≤U.card := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  let a := chainTo (angle ν C x) (kept ν C A) (U.erase b)
  let d := angle ν C x (U.erase b) b
  let e := chainTo (angle ν C x) (kept ν C (insert b A)) U
  change |a+d-e|≤(2*(U.card:ℝ)+1)*E
  have h0 : |a|≤(U.card:ℝ)*E := hOld.trans (mul_le_mul_of_nonneg_right hcard0 he)
  have h1 : |e|≤(U.card:ℝ)*E := hNew.trans (mul_le_mul_of_nonneg_right hcard1 he)
  have h2 : |d|≤E := hb0
  calc
    _ ≤ |a+d|+|e| := abs_sub _ _
    _ ≤ (|a|+|d|)+|e| := add_le_add (abs_add_le a d) (le_refl |e|)
    _ ≤ (U.card:ℝ)*E+E+(U.card:ℝ)*E := add_le_add (add_le_add h0 h2) h1
    _ = _ := by ring

section Standardized
open FourierDiagonalProducts FourierStrongComposition WeakMeasureCore FourierSmoothSelfCharge

theorem rawStdWitness (C : ChainContext L) (k e0 e : ℝ) (K : Finset (Fin L.length))
    (hk : 0 ≤ k) (he0 : 0 ≤ e0) (he : 0 ≤ e)
    (hBase : StdRawWitness ν k e0 (fun x => (C.base x : ℂ)))
    (hW : ∀ i, StdRawWitness ν k e (fun x => ((L.get i).mask x : ℂ))) :
    StdRawWitness ν k (e0+(K.card:ℝ)*e) (fun x=>(rawMask C.base L K x:ℂ)) := by
  have hProd := std_raw_finset_product ν k e hk he K (fun i x=>((L.get i).mask x:ℂ)) (fun i _=>hW i)
  have hh := std_raw_mul ν k e0 ((K.card:ℝ)*e) hk he0 (by positivity)
    (fun x=>(C.base x:ℂ)) (fun x=>∏ i∈K,((L.get i).mask x:ℂ)) hBase hProd
  simpa only [rawMask,Complex.ofReal_mul,Complex.ofReal_prod] using hh

theorem standardized_goodBase (C : ChainContext L) (M lam ep x : ℝ) (K : Finset (Fin L.length))
    (hM : 0 < M) (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (he0 : 0 ≤ ep) (he1 : ep ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν C.θ (fun _ => 1) x‖ = 1)
    (hW : StdRawWitness ν (lam / M) ep (fun x => (rawMask C.base L K x : ℂ))) :
    goodBase ν C x K := by
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hStrong⟩:=std_raw_two_budget ν M lam ep hM hlam he0 he1 _ hW
  let : Fintype τ := hτ
  have hWeak := strongWeak_to_mweak ν p (fun t=>χ (s t)) M (2*lam) hν hStrong
  have hh := raw_global_goodness ν C.θ p s x (2*lam) C.θm C.θbound hp hp1 hunit hWeak
  rw [hm] at hh
  unfold goodBase
  nlinarith [norm_nonneg (maskedFourier ν C.θ (fun y=>(rawMask C.base L K y:ℂ)) x)]

theorem standardized_gate_square_margin (C : ChainContext L) (h : ℕ) (M lam ep x : ℝ)
    (K : Finset (Fin L.length)) (i j : Fin L.length) (hK : K.card ≤ h)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (he0 : 0 ≤ ep) (he1 : ep ≤ 1) (hδ : C.δ = m8delta M) (hseam : 2 * M * m8delta M ≤ 1 / 50)
    (hList : MaskListGood ν C.base M C.γ (1 / (100000 * M)) L)
    (hunit : ∀ x, ‖maskedFourier ν C.θ (fun _ => 1) x‖ = 1)
    (hU0 : rawMask C.base L K 0 = 1)
    (hW : StdRawWitness ν (lam / M) ep (fun x => (rawMask C.base L K x : ℂ)))
    (hi : x ∈ gateOpen ν C.θ C.base L h M i) (hj : x ∈ gateOpen ν C.θ C.base L h M j) :
    ∀ r∈Set.Icc (0:ℝ) 2,∀ s∈Set.Icc (0:ℝ) 2,
      9/10<‖maskedFourier ν C.θ (fun y=>(rawMask C.base L K y*
        smoothPath (L.get i).mask C.δ r y*smoothPath (L.get j).mask C.δ s y:ℝ)) x‖ := by
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hStrong⟩:=std_raw_two_budget ν M lam ep (by linarith) hlam he0 he1 _ hW
  let : Fintype τ := hτ
  have hWeak := strongWeak_to_mweak ν p (fun t=>χ (s t)) M (2*lam) hν hStrong
  have hWeak' : mweak ν p (fun t=>χ (s t)) (1/1000) := fun f hf hb=>(hWeak f hf hb).trans hlam1
  let A : SmallSubsets L.length h := ⟨K,by simp [hK]⟩
  intro r hr t ht
  rw [hδ]
  exact gateOpen_square ν C.θ x C.base L h M C.γ (1/(100000*M)) A i j r t p s hM hν C.θm C.θbound
    hunit C.basebound C.basem hList (fun y=>congrFun hm y) hp hp1 hWeak' hU0
    hr.1 hr.2 ht.1 ht.2 hseam hi hj

theorem standardized_goodGate (C : ChainContext L) (h : ℕ) (M lam ep x : ℝ)
    (K : Finset (Fin L.length)) (i : Fin L.length) (hK : K.card ≤ h)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (he0 : 0 ≤ ep) (he1 : ep ≤ 1) (hδ : C.δ = m8delta M) (hseam : 2 * M * m8delta M ≤ 1 / 50)
    (hList : MaskListGood ν C.base M C.γ (1 / (100000 * M)) L)
    (hunit : ∀ x, ‖maskedFourier ν C.θ (fun _ => 1) x‖ = 1)
    (hU0 : rawMask C.base L K 0 = 1)
    (hW : StdRawWitness ν (lam / M) ep (fun x => (rawMask C.base L K x : ℂ)))
    (hi : x ∈ gateOpen ν C.θ C.base L h M i) : goodGate ν C x K i := by
  intro t ht
  have hh := standardized_gate_square_margin ν C h M lam ep x K i i hK hM hν hlam hlam1
    he0 he1 hδ hseam hList hunit hU0 hW hi hi t ht 0 (by norm_num)
  simpa only [edgeSignal,smoothPath_zero,mul_one] using hh

theorem standardized_goodSquare (C : ChainContext L) (h : ℕ) (M lam ep x : ℝ)
    (K : Finset (Fin L.length)) (i j : Fin L.length) (hK : K.card ≤ h)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (he0 : 0 ≤ ep) (he1 : ep ≤ 1) (hδ : C.δ = m8delta M) (hseam : 2 * M * m8delta M ≤ 1 / 50)
    (hList : MaskListGood ν C.base M C.γ (1 / (100000 * M)) L)
    (hunit : ∀ x, ‖maskedFourier ν C.θ (fun _ => 1) x‖ = 1)
    (hU0 : rawMask C.base L K 0 = 1)
    (hW : StdRawWitness ν (lam / M) ep (fun x => (rawMask C.base L K x : ℂ)))
    (hi : x ∈ gateOpen ν C.θ C.base L h M i) (hj : x ∈ gateOpen ν C.θ C.base L h M j) :
    goodSquare ν C x K i j :=
  fun r hr s hs=>norm_pos_iff.mp
      (lt_trans (by norm_num) (standardized_gate_square_margin ν C h M lam ep x K i j
    hK hM hν hlam hlam1 he0 he1 hδ hseam hList hunit hU0 hW hi hj r hr s hs))

theorem rawMask_atzero (C : ChainContext L) (K : Finset (Fin L.length))
    (hBase0 : C.base 0 = 1) (hMask0 : ∀ i, (L.get i).mask 0 = 1) :
    rawMask C.base L K 0=1 := by
  rw [rawMask,hBase0,one_mul]
  exact Finset.prod_eq_one (fun i _=>hMask0 i)

/-- Raw product eligibility over all small subsets. This consumes exactly
the additive clipped base and mask budgets, without abstract phase premises. -/
structure SmallWitnessContext (C : ChainContext L) (h : ℕ) (M lam e0 e : ℝ) : Prop where
  M_ge_one : 1≤M
  mass_le : ν.real Set.univ≤M
  lam_nonneg : 0≤lam
  lam_small : 2*lam≤1/1000
  e0_nonneg : 0≤e0
  e_nonneg : 0≤e
  e_budget : e0+(h:ℝ)*e≤1
  δ_eq : C.δ=m8delta M
  seam : 2*M*m8delta M≤1/50
  listGood : MaskListGood ν C.base M C.γ (1/(100000*M)) L
  unitary : ∀ x,‖maskedFourier ν C.θ (fun _=>1) x‖=1
  base0 : C.base 0=1
  rawBase : StdRawWitness ν (lam/M) e0 (fun x=>(C.base x:ℂ))
  rawMasks : ∀ i,StdRawWitness ν (lam/M) e (fun x=>((L.get i).mask x:ℂ))

theorem ctx_goodBase (C : ChainContext L) (h : ℕ) (M lam e0 e x : ℝ)
    (H : SmallWitnessContext ν C h M lam e0 e) (K : Finset (Fin L.length)) (hK : K.card ≤ h) :
    goodBase ν C x K := by
  have hh : (K.card:ℝ)≤h := by exact_mod_cast hK
  have hl := H.lam_nonneg
  have hM := H.M_ge_one
  have he0 := H.e0_nonneg
  have he := H.e_nonneg
  exact standardized_goodBase ν C M lam (e0+(K.card:ℝ)*e) x K (by linarith [H.M_ge_one])
    H.mass_le H.lam_nonneg H.lam_small (by positivity)
        ((add_le_add (le_refl e0) (mul_le_mul_of_nonneg_right hh H.e_nonneg)).trans H.e_budget)
    H.unitary (rawStdWitness ν C (lam/M) e0 e K (by positivity) H.e0_nonneg H.e_nonneg H.rawBase
        H.rawMasks)

theorem ctx_goodGate (C : ChainContext L) (h : ℕ) (M lam e0 e x : ℝ)
    (H : SmallWitnessContext ν C h M lam e0 e) (K : Finset (Fin L.length)) (hK : K.card ≤ h)
    (i : Fin L.length) (hi : x ∈ gateOpen ν C.θ C.base L h M i) : goodGate ν C x K i := by
  have hh : (K.card:ℝ)≤h := by exact_mod_cast hK
  have hl := H.lam_nonneg
  have hM := H.M_ge_one
  have he0 := H.e0_nonneg
  have he := H.e_nonneg
  exact standardized_goodGate ν C h M lam (e0+(K.card:ℝ)*e) x K i hK H.M_ge_one H.mass_le
    H.lam_nonneg H.lam_small (by positivity)
        ((add_le_add (le_refl e0) (mul_le_mul_of_nonneg_right hh H.e_nonneg)).trans H.e_budget)
    H.δ_eq H.seam H.listGood H.unitary
    (rawMask_atzero C K H.base0 (fun i=>(H.listGood.each _ (List.get_mem L i)).atzero))
    (rawStdWitness ν C (lam/M) e0 e K (by positivity) H.e0_nonneg H.e_nonneg H.rawBase H.rawMasks)
        hi

theorem ctx_goodSquare (C : ChainContext L) (h : ℕ) (M lam e0 e x : ℝ)
    (H : SmallWitnessContext ν C h M lam e0 e) (K : Finset (Fin L.length)) (hK : K.card ≤ h)
    (i j : Fin L.length) (hi : x ∈ gateOpen ν C.θ C.base L h M i)
        (hj : x ∈ gateOpen ν C.θ C.base L h M j) :
    goodSquare ν C x K i j := by
  have hh : (K.card:ℝ)≤h := by exact_mod_cast hK
  have hl := H.lam_nonneg
  have hM := H.M_ge_one
  have he0 := H.e0_nonneg
  have he := H.e_nonneg
  exact standardized_goodSquare ν C h M lam (e0+(K.card:ℝ)*e) x K i j hK H.M_ge_one H.mass_le
    H.lam_nonneg H.lam_small (by positivity)
        ((add_le_add (le_refl e0) (mul_le_mul_of_nonneg_right hh H.e_nonneg)).trans H.e_budget)
    H.δ_eq H.seam H.listGood H.unitary
    (rawMask_atzero C K H.base0 (fun i=>(H.listGood.each _ (List.get_mem L i)).atzero))
    (rawStdWitness ν C (lam/M) e0 e K (by positivity) H.e0_nonneg H.e_nonneg H.rawBase H.rawMasks)
        hi hj

/-- No abstract gate, square or raw-good hypothesis remains in this
actual correction coherence result; only the literal standardized witness
budget, actual gate eligibility and finite rank bound. -/
theorem ctx_correction_coherence (C : ChainContext L) (h : ℕ) (M lam e0 e x : ℝ)
    (H : SmallWitnessContext ν C h M lam e0 e)
    (A : Finset (Fin L.length)) (b c : Fin L.length) (hbc : b ≠ c) (hb : b ∉ A) (hc : c ∉ A)
    (hU : (commonUnion ν C A b c).card ≤ h)
    (hgb : x ∈ gateOpen ν C.θ C.base L h M b) (hgc : x ∈ gateOpen ν C.θ C.base L h M c) :
    actualCorrection ν C x A b + actualCorrection ν C x (insert b A) c =
      actualCorrection ν C x A c + actualCorrection ν C x (insert c A) b :=
  actualCorrection_coherence ν C x A b c hbc hb hc
    (fun V hV=>ctx_goodBase ν C h M lam e0 e x H V ((Finset.card_le_card hV).trans hU))
    (fun V hV=>ctx_goodGate ν C h M lam e0 e x H V
        ((Finset.card_le_card (hV.trans (Finset.erase_subset _ _))).trans hU) b hgb)
    (fun V hV=>ctx_goodGate ν C h M lam e0 e x H V
        ((Finset.card_le_card (hV.trans (Finset.erase_subset _ _))).trans hU) c hgc)
    (ctx_goodSquare ν C h M lam e0 e x H _ ((Finset.card_le_card
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans hU) b c hgb hgc)

end Standardized

end FourierActualChains

end
end FourierBank
