/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzaEdgeEvidence

/-! Supports the binary-movie formalization, beginning with `backFilm`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open A62U12.Family
open scoped ENNReal NNReal
/-- Reflect the time argument of a whole Boolean movie. -/
def backFilm (f : Film) : Film := fun t => f (-t)
/-- Negative time coordinate of a boundary found by the backward layer search. -/
def pastEdge (L : ℝ) (m : Film) (i : ℤ) := -layer L m (1-i).toNat
/-- Forward time coordinate of a boundary found by layer search. -/
def nextEdge (R : ℝ) (m : Film) (i : ℤ) := layer R m i.toNat
/-- Nonnegative difference of successive boundary locations. -/
def halfDur (e : ℤ → ℝ) (i : ℤ) := (e (i+1)-e i).toNNReal
/-- All word and parity duration coordinates used by the complete gate. -/
def cells (k : ℕ) := selected (flankA k) (insert 0 (flankB k))
/-- Backward flank event: require its boundary before clipping and test the negative-index
durations. -/
def leftRead (k : ℕ) (u v z L : ℝ) (J : Set ℝ≥0) : Set Film :=
  {m | -L<pastEdge L m (startIx k) ∧ ∀ i∈cells k,atIx i<0 → halfDur (pastEdge L m)
    (atIx i)∈gateCells u v z J i}
/-- Forward flank event: require initial false color, an unclipped final edge and the
positive-index durations. -/
def rightRead (k : ℕ) (u v z R : ℝ) (J : Set ℝ≥0) : Set Film :=
  {m | m 0=false ∧ nextEdge R m (stopIx k)<R ∧ ∀ i∈cells k,0<atIx i → halfDur (nextEdge R m)
    (atIx i)∈gateCells u v z J i}
theorem backFilm_meas : Measurable backFilm := Measurable.of_eval (fun t => measurable_pi_apply
    (-t))
theorem halfDur_meas {e : Film → ℤ → ℝ} (m : ∀ i, Measurable (fun f => e f i)) (i : ℤ) :
    Measurable (fun f => halfDur (e f) i) :=
  (by fun_prop : Measurable Real.toNNReal).comp ((m _).sub (m _))
theorem leftRead_meas (k u v z L) {J} (mJ : MeasurableSet J) : MeasurableSet
    (leftRead k u v z L J) := by
  unfold leftRead
  rw [Set.ofPred_and]
  have h : Measurable (fun m : Film => pastEdge L m (startIx k)) := (layer_meas _ _).neg
  refine (measurableSet_lt measurable_const h).inter ?_
  apply measurableSet_setOfPred.mpr;apply Measurable.forall;intro i
  apply measurable_const.imp;apply measurable_const.imp
  apply measurableSet_setOfPred.mp
  exact (cell_meas u v z mJ i).preimage (halfDur_meas (e:=pastEdge L) (fun i =>
    (layer_meas _ _).neg) (atIx i))
theorem rightRead_meas (k u v z R) {J} (mJ : MeasurableSet J) : MeasurableSet
    (rightRead k u v z R J) := by
  unfold rightRead
  rw [Set.ofPred_and,Set.ofPred_and]
  have h : Measurable (fun m : Film => nextEdge R m (stopIx k)) := layer_meas _ _
  refine (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter ((measurableSet_lt h
    measurable_const).inter ?_)
  apply measurableSet_setOfPred.mpr;apply Measurable.forall;intro i
  apply measurable_const.imp;apply measurable_const.imp
  apply measurableSet_setOfPred.mp
  exact (cell_meas u v z mJ i).preimage (halfDur_meas (e:=nextEdge R) (fun i => layer_meas _ _)
    (atIx i))
theorem layer_nonneg {R : ℝ} (hR : 0 ≤ R) (m : Film) (n : ℕ) : 0≤layer R m n := by
  cases n with
  | zero => exact le_rfl
  | succ n => apply le_ciInf;intro q;unfold probe;split <;> grind
theorem zero_ix (i : Ix) (h : atIx i = 0) : i=(false,0) := by
  rcases i with ⟨b,n⟩;cases b <;> simp [atIx] at h ⊢ <;> omega
theorem center_mem (k : ℕ) : (false,(0:ℤ))∈cells k := by
  apply Finset.mem_union_left;apply Finset.mem_map.mpr;refine ⟨0,?_,rfl⟩;simp [flankA];omega
/-- First forward and backward color-change times read from the same movie. -/
def splitTime (L R : ℝ) (f : Film) : ℝ×ℝ := (layer R f 1,layer L (backFilm f) 1)
theorem splitTime_meas (L R : ℝ) : Measurable (splitTime L R) :=
  (layer_meas R 1).prodMk ((layer_meas L 1).comp backFilm_meas)
/-- Two residual times in their bounding windows whose sum lies in `(u,v]`. -/
def diagonalStrip (u v : ℝ) : Set (ℝ×ℝ) :=
  {q | q.1∈Icc 0 u ∧ q.2∈Icc 0 v ∧ q.2∈Ioc (u-q.1) (v-q.1)}
theorem diagonalStrip_meas (u v : ℝ) : MeasurableSet (diagonalStrip u v) :=
  (measurableSet_Icc.preimage measurable_fst).inter ((measurableSet_Icc.preimage
    measurable_snd).inter
    ((measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))))
theorem directed_halves (k u v z L R J) (hL : 0 ≤ L) (hR : 0 ≤ R) (f : Film) :
    f∈directed k u v z L R J ↔ backFilm f∈leftRead k u v z L J ∧
      f∈rightRead k u v z R J ∧ splitTime L R f∈diagonalStrip u v := by
  have left (i : ℤ) (hi : i≤0) : decoded L R f i=pastEdge L (backFilm f) i := by
    simp [decoded,not_lt.mpr hi,pastEdge];rfl
  have right (i : ℤ) (hi : 0< i) : decoded L R f i=nextEdge R f i := by simp [decoded,hi,nextEdge]
  have ld (i : ℤ) (hi : i<0) : durations L R f i=halfDur (pastEdge L (backFilm f)) i := by
    simp only [durations,halfDur,left _ (show i+1≤0 by omega),left _ hi.le]
  have rd (i : ℤ) (hi : 0< i) : durations L R f i=halfDur (nextEdge R f) i := by
    simp only [durations,halfDur,right _ (show 0< i+1 by omega),right _ hi]
  have pd:=layer_nonneg hR f 1;have ad:=layer_nonneg hL (backFilm f) 1
  have central : ((durations L R f 0:ℝ≥0):ℝ)= (splitTime L R f).1+(splitTime L R f).2 := by
    change max (decoded L R f 1 - decoded L R f 0) 0 = _
    rw [right 1 (by omega), left 0 (by omega)]
    change max (layer R f 1 - -layer L (backFilm f) 1) 0 = _
    rw [sub_neg_eq_add]
    exact max_eq_left (add_nonneg pd ad)
  have endL:=left (startIx k) (by unfold startIx;omega)
  have endR:=right (stopIx k) (by unfold stopIx;omega)
  have one : decoded L R f 1=(splitTime L R f).1 := by rfl
  constructor
  · rintro ⟨col,p,lo,hi,g⟩
    change ∀ i∈cells k,durations L R f (atIx i)∈gateCells u v z J i at g
    have mid:=g _ (center_mem k)
    change u<(durations L R f 0:ℝ) ∧ (durations L R f 0:ℝ)≤v at mid
    rw [central] at mid
    refine ⟨⟨endL ▸ lo,fun i mem neg => ld _ neg ▸ g i mem⟩,
      ⟨col,endR ▸ hi,fun i mem pos => rd _ pos ▸ g i mem⟩,?_⟩
    change (splitTime L R f).1≤u at p
    change 0≤(splitTime L R f).1 at pd
    change 0≤(splitTime L R f).2 at ad
    exact ⟨⟨pd,p⟩,⟨ad,by linarith [mid.2]⟩,by linarith [mid.1],by linarith [mid.2]⟩
  · rintro ⟨⟨lo,l⟩,⟨col,hi,r⟩,⟨p,a,lo',hi'⟩⟩
    refine ⟨col,one ▸ p.2,endL ▸ lo,endR ▸ hi,?_⟩
    change ∀ i∈cells k,durations L R f (atIx i)∈gateCells u v z J i
    intro i mem;rcases lt_trichotomy (atIx i) 0 with neg|eq|pos
    · rw [ld _ neg];exact l i mem neg
    · obtain rfl := zero_ix i eq
      change u<(durations L R f 0:ℝ) ∧ (durations L R f 0:ℝ)≤v
      rw [central];exact ⟨by linarith,by linarith⟩
    · rw [rd _ pos];exact r i mem pos
end A62U12.Ideal
