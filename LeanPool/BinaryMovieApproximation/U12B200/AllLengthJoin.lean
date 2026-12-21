/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.CutExhaustion
public import LeanPool.BinaryMovieApproximation.U12B188.MicroscopicFiber

/-! The disjoint measured 3-cut strata exhaust the literal
native selected common-reference test, at every microscopic length. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory A62U12.Ideal U12B169 U12B188
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Lengths indexing the left flank, middle segment, and right flank of a trace. -/
abbrev TripleIndex := ℕ×ℕ×ℕ

open scoped Classical in
/-- Length-tagged image of traces admitting the prescribed three-piece layout at the given cuts. -/
def taggedCut (d : X → Bool) (l : ℕ) (q : TripleIndex) : Set (AllTraces X) :=
  Sigma.mk (joined (joined q.1 q.2.1) q.2.2) '' cutEvent d l q.1 q.2.1 q.2.2

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem tagged_cut_meas (d : X → Bool) (l : ℕ) (q : TripleIndex) [Finite X] :
    MeasurableSet (taggedCut d l q) := by
  classical
  let := Fintype.ofFinite X
  exact
    measurable_fiberImage (cut_event_meas d l q.1 q.2.1 q.2.2)

open scoped Classical in
/-- Read the padded phase rank of a length-tagged trace at a natural index. -/
def tagRank (d : X → Bool) (z : AllTraces X) (i : ℕ) := paddedRank d z.2 i

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
theorem tagged_cut_rank [Finite X] (d : X → Bool) {l : ℕ} (lp : 0 < l) (q : TripleIndex)
    {z : AllTraces X} (hz : z ∈ taggedCut d l q) (i : ℕ) :
    tagRank d z i=l↔q.1+1 ≤ i ∧ i < joined q.1 q.2.1+1 := by
  classical
  let := Fintype.ofFinite X
  rcases q with ⟨a,m,b⟩
  rcases hz with ⟨y,hy,rfl⟩
  let u := (parseThree a m b y).1
  let v := (parseThree a m b y).2.1
  let w := (parseThree a m b y).2.2
  have H : Layout d l u v w := hy
  have eq : joinThree u v w=y := parse_three_inverse a m b y
  let N := joined (joined a m) b
  change paddedRank d y i=l↔a+1 ≤ i ∧ i < joined a m+1
  by_cases hi : i ≤ N
  · unfold paddedRank
    rw [←eq,layout_center_band d lp H]
    simp only [padSlot,joined]
    omega
  · have h : paddedRank d y i=phases d y := by
      unfold paddedRank
      rw [show padSlot N i=Fin.last N from Fin.ext
        (by simp [padSlot,min_eq_right (by omega : N ≤ i)]),rank_last]
    have p : phases d y=2*l := by rw [←eq];exact (layout_offsets d lp H).2.2
    rw [h,p]
    dsimp only [N,joined] at hi ⊢
    omega

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
theorem tagged_cuts_disjoint [Finite X] (d : X → Bool) {l : ℕ} (lp : 0 < l) :
    Pairwise (fun q u : TripleIndex=>Disjoint (taggedCut d l q) (taggedCut d l u)) := by
  classical
  let := Fintype.ofFinite X
  intro q u ne
  rw [Set.disjoint_left]
  intro z hq hu
  have aq := tagged_cut_rank d lp q hq
  have au := tagged_cut_rank d lp u hu
  have W : q.1+1 ≤ u.1+1 := ((aq _).mp ((au (u.1+1)).mpr (by dsimp [joined];omega))).1
  have E : u.1+1 ≤ q.1+1 := ((au _).mp ((aq (q.1+1)).mpr (by dsimp [joined];omega))).1
  have Q : q.1=u.1 := by omega
  have P : joined q.1 q.2.1 < joined u.1 u.2.1+1 :=
    ((au _).mp ((aq (joined q.1 q.2.1)).mpr (by dsimp [joined];omega))).2
  have U : joined u.1 u.2.1 < joined q.1 q.2.1+1 :=
    ((aq _).mp ((au (joined u.1 u.2.1)).mpr (by dsimp [joined];omega))).2
  have M : q.2.1=u.2.1 := by dsimp [joined] at P U;omega
  have qN : z.1=joined (joined q.1 q.2.1) q.2.2 := by rcases hq with ⟨w,_,rfl⟩;rfl
  have uN : z.1=joined (joined u.1 u.2.1) u.2.2 := by rcases hu with ⟨w,_,rfl⟩;rfl
  have B : q.2.2=u.2.2 := by dsimp [joined] at qN uN;omega
  exact ne (Prod.ext Q (Prod.ext M B))

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem raw_test_cut_cover (C : Rival X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) (z : AllTraces X)
    (h : rawGeometricTest C d k G D z ≠ 0) : ∃ q : TripleIndex,z∈taggedCut d (2*k-1) q := by
  classical
  obtain ⟨n,w⟩:=z
  obtain ⟨a,m,b,e,he⟩:=selected_support_cut_exists C d hk G D w h
  refine ⟨(a,m,b),⟨e ▸ w,he,?_⟩⟩
  cases e
  rfl

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem raw_test_as_sum (C : Rival X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) (z : AllTraces X) :
    rawGeometricTest C d k G D z=
      ∑' q : TripleIndex,(taggedCut d (2*k-1) q).indicator (rawGeometricTest C d k G D) z := by
  classical
  by_cases h : rawGeometricTest C d k G D z=0
  · symm
    rw [h]
    have E (q : TripleIndex) : (taggedCut d
      (2*k-1) q).indicator (rawGeometricTest C d k G D) z=0 := by
      by_cases w : z∈taggedCut d (2*k-1) q <;> simp [w,h]
    simp only [E,tsum_zero]
  · obtain ⟨p,hp⟩:=raw_test_cut_cover C d hk G D z h
    rw [tsum_eq_single p,Set.indicator_of_mem hp]
    intro q ne
    exact Set.indicator_of_notMem
      (fun hq=>Set.disjoint_left.mp (tagged_cuts_disjoint d (by omega) ne) hq hp) _

open scoped Classical in
omit [DecidableEq X] in
theorem selected_overlap_integral (C : Rival X) (d : X → Bool) (k : ℕ)
    {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ} (mG : MeasurableSet G) (mD : MeasurableSet D) :
    selectedOverlap d k C G D=∫⁻ z,rawGeometricTest C d k G D z ∂allRef := by
  classical
  unfold selectedOverlap
  have hs := (center_measurable (X:=X) d k) mD
  have ht := chosen_measurable d k mG
  rw [Measure.map_apply (center_measurable d k) mD,Measure.restrict_apply hs,
    integrated_geometric_weight,withDensity_apply _ (hs.inter ht),←lintegral_indicator (hs.inter
      ht)]
  apply lintegral_congr
  intro z
  by_cases h : z∈chosen d k G <;> by_cases q : center d k z∈D <;> simp [rawGeometricTest,h,q]

omit [DecidableEq X] in
open scoped Classical in
/-- True selected overlap on the entire original all-length
common reference equals the exact three-cut integral sum. -/
theorem selected_cut_sum (C : Rival X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ} (mG : MeasurableSet G) (mD : MeasurableSet D) :
    selectedOverlap d k C G D=
      ∑' q : TripleIndex, ∫⁻ v,flankVector C d (2*k-1) G q.1 (v 0).1*middlePay C d D v*
        flankVector C d (2*k-1) G q.2.2 (v (Fin.last q.2.1)).1 ∂ref q.2.1 := by
  classical
  rw [selected_overlap_integral C d k mG mD]
  simp_rw [raw_test_as_sum C d hk G D]
  rw [lintegral_tsum (fun q=>((raw_geometric_test_meas C d k mG mD).indicator
    (tagged_cut_meas d (2*k-1) q)).aemeasurable)]
  apply tsum_congr
  rintro ⟨a,m,b⟩
  rw [lintegral_indicator (tagged_cut_meas d (2*k-1) (a,m,b)),taggedCut,
    reference_restrict_fiber _ (cut_event_meas d (2*k-1) a m b),
    lintegral_map (raw_geometric_test_meas C d k mG mD) (measurable_fiber _)]
  exact fixed_reflected_fiber C d hk mG mD

end
end U12B200
