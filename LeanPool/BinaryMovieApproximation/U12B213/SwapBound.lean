/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.Bands

/-! Uniform deterministic comparison of full physically anchored
literal-clock packets and clipped grid-anchored literal-clock packets.
A charge for a changed cutoff is a genuine sampled flip; a charge for
newly available flanks is their newly available terminal flip. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B143
open A62U12.Ideal (Epochs epochLaw ticks ticks_end)
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Count packets with centers in the realized time window using all available clock ranks. -/
def fullTimed (T s u : ℝ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (p : GridWord × Epochs) : ℝ :=
  packets p.1 (flips p.1 p.2.1) l r T G p.2 (timeCut T s u p.2)

open scoped Classical in
/-- Count grid-cut packets using only ranks up to both the box bound and the realized epoch
count. -/
def boxedGrid (h T s u : ℝ) (m l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (p : GridWord × Epochs) : ℝ :=
  packets p.1 (flips p.1 (min m p.2.1)) l r T G p.2 (gridCut h s u)

open scoped Classical in
/-- Clock samples whose supremum deviation exceeds the allowed tolerance. -/
def clockBad (T h δ : ℝ) : Set Epochs := {ω | δ<(clockSup T h ω).toReal}

open scoped Classical in
/-- Union of the tolerance bands near both test-window endpoints and the playback horizon. -/
def centerBands (h T s u δ : ℝ) :=
  gridBand h s δ ∪ gridBand h u δ ∪ gridBand h T δ

open scoped Classical in
theorem candidate_mono (x : GridWord) {S R : Finset ℤ} (ss : S ⊆ R) :
    candidate x S≤candidate x R := by
  unfold candidate
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ ss)

open scoped Classical in
theorem candidate_union (x : GridWord) (S R : Finset ℤ) :
    candidate x (S∪R)≤candidate x S+candidate x R := by
  unfold candidate
  rw [Finset.filter_union]
  exact_mod_cast Finset.card_union_le _ _

open scoped Classical in
theorem flips_length_eq (x : GridWord) (m : ℕ) :
    ((flips x m).length:ℝ)=candidate x (Finset.Ioc 0 (m:ℤ)) := by
  simp [flips,Windowed,candidate]

open scoped Classical in
theorem packets_bounds (x : GridWord) (L : List ℤ) (l r : ℕ) (T : ℝ)
    (G : Set (Fin (l + r) → ℝ)) (ω : Epochs) (cut : ℤ → Prop) :
    0≤packets x L l r T G ω cut ∧ packets x L l r T G ω cut≤L.length := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  have h := Finset.card_le_card (Finset.filter_subset (s:=Finset.range L.length)
    (fun i=>packetClaim x L l r T G ω i ∧ cut (rankAt L i)))
  change ((kept x L l r T G ω cut).card:ℝ)≤_
  exact_mod_cast (show (kept x L l r T G ω
    cut).card≤L.length by simpa only [kept,Finset.card_range] using h)

open scoped Classical in
theorem clock_count_upper {ω : Epochs} {T h : ℝ} (T0 : 0 ≤ T) (h0 : 0 ≤ h) :
    (ω.1:ℝ)*h≤T+(clockSup T h ω).toReal := by
  have e := deviation_control T0 h0 ω T ⟨T0,le_rfl⟩
  unfold deviationAt at e
  rw [ticks_end T0] at e
  linarith only [(abs_le.mp e).2]

open scoped Classical in
theorem good_full_cut {T h δ s u : ℝ} (T0 : 0 ≤ T) (h0 : 0 < h)
    (x : GridWord) (ω : Epochs) (strict : strictEpochs T ω)
    (good : (clockSup T h ω).toReal ≤ δ) (l r : ℕ)
    (G : Set (Fin (l + r) → ℝ)) :
    |fullTimed T s u l r G (x,ω)-
      packets x (flips x ω.1) l r T G ω (gridCut h s u)|≤
      candidate x (gridBand h s δ∪gridBand h u δ) := by
  apply mismatched_cut_charge _ _ _ _ _ _ _ _ _ _
    (Finset.sort_nodup _ _) (fun j hj=>(Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).2)
  intro j hj mis
  have range := Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).1
  have dr := (epochAt_dev T0 h0.le strict range.1 range.2).trans good
  by_contra fail
  apply mis
  have l : ¬|(j:ℝ)*h-s|≤δ := fun m=>fail (Finset.mem_union.mpr (Or.inl ((band_mem h0 _).mpr m)))
  have r : ¬|(j:ℝ)*h-u|≤δ := fun m=>fail (Finset.mem_union.mpr (Or.inr ((band_mem h0 _).mpr m)))
  exact (ioc_same_off_bands dr l r).symm

open scoped Classical in
theorem good_clip_suffix {T h δ s u : ℝ} (T0 : 0 ≤ T) (h0 : 0 < h) {m : ℕ} (mh : (m : ℝ) * h = T)
    (x : GridWord) (ω : Epochs) (good : (clockSup T h ω).toReal ≤ δ)
    (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) :
    |packets x (flips x ω.1) l r T G ω (gridCut h s u)-
      boxedGrid h T s u m l r G (x,ω)|≤candidate x (gridBand h T δ) := by
  let N := min m ω.1
  have le : (N:ℤ)≤ω.1 := by exact_mod_cast min_le_right m ω.1
  have eq : flips x ω.1=flips x N++(Windowed x N ω.1).sort :=
    flip_chunks x (Int.natCast_nonneg _) le
  change |packets x (flips x ω.1) l r T G ω (gridCut h s u)-
    packets x (flips x N) l r T G ω (gridCut h s u)|≤_
  rw [eq]
  apply (added_packet_bound _ _ _ _ _ _ _ _ _).trans
  have e : (((Windowed x N ω.1).sort (fun a b : ℤ=>a≤b)).length:ℝ)=
      candidate x (Finset.Ioc (N:ℤ) (ω.1:ℤ)) := by simp [Windowed,candidate]
  rw [e]
  apply candidate_mono
  intro j hj
  obtain ⟨lo,hi⟩:=Finset.mem_Ioc.mp hj
  have nn : m≤ω.1 := by
    by_contra! hn
    have k : N=ω.1 := min_eq_right hn.le
    rw [k] at lo
    exact lo.not_ge hi
  change ((min m ω.1:ℕ):ℤ)<j at lo
  rw [min_eq_left nn] at lo
  have L : T<(j:ℝ)*h := mh ▸ mul_lt_mul_of_pos_right (by exact_mod_cast lo) h0
  have U : (j:ℝ)*h≤T+δ :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h0.le).trans
      ((clock_count_upper (ω:=ω) T0 h0.le).trans (add_le_add le_rfl good))
  exact (band_mem h0 _).mpr (abs_le.mpr
    ⟨by linarith [ENNReal.toReal_nonneg (a:=clockSup T h ω)],by linarith⟩)

open scoped Classical in
theorem absolute_swap_pointwise {T h δ s u : ℝ} (T0 : 0 ≤ T) (h0 : 0 < h) {m : ℕ}
    (mh : (m : ℝ) * h = T) (l r : ℕ) (G : Set (Fin (l + r) → ℝ))
    (x : GridWord) (ω : Epochs) (strict : strictEpochs T ω) :
    |fullTimed T s u l r G (x,ω)-boxedGrid h T s u m l r G (x,ω)|≤
      candidate x (gridBand h s δ∪gridBand h u δ)+
      candidate x (gridBand h T δ)+
      (clockBad T h δ).indicator (fun w=>candidate x (Finset.Ioc 0 (w.1:ℤ))) ω := by
  by_cases bad : ω∈clockBad T h δ
  · have pp := packets_bounds x (flips x ω.1) l r T G ω (timeCut T s u ω)
    have qq := packets_bounds x (flips x (min m ω.1)) l r T G ω (gridCut h s u)
    rw [flips_length_eq] at pp qq
    have qp : candidate x (Finset.Ioc 0 ((min m ω.1:ℕ):ℤ))≤candidate x (Finset.Ioc 0 (ω.1:ℤ)) := by
      apply candidate_mono
      intro j hj
      obtain ⟨j0,j1⟩:=Finset.mem_Ioc.mp hj
      exact Finset.mem_Ioc.mpr ⟨j0,j1.trans (by exact_mod_cast min_le_right m ω.1)⟩
    have ub : |fullTimed T s u l r G (x,ω)-boxedGrid h T s u m l r G (x,ω)|≤
          candidate x (Finset.Ioc 0 (ω.1:ℤ)) := by
      unfold fullTimed boxedGrid
      rw [abs_le]
      constructor <;> linarith [pp.1,pp.2,qq.1,qq.2,qp]
    rw [Set.indicator_of_mem bad]
    exact ub.trans (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  · have good : (clockSup T h ω).toReal≤δ := le_of_not_gt bad
    rw [Set.indicator_of_notMem bad,add_zero]
    let B := packets x (flips x ω.1) l r T G ω (gridCut h s u)
    have a : fullTimed T s u l r G (x,ω)-boxedGrid h T s u m l r G (x,ω)=
        (fullTimed T s u l r G (x,ω)-B)+(B-boxedGrid h T s u m l r G (x,ω)) := by ring
    rw [a]
    exact (abs_add_le _ _).trans (add_le_add (good_full_cut T0 h0 x ω strict good l r G)
      (good_clip_suffix T0 h0 mh x ω good l r G))

end
end U12B213
