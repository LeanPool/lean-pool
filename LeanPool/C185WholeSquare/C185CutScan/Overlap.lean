/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185CutScan.Chart

/-! The kernel-supported overlap argument uses only one common physical
square. No independence of overlapping occurrences is assumed. -/

@[expose] public section

noncomputable section
open C185Square C185Collar C185Complete C185Scan C185Multi Finset MeasureTheory Set
namespace C185CutScan

/-- The full regular-block word is the short word `u` zero-padded at this slot. -/
def cutHit {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (w : Field N)
    (p : Slot N q (winLen L)) : Prop :=
  C185Complete.read hq w p.1 = padAt (p.2.val+8) u

open scoped Classical in
/-- Count regular-chart slots whose full block has the specified zero-padded word. -/
def countCut {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (w : Field N) : ℕ :=
  ∑ p : Slot N q (winLen L), if cutHit hq u w p then 1 else 0

theorem cut_implies_scan {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (w : Field N)
    (p : Slot N q (winLen L)) (hp : cutHit hq u w p) :
    scanHit u w (asStart hq p) := by
  unfold cutHit at hp
  rw [scanHit,start_subword,hp,slice_padAt _ _ _ (by omega)]
  rw [show p.2.val+8-p.2.val=8 by omega]
  rfl

/-- Square height configurations whose observed chart word is the padded word at slot `p`. -/
def hitEvent {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (s : ℝ)
    (p : Slot N q (winLen L)) : Set (Site N→ℝ) :=
  {x | cutHit hq u (squareField N s x) p}

/-- Embed the vertex offsets of a fixed regular block into the physical square. -/
def chartVertex {N q : ℕ} (hq : 21 ≤ q) (b : Fin (copies N q)) :
    Fin (q-1+1) ↪ Site N :=
  ⟨fun k => C185Complete.sites hq (b,k),fun _ _ h=>congrArg Prod.snd (disjoint_sites hq h)⟩

theorem hit_event_geom {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (s : ℝ)
    (p : Slot N q (winLen L)) :
    hitEvent hq u s p =
      (fun (x : Site N→ℝ) j => x (chartVertex hq p.1 j)) ⁻¹'
        ((cell (q-1) s) ⁻¹' {padAt (p.2.val+8) u}) := by
  ext x
  change C185Complete.read hq (squareField N s x) p.1=padAt (p.2.val+8) u ↔ _
  rw [measured_read]
  rfl

theorem hit_measurable {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (s : ℝ)
    (p : Slot N q (winLen L)) : MeasurableSet (hitEvent hq u s p) := by
  rw [hit_event_geom]
  exact (measurable_cell _ _ (measurableSet_singleton _)).preimage
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem hit_actual_mass {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (s : ℝ)
    (p : Slot N q (winLen L)) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (grid N μ).real (hitEvent hq u s p) = cellMass (q-1) μ s (padAt (p.2.val+8) u) := by
  rw [hit_event_geom,
    (sampled_pi μ (chartVertex hq p.1) (chartVertex hq p.1).injective).measureReal_preimage
      (measurable_cell _ _ (measurableSet_singleton _)).nullMeasurableSet]
  rfl

theorem omitted_or_split {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (w : Field N)
    (h : countScan u w ≠ countCut hq u w) :
    (∃ a ∈ chartBad N q (winLen L) hq, scanHit u w a) ∨
      ∃ p : Slot N q (winLen L), scanHit u w (asStart hq p) ∧ ¬cutHit hq u w p := by
  classical
  by_contra! hn
  apply h
  unfold countScan countCut
  rw [partition_chart_sum hq]
  have b : (∑ a ∈ chartBad N q (winLen L) hq, if scanHit u w a then 1 else 0) = (0:ℕ) := by
    apply sum_eq_zero; intro a ha; simp [hn.1 a ha]
  rw [b,zero_add]
  apply sum_congr rfl
  intro p _
  simp only [show scanHit u w (asStart hq p) ↔ cutHit hq u w p from ⟨hn.2 p,
    cut_implies_scan hq u w p⟩]

/-- Square measure of disagreement between the overlapping and regular-chart counts for `u`. -/
def mismatch {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L) (μ : Measure ℝ) (s : ℝ) : ℝ :=
  (grid N μ).real {x | countScan u (squareField N s x) ≠ countCut hq u (squareField N s x)}

/-- A finite, physical overlap bound on the original shifted B70 chart,
with the exact omitted-start multiplicity. -/
theorem finite_chart_error {N q L : ℕ} (hq : 21 ≤ q) (u : Cell L)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    mismatch (N:=N) hq u μ s ≤
      ((chartBad N q (winLen L) hq).card:ℝ)*collaredMass u 8 8 μ s +
      ((chartGood N q (winLen L) hq).card:ℝ)*
        (collaredMass u 8 8 μ s-collaredMass u (q-1) (q-1) μ s) := by
  let B := chartBad N q (winLen L) hq
  let pA (a : B) := scanEvent u s a.val
  let pD (p : Slot N q (winLen L)) := scanEvent u s (asStart hq p) \ hitEvent hq u s p
  have hs : {x | countScan u (squareField N s x) ≠ countCut hq u (squareField N s x)} ⊆
      (⋃ a : B,pA a) ∪ (⋃ p,pD p) := by
    intro x hx
    rcases omitted_or_split hq u (squareField N s x) hx with ⟨a,ha,hit⟩|⟨p,a,b⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hit⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨p,⟨a,b⟩⟩)
  have hm (p : Slot N q (winLen L)) : (grid N μ).real (pD p) ≤
      collaredMass u 8 8 μ s-collaredMass u (q-1) (q-1) μ s := by
    have hp : hitEvent hq u s p ⊆ scanEvent u s (asStart hq p) :=
      fun x h=>cut_implies_scan hq u (squareField N s x) p h
    unfold pD
    rw [measureReal_sdiff hp (hit_measurable hq u s p) (measure_ne_top _ _),
      scan_mass,hit_actual_mass]
    refine sub_le_sub_left (whole_block_mass_lower u _ ?_ μ s) _
    have Z := slot_fits p
    change p.2.val + (8 + L + 8) ≤ q - 1 at Z
    omega
  refine ((measureReal_mono (h₂:=measure_ne_top _ _) hs).trans
    (measureReal_union_le (⋃ a : B,pA a) (⋃ p,pD p))).trans ?_
  apply add_le_add
  · apply (measureReal_iUnion_fintype_le pA).trans_eq
    simp [pA,scan_mass,B,nsmul_eq_mul]
  · apply (measureReal_iUnion_fintype_le pD).trans
    calc
      _ ≤ ∑ _ : Slot N q (winLen L), (collaredMass u 8 8 μ s-collaredMass u (q-1) (q-1) μ s) :=
        sum_le_sum (fun i _=>hm i)
      _ = _ := by
        simp [chartGood,nsmul_eq_mul,mul_sub]

end C185CutScan
