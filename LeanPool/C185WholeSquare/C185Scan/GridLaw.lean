/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.Readout

/-! The mismatch coupling is on one physical square. Overlapping successes
are never treated as independent. Each individual mass is exact. -/

@[expose] public section

noncomputable section
open C185Square C185Collar Finset MeasureTheory Set
namespace C185Scan

/-- Site heights for which the window at `a` shows the collared word `u`. -/
def scanEvent {N L : ℕ} (u : Cell L) (s : ℝ) (a : Start N (winLen L)) :
    Set (Site N → ℝ) := {x | scanHit u (squareField N s x) a}

/-- Site heights for which the block at `p` has the required isolated word. -/
def isoEvent {N m L : ℕ} (u : Cell L) (s : ℝ) (p : Offset N m (winLen L)) :
    Set (Site N → ℝ) := {x | isoHit u (squareField N s x) p}

/-- Embed the vertices of one retained block into the square lattice. -/
def blockVertex (N m : ℕ) (b : Fin (blocks N m)) : Fin (m+1) ↪ Site N :=
  ⟨fun k => siteAt N m (b,k),fun _ _ h => congrArg Prod.snd (siteAt_injective N m h)⟩

theorem scan_event_rw {N L : ℕ} (u : Cell L) (s : ℝ) (a : Start N (winLen L)) :
    scanEvent u s a = (fun (x : Site N → ℝ) j => x (walk N (winLen L) a j)) ⁻¹'
      ((cell (winLen L) s) ⁻¹' {pad 8 8 u}) := by
  ext x
  simp [scanEvent,scanHit,read_eq_cell,Function.comp_def,Set.mem_singleton_iff]

theorem iso_event_rw {N m L : ℕ} (u : Cell L) (s : ℝ) (p : Offset N m (winLen L)) :
    isoEvent u s p =
      (fun (x : Site N → ℝ) j => x (blockVertex N m ((anchor N m).symm p.1) j)) ⁻¹'
      ((cell m s) ⁻¹' {padAt (p.2.val+8) u}) := by
  ext x
  simp only [isoEvent,isoHit,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff,readField_eq]
  rfl

theorem scan_mass {N L : ℕ} (u : Cell L) (s : ℝ) (a : Start N (winLen L))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (grid N μ).real (scanEvent u s a) = collaredMass u 8 8 μ s := by
  rw [scan_event_rw,(sampled_pi μ (walk N (winLen L) a) (walk N (winLen L)
    a).injective).measureReal_preimage
    (measurable_cell _ _ (measurableSet_singleton _)).nullMeasurableSet]
  rfl

theorem iso_measurable {N m L : ℕ} (u : Cell L) (s : ℝ) (p : Offset N m (winLen L)) :
    MeasurableSet (isoEvent u s p) := by
  rw [iso_event_rw]
  exact (measurable_cell _ _ (measurableSet_singleton _)).preimage
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem iso_mass {N m L : ℕ} (u : Cell L) (s : ℝ) (p : Offset N m (winLen L))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (grid N μ).real (isoEvent u s p) = cellMass m μ s (padAt (p.2.val+8) u) := by
  rw [iso_event_rw,(sampled_pi μ (blockVertex N m ((anchor N m).symm p.1))
    (blockVertex N m ((anchor N m).symm p.1)).injective).measureReal_preimage
    (measurable_cell _ _ (measurableSet_singleton _)).nullMeasurableSet]
  rfl

theorem loss_mass {N m L : ℕ} (H : winLen L ≤ m) (u : Cell L) (s : ℝ)
    (p : Offset N m (winLen L)) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (grid N μ).real (scanEvent u s (embedStart N m (winLen L) H p) \ isoEvent u s p)
    = collaredMass u 8 8 μ s - cellMass m μ s (padAt (p.2.val+8) u) := by
  have hsub : isoEvent u s p ⊆ scanEvent u s (embedStart N m (winLen L) H p) :=
    fun x h => iso_implies_scan H u (squareField N s x) p h
  rw [measureReal_sdiff hsub (iso_measurable u s p) (measure_ne_top _ _),
    scan_mass,iso_mass]

theorem whole_block_mass_lower {m L : ℕ} (u : Cell L) (d : ℕ) (hd : d ≤ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    collaredMass u m m μ s ≤ cellMass m μ s (padAt d u) := by
  let n := m+L+m
  have h : m-d+m≤n := by dsimp [n]; omega
  rw [← slice_mass (m-d) h (padAt d u) μ s]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro x hx
  have hh : cell n s x = pad m m u := hx
  change slice (m-d) h (cell n s x) = padAt d u
  rw [hh,show pad m m u = padAt m u from rfl,
    slice_padAt _ _ _ (Nat.sub_le ..),Nat.sub_sub_self hd]

/-- Exact finite-volume error bound for the ordinary overlapping square scan
versus the deterministic isolation readout from independent B70 blocks. -/
theorem scan_coupling_bound {N m L : ℕ} (H : winLen L ≤ m) (u : Cell L)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    (grid N μ).real {x | countScan u (squareField N s x) ≠
      countIsolated (m:=m) u (squareField N s x)} ≤
      ((bad N m (winLen L) H).card : ℝ) * collaredMass u 8 8 μ s
      + ((good N m (winLen L) H).card : ℝ) *
        (collaredMass u 8 8 μ s - collaredMass u m m μ s) := by
  classical
  let B := bad N m (winLen L) H
  let G := Offset N m (winLen L)
  let hit : B → Set (Site N → ℝ) := fun a => scanEvent u s a
  let loss : G → Set (Site N → ℝ) := fun p =>
    scanEvent u s (embedStart N m (winLen L) H p) \ isoEvent u s p
  have hc : {x | countScan u (squareField N s x) ≠
      countIsolated (m:=m) u (squareField N s x)} ⊆ (⋃ a : B, hit a) ∪ (⋃ p : G, loss p) := by
    intro x hx
    rcases mismatch_has_witness H u (squareField N s x) hx with ⟨a,ha,hh⟩ | ⟨p,hp,hi⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hh⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨p,⟨hp,hi⟩⟩)
  have hf := (measureReal_mono (h₂ := measure_ne_top _ _) hc).trans
    (measureReal_union_le (μ := grid N μ) (⋃ a : B, hit a) (⋃ p : G, loss p))
  have hh := measureReal_iUnion_fintype_le (μ := grid N μ) hit
  have hl := measureReal_iUnion_fintype_le (μ := grid N μ) loss
  apply hf.trans (add_le_add (hh.trans _) (hl.trans _))
  · simp_rw [hit,scan_mass]
    simp [B,nsmul_eq_mul]
  · have hmax (p : G) : (grid N μ).real (loss p) ≤ collaredMass u 8 8 μ s -
        collaredMass u m m μ s := by
      change (grid N μ).real (scanEvent u s (embedStart N m (winLen L) H p) \ isoEvent u s p) ≤ _
      rw [loss_mass]
      apply sub_le_sub_left
      exact whole_block_mass_lower u (p.2.val+8) (by
        have hh := p.2.isLt; unfold winLen at hh; omega) μ s
    have he := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset G)) => hmax p)
    simpa [G,good,Finset.card_map,nsmul_eq_mul,mul_sub] using he

end C185Scan
