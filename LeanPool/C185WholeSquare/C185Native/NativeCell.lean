/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.Bank
public import LeanPool.C185WholeSquare.C185General.LeadingCell

/-! The literal B70 ternary polynomial supplies the finite order used by
B121, including the zero-rate case. There is no separate moment oracle. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory C185Square C185Scan Polynomial
open scoped Topology
namespace C185Native

theorem cell_event_le_active {m : ℕ} (y : Cell m) (j : Fin m) (hj : y j ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    cellMass m μ s y ≤ (oneBlock 1 μ).real (active s) := by
  let h : j.val+1 ≤ m := j.isLt
  let f : Fin 2 ↪ Fin (m+1) := vSlice j.val h
  let E : Set (Fin (m+1) → ℝ) :=
    (fun (x : Fin (m+1) → ℝ) k => x (f k)) ⁻¹' active s
  have hE : (oneBlock m μ).real E = (oneBlock 1 μ).real (active s) :=
    (sampled_pi μ f f.injective).measureReal_preimage (measurable_active s).nullMeasurableSet
  rw [← hE]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro x hx
  have hx' : cell m s x = y := hx
  change cell 1 s (fun k => x (f k)) 0 ≠ 0
  have ht := congrFun (code_slice j.val h s x) (0 : Fin 1)
  have hj0 : eSlice j.val h (0 : Fin 1) = j := Fin.ext (by simp [eSlice])
  change cell m s x (eSlice j.val h (0 : Fin 1)) =
    cell 1 s (fun k => x (f k)) 0 at ht
  rw [hj0,hx'] at ht
  exact ht ▸ hj

/-- The all-negative cell is exceptional. Every actual cell with at least
one required strict comparison has zero constant coefficient. -/
theorem zero_constant_of_active_cell {m : ℕ} (y : Cell m)
    (hy : ∃ j, y j ≠ 0) {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r : ℝ} (H : C185Physical.LinearTail μ c r) :
    (C185General.cellPoly μ c y).coeff 0 = 0 := by
  obtain ⟨j,hj⟩ := hy
  have hc : Tendsto (fun s => cellMass m μ s y) (𝓝[>] (0:ℝ))
      (𝓝 ((C185General.cellPoly μ c y).coeff 0)) := by
    simpa using C185General.leading_cell y H 0 (by decide) (fun i hi => by omega)
  have z : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hcz : Tendsto (fun x : ℝ => 2*(c*x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (z.const_mul c).const_mul (2:ℝ)
  have hle : (C185General.cellPoly μ c y).coeff 0 ≤ 0 := by
    apply le_of_tendsto_of_tendsto hc hcz
    filter_upwards [self_mem_nhdsWithin,z.eventually_lt_const H.radius] with s hs hr
    exact (cell_event_le_active y j hj μ s).trans
      (active_mass_bound H (show 0<s from hs).le hr.le)
  have hge := C185General.coeff_nonnegative y H 0 (by decide) (fun i hi => by omega)
  exact le_antisymm hle hge

theorem positive_sequence_right {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) : Tendsto s atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall hs⟩

/-- Select the first nonzero actual coefficient through degree four.
A physical nonempty word has either a positive degree 1–4 rate or a
genuinely zero normalized degree-four limit. -/
theorem four_order_from_actual_cell {m : ℕ} (y : Cell m) (hy : ∃ j, y j ≠ 0)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (H : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) :
    ∃ d : ℕ, Nonempty (FourOrder s (fun n => cellMass m μ (s n) y) d) := by
  classical
  let p := C185General.cellPoly μ c y
  have hp0 : p.coeff 0 = 0 := zero_constant_of_active_cell y hy H
  have hr := positive_sequence_right hs h0
  let P : ℕ → Prop := fun j => j≤4 ∧ p.coeff j ≠ 0
  by_cases he : ∃ j, P j
  · let d := Nat.find he
    have hd : P d := Nat.find_spec he
    have hd1 : 1 ≤ d := by
      by_contra! hh
      have h : d = 0 := by omega
      exact hd.2 (h.symm ▸ hp0)
    have low (i : ℕ) (hi : i<d) : p.coeff i = 0 := by
      by_contra hn
      have hP : P i := ⟨(Nat.le_of_lt hi).trans hd.1,hn⟩
      exact (not_le_of_gt hi) (Nat.find_min' he hP)
    have hlim := (C185General.leading_cell y H d hd.1 low).comp hr
    have hnon := C185General.coeff_nonnegative y H d hd.1 low
    have hpos : 0 < p.coeff d := lt_of_le_of_ne hnon hd.2.symm
    refine ⟨d,⟨⟨hd1,hd.1.trans (by decide),p.coeff d,?_,fun _ => hpos,fun h => ?_⟩⟩⟩
    · rw [min_eq_left hd.1]
      change Tendsto (fun n : ℕ => cellMass m μ (s n) y / (s n)^d) atTop (𝓝 (p.coeff d))
      exact hlim
    · exfalso; have := hd.1; omega
  · have zero (i : ℕ) (hi : i≤4) : p.coeff i = 0 := by
      by_contra hn
      exact he ⟨i,hi,hn⟩
    have hlim := (C185General.leading_cell y H 4 le_rfl (fun i hi => zero i hi.le)).comp hr
    rw [show (C185General.cellPoly μ c y).coeff 4 = 0 from zero 4 le_rfl] at hlim
    refine ⟨5,⟨⟨by decide,le_rfl,0,?_,fun h => ?_,fun _ => rfl⟩⟩⟩
    · change Tendsto (fun n : ℕ => cellMass m μ (s n) y / (s n)^4) atTop (𝓝 0)
      exact hlim
    · omega

/-- Pad the word with `k` blank letters on each side. -/
def radiusWord {L : ℕ} (u : Cell L) (k : ℕ) : Cell (k+L+k) := pad k k u

theorem radiusWord_active {L : ℕ} (u : Cell L) (hu : ∃ j, u j ≠ 0) (k : ℕ) :
    ∃ j, radiusWord u k j ≠ 0 := by
  obtain ⟨i,hi⟩ := hu
  let j : Fin (k+L+k) := ⟨k+i.val,by have := i.isLt; omega⟩
  refine ⟨j,?_⟩
  change padAt k u j ≠ 0
  have hh : padAt k u j = u i := by
    rw [padAt_inside _ _ (by dsimp [j]; omega) (by dsimp [j]; have := i.isLt; omega)]
    congr 1
    apply Fin.ext
    dsimp [j]
    omega
  rwa [hh]

theorem concrete_collar_orders {L : ℕ} (u : Cell L) (hu : ∃ j, u j ≠ 0)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (H : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) :
    ∃ d : ℕ→ℕ, Nonempty (∀ k, FourOrder s (fun n => collaredMass u k k μ (s n)) (d k)) := by
  classical
  have hh (k : ℕ) := four_order_from_actual_cell (radiusWord u k) (radiusWord_active u hu k) H hs h0
  choose d hd using hh
  exact ⟨d,⟨fun k => Classical.choice (hd k)⟩⟩

/-- The cylinder mass polynomial for the word with eight blank letters on each side. -/
def eightPoly {L : ℕ} (u : Cell L) (μ : Measure ℝ) (c : ℝ) : ℝ[X] :=
  C185General.cellPoly μ c (radiusWord u 8)

theorem concrete_eight_rate {L : ℕ} (u : Cell L)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (H : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0))
    (hz : ∀ j < 4, (eightPoly u μ c).coeff j = 0) :
    0 ≤ (eightPoly u μ c).coeff 4 ∧
      Tendsto (normAt s (fun n => collaredMass u 8 8 μ (s n)) 4) atTop
        (𝓝 ((eightPoly u μ c).coeff 4)) := by
  refine ⟨C185General.coeff_nonnegative (radiusWord u 8) H 4 le_rfl hz,?_⟩
  exact (C185General.leading_cell (radiusWord u 8) H 4 le_rfl hz).comp
    (positive_sequence_right hs h0)

end C185Native
