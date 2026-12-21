/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.Fisher

/-! Sampling at exactly the recorded jh times is a deterministic measurable
projection of the original W-movie, not an extra fit condition. -/

@[expose] public section
namespace U12B145
noncomputable section


open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 in
open scoped ENNReal NNReal in
/-- Time in the observation window corresponding to a finite grid index. -/
def gridTime {h W : ℝ} (hh : 0 < h) (W0 : 0 ≤ W) (i : Fin (⌊W / h⌋₊ + 1)) : Icc 0 W :=
  ⟨(i.val:ℝ)*h,by positivity,(le_div_iff₀ hh).mp
    ((show (i.val:ℝ)≤(⌊W/h⌋₊:ℕ) by exact_mod_cast Nat.le_of_lt_succ i.isLt).trans
      (Nat.floor_le (div_nonneg W0 hh.le)))⟩

open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 in
open scoped ENNReal NNReal in
/-- Sample a finite movie on the regular mesh starting at time zero. -/
def gridFromMovie {h W : ℝ} (hh : 0 < h) (W0 : 0 ≤ W) (f : Icc 0 W → Bool) : Frames ⌊W/h⌋₊ :=
  fun i=>f (gridTime hh W0 i)

open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 in
open scoped ENNReal NNReal in
theorem gridFromMovie_meas {h W : ℝ} (hh : 0 < h) (W0 : 0 ≤ W) : Measurable (gridFromMovie hh W0) :=
  Measurable.of_eval (fun i=>measurable_pi_apply (gridTime hh W0 i))

open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 in
open scoped ENNReal NNReal in
theorem eventTV_projection {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P Q : Measure A) (f : A → B) (mf : Measurable f) {ε : ℝ≥0∞} (tv : eventTV P Q ≤ ε) :
    eventTV (P.map f) (Q.map f)≤ε := by
  apply (eventTV_le _ _ _).mpr
  intro E m
  rw [Measure.map_apply mf m,Measure.map_apply mf m]
  exact (eventTV_le _ _ _).mp tv _ (m.preimage mf)

open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 in
open scoped ENNReal NNReal in
theorem original_W_projects_grid {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (b : X → Bool) (P : Measure (RegularPath X)) (stat : ∀ d, P.map (timeShift d) = P)
    (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (L : ℝ) {W h : ℝ} (W0 : 0 ≤ W) (hh :
        0 < h) {ε : ℝ≥0∞}
    (tv : eventTV ((idealFilm k c hc).map (readWindow id (-L) W))
       (P.map (readWindow b (-L) W ∘ Subtype.val)) ≤ ε) :
    eventTV ((idealFilm k c hc).map (gridPrefix ⌊W/h⌋₊ h L))
       ((((P.map Subtype.val).map (nativeTape b h))).map (takeFrames ⌊W/h⌋₊))≤ε := by
  classical
  let := Fintype.ofFinite X
  have a := eventTV_projection _ _ _ (gridFromMovie_meas hh W0) tv
  rw [translated_native P stat b (-L) W,
    Measure.map_map (gridFromMovie_meas hh W0) (readWindow_meas ..),
    Measure.map_map (gridFromMovie_meas hh W0) ((readWindow_meas ..).comp
      measurable_subtype_coe)] at a
  have i : gridFromMovie hh W0 ∘ readWindow id (-L) W=gridPrefix ⌊W/h⌋₊ h L := rfl
  have j : gridFromMovie hh W0 ∘ (readWindow b 0 W ∘ (Subtype.val : RegularPath X→(ℝ→X)))=
      (takeFrames ⌊W/h⌋₊ ∘ nativeTape b h) ∘ Subtype.val := by
    funext f n
    change b (f.val (((n.val:ℝ)*h)+0))=b (f.val ((n.val:ℝ)*h))
    rw [add_zero]
  rw [i,j,←Measure.map_map ((takeFrames_meas _).comp (nativeTape_meas b h)) measurable_subtype_coe,
    ←Measure.map_map (takeFrames_meas _) (nativeTape_meas b h)] at a
  exact a

end
end U12B145
