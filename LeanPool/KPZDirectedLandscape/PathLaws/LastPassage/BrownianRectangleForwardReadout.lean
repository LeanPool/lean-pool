/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReversedIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeAux
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Brownian rectangle forward readout -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The literal normalized stationary energy on forward half-paths, with the
terminal jump subtracted (eq:BDPstatcoupling). -/
private noncomputable def forwardRectangleEnergy {n : ℕ} (k : Fin (n + 1))
    (γ : StationaryOCY.closedSimplex (n - k.val))
    (f : Fin (n + 1) → C(ℝ≥0, ℝ)) : ℝ :=
  f (Fin.last n)
      (NNReal.mk (StationaryOCY.jump γ.val (Fin.last (n - k.val)))
        (StationaryOCY.jump_bounds γ.property _).1) +
    ∑ j : Fin (n - k.val),
      (f ⟨k.val + j.val, by omega⟩
          (NNReal.mk (StationaryOCY.jump γ.val j.succ)
            (StationaryOCY.jump_bounds γ.property _).1) -
        f ⟨k.val + j.val, by omega⟩
          (NNReal.mk (StationaryOCY.jump γ.val j.castSucc)
            (StationaryOCY.jump_bounds γ.property _).1)) -
    StationaryOCY.jump γ.val (Fin.last (n - k.val))

/-- Fixed weak simplex tuples give continuous normalized energies on the
product of forward half-path spaces (eq:BDPstatcoupling). -/
private theorem continuous_forwardRectangleEnergy {n : ℕ} (k : Fin (n + 1))
    (γ : StationaryOCY.closedSimplex (n - k.val)) :
    Continuous (forwardRectangleEnergy k γ) := by
  unfold forwardRectangleEnergy
  fun_prop

/-- Row offsets cancel in the normalized energy, leaving only the terminal
row's offset (eq:BDPstatcoupling). -/
private theorem forwardRectangleEnergy_actual {n : ℕ}
    (B : StationaryOCY.Environment n) (k : Fin (n + 1))
    (γ : StationaryOCY.closedSimplex (n - k.val)) :
    forwardRectangleEnergy k γ (fun i => forwardIncrementHalfPath 0 (B i)) =
      StationaryOCY.lastPassageEnergy B 0 k γ - B (Fin.last n) 0 := by
  -- In every bulk row, the two copies of the row's value at zero cancel.
  simp only [forwardRectangleEnergy, StationaryOCY.lastPassageEnergy, StationaryOCY.H]
  simp only [forwardIncrementHalfPath_apply, NNReal.coe_mk, zero_add]
  have hterm (j : Fin (n - k.val)) :
      (B ⟨k.val + j.val, by omega⟩ (StationaryOCY.jump γ.val j.succ) -
          B ⟨k.val + j.val, by omega⟩ 0) -
        (B ⟨k.val + j.val, by omega⟩ (StationaryOCY.jump γ.val j.castSucc) -
          B ⟨k.val + j.val, by omega⟩ 0) =
      B ⟨k.val + j.val, by omega⟩ (StationaryOCY.jump γ.val j.succ) -
        B ⟨k.val + j.val, by omega⟩ (StationaryOCY.jump γ.val j.castSucc) := by
    ring
  simp_rw [hterm]
  ring

/-- The actual stationary rectangle at zero is a Borel function of the forward
increment half-paths, after subtracting the terminal offset. No probability law
is needed (eq:BDPstatcoupling, Brownian tail route, Step 1). -/
theorem exists_measurable_forwardRectangleReadout {n : ℕ} (k : Fin (n + 1)) :
    ∃ g : (Fin (n + 1) → C(ℝ≥0, ℝ)) → ℝ, Measurable g ∧
      ∀ M : StationaryOCY.LastPassageModel n,
        g (fun i => forwardIncrementHalfPath 0 (M.val i)) =
          StationaryOCY.L M 0 k - M.val (Fin.last n) 0 := by
  -- The full indexed supremum is lower semicontinuous in EReal, even away
  -- from actual model inputs; taking toReal therefore gives a Borel map.
  let S (f : Fin (n + 1) → C(ℝ≥0, ℝ)) : EReal :=
    ⨆ γ : StationaryOCY.closedSimplex (n - k.val), (forwardRectangleEnergy k γ f : EReal)
  have hS : LowerSemicontinuous S :=
    lowerSemicontinuous_iSup fun γ =>
      (continuous_coe_real_ereal.comp (continuous_forwardRectangleEnergy k γ)).lowerSemicontinuous
  refine ⟨fun f => (S f).toReal, hS.measurable.ereal_toReal, ?_⟩
  intro M
  let f : Fin (n + 1) → C(ℝ≥0, ℝ) := fun i => forwardIncrementHalfPath 0 (M.val i)
  let c : ℝ := M.val (Fin.last n) 0
  -- Weak tuples include the all-zero tuple, also when the tail is empty.
  let γ₀ : StationaryOCY.closedSimplex (n - k.val) :=
    ⟨fun _ => 0, by
      intro i j _
      simp only [StationaryOCY.jump, dite_eq_ite, ite_self]
      exact le_rfl⟩
  have hne : (range (StationaryOCY.lastPassageEnergy M.val 0 k)).Nonempty :=
    ⟨_, ⟨γ₀, rfl⟩⟩
  have hb := M.property 0 k
  have he (γ : StationaryOCY.closedSimplex (n - k.val)) :
      forwardRectangleEnergy k γ f = StationaryOCY.lastPassageEnergy M.val 0 k γ - c :=
    forwardRectangleEnergy_actual M.val k γ
  -- The real model supremum is an upper bound for every normalized energy.
  have hupper : S f ≤ ((StationaryOCY.L M 0 k - c : ℝ) : EReal) := by
    apply iSup_le
    intro γ
    apply EReal.coe_le_coe_iff.mpr
    rw [he]
    exact sub_le_sub_right (le_csSup hb (mem_range_self γ)) c
  have htop : S f ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hupper (EReal.coe_lt_top _))
  have hlower : (forwardRectangleEnergy k γ₀ f : EReal) ≤ S f :=
    le_iSup (fun γ => (forwardRectangleEnergy k γ f : EReal)) γ₀
  have hbot : S f ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlower)
  -- Each real energy is bounded by toReal of the extended supremum plus
  -- the terminal offset, so the real sSup gives the reverse inequality.
  have hreal : StationaryOCY.L M 0 k ≤ (S f).toReal + c := by
    apply csSup_le hne
    rintro _ ⟨γ, rfl⟩
    have hγ : (forwardRectangleEnergy k γ f : EReal) ≤ ((S f).toReal : EReal) := by
      rw [EReal.coe_toReal htop hbot]
      exact le_iSup (fun γ => (forwardRectangleEnergy k γ f : EReal)) γ
    have hγreal := EReal.coe_le_coe_iff.mp hγ
    rw [he] at hγreal
    exact (sub_le_iff_le_add).mp hγreal
  have heq : S f = ((StationaryOCY.L M 0 k - c : ℝ) : EReal) := by
    apply le_antisymm hupper
    rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_le_coe_iff.mpr ((sub_le_iff_le_add).mpr hreal)
  change (S f).toReal = StationaryOCY.L M 0 k - c
  rw [heq, EReal.toReal_coe]

/-- Differences of stationary rectangle values factor through the same forward
half-path input, by subtracting the two Borel readouts (eq:BDPstatcoupling,
Brownian tail route, Step 1). -/
theorem exists_measurable_forwardRectangleDifference {n : ℕ} (k l : Fin (n + 1)) :
    ∃ gk gl : (Fin (n + 1) → C(ℝ≥0, ℝ)) → ℝ,
      Measurable gk ∧ Measurable gl ∧ Measurable (fun f => gk f - gl f) ∧
      ∀ M : StationaryOCY.LastPassageModel n,
        gk (fun i => forwardIncrementHalfPath 0 (M.val i)) -
          gl (fun i => forwardIncrementHalfPath 0 (M.val i)) =
            StationaryOCY.L M 0 k - StationaryOCY.L M 0 l := by
  obtain ⟨gk, hgk, hk⟩ := exists_measurable_forwardRectangleReadout k
  obtain ⟨gl, hgl, hl⟩ := exists_measurable_forwardRectangleReadout l
  refine ⟨gk, gl, hgk, hgl, hgk.sub hgl, ?_⟩
  intro M
  rw [hk M, hl M]
  ring

end PathLaws.DL

end
