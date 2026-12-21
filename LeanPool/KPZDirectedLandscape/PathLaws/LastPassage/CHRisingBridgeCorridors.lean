/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # CH rising bridge corridors -/

@[expose] public section
open Set
namespace PathLaws.DL

/-- The translated clipped-ramp centers from Corwin–Hammond Figure 6. -/
noncomputable def chCorridorCenterline (T : ℝ) (n : ℕ) (K lWall rWall : ℝ) (t : ℝ) : ℝ :=
  let a := lWall - 1/2 - n
  let b := lWall + K + 1
  let c := rWall + K + 1
  let d := rWall - 1/2 - n
  a + (b-a) * min 1 (max 0 t) +
    ((c-b)/(T-2)) * min (T-2) (max 0 (t-1)) + (d-c) * max 0 (t-(T-1))

/-- The increasing family of unit-spaced centers from Corwin–Hammond Figure 6. -/
noncomputable def chCorridorCenters (T : ℝ) (n : ℕ) (K lWall rWall : ℝ) :
    Fin (n+1) → C(Icc (0 : ℝ) T, ℝ) := fun i =>
  ⟨fun t => chCorridorCenterline T n K lWall rWall t + i.val, by
    have hc : Continuous (chCorridorCenterline T n K lWall rWall) := by
      unfold chCorridorCenterline
      fun_prop
    exact (hc.comp continuous_subtype_val).add continuous_const⟩

/-- Corwin–Hammond Lemma 5.13, Figure 6 and (47): the explicit centers give the corridor inclusion.
-/
theorem ch_rising_bridge_corridors_explicit {T : ℝ} (hT : 3 ≤ T)
    (n : ℕ) (K lWall rWall : ℝ) (_hK : 0 ≤ K) :
    let I := Icc (0 : ℝ) T
    let t₀ : I := ⟨0, by constructor <;> linarith⟩
    let t₁ : I := ⟨1, by constructor <;> linarith⟩
    let t₂ : I := ⟨T-1, by constructor <;> linarith⟩
    let t₃ : I := ⟨T, by constructor <;> linarith⟩
    let g := chCorridorCenters T n K lWall rWall;
    (∀ i, g i t₀ = lWall - 1/2 - ((n : ℝ) - i.val) ∧
        g i t₃ = rWall - 1/2 - ((n : ℝ) - i.val)) ∧
      ∀ P : Fin (n+1) → C(I, ℝ),
        (∀ i t, |P i t - g i t| < 1/2) →
        (∀ t, StrictMono (fun i => P i t)) ∧
        lWall + K < P 0 t₁ ∧ rWall + K < P 0 t₂ := by
  dsimp only
  -- Choose the endpoint and interior heights of the bottom center.
  let a : ℝ := lWall - 1/2 - n
  let b : ℝ := lWall + K + 1
  let c : ℝ := rWall + K + 1
  let d : ℝ := rWall - 1/2 - n
  let centerline := chCorridorCenterline T n K lWall rWall
  -- These clipped ramps realize the piecewise-linear centerline in Figure 6.
  have hden : T - 2 ≠ 0 := by linarith
  have hcenter0 : centerline 0 = a := by
    simp [centerline, chCorridorCenterline, a, min_eq_right (show (0:ℝ) ≤ T-2 by linarith),
      max_eq_left (show (1:ℝ) - T ≤ 0 by linarith)]
  have hcenter1 : centerline 1 = b := by
    simp [centerline, chCorridorCenterline, b, min_eq_right (show (0:ℝ) ≤ T-2 by linarith),
      max_eq_left (show (1:ℝ) - (T-1) ≤ 0 by linarith)]
  have hcenter2 : centerline (T-1) = c := by
    have h₁ : min (1:ℝ) (max 0 (T-1)) = 1 := by rw [max_eq_right (by linarith), min_eq_left (by
      linarith)]
    have h₂ : min (T-2) (max 0 (T-1-1)) = T-2 := by rw [max_eq_right (by linarith), min_eq_left (by
      linarith)]
    have h₃ : max (0:ℝ) (T-1-(T-1)) = 0 := by simp
    simp only [centerline, chCorridorCenterline, c, h₁, h₂, h₃, mul_one, mul_zero, add_zero]
    field_simp; ring
  have hcenter3 : centerline T = d := by
    have h₁ : min (1:ℝ) (max 0 T) = 1 := by rw [max_eq_right (by linarith), min_eq_left (by
      linarith)]
    have h₂ : min (T-2) (max 0 (T-1)) = T-2 := by rw [max_eq_right (by linarith), min_eq_left (by
      linarith)]
    have h₃ : max (0:ℝ) (T-(T-1)) = 1 := by rw [max_eq_right (by linarith)]; ring
    simp only [centerline, chCorridorCenterline, d, h₁, h₂, h₃, mul_one]
    field_simp; ring
  -- Translate the bottom center by one unit for each higher curve.
  let g := chCorridorCenters T n K lWall rWall
  change (∀ i, g i _ = _ ∧ g i _ = _) ∧ _
  refine ⟨?_, ?_⟩
  · intro i
    change centerline 0 + (i.val:ℝ) = _ ∧ centerline T + (i.val:ℝ) = _
    rw [hcenter0, hcenter3]
    dsimp [a, d]
    constructor <;> ring
  · intro P hP
    -- The half-width bounds turn unit spacing into strict separation.
    have hb : ∀ i t, -(1/2:ℝ) < P i t - g i t ∧ P i t - g i t < 1/2 :=
      fun i t => abs_lt.mp (hP i t)
    refine ⟨?_, ?_, ?_⟩
    · intro t i j hij
      have hij' : (i.val:ℝ) + 1 ≤ j.val := by
        exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      have hi := (hb i t).2
      have hj := (hb j t).1
      change P i t - (centerline t + i.val) < 1/2 at hi
      change -(1/2:ℝ) < P j t - (centerline t + j.val) at hj
      linarith
    · have h := (hb 0 ⟨1, by constructor <;> linarith⟩).1
      simp only [g, chCorridorCenters, ContinuousMap.coe_mk, Fin.val_zero, Nat.cast_zero,
        add_zero] at h
      rw [show chCorridorCenterline T n K lWall rWall 1 = b from hcenter1] at h
      dsimp [b] at h
      linarith
    · have h := (hb 0 ⟨T-1, by constructor <;> linarith⟩).1
      simp only [g, chCorridorCenters, ContinuousMap.coe_mk, Fin.val_zero, Nat.cast_zero,
        add_zero] at h
      rw [show chCorridorCenterline T n K lWall rWall (T-1) = c from hcenter2] at h
      dsimp [c] at h
      linarith

/-- Corwin–Hammond Lemma 5.13, Figure 6 and (47): the unit corridors imply ordering and the height
bounds. -/
theorem ch_rising_bridge_corridors {T : ℝ} (hT : 3 ≤ T)
    (n : ℕ) (K lWall rWall : ℝ) (hK : 0 ≤ K) :
    let I := Icc (0 : ℝ) T
    let t₀ : I := ⟨0, by constructor <;> linarith⟩
    let t₁ : I := ⟨1, by constructor <;> linarith⟩
    let t₂ : I := ⟨T-1, by constructor <;> linarith⟩
    let t₃ : I := ⟨T, by constructor <;> linarith⟩
    ∃ g : Fin (n+1) → C(I, ℝ),
      (∀ i, g i t₀ = lWall - 1/2 - ((n : ℝ) - i.val) ∧
        g i t₃ = rWall - 1/2 - ((n : ℝ) - i.val)) ∧
      ∀ P : Fin (n+1) → C(I, ℝ),
        (∀ i t, |P i t - g i t| < 1/2) →
        (∀ t, StrictMono (fun i => P i t)) ∧
        lWall + K < P 0 t₁ ∧ rWall + K < P 0 t₂ := by
  dsimp only
  exact ⟨chCorridorCenters T n K lWall rWall, ch_rising_bridge_corridors_explicit hT n K lWall rWall
    hK⟩

end PathLaws.DL
