/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Experiment

/-! # Bright and dark directions in wavelength units -/
@[expose] public section

namespace YoungInterference

noncomputable section
open scoped BigOperators Topology
open Filter Native

/-- Source displacement supported on one coordinate axis. -/
def axialBaseline (axis : Fin 3) (distance : ℤ) : Fin 3 → ℤ :=
  fun j => if j = axis then distance else 0

/-- Euclidean magnitude of the integer wavevector. -/
def waveIndexNorm (k : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (∑ j, (k j : ℝ) ^ 2)

/-- Signed projection of the wave direction onto the baseline axis. -/
def angleSine (k : Fin 3 → ℤ) (axis : Fin 3) : ℝ :=
  (k axis : ℝ) / waveIndexNorm k

/-- Wavelength in lattice coordinates at the selected periodic wave index. -/
def wavelength (N : ℕ) (pitch : ℝ) (k : Fin 3 → ℤ) : ℝ :=
  pitch * N / waveIndexNorm k

theorem waveIndexNorm_pos (k : Fin 3 → ℤ) (hk : k ≠ 0) :
    0 < waveIndexNorm k := by
  have h : ∃ j, k j ≠ 0 := by
    by_contra! hz
    exact hk (funext hz)
  obtain ⟨j, hj⟩ := h
  apply Real.sqrt_pos_of_pos
  refine lt_of_lt_of_le (sq_pos_of_ne_zero (by exact_mod_cast hj))
    (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))

theorem angleSine_abs_le_one (k : Fin 3 → ℤ) (hk : k ≠ 0) (axis : Fin 3) :
    |angleSine k axis| ≤ 1 := by
  rw [angleSine, abs_div, abs_of_pos (waveIndexNorm_pos k hk),
    div_le_iff₀ (waveIndexNorm_pos k hk), one_mul]
  have hb := Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ axis)
  have hn : (waveIndexNorm k) ^ 2 = ∑ i, (k i : ℝ) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have ha : |(k axis : ℝ)| ^ 2 = (k axis : ℝ) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (k axis : ℝ), (waveIndexNorm_pos k hk).le]

theorem wavelength_pos (N : ℕ) [NeZero N] (pitch : ℝ) (hp : 0 < pitch)
    (k : Fin 3 → ℤ) (hk : k ≠ 0) : 0 < wavelength N pitch k :=
  div_pos (mul_pos hp (by exact_mod_cast NeZero.pos N)) (waveIndexNorm_pos k hk)

theorem axial_phase (N : ℕ) [NeZero N] (pitch : ℝ) (hp : 0 < pitch)
    (k : Fin 3 → ℤ) (hk : k ≠ 0) (axis : Fin 3) (distance : ℤ) :
    baselinePhase (N := N) k (axialBaseline axis distance) =
      2 * Real.pi * (pitch * distance * angleSine k axis / wavelength N pitch k) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hK := ne_of_gt (waveIndexNorm_pos k hk)
  unfold baselinePhase axialBaseline angleSine wavelength
  simp only [Int.cast_ite, Int.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  field_simp [ne_of_gt hp]

/-- Young's bright and dark laws on the periodic directional receiver. Here
angleSine is the measured wavevector projection. Its absolute value is at most
one, and changing the shared length unit leaves every angular order unchanged. -/
theorem bright_dark_live {N : ℕ} [NeZero N] (h : ℝ) (p q : Layer N) (n : ℕ)
    (k : Fin 3 → ℤ) (hk : k ≠ 0) (axis : Fin 3) (distance : ℤ) (m : ℤ)
    (pitch : ℝ) (hp : 0 < pitch) :
    let w := channel (N := N) k
    let d := wrap (N := N) (axialBaseline axis distance)
    let baseline := pitch * distance
    let I := Complex.normSq (single w h p q n)
    (baseline * angleSine k axis = m * wavelength N pitch k →
      Tendsto (intensity w h (pair d 1 p) (pair d 1 q) n) (𝓝[≠] 0) (𝓝 (4 * I))) ∧
    (baseline * angleSine k axis = ((m : ℝ) + 1 / 2) * wavelength N pitch k →
      Tendsto (intensity w h (pair d 1 p) (pair d 1 q) n) (𝓝[≠] 0) (𝓝 0)) := by
  dsimp only
  have ht := (young_live h p q n k (axialBaseline axis distance)).1
  rw [axial_phase N pitch hp k hk axis distance] at ht
  let θ := Real.arcsin (angleSine k axis)
  have hs : Real.sin θ = angleSine k axis := by
    have ha := abs_le.mp (angleSine_abs_le_one k hk axis)
    exact Real.sin_arcsin ha.1 ha.2
  have ho := young_orders (Complex.normSq (single (channel k) h p q n))
    (pitch * distance) (wavelength N pitch k) θ (wavelength_pos N pitch hp k hk) m
  rw [hs] at ho
  exact ⟨fun he => (ho.1 he) ▸ ht, fun he => (ho.2 he) ▸ ht⟩

end
end YoungInterference
