/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Readout

/-! Sampling on integer sites and layers. No condition on the rate at
which observation coordinates approach their limits is required. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology
open Stage1Native.SharedAction
open LeanDirac (latticePhase)

/-- Read the real field on consecutive layers at a fixed site. -/
def timeSignal {k : V} (m : Mode k) (e : ℝ) (n : ℕ) (i : CubicSite) : V :=
  fun j => -(((history m e (n+1)).chi i j).re - ((history m e n).chi i j).re) / (e*tick)

/-- Read a real field difference across a face on the same layer. -/
def spatialSignal {k : V} (m : Mode k) (e : ℝ) (n : ℕ) (i : CubicSite) (a : Fin 3) : V :=
  fun j => (((history m e n).chi (Stage2.CorkscrewMaxwell.shift i a 1) j).re -
    ((history m e n).chi i j).re) / e

theorem frequency_limit (k : V) :
    Tendsto (fun e => phaseStep k e / (e*tick)) (𝓝[≠] 0) (𝓝 (freq k)) := by
  have h := (phase_derivative k).tendsto_slope_zero.div_const tick
  rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num [tick, ApprovedLight.step] : tick ≠ 0)] at h
  apply h.congr'
  filter_upwards with e
  simp only [zero_add, step_zero, sub_zero, smul_eq_mul]
  ring

/-- Sequences of integer sites and layers converging in macroscopic coordinates. -/
structure Samples (x : V) (t : ℝ) where
  /-- Positive sequence of refinement scales. -/
  e : ℕ → ℝ
  /-- Lattice sites approaching the macroscopic position after scaling. -/
  site : ℕ → CubicSite
  /-- Committed time layers approaching the macroscopic time after scaling. -/
  layer : ℕ → ℕ
  positive : ∀ l, 0 < e l
  refine : Tendsto e atTop (𝓝[≠] 0)
  place : ∀ j, Tendsto (fun l => e l * (site l j : ℝ)) atTop (𝓝 (x j))
  time : Tendsto (fun l => e l * tick * (layer l : ℝ)) atTop (𝓝 t)

private theorem rounded_limit (u : ℝ) (e v : ℕ → ℝ) (ep : ∀ l, 0 < e l)
    (ez : Tendsto e atTop (𝓝 0)) (lower : ∀ l, v l ≤ u / e l)
    (upper : ∀ l, u / e l < v l + 1) :
    Tendsto (fun l => e l * v l) atTop (𝓝 u) := by
  have lo : Tendsto (fun l => u - e l) atTop (𝓝 u) := by
    simpa using ez.const_sub u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    (Eventually.of_forall fun l => ?_) (Eventually.of_forall fun l => ?_)
  · nlinarith [(div_lt_iff₀ (ep l)).mp (upper l)]
  · nlinarith [(le_div_iff₀ (ep l)).mp (lower l)]

/-- A concrete integer sampling sequence for every spatial point and
nonnegative macroscopic time, including negative spatial coordinates. -/
theorem samples_exist (x : V) (t : ℝ) (ht : 0 ≤ t) : Nonempty (Samples x t) := by
  let e := fun l : ℕ => 1 / ((l:ℝ)+1)
  have ep (l) : 0 < e l := by unfold e; positivity
  have ez : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tp : 0 < tick := by norm_num [tick, ApprovedLight.step]
  refine ⟨⟨e, (fun l j => ⌊x j / e l⌋), (fun l => ⌊t / (e l * tick)⌋₊),
    ep, tendsto_nhdsWithin_iff.mpr ⟨ez, Eventually.of_forall fun l => (ep l).ne'⟩,
    ?_, ?_⟩⟩
  · intro j
    exact rounded_limit (x j) e _ ep ez (fun l => Int.floor_le _) (fun l => Int.lt_floor_add_one _)
  · apply rounded_limit t (fun l => e l * tick) _ (fun l => mul_pos (ep l) tp)
    · simpa using ez.mul_const tick
    · intro l; exact Nat.floor_le (div_nonneg ht (mul_pos (ep l) tp).le)
    · intro l; exact Nat.lt_floor_add_one _

variable {x : V} {t : ℝ} (s : Samples x t)

theorem sampling_phase (k : V) :
    Tendsto (fun l => localPhase k (s.e l) (s.layer l) (s.site l)) atTop (𝓝 (phase k x t)) := by
  have a := ((s.place 0).const_mul (k 0)).add ((s.place 1).const_mul (k 1))
  have b := a.add ((s.place 2).const_mul (k 2))
  apply (b.sub (((frequency_limit k).comp s.refine).mul s.time)).congr'
  filter_upwards with l
  simp only [Function.comp_apply, localPhase, latticePhase, Fin.sum_univ_three, scale]
  have he := (s.positive l).ne'
  have ht : tick ≠ 0 := by norm_num [tick, ApprovedLight.step]
  field_simp

variable {k : V} (m : Mode k)

private theorem translate (θ z : ℝ) (j : Fin 3) :
    profile m (θ+z) j - profile m θ j =
    Real.cos θ * (profile m (0+z) j - profile m 0 j) +
    Real.sin θ * (profile m (Real.pi/2+z) j - profile m (Real.pi/2) j) := by
  simp [profile, Real.cos_add, Real.sin_add]
  ring

private theorem rotate_limit {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (lin : ∀ θ e, f θ e = Real.cos θ * f 0 e + Real.sin θ * f (Real.pi / 2) e)
    (lim : ∀ θ, Tendsto (f θ) (𝓝[≠] 0) (𝓝 (g θ))) :
    Tendsto (fun l => f (localPhase k (s.e l) (s.layer l) (s.site l)) (s.e l))
      atTop (𝓝 (g (phase k x t))) := by
  let θ := phase k x t
  have fixed := ((lim 0).const_mul (Real.cos θ)).add ((lim (Real.pi/2)).const_mul (Real.sin θ))
  have eq := tendsto_nhds_unique (lim θ)
    (fixed.congr' (Eventually.of_forall fun e => (lin θ e).symm))
  rw [eq]
  have p := sampling_phase s k
  apply (((Real.continuous_cos.continuousAt.tendsto.comp p).mul ((lim 0).comp s.refine)).add
    ((Real.continuous_sin.continuousAt.tendsto.comp p).mul
      ((lim (Real.pi/2)).comp s.refine))).congr'
  exact Eventually.of_forall fun _ => (lin _ _).symm

theorem sampled_electric (j : Fin 3) :
    Tendsto (fun l => timeSignal m (s.e l) (s.layer l) (s.site l) j)
      atTop (𝓝 (electric m (phase k x t) j)) := by
  have q := rotate_limit (k := k) s (f := fun θ e => timeReading m θ e j)
    (g := fun θ => electric m θ j) (by
      intro θ e
      simp only [timeReading, sub_eq_add_neg θ (phaseStep k e),
        sub_eq_add_neg (0:ℝ) (phaseStep k e), sub_eq_add_neg (Real.pi/2) (phaseStep k e)]
      rw [translate m θ (-phaseStep k e) j]
      ring) (fun θ => electric_limit m θ j)
  exact q.congr' (Eventually.of_forall fun l => sample_time m _ _ _ j)

theorem sampled_difference (a j : Fin 3) :
    Tendsto (fun l => spatialSignal m (s.e l) (s.layer l) (s.site l) a j)
      atTop (𝓝 (k a * tangent m (phase k x t) j)) := by
  have q := rotate_limit (k := k) s (f := fun θ e => faceReading m θ e a j)
    (g := fun θ => k a * tangent m θ j) (by
      intro θ e
      unfold faceReading
      rw [translate m θ (e*k a) j]
      ring) (fun θ => face_limit m θ a j)
  exact q.congr' (Eventually.of_forall fun l => sample_face m _ _ _ a j)

theorem sampled_magnetic (j : Fin 3) :
    Tendsto (fun l => spin (spatialSignal m (s.e l) (s.layer l) (s.site l)) j)
      atTop (𝓝 (magnetic m (phase k x t) j)) := by
  fin_cases j
  · exact (sampled_difference s m 1 2).sub (sampled_difference s m 2 1)
  · exact (sampled_difference s m 2 0).sub (sampled_difference s m 0 2)
  · exact (sampled_difference s m 0 1).sub (sampled_difference s m 1 0)

end
end LeanEinstein.Wave
