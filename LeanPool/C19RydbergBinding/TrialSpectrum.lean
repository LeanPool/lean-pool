/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.PacketTime
public import LeanPool.C19RydbergBinding.BindingReadout
public import LeanPool.C19RydbergBinding.RadialReference
public import LeanPool.C19Core.C19Fourier

/-! # Radial trial carriers and their exact overlap recurrence -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein Filter
open scoped BigOperators ComplexConjugate Topology
noncomputable section

/-- The squared-frequency kinetic coefficient is the actual second
moment of the native directed face and edge stencil. -/
theorem matter_axis_second_moment (j : Fin 3) :
    ∑ d : C19Neighbor, c19Weight d * (c19Coord j d : ℝ) ^ 2 = 12 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (LeanDirac.c19_second_moment_isotropic j j)
  have coord (d : C19Neighbor) : LeanDirac.c19Coord j d = c19Coord j d := by
    fin_cases j <;> fin_cases d <;> rfl
  have weight (d : C19Neighbor) : LeanDirac.c19Weight d = c19Weight d := by
    fin_cases d <;> rfl
  simp only [LeanDirac.c19SecondMoment, Int.cast_sum, Int.cast_mul,
    ← LeanDirac.c19_weight_is_integer_weight, mul_assoc, coord, weight] at h
  simpa [pow_two] using h

/-- Native squared carrier frequency of the radial reference mode. -/
def trialRate (k s : ℝ) : ℝ := 361 - 12 * k ^ 2 * s ^ 2

/-- Finite lattice sample of a radial trial profile. -/
def radialSample (sites : Finset CubicSite) (s k b : ℝ) : L2 :=
  ∑ i ∈ sites, lp.single 2 i
    ((1 + b * (s * latticeRadius i)) * Real.exp (-k * (s * latticeRadius i)) : ℝ)

theorem radial_sample_nonzero (sites : Finset CubicSite) (origin : 0 ∈ sites) (s k b : ℝ) :
    radialSample sites s k b ≠ 0 := by
  have zeroFn : (fun j : Fin 3 => ((0 : CubicSite) j : ℝ)) = 0 := by funext j; simp
  have radius : latticeRadius 0 = 0 := by unfold latticeRadius; rw [zeroFn]; simp
  have h : radialSample sites s k b 0 = 1 := by
    rw [radialSample, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem (0 : CubicSite)
      origin]
    · simp [radius]
    · intro i _ hi
      exact lp.single_apply_ne 2 i _ (Ne.symm hi)
  intro eq
  rw [eq] at h
  exact zero_ne_one h

/-- Two prepared layers of a finite radial trial in the core carrier frame. -/
def trialLaunch (sites : Finset CubicSite) (s k b : ℝ) : Packet × Packet :=
  let u := radialSample sites s k b
  let phase := conj (coreCarrier s) * V2.harmonicPhaseStep (1 / 19) (trialRate k s)
  ((u, 0), (phase • u, 0))

/-- Complex matter overlap with the source-core phase restored. -/
def nativeTrialOverlap {s : ℝ} (bg : PacketSource s) (u₀ u₁ : Packet)
    (trial : L2) (n : ℕ) : ℂ :=
  (coreCarrier s) ^ n * inner ℂ trial (livePacket bg u₀ u₁ n).1

/-- The measured complex overlap obeys the trial recurrence with a defect
given by the actual matter and regulator response of the live packet. -/
theorem native_trial_overlap_defect {s : ℝ} (bg : PacketSource s) (u₀ u₁ : Packet)
    (trial : L2) (rate : ℝ) (n : ℕ) :
    BindingReadout.projectedDefect (V2.harmonicPhaseStep (1 / 19) rate)
      (nativeTrialOverlap bg u₀ u₁ trial) n =
      -((1 / 19 : ℂ) ^ 2) * (coreCarrier s) ^ (n + 1)*
        (inner ℂ trial (packetResponse bg (n + 1) (livePacket bg u₀ u₁ (n + 1))).1 -
          ((rate - matterRate s 0 : ℝ) : ℂ) * inner ℂ trial (livePacket bg u₀ u₁ (n + 1)).1) := by
  let p := coreCarrier s
  have hunit : Complex.normSq p = 1 :=
    (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
  have hp : p * conj p = 1 := by
    rw [Complex.mul_conj, hunit, Complex.ofReal_one]
  let z := V2.harmonicPhaseStep (1 / 19) rate
  have trace : z + conj z = 2 - (1 / 19 : ℂ) ^ 2 * (rate : ℂ) := by
    rw [show (1 / 19 : ℂ) ^ 2 = ((1 / 361 : ℝ) : ℂ) by norm_num]
    apply Complex.ext
    · simp [z, V2.harmonicPhaseStep]
      ring
    · simp [z, V2.harmonicPhaseStep]
  have realScale (a : ℝ) (x : L2) : inner ℂ trial (a • x) = (a : ℂ) * inner ℂ trial x := by
    change inner ℂ trial ((a : ℂ) • x) = _
    exact inner_smul_right _ _ _
  unfold BindingReadout.projectedDefect nativeTrialOverlap
  rw [live_packet_next bg u₀ u₁ n]
  change p ^ (n + 2) * inner ℂ trial (nextRotatingPacket bg (n + 1)
    (livePacket bg u₀ u₁ n) (livePacket bg u₀ u₁ (n + 1))).1 -
    (z + conj z) * (p ^ (n + 1) * inner ℂ trial (livePacket bg u₀ u₁ (n + 1)).1) +
      p ^ n * inner ℂ trial (livePacket bg u₀ u₁ n).1 = _
  simp only [nextRotatingPacket, inner_smul_right, inner_sub_right, inner_add_right, realScale,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_pow]
  rw [trace]
  change p ^ (n + 2) * (conj p * _) - _ + _ = _
  simp only [pow_succ, Complex.ofReal_sub]
  linear_combination (p ^ n*
    (p * (2 * inner ℂ trial (livePacket bg u₀ u₁ (n + 1)).1 -
      (1 / 19 : ℂ) ^ 2 * (inner ℂ trial (packetResponse bg (n + 1) (livePacket bg u₀ u₁ (n +
        1))).1 +
        (matterRate s 0 : ℂ) * inner ℂ trial (livePacket bg u₀ u₁ (n + 1)).1)) -
      (p * conj p + 1) * inner ℂ trial (livePacket bg u₀ u₁ n).1)) * hp

/-- Both radial reference shapes can be launched and evolved on the
same source with common whole-lattice stability constants. The
reference phase prepares the adjacent sample and is not a measured
carrier of the live history. -/
theorem two_trial_launches_binding_stability :
    ∃ k₀ k₁ b : ℝ, Radial.Admissible 12 (38 / (4 * Real.pi)) k₀ 0 ∧
      Radial.Admissible 12 (38 / (4 * Real.pi)) k₁ b ∧ k₁ < k₀ ∧
      ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∃ bg : PacketSource s,
        ∀ (sites : Finset CubicSite), (0 : CubicSite) ∈ sites → ∀ (N : ℕ) (T : ℝ),
          (N : ℝ) * s ^ 2 ≤ T →
          ∀ j : Fin 2, let init := trialLaunch sites s (![k₀, k₁] j) (![0, b] j)
            init.1.1 ≠ 0 ∧ Real.sqrt (packetEnergy bg N (livePacket bg init.1 init.2 N)
              (livePacket bg init.1 init.2 (N + 1))) ≤
              Real.sqrt (packetEnergy bg 0 init.1 init.2) * Real.exp (K * T * s) := by
  obtain ⟨k₀, k₁, b, h₀, h₁, order, _, _, _⟩ := Radial.two_bound_reference_modes 12 (38 / (4 *
    Real.pi))
    (by norm_num) (by positivity)
  obtain ⟨ε, hε, K, hK, stable⟩ := stability_of_launches_on_same_source
  refine ⟨k₀, k₁, b, h₀, h₁, order, ε, hε, K, hK, fun s hs => ?_⟩
  obtain ⟨bg, go⟩ := stable s hs
  exact ⟨bg, fun sites origin N T window j => ⟨radial_sample_nonzero sites origin s _ _,
    go _ _ N T window⟩⟩

theorem trial_carrier_limit (k : ℝ) (hk : 0 < k) (s : ℕ → ℝ)
    (mesh : Tendsto s atTop (𝓝 0)) (positive : ∀ n, 0 < s n) :
    Tendsto (fun n => (BindingReadout.angle 361 - BindingReadout.angle (trialRate k (s n))) / (s
      n) ^ 2)
      atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k ^ 2))) := by
  apply BindingReadout.angle_limit_on_binding_scale _ _ _ mesh positive
  · exact Eventually.of_forall fun n => by
      unfold trialRate
      have h : 0 < 12 * k ^ 2 * s n ^ 2 := mul_pos (mul_pos (by norm_num) (pow_pos hk _))
        (pow_pos (positive n) _)
      linarith
  · apply tendsto_const_nhds.congr
    intro n
    unfold trialRate
    field_simp [(positive n).ne']
    ring

end
end Rydberg.Quiet
