/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBackflowDerivation at commit
295f968139b947175e52c32c5e420bd67a734324.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Wigner.NativeTick
public import LeanPool.LatticeDiracDerivation.Gauge.Noether

/-! # A two-mode packet on the exact centered C19 free branch -/

@[expose] public section

namespace Backflow

open C19SpeedLimit C19Core.CoarseGraining LeanDirac Complex
open scoped ComplexConjugate

noncomputable section

/-- Axial coordinates on the periodic specimen. -/
abbrev Axis := ZMod 8

/-- The physical periodic lattice. -/
abbrev Site := PeriodicCubicSite 8

/-- Embed a scalar coordinate as an axial site or Fourier label. -/
def axial (x : Axis) : Site := ![x, 0, 0]

/-- The lower forward momentum in the positive-temporal-phase convention. -/
def slow : Site := axial (-1)

/-- The higher forward momentum in the positive-temporal-phase convention. -/
def fast : Site := axial (-2)

/-- The two nonzero coefficients in the first transverse component. -/
def amplitudes (k : PacketMode 8) : ℂ :=
  (if k = (slow, 0) then 1 else 0) - (4 / 5 : ℂ) * (if k = (fast, 0) then 1 else 0)

theorem distinct_modes : slow ≠ fast := by
  intro h
  have he := congrFun h (0 : Fin 3)
  change (-1 : ZMod 8) = -2 at he
  exact (by decide : (-1 : ZMod 8) ≠ -2) he

theorem spectral_support (k : PacketMode 8) (hk : amplitudes k ≠ 0) :
    k = (slow, 0) ∨ k = (fast, 0) := by
  by_contra! h
  exact hk (by simp [amplitudes, h.1, h.2])

/-- Single-character native phase on an axial slice. -/
def character (k : Axis) (x : Axis) : ℂ := ZMod.stdAddChar (k * x)

theorem character_axial (k : Axis) (x : Site) :
    torusChar 8 (axial k) x = character k (x 0) := by
  change ZMod.stdAddChar (∑ i : Fin 3, axial k i * x i) = _
  simp [axial, character, Fin.sum_univ_three]

/-- The actual first transverse matter amplitude at one committed layer. -/
def line (h : ℝ) (n : ℕ) (x : Axis) : ℂ :=
  character (-1) x * C19Wigner.root 8 h slow ^ n -
    (4 / 5 : ℂ) * (character (-2) x * C19Wigner.root 8 h fast ^ n)

theorem line_packet (h : ℝ) (n : ℕ) (x : Site) :
    packet 8 h amplitudes n 0 x = line h n (x 0) := by
  classical
  unfold packet synthesis line amplitudes
  simp only [modeAt, packetRates, C19Wigner.root]
  have hterm (k : Site) : torusChar 8 k x *
      ((harmonicPhaseStep h (modalRate 8 k)) ^ n *
        ((if (k, (0 : Fin 2)) = (slow, 0) then 1 else 0) -
          (4 / 5 : ℂ) * (if (k, (0 : Fin 2)) = (fast, 0) then 1 else 0))) =
        (if k = slow then torusChar 8 k x * (harmonicPhaseStep h (modalRate 8 k)) ^ n else 0) -
          (4 / 5 : ℂ) *
            (if k = fast then
              torusChar 8 k x * (harmonicPhaseStep h (modalRate 8 k)) ^ n else 0) := by
    simp only [Prod.mk.injEq, and_true]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hone (k : Site) :
      (∑ q : Site, if q = k then torusChar 8 q x * harmonicPhaseStep h (modalRate 8 q) ^ n else 0) =
        torusChar 8 k x * harmonicPhaseStep h (modalRate 8 k) ^ n := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  rw [hone slow, hone fast]
  simp only [slow, fast, character_axial]

theorem second_component_zero (h : ℝ) (n : ℕ) (x : Site) :
    packet 8 h amplitudes n 1 x = 0 := by
  classical
  unfold packet synthesis modeAt amplitudes
  simp

/-- The explicit line is the free tangent of the reciprocal C19 update. -/
theorem full_action_derivative {h : ℝ} (hs : StableBand h) (n : ℕ) (x : Site) :
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry 8))
      (stateOfLayer (packetLine (packet 8 h amplitudes n) ε))
      (stateOfLayer (packetLine (packet 8 h amplitudes (n + 1)) ε))
    HasDerivAt (fun ε => (next ε).psi x 1) (line h (n + 2) (x 0)) 0 ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi x j) 0 0) := by
  obtain ⟨hm, hc⟩ := packet_native_step 8 h amplitudes n (stable_packet_modes 8 hs) x
  refine ⟨?_, hc⟩
  simpa [line_packet] using hm 0

end

end Backflow
