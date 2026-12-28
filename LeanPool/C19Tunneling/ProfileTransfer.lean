/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Barrier
public import LeanPool.C19Tunneling.Scattering

/-! # Apply the variable transfer to actual coefficients of an admitted profile -/

@[expose] public section
namespace Tunneling

noncomputable section

/-- The actual strip coefficients ordered for propagation from the outgoing side. -/
def profileRows (coefficient : ℤ → ℝ) (endPlane : ℤ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => coefficient (endPlane - n) :: profileRows coefficient endPlane n

/-- Local planar trace including the matter density of the supplied profile. -/
def profileCoefficient (freqSq : ℝ) (p : Profile) (radius : ℤ → ℝ) (i : ℤ) : ℝ :=
  spatialTrace (radius i) (freqSq - Complex.normSq (p i))

theorem profileRows_length (coefficient : ℤ → ℝ) (endPlane : ℤ) (n : ℕ) :
    (profileRows coefficient endPlane n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [profileRows, List.length_cons, ih]

/-- `amplitude` normalizes only the transmission readout. The native profile
is never rescaled as a new solution of the nonlinear equations. -/
theorem actual_profile_transfer {p a : Profile} {radius : ℤ → ℝ} {freqSq : ℝ}
    (profile : HarmonicProfile freqSq p a) (endPlane : ℤ) (width : ℕ)
    (axial : ∀ j, endPlane - (width : ℤ) < j → j ≤ endPlane →
      a j = (radius j : ℂ) ∧ radius j ≠ 0)
    {z amplitude : ℂ} (out : weighted p a (endPlane + 1) = amplitude * z)
    (out' : weighted p a endPlane = amplitude) :
    let q := throughRows z (profileRows (profileCoefficient freqSq p radius) endPlane width)
    (weighted p a (endPlane - (width : ℤ) + 1), weighted p a (endPlane - (width : ℤ))) =
      (amplitude * q.1, amplitude * q.2) := by
  induction width with
  | zero => simpa [profileRows, throughRows] using And.intro out out'
  | succ n ih =>
      have previous := ih (fun j hl hu => axial j (by omega) hu)
      have hi := axial (endPlane - n) (by omega) (by omega)
      have row := nonlinear_row hi.2 hi.1 (profile (endPlane - n)).1
      let q := throughRows z (profileRows (profileCoefficient freqSq p radius) endPlane n)
      change (weighted p a (endPlane - (n : ℤ) + 1), weighted p a (endPlane - (n : ℤ))) =
        (amplitude * q.1, amplitude * q.2) at previous
      have h₁ := congrArg Prod.fst previous
      have h₂ := congrArg Prod.snd previous
      dsimp only at h₁ h₂
      rw [h₁, h₂] at row
      change (weighted p a (endPlane - ((n + 1 : ℕ) : ℤ) + 1),
        weighted p a (endPlane - ((n + 1 : ℕ) : ℤ))) =
        (amplitude * q.2,
          amplitude * ((profileCoefficient freqSq p radius (endPlane - n) : ℂ) * q.2 - q.1))
      rw [show endPlane - ((n + 1 : ℕ) : ℤ) + 1 = endPlane - (n : ℤ) by omega, h₂,
        show endPlane - ((n + 1 : ℕ) : ℤ) = endPlane - (n : ℤ) - 1 by omega]
      apply Prod.ext
      · rfl
      · change weighted p a (endPlane - (n : ℤ) - 1) = _
        unfold profileCoefficient
        linear_combination row

end

end Tunneling
