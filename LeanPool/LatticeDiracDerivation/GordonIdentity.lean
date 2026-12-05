/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Helicity

/-!
# forward on-shell Gordon relation

This is the forward, equal-momentum current relation for the normalized free
state.  It is not a non-forward electromagnetic vertex and does not prove
`g = 2`.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

theorem free_spinor_forward_gordon_time
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (q : UniformCell2) :
    mass * cubicalCell4Density
        (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
      energy * freeSpinorScalarBilinear
        (normalizedPositiveFrequencyEmbedding mass energy px py pz q) := by
  rw [normalized_positive_frequency_density mass energy px py pz
    hpositive hshell q]
  rw [free_spinor_normalized_scalar_bilinear mass energy px py pz
    hpositive hshell q]
  ring

theorem free_spinor_forward_gordon_space
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (q : UniformCell2) (axis : Fin 3) :
    mass * cubicalDiracCurrent axis
        (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
      c19ContinuumSpeed *
        (fun axis : Fin 3 =>
          if axis = 0 then px else if axis = 1 then py else pz) axis *
        freeSpinorScalarBilinear
          (normalizedPositiveFrequencyEmbedding mass energy px py pz q) := by
  rw [normalized_positive_frequency_current mass energy px py pz
    hpositive hshell q axis]
  rw [free_spinor_normalized_scalar_bilinear mass energy px py pz
    hpositive hshell q]
  ring

structure FreeSpinorForwardGordonCertificate : Prop where
  time : ∀ mass energy px py pz,
    0 < energy + mass →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 → ∀ q,
      mass * cubicalCell4Density
          (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
        energy * freeSpinorScalarBilinear
          (normalizedPositiveFrequencyEmbedding mass energy px py pz q)
  space : ∀ mass energy px py pz,
    0 < energy + mass →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 → ∀ q axis,
      mass * cubicalDiracCurrent axis
          (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
        c19ContinuumSpeed *
          (fun axis : Fin 3 =>
            if axis = 0 then px else if axis = 1 then py else pz) axis *
          freeSpinorScalarBilinear
            (normalizedPositiveFrequencyEmbedding mass energy px py pz q)

theorem free_spinor_forward_gordon : FreeSpinorForwardGordonCertificate where
  time := free_spinor_forward_gordon_time
  space := free_spinor_forward_gordon_space

end
end LeanDirac
