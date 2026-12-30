/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Wick.PsiMomentum
public import LeanPool.QEDMagneticMoment.Frozen.Wick.PhotonMomentum
public import LeanPool.QEDMagneticMoment.Frozen.Wick.VertexFactor
public import LeanPool.QEDMagneticMoment.Frozen.OneLoop.ElectronPropagator
public import LeanPool.QEDMagneticMoment.Frozen.OneLoop.PhotonPropagator
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Perm

/-! # `contractionAmplitude` in Wick contractions -/

@[expose] public section

open Complex

namespace QED.Wick

open scoped Classical in
/-- (V₂₀) The amplitude of a contraction at loop momentum `ℓ`, for outgoing spinor index `αe`,
incoming spinor index `βe` and photon index `μ`: the sum over the spinor and Lorentz indices of
all vertex fields of the product of the vertex factors (V₁₉), a factor `(1/i) S_tilde(k)` for each
internal fermion line (the propagator `⟨Ψ Ψ_bar⟩`, (58.19)) and `(1/i) Δ_tilde(k)` for each internal
photon
line (decision D-5), with the line momenta of the routing (V₁₆). The external propagators are
amputated: the `Ψ_bar` contracted with `Ψ(x)` carries the index `αe`, the `Ψ` contracted with
`Ψ_bar(y)` carries `βe`, and the photon field contracted with `A(z)` carries `μ` (rule 10). Only
`ε > 0` is source-facing. -/
noncomputable def contractionAmplitude (e δ₁ δ₂ δm δ₃ m mγ Λ ε : ℝ) {N : ℕ} {κ : Fin N → VertexKind}
    (C : Contraction κ) (p' p ℓ : Fin 4 → ℝ) (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun αe βe => ∑ α : FermionVertex κ → Fin 4, ∑ β : FermionVertex κ → Fin 4,
    ∑ lor : PhotonSlot κ → Fin 4,
      (if (∀ j, C.val.1 none = some j → α j = αe) ∧ (∀ t, C.val.1 (some t) = none → β t = βe) ∧
          (∀ a, C.val.2 none = some a → lor a = μ) then 1 else 0) *
        ((∏ t, vertexFactor e δ₁ δ₂ δm δ₃ m α β lor (psiMomentum C p' p ℓ)
            (photonMomentum C p' p ℓ) t) *
          (∏ f : FermionLine C, (1 / I) *
            QED.OneLoop.electronPropagator m ε (lineMomentum C p' p ℓ (.inl f)) (β f.val)
              (α ((C.val.1 (some f.val)).get (Option.ne_none_iff_isSome.mp f.property)))) *
          ∏ g : PhotonLine C, (1 / I) *
            QED.OneLoop.photonPropagator mγ Λ ε (lineMomentum C p' p ℓ (.inr g)) (lor g.val)
              (lor ((C.val.2 (some g.val)).get
                (Option.isSome_iff_exists.mpr (g.property.imp fun _ h => h.1)))))

end QED.Wick

end
