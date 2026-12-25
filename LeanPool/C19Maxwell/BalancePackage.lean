/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Maxwell.Radiation
public import LeanPool.C19Maxwell.Transport

/-! ### Reusable energy--momentum--polarization package

This theorem packages existing native results for one prepared transverse
carrier.  It introduces no Maxwell state and assumes no superposition.
-/

@[expose] public section
namespace LeanEinstein.Wave

noncomputable section

theorem prepared_balance_polarization {d : V} (f : Frame d)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) (ha : 0 < a)
    (bound : a ^ 2 + b ^ 2 ≤ 361) :
    let m := polarized f r a b bound
    Radiation m ∧
      (∀ θ, 0 ≤ energy m θ ∧
        energy m θ ^ 2 = 12 * inner3 (momentum m θ) (momentum m θ)) ∧
      (∀ θ, poynting m θ = scale (Real.sqrt 12 * energy m θ) d) ∧
      (∀ θ i, inner3 d (stressFlux m i θ) = energy m θ * d i) ∧
      (∀ θ,
        inner3 f.x (electric m θ) * inner3 f.y (electric m (θ + Real.pi / 2)) -
          inner3 f.y (electric m θ) * inner3 f.x (electric m (θ + Real.pi / 2)) =
            freq (scale r d) ^ 2 * a * b) := by
  dsimp
  let m := polarized f r a b bound
  have hrad : Radiation m := (polarized_radiation f hr a b ha bound).1
  refine ⟨hrad, ?_, ?_, ?_, ?_⟩
  · intro θ
    exact ⟨nonnegative_energy m θ, energy_momentum m θ⟩
  · intro θ
    exact (directed_transport f.unitD hr m θ).1
  · intro θ i
    exact (directed_transport f.unitD hr m θ).2.2 i
  · intro θ
    exact handedness f r a b bound θ

end
end LeanEinstein.Wave

