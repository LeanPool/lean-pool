/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PairInsertionFubini
public import LeanPool.C187.C187PopulationSeamMarginal

/-! # Cross population insertion -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace C187.PassB

noncomputable section

/-- The product of the literal population kernel and its input Slater wavefunction. -/
def heatedPopulationSlater {n : ℕ} (ωx ωy t : ℝ) (a q : Fin n → ℝ × ℝ) : ℝ :=
  (∏ i, planarOscillatorMehler ωx ωy t (a i) (q i)) * populationSlater ωx ωy q

/-- One cross-population insertion contracts with exactly the two one-body marginals. -/
theorem integral_crossPopulationInsertion {n m : ℕ} {ωx ωy t : ℝ}
    (a : Fin (n + 1) → ℝ × ℝ) (b : Fin (m + 1) → ℝ × ℝ)
    (p : Fin (n + 1)) (q : Fin (m + 1)) (w : ℝ × ℝ → ℝ)
    (h : Integrable (fun x : (Fin (n + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) =>
      w (x.1 p - x.2 q) * (heatedPopulationSlater ωx ωy t a x.1 *
        heatedPopulationSlater ωx ωy t b x.2))) :
    let G (z : (ℝ × ℝ) × (ℝ × ℝ)) := w (z.1 - z.2) *
      (populationMehlerMarginal ωx ωy t a p z.1 * populationMehlerMarginal ωx ωy t b q z.2)
    Integrable G ∧
    (∫ x : (Fin (n + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ),
      w (x.1 p - x.2 q) * (heatedPopulationSlater ωx ωy t a x.1 *
        heatedPopulationSlater ωx ωy t b x.2)) = ∫ z, G z := by
  intro G
  let ep := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) p
  let eq := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) q
  let e := ep.symm.prodCongr eq.symm
  have hp : MeasurePreserving ep := volume_preserving_piFinSuccAbove _ p
  have hq : MeasurePreserving eq := volume_preserving_piFinSuccAbove _ q
  have he : MeasurePreserving e := (hp.symm ep).prod (hq.symm eq)
  let W (x : (Fin (n + 1) → ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) :=
    w (x.1 p - x.2 q) * (heatedPopulationSlater ωx ωy t a x.1 *
      heatedPopulationSlater ωx ωy t b x.2)
  let f := heatedPopulationSlater ωx ωy t a ∘ ep.symm
  let g := heatedPopulationSlater ωx ωy t b ∘ eq.symm
  have hsplit (x : ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) × ((ℝ × ℝ) × (Fin m → ℝ × ℝ))) :
      W (e x) = w (x.1.1 - x.2.1) * (f x.1 * g x.2) := by
    change W (ep.symm x.1, eq.symm x.2) = _
    simp [W, ep, eq, f, g, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv]
  have hi : Integrable (fun x : ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) ×
      ((ℝ × ℝ) × (Fin m → ℝ × ℝ)) => w (x.1.1 - x.2.1) * (f x.1 * g x.2)) := by
    simpa only [Function.comp_def, hsplit] using he.integrable_comp_of_integrable (g := W) h
  have hm := integral_pairInsertion_marginals volume volume volume f g (fun r s => w (r - s)) hi
  refine ⟨hm.1, ?_⟩
  change (∫ x, W x) = _
  rw [← he.integral_comp' W]
  simp_rw [hsplit]
  exact hm.2

end

end C187.PassB
