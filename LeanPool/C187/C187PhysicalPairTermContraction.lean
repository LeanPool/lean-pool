/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalPairTermIntegrable
public import LeanPool.C187.C187PhysicalPopulationCoordinates

/-! # Physical pair term contraction -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace C187.PassB

noncomputable section

variable {N M : ℕ} {ωx ωy t : ℝ}
local notation "X" => Configuration N M
local notation "P" => (Fin N → KatoPlane) × (Fin M → KatoPlane)
local notation "I" => Fin (N + M)

/-- One summand of the physical kernel applied to the all-pair forcing. -/
def physicalMehlerPairTerm (ωx ωy t : ℝ) (w : KatoPlane → ℝ)
    (x : X) (p q : I) (y : X) : ℝ :=
  configurationHarmonicMehler ωx ωy t x y *
    (w (labeledPositions y p - labeledPositions y q) * zeroCouplingWavefunction ωx ωy y)

/-- Exact transport of a physical pair integral into population coordinates. -/
theorem physicalMehlerPairTerm_in_populations
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (x : X) {p q : I} (hpq : p ≠ q) (v : P → ℝ)
    (hv : ∀ y : X, v (configurationPopulationEquiv N M y) =
      w (labeledPositions y p - labeledPositions y q)) :
    let a := (configurationPopulationEquiv N M x).1
    let b := (configurationPopulationEquiv N M x).2
    let F (r : P) := v r * (heatedPopulationSlater ωx ωy t a r.1 *
      heatedPopulationSlater ωx ωy t b r.2)
    Integrable F ∧ (∫ y, physicalMehlerPairTerm ωx ωy t w x p q y) = ∫ r, F r := by
  intro a b F
  let e := configurationPopulationEquiv N M
  have he : MeasurePreserving e := measurePreserving_configurationPopulationEquiv
  have hpoint (y : X) : F (e y) = physicalMehlerPairTerm ωx ωy t w x p q y := by
    change v (e y) * (_ * _) = _
    rw [hv, ← heatedSlater_population_product]
    unfold physicalMehlerPairTerm
    ring
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mp ?_, ?_⟩
  · simpa only [Function.comp_def, hpoint, physicalMehlerPairTerm] using
      integrable_physicalMehler_pairTerm hx hy ht hw hKato p q hpq x
  · simpa only [hpoint] using he.integral_comp' F

/-- A physical pair inside the first population is killed by the second seam. -/
theorem physicalMehlerPairTerm_first_zero
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hM : 1 ≤ M) (x : X) {u v : Fin N} (huv : u ≠ v) {p q : Fin M}
    (hpq : p ≠ q)
    (hwall : ((configurationPopulationEquiv N M x).2 p).1 =
      ((configurationPopulationEquiv N M x).2 q).1) :
    (∫ y, physicalMehlerPairTerm ωx ωy t w x (u.castAdd M) (v.castAdd M) y) = 0 := by
  let a := (configurationPopulationEquiv N M x).1
  let b := (configurationPopulationEquiv N M x).2
  have h := physicalMehlerPairTerm_in_populations hx hy ht hw hKato x
    (show u.castAdd M ≠ v.castAdd M from fun h => huv (Fin.ext (congrArg (fun i : I => i.val) h)))
    (fun y => w (y.1 u - y.1 v)) (fun y => by rw [configurationPopulationEquiv_apply])
  rw [h.2]
  let f (z : Fin N → KatoPlane) := w (z u - z v) * heatedPopulationSlater ωx ωy t a z
  have hcancel := integral_samePopulationInsertion_zero volume f hM hx hy ht b hpq hwall
  rw [← hcancel]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp [f, heatedPopulationSlater]; ring)

/-- A physical pair inside the second population is killed by the first seam. -/
theorem physicalMehlerPairTerm_second_zero
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hN : 1 ≤ N) (x : X) {u v : Fin M} (huv : u ≠ v) {p q : Fin N}
    (hpq : p ≠ q)
    (hwall : ((configurationPopulationEquiv N M x).1 p).1 =
      ((configurationPopulationEquiv N M x).1 q).1) :
    (∫ y, physicalMehlerPairTerm ωx ωy t w x (u.natAdd N) (v.natAdd N) y) = 0 := by
  let a := (configurationPopulationEquiv N M x).1
  let b := (configurationPopulationEquiv N M x).2
  have h := physicalMehlerPairTerm_in_populations hx hy ht hw hKato x
    (show u.natAdd N ≠ v.natAdd N from fun h => huv (Fin.ext (Nat.add_left_cancel (congrArg
        Fin.val h))))
    (fun y => w (y.2 u - y.2 v)) (fun y => by rw [configurationPopulationEquiv_apply])
  rw [h.2]
  let f (z : Fin M → KatoPlane) := w (z u - z v) * heatedPopulationSlater ωx ωy t b z
  have hcancel := integral_samePopulationInsertion_zero volume f hN hx hy ht a hpq hwall
  change (∫ r : P, w (r.2 u - r.2 v) *
    (heatedPopulationSlater ωx ωy t a r.1 * heatedPopulationSlater ωx ωy t b r.2)
      ∂((volume : Measure (Fin N → KatoPlane)).prod volume)) = 0
  rw [← integral_prod_swap (fun y : P => w (y.2 u - y.2 v) *
    (heatedPopulationSlater ωx ωy t a y.1 * heatedPopulationSlater ωx ωy t b y.2))]
  rw [← hcancel]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp [f, heatedPopulationSlater]; ring)

/-- A cross-population physical pair is the product of the two literal row marginals. -/
theorem physicalMehlerPairTerm_cross {n m : ℕ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (x : Configuration (n + 1) (m + 1)) (p : Fin (n + 1)) (q : Fin (m + 1)) :
    let a := (configurationPopulationEquiv (n + 1) (m + 1) x).1
    let b := (configurationPopulationEquiv (n + 1) (m + 1) x).2
    let F (r : KatoPlane × KatoPlane) := w (r.1 - r.2) *
      (populationMehlerMarginal ωx ωy t a p r.1 * populationMehlerMarginal ωx ωy t b q r.2)
    Integrable F ∧ (∫ y : Configuration (n + 1) (m + 1),
      physicalMehlerPairTerm ωx ωy t w x (p.castAdd (m + 1)) (q.natAdd (n + 1)) y) = ∫ r, F r := by
  intro a b F
  have hne : p.castAdd (m + 1) ≠ q.natAdd (n + 1) := by
    intro h
    have := congrArg Fin.val h
    have := p.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at *
    omega
  have h := physicalMehlerPairTerm_in_populations hx hy ht hw hKato x hne
    (fun r => w (r.1 p - r.2 q)) (fun y => by rw [configurationPopulationEquiv_apply])
  have hcross := integral_crossPopulationInsertion a b p q w h.1
  exact ⟨hcross.1, h.2.trans hcross.2⟩

end

end C187.PassB
