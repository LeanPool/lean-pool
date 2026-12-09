/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarAssembly.Data

/-!
# Fixed-Sun assembly: the joint P-G data (Part 13)

Blueprint P, Part 13 (`bpP:p13:fixed-hamiltonian-form`, `bpP:p13:data`, `bpP:p13:chart`,
`bpP:p13:pg-hypotheses` and their steps).  The fixed-Sun constant coupling family is the existing
total `fFix` composed with the same `PlanarAssembly.totalChart`; `FixedAssembly.pg_hypotheses`
specializes the joint construction of the planar assembly to the fixed branch `p11cHatFix` of the
declarations `patch` / `PlanarBirkhoffResult`, which share the same Birkhoff map `T` and the
same jets (`2 σ`, `p11cBeta`) for both perturbations.  Nothing is imported from a P-G theorem.
-/

@[expose] public noncomputable section

open Set Metric Real MeasureTheory Function
open scoped BigOperators

namespace KAM.Planetary
open KAM KAM.Kepler

namespace FixedAssembly

/-- Fixed-Sun constant coupling family; the same total chart, a different perturbation. -/
def perturbation (G m0 : ℝ) (m : Fin 2 → ℝ) (T : Phase 4 → Phase 4) :
    ℝ → Phase 4 → ℝ := fun _ z => fFix G m (PlanarAssembly.totalChart G m0 m T z)

/-- bpP:p13:fixed-hamiltonian-form (a); exact existing product chart identity. -/
theorem fixed_hamiltonian_form {n : ℕ} {G m0 ε : ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (hκ : 0 < G * m0) {z : Phase (n + n)}
    (hz : z ∈ poincareProdDom n) :
    fixedHamiltonian G m0 m ε (poincareProd m (G * m0) z) =
      hProd (G * m0) m z + ε * fFix G m (poincareProd m (G * m0) z) :=
  fixedHamiltonian_poincareProd hm hκ hz

/-- Conditional difference identity; no restriction on either real coupling. -/
theorem perturbation_difference (G m0 : ℝ) (m : Fin 2 → ℝ) (T : Phase 4 → Phase 4)
    (μ : ℝ) (z : Phase 4) :
    PlanarAssembly.perturbation G m0 m T μ z - perturbation G m0 m T μ z =
      planeSq (∑ i : Fin 2, bodyVector (PlanarAssembly.totalChart G m0 m T z).2 i) /
        (2 * m0) := by
  unfold PlanarAssembly.perturbation perturbation fMov fFix
  ring

/-- The fixed counterpart of the fast-action-preserving chart identity. -/
theorem chart_of_preserves_fast {G m0 : ℝ} {m : Fin 2 → ℝ}
    (hm : ∀ i, 0 < m i) (hκ : 0 < G * m0) {T : Phase 4 → Phase 4}
    {z : Phase 4} (hz : T z ∈ poincareProdDom 2)
    (hI : fast (a := 2) (b := 2) (T z).2 = (fast (a := 2) (b := 2) z.2 : Fin 2 → ℝ)) (ε : ℝ) :
    fixedHamiltonian G m0 m ε (PlanarAssembly.totalChart G m0 m T z) =
      degenerateHamiltonian (a := 2) (b := 2) (PlanarAssembly.keplerH (G * m0) m)
        (perturbation G m0 m T) ε z := by
  have hpc := PlanarAssembly.product_chart (n := 2) (by norm_num) (G * m0) m hκ hm
  have h1 := fixed_hamiltonian_form (G := G) (m0 := m0) (ε := ε) hm hκ hz
  have h2 : hProd (G * m0) m (T z) =
      PlanarAssembly.keplerH (G * m0) m (fast (a := 2) (b := 2) z.2) := by
    rw [hpc.2.2.1 (T z), hI]
  unfold degenerateHamiltonian
  exact h1.trans (by rw [h2]; rfl)

/-- Joint output of the chart and P-G construction for the fixed-Sun perturbation. -/
theorem pg_hypotheses (G m0 : ℝ) (m a : Fin 2 → ℝ)
    (hG : 0 < G) (hm0 : 0 < m0) (hm : ∀ i, 0 < m i)
    (ha : ∀ i, 0 < a i) (hsep : a 0 < a 1) (η : ℝ) (hη : 0 < η) :
    PlanarAssembly.PGHypotheses G m0 m a η (fixedHamiltonian G m0 m) (fFix G m) :=
  PlanarAssembly.pg_hypotheses_of_chart G m0 m a hG hm0 hm ha hsep η hη _ _
    (Set.mem_insert _ _) (fun _ _ hw => fixed_hamiltonian_form hm (mul_pos hG hm0) hw)

end FixedAssembly
end KAM.Planetary
end
