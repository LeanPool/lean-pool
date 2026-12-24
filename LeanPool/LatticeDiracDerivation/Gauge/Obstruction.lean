/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeAction
public import LeanPool.LatticeDiracDerivation.Core.SubstrateAction

/-! # A two-site test of the actual substrate potential -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

/-- A single directed link with arbitrary positive weight. -/
def edge (w : ℝ) : Bond Bool := ⟨false, true, w⟩

/-- Constant chi along axis zero. Only the sign of psi at the target varies. -/
def sample (s : ℝ) : State Bool :=
  ⟨fun b => ![0, if b then (s : ℂ) else 1, 0], fun _ => ![19, 0, 0]⟩

theorem sign_cost (w : ℝ) :
    exteriorAreaBond 19 (sample (-1)) (edge w) -
      exteriorAreaBond 19 (sample 1) (edge w) = 2 * w := by
  norm_num [exteriorAreaBond, sample, edge, wedge, density, difference,
    Fin.sum_univ_succ, Complex.normSq_apply]
  ring

theorem same_sites (b : Bool) :
    substrateSitePotential 19 (sample (-1)) b = substrateSitePotential 19 (sample 1) b := by
  cases b <;> norm_num [substrateSitePotential, sample, density, Fin.sum_univ_succ,
    Complex.normSq_apply]

/-- Local sign reversal is a U(1) phase of pi. On-site and spring terms cannot cancel it. -/
theorem potential_gap (w : ℝ) :
    substratePotential 19 (sample (-1)) (fun _ : Unit => edge w) -
      substratePotential 19 (sample 1) (fun _ : Unit => edge w) = 2 * w := by
  have eq : (fun b => substrateSitePotential 19 (sample (-1)) b) =
      fun b => substrateSitePotential 19 (sample 1) b := funext same_sites
  have es : substrateChiSpringBond (sample (-1)) (edge w) =
      substrateChiSpringBond (sample 1) (edge w) := rfl
  unfold substratePotential
  rw [eq]
  simpa [es] using sign_cost w

end
end LeanGauge
