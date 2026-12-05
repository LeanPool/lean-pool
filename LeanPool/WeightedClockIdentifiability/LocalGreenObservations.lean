/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalCellObservations
public import LeanPool.WeightedClockIdentifiability.StarGreenBlock

/-!
# Actual selected-cell observations identify a physical hidden Green block

One shared baseline and the selected cells' singleton/pair sensor readings
identify the Green entries covered by those cells. The graph remains global;
reference charts and explicit cell coverage are the only local algebraic
conditions. Universal-sensor support is derived from the given root star.
-/

@[expose] public section

namespace CXS6106n.LocalGreenObservations

open CellObservationUniqueness CellFactorization PhysicalCellObservations StarGreenBlock
open ObservationSeparation SparseDeterminants

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

omit [Fintype E] [DecidableEq E] in
/-- The actual root-star topology supplies universal sensor edge support. -/
theorem root_star_support (src dst : E → Fin (n + 1)) (star : RootStar src dst) :
    ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0) := by
  intro i
  exact ⟨star.edge i, Or.inl ⟨star.src_root i, star.dst_hidden i⟩⟩

/-- MAIN OBSERVATION-TO-GREEN-BLOCK BRIDGE.

For arbitrary real positive global directional rates and independent positive
dilutions, baseline and selected-cell two-amplitude raw sensor agreement give
agreement of the actual physical Green matrix on D. Reference local raw
nonflatness and exhaustive reference charts are explicit. The coverage
premise requires each ordered pair in D to occur together in a supplied cell;
no shared hidden anchor or concrete coverage claim is introduced.
-/
theorem positive_observations_green_agree {C : Type*}
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ) (θ θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hθ : 0 < θ) (hθ' : 0 < θ') (star : RootStar src dst)
    (cells : C → Fin 6 → E) (hc : ∀ c, Function.Injective (cells c))
    (vertices : C → Fin 4 → Fin (n + 1))
    (hsrc : ∀ c e, src (cells c e) = vertices c (cellTail e))
    (hdst : ∀ c e, dst (cells c e) = vertices c (cellHead e))
    (hbase : reading src dst f' r' θ' 0 = reading src dst f r θ 0)
    (hs : ∀ c i, ∀ d ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (singletonIncrement (cells c i) d) =
        reading src dst f r θ (singletonIncrement (cells c i) d))
    (hp : ∀ c i j, i ≠ j → ∀ d ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (pairIncrement (cells c i) (cells c j) d) =
        reading src dst f r θ (pairIncrement (cells c i) (cells c j) d))
    (hraw : ∀ c, NonflatTable (fun i j : Fin 6 => i ≠ j)
      (rawTable src dst f r θ (cells c)))
    (chartA : ∀ c, Chart ((physicalA src dst f r).submatrix (cells c) (cells c)))
    (chartB : ∀ c, Chart ((physicalB src dst f r).submatrix (cells c) (cells c)))
    (D : Finset (Fin n))
    (hcover : ∀ i ∈ D, ∀ j ∈ D, ∃ c x y,
      cells c x = star.edge i ∧ cells c y = star.edge j) :
    TargetLocality.AgreeOn
      (PhysicalAffinity.green (CXS61.PositiveResponse.returns
          (CXS61.PhysicalResponse.rateGenerator src dst f r))
        (CXS61.PositiveResponse.hiddenRates
          (CXS61.PhysicalResponse.rateGenerator src dst f r)))
      (PhysicalAffinity.green (CXS61.PositiveResponse.returns
          (CXS61.PhysicalResponse.rateGenerator src dst f' r'))
        (CXS61.PositiveResponse.hiddenRates
          (CXS61.PhysicalResponse.rateGenerator src dst f' r'))) D := by
  apply actual_cells_imply_green_agree src dst f r f' r' star cells D hcover
  intro c
  exact (positive_raw_cell_observations_unique src dst f r f' r' θ θ'
    hf hr hf' hr' hθ hθ' (root_star_support src dst star)
    (cells c) (hc c) (vertices c) (hsrc c) (hdst c)
    hbase (hs c) (hp c) (hraw c) (chartA c) (chartB c)).2.symm


end
end CXS6106n.LocalGreenObservations
