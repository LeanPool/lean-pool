/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.StrictCut
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Basic

/-! # Good costs and cost transfer -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

variable {L M : Type*} [RankLat L] [RankLat M]

/-- A lower semicontinuous submodular cost on a lattice vanishing at bottom and top. -/
structure GoodCost (h : L → ℝ≥0∞) : Prop where
  lsc : LowerSemicontinuous h
  submod (x y) : h (x ⊓ y) + h (x ⊔ y) ≤ h x + h y
  bot : h ⊥ = 0
  top : h ⊤ = 0

variable [OAI.NumberTheory.ShaFiniteness.FTh L] [OAI.NumberTheory.ShaFiniteness.FTh M]

/-- Pairs of specified flags, with matching score laws. -/
structure Pairing (L M : Type*) [RankLat L] [RankLat M] [OAI.NumberTheory.ShaFiniteness.FTh L]
    [OAI.NumberTheory.ShaFiniteness.FTh M] where
  /-- The relation pairing flags of `L` with flags of `M`. -/
  Rel : OAI.NumberTheory.ShaFiniteness.F L → OAI.NumberTheory.ShaFiniteness.F M → Prop
  bounded {f f'} : Rel f f' → Capped f ∧ Capped f'
  law {f f'} : Rel f f' → ∀ t, len (strictCut f t) = len (strictCut f' t)
  const (t : ℝ) : Rel (anchor t) (anchor t)
  rel_shift {f f'} (h : Rel f f') (t : ℝ) : Rel (shift f t) (shift f' t)
  rel_dil {f f' t} (h : Rel f f') (ht : 0 < t) : Rel (dil t f) (dil t f')
  rel_sup {f f' g g'} (h : Rel f f') (k : Rel g g') : Rel (f ⊔ g) (f' ⊔ g')

namespace Pairing
variable (p : Pairing L M)

/-- Corresponding specified cuts. -/
def Cuts (x : L) (x' : M) : Prop :=
  ∃ f f', p.Rel f f' ∧ strictCut f 0 = x ∧ strictCut f' 0 = x'

/-- The costs `h` and `h'` agree on every pair of cuts related by the pairing. -/
def TransfersCost (h : L → ℝ≥0∞) (h' : M → ℝ≥0∞) : Prop :=
  ∀ ⦃x x'⦄, p.Cuts x x' → h x = h' x'

/-- Transfer of local tests on reduced pair intersections, one sector at a time.
`δ t v u` is the intersection length after reduction to duration t. -/
structure TransfersLocal (h : L → ℝ≥0∞)
    (δ : ℝ → L → L → ℝ) (δ' : ℝ → M → M → ℝ) : Prop where
  /-- Transversality over a base cut, through all durations. -/
  transverse {b b' u u' v v'} :
    p.Cuts b b' → p.Cuts u u' → p.Cuts v v' → b ≤ u → b ≤ v → h b ≠ ⊤ → h v ≠ ⊤ →
    ((∀ t > 0, δ t v u = t * len b) ↔ (∀ t > 0, δ' t v' u' = t * len b'))
  /-- Local inclusion over a base cut, at durations indexed by flag threshold. -/
  include_levels {b b' v v' f f'} :
    p.Cuts b b' → p.Cuts v v' → p.Rel f f' → b ≤ v → h v ≠ ⊤ →
    ((∀ t > 0, δ t v (b ⊔ strictCut f t) = t * len (b ⊔ strictCut f t)) ↔
      (∀ t > 0, δ' t v' (b' ⊔ strictCut f' t) = t * len (b' ⊔ strictCut f' t)))

end Pairing
end OAI.NumberTheory.BSD.RADCOM.C04.Lift
