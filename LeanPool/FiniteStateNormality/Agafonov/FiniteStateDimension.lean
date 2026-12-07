/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.RationalWeightedGambler
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-! ADSD Section IV: actual finite-state alpha-gales and their success exponents.
Finite-state witnesses retain the paper's rational-wager requirement. -/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- The source's alpha-s-gale, with initial capital one. -/
def galeValue (G : WeightedGambler α Q) (s : ℝ) (q : Q) (w : List (Fin b)) : ℝ :=
  α.wordMass w ^ (1 - s) * G.capital q w

theorem galeValue_nonneg (G : WeightedGambler α Q) (s : ℝ) (q : Q)
    (w : List (Fin b)) : 0 ≤ G.galeValue s q w :=
  mul_nonneg (Real.rpow_nonneg (α.wordMass_nonneg w) _) (G.capital_nonneg q w)

@[simp] theorem galeValue_nil (G : WeightedGambler α Q) (s : ℝ) (q : Q) :
    G.galeValue s q [] = 1 := by simp [galeValue, capital]

/-- The defining alpha-s-gale identity follows from the existing fair capital
identity; it is not an assumed property of the dimension model. -/
theorem galeValue_identity (G : WeightedGambler α Q) (hα : α.FullSupport)
    (s : ℝ) (q : Q) (w : List (Fin b)) :
    (∑ a, α.prob a ^ s * G.galeValue s q (w ++ [a])) = G.galeValue s q w := by
  have he (a : Fin b) : α.prob a ^ s * G.galeValue s q (w ++ [a]) =
      α.wordMass w ^ (1-s) * G.capital q w *
        (α.prob a * G.factor (G.run q w) a) := by
    simp only [galeValue, LetterDistribution.wordMass_append,
      LetterDistribution.wordMass_cons, LetterDistribution.wordMass_nil, mul_one,
      capital_append, capital, Real.mul_rpow (α.wordMass_nonneg w) (α.nonneg a)]
    calc
      _ = α.wordMass w ^ (1-s) * G.capital q w *
          (α.prob a ^ s * α.prob a ^ (1-s)) * G.factor (G.run q w) a := by ring
      _ = _ := by rw [← Real.rpow_add (hα a)]; simp; ring
  simp_rw [he, ← Finset.mul_sum, G.fair, mul_one]
  rfl

/-- Source limsup equal to infinity, expressed without totalizing an infinite real. -/
def GaleSucceeds (G : WeightedGambler α Q) (s : ℝ) (x : ℕ → Fin b) : Prop :=
  ∀ M : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M < G.galeValue s G.start (prefixList x n)

/-- Exact bridge to the source's extended-real limsup formulation. -/
theorem galeSucceeds_iff_limsup (G : WeightedGambler α Q) (s : ℝ) (x : ℕ → Fin b) :
    G.GaleSucceeds s x ↔
      limsup (fun n => ENNReal.ofReal (G.galeValue s G.start (prefixList x n))) atTop = ∞ := by
  rw [← top_le_iff, le_limsup_iff]
  constructor
  · intro h y hy
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hv⟩ := h y.toReal N
    refine ⟨n, hn, ?_⟩
    have ht : y ≠ ∞ := ne_of_lt hy
    rw [← ENNReal.ofReal_toReal ht]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hv
  · intro h M N
    have hf := h (ENNReal.ofReal (max M 0)) ENNReal.ofReal_lt_top
    obtain ⟨n, hn, hv⟩ := frequently_atTop.mp hf N
    refine ⟨n, hn, ?_⟩
    have hv' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right M 0)).mp hv
    exact (le_max_left M 0).trans_lt hv'

/-- Source liminf equal to infinity. -/
def GaleSucceedsStrongly (G : WeightedGambler α Q) (s : ℝ) (x : ℕ → Fin b) : Prop :=
  Tendsto (fun n : ℕ => G.galeValue s G.start (prefixList x n)) atTop atTop

/-- Exact strong-success bridge to the source's extended-real liminf. -/
theorem galeSucceedsStrongly_iff_liminf (G : WeightedGambler α Q) (s : ℝ) (x : ℕ → Fin b) :
    G.GaleSucceedsStrongly s x ↔
      liminf (fun n => ENNReal.ofReal (G.galeValue s G.start (prefixList x n))) atTop = ∞ := by
  change Tendsto _ atTop atTop ↔ _
  rw [← ENNReal.tendsto_ofReal_nhds_top]
  constructor
  · intro h
    exact h.liminf_eq
  · intro h
    exact tendsto_of_le_liminf_of_limsup_le h.ge le_top

theorem GaleSucceedsStrongly.succeeds {G : WeightedGambler α Q} {s : ℝ}
    {x : ℕ → Fin b} (h : G.GaleSucceedsStrongly s x) : G.GaleSucceeds s x := by
  intro M N
  have hm := h.eventually (eventually_gt_atTop M)
  obtain ⟨n, hn, hm⟩ := (eventually_ge_atTop N).and hm |>.exists
  exact ⟨n, hn, hm⟩

end WeightedGambler

/-- The set G^alpha(S) printed in Section IV. The type and the finite state
instance are existentially chosen once, before any prefix length. -/
def finiteStateSuccessExponents {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
    G.RationalWagers ∧ G.GaleSucceeds s x}

/-- Exponents at which a rational finite-state gambler succeeds strongly on the stream. -/
def finiteStateStrongSuccessExponents {b : ℕ} (α : LetterDistribution b)
    (x : ℕ → Fin b) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
    G.RationalWagers ∧ G.GaleSucceedsStrongly s x}

/-- Finite-state alpha-dimension is the infimum of genuine rational finite-state
success exponents. For the examples below this set is proved nonempty. -/
def finiteStateDimension {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) : ℝ :=
  sInf (finiteStateSuccessExponents α x)

/-- Infimum of the strong-success exponents for the given reference letter law. -/
def finiteStateStrongDimension {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) : ℝ :=
  sInf (finiteStateStrongSuccessExponents α x)

theorem finiteStateDimension_nonneg {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    0 ≤ finiteStateDimension α x :=
  Real.sInf_nonneg (fun _ hs => hs.1)

theorem finiteStateStrongDimension_nonneg {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    0 ≤ finiteStateStrongDimension α x :=
  Real.sInf_nonneg (fun _ hs => hs.1)

theorem finiteStateDimension_le_of_mem {b : ℕ} {α : LetterDistribution b} {x : ℕ → Fin b}
    {s : ℝ} (hs : s ∈ finiteStateSuccessExponents α x) : finiteStateDimension α x ≤ s :=
  csInf_le ⟨0, fun _ ht => ht.1⟩ hs

theorem finiteStateStrongDimension_le_of_mem {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} {s : ℝ} (hs : s ∈ finiteStateStrongSuccessExponents α x) :
    finiteStateStrongDimension α x ≤ s :=
  csInf_le ⟨0, fun _ ht => ht.1⟩ hs

end
end Agafonov
