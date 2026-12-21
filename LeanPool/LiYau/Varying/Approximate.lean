/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Exact

/-! # Reduction at arbitrary bracket length to a finite order approximation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F

variable {ψ : F × ℝ → E → F} {R : F × ℝ → ι → E → F}
  (c : ContDiff ℝ ∞ ψ.uncurry)
  (d : ∀ i, ContDiff ℝ ∞ (fun z : (F × ℝ) × E => R z.1 i z.2))

variable (j : ∀ p i z, fderiv ℝ (ψ p) z (coordinateWord U (.leaf i) z) + p.2 ^ n • R p i z =
  p.2 • coordinateWord V (.leaf i) (ψ p z))

variable [Fintype ι] {A : ι → F → ℝ}

/- The projection on the model need only intertwine generators up to
a smooth multiple of the radius to the order needed to span at x. -/
include c d j in
theorem approximate {β : Type*} [Finite β] (w : β → Word ι)
    (l : ∀ i, (w i).length ≤ n)
    (r : Submodule.span ℝ (range (fun i => coordinateWord V (w i) x)) = ⊤)
    (b : BracketRank U 0) (m : ∀ p, ψ p 0 = p.1)
    (f : ∀ i, ContDiff ℝ ∞ (A i)) :
    InteriorAt V A x := by
  let _ := Fintype.ofFinite β
  let Y := higherFields c d V U n
  have g (i) : ContDiff ℝ ∞ (fun z : (P) × (D) => ((Y z.1 i).val z.2 : D)) :=
    higher_smooth c d V U n i
  refine augmented w g (corrected_smooth c n) l r b ?_ (higher_fst c d V U n _)
    (higher_map c d j) ?_ f
  · intro p
    simp [corrected,m]
  intro p z v
  rw [corrected_derivative c]
  simp

/-- A finite-order geometric approximation, with model dimension allowed
to depend on the target and the order. -/
def Approximation (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (n : ℕ) :=
  ∃ (k : ℕ) (U : ι → VectorForm.Field 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ))
    (ψ : (P) → (Fin k → ℝ) → F) (R : (P) → ι → (Fin k → ℝ) → F),
    BracketRank U 0 ∧ (∀ p, ψ p 0 = p.1) ∧ ContDiff ℝ ∞ ψ.uncurry ∧
    (∀ i, ContDiff ℝ ∞ (fun z : (P) × (Fin k → ℝ) => R z.1 i z.2)) ∧
    ∀ p i z, fderiv ℝ (ψ p) z (coordinateWord U (.leaf i) z) + p.2^n • R p i z =
      p.2 • coordinateWord V (.leaf i) (ψ p z)

theorem all_orders (a : BracketRank V x) (f : ∀ i, ContDiff ℝ ∞ (A i))
    (h : ∀ n : ℕ, Approximation V n) : InteriorAt V A x := by
  obtain ⟨w,u⟩ := a
  let N := Finset.univ.sup (fun i => (w i).length)
  obtain ⟨k,U,ψ,R,b,m,c,d,j⟩ := h N
  refine approximate c d j w (fun i => Finset.le_sup (f:=fun i => (w i).length)
    (Finset.mem_univ _)) ?_ b m f
  change LinearIndependent ℝ (fun i => coordinateWord V (w i) x) at u
  exact u.span_eq_top_of_card_eq_finrank' (by simp)

end
end LiYau.Varying
