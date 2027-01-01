/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedRemainder

/-! # Finite inversion of the endpoint differential -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}
variable {β : Type*} [Fintype β] {w : β → Word ι}
local notation "P" => (β → ℝ)
local notation "J" => 𝓘(ℝ,β → ℝ)

namespace BasisWords
variable (b : BasisWords V w)
include b
variable (d : DegreeOne V (Homeomorph.refl (κ → ℝ)) (anisotropic σ))
include d


/-- The iterates that invert the linear term plus the higher-degree remainder. -/
def approx (b : BasisWords V w) (x v : P) : ℕ → P
  | 0 => 0
  | n+1 => v - b.rest x (b.approx x v n)

/-- The inverse obtained after iterating beyond the largest basis degree. -/
def inverse (b : BasisWords V w) (x v : P) :=
  b.approx x v (Finset.univ.sup (degrees w) + 1)

omit d [Fintype ι] in
theorem approx_smooth (v : P) (n : ℕ) :
    ContDiff ℝ ∞ (fun x => b.approx x v n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    exact contDiff_const.sub (b.rest_smooth.comp (f:=fun x => (x,b.approx x v n))
      (contDiff_id.prodMk ih))

omit d [Fintype ι] in
theorem inverse_smooth (v : P) : ContDiff ℝ ∞ (fun x => b.inverse x v) :=
  b.approx_smooth v _

omit [Fintype ι] in
theorem approx_stable (x v : P) (n : ℕ) (i : β) (l : degrees w i < n) :
    b.approx x v (n+1) i = b.approx x v n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [approx,Pi.sub_apply,b.rest_triangular d x i _ (b.approx x v n) (fun k g => ih k (by omega))]
    rfl

omit [Fintype ι] in
theorem right (x v : P) : b.change x (b.inverse x v) 1 = v := by
  have g : v - b.rest x (b.inverse x v) = b.inverse x v := by
    ext i
    exact b.approx_stable d x v _ i (Nat.lt_succ_of_le
      (Finset.le_sup (f:=degrees w) (Finset.mem_univ _)))
  unfold rest at g
  simpa [add_comm] using (sub_eq_iff_eq_add.mp g).symm

omit [Fintype ι] in
theorem unique (x h k : P) (e : b.change x h 1 = b.change x k 1) : h = k := by
  have r : h + b.rest x h = k + b.rest x k := by simp [rest,e]
  have u (n : ℕ) (i : β) (l : degrees w i < n) : h i = k i := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      have q := congrFun r i
      rw [Pi.add_apply,Pi.add_apply,b.rest_triangular d x i h k (fun j g => ih j (by omega))] at q
      exact add_right_cancel q
  exact funext fun i => u _ i (Nat.lt_succ_self _)

end BasisWords

end Graded

end
end LiYau.VectorForm
