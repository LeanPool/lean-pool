/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.NullRank

/-! # Interior estimates from a scaled projection with a vertical derivative -/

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

variable {β : Type*} (w : β → Word ι)
  (c : ∀ i, ContDiff ℝ ∞ (fun z : (F × ℝ) × (E × F) => ((Y z.1 i).val z.2 : E × F)))
  (e : ContDiff ℝ ∞ Φ.uncurry)

variable [Fintype β] [Fintype ι] {A : ι → F → ℝ}
include c e in
omit [Fintype β] in
theorem augmented [Finite β] (l : ∀ j, (w j).length ≤ n)
    (r : Submodule.span ℝ (range (fun j => coordinateWord V (w j) x)) = ⊤)
    (b : BracketRank U 0) (m : ∀ p, Φ p 0 = p.1)
    (g : ScaledMap (Y (x, 0)) U Prod.fst 1)
    (h : ∀ p, ScaledMap (Y p) V (Φ p) p.2)
    (d : ∀ p z v, fderiv ℝ (Φ p) z (0, v) = p.2 ^ n • v)
    (f : ∀ i, ContDiff ℝ ∞ (A i)) :
    InteriorAt V A x := by
  let _ := Fintype.ofFinite β
  let B : ι ⊕ β → F → ℝ := Sum.elim A (fun _ => 0)
  have q (i) : ContDiff ℝ ∞ (B i) := by
    rcases i with i|i
    · exact f i
    exact contDiff_const
  exact unpad (B:=B) (fun _ => rfl) (limit univ_mem (augment_smooth w c e V n)
    (augment_rank w c e r b (x,0) (m _) n g) q Φ e
    (fun z a _ => ⟨augment_map w c e l (z,a) (h _) (d _),m _⟩))
end
end LiYau.Varying
