/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Raise

/-! # Closure of smooth remainders under the chain rule -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → Axis ι N → ℝ}

variable {f : F → F} {y : F}

variable (h : ScaledMap U fields φ 1) (e : φ 0 = 0)
local notation "P" => F × ℝ

variable {G H : F × ℝ → E → F} {m : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Factor.zero (c : ContDiff ℝ ∞ G.uncurry) : Factor 0 G :=
  ⟨G,c,by simp⟩

theorem Factor.sub (a : Factor m G) (b : Factor m H) : Factor m (fun p x => G p x - H p x) := by
  obtain ⟨g,c,l⟩ := a
  obtain ⟨h,d,r⟩ := b
  exact ⟨fun p x => g p x - h p x,c.sub d,fun p x => by dsimp only; rw [l,r,smul_sub]⟩

theorem Factor.add (a : Factor m G) (b : Factor m H) : Factor m (fun p x => G p x + H p x) := by
  obtain ⟨g,c,l⟩ := a
  obtain ⟨h,d,r⟩ := b
  exact ⟨fun p x => g p x + h p x,c.add d,fun p x => by dsimp only; rw [l,r,smul_add]⟩

theorem Factor.radius (a : Factor m G) : Factor (m+1) (fun p x => p.2 • G p x) := by
  obtain ⟨g,c,l⟩ := a
  exact ⟨g,c,fun p x => by dsimp only; rw [l,smul_smul,pow_succ']⟩

theorem Factor.apply {L : (F × ℝ) → E → F →L[ℝ] F} (a : Factor m G)
    (b : ContDiff ℝ ∞ L.uncurry) : Factor m (fun p x => L p x (G p x)) := by
  obtain ⟨g,c,l⟩ := a
  exact ⟨fun p x => L p x (g p x),b.clm_apply c,fun p x => by dsimp only; rw [l,map_smul]⟩

theorem Factor.lower {n : ℕ} (a : Factor n G) (l : m ≤ n) : Factor m G := by
  obtain ⟨g,c,e⟩ := a
  refine ⟨fun p x => p.2^(n-m) • g p x,((contDiff_snd.comp contDiff_fst).pow _).smul c,?_⟩
  intro p x
  dsimp only
  rw [e,smul_smul,← pow_add,Nat.add_sub_of_le l]

end
end LiYau.Signature
