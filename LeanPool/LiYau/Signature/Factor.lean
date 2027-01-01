/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Const

/-! # Smooth factors in the radius variable -/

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

/-- Smooth divisibility by the specified power of the scale coordinate. -/
def Factor (m : ℕ) (G : (P) → E → F) :=
  ∃ H : (P) → E → F, ContDiff ℝ ∞ H.uncurry ∧ ∀ p x, G p x = p.2^m • H p x

omit [FiniteDimensional ℝ E] in
theorem factor_one (g : ContDiff ℝ ∞ G.uncurry) (z : ∀ y x, G (y, 0) x = 0) :
    Factor 1 G := by
  let f (z : F × E) (t : ℝ) := G (z.1,t) z.2
  have a : ContDiff ℝ ∞ f.uncurry :=
    g.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst))
  obtain ⟨r,b,k⟩ := Varying.division (n:=1) a (by
    intro w i hi
    have q : i = 0 := by omega
    simp [q,f,z])
  exact ⟨fun p x => r (p.1,x) p.2,b.comp
    (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)),fun p x => k (p.1,x) p.2⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem cancel_radius (a : ContDiff ℝ ∞ G.uncurry) (b : ContDiff ℝ ∞ H.uncurry)
    (j : ∀ p x, p.2 ^ m • G p x = p.2 ^ m • H p x) (p : P) (x : E) :
    G p x = H p x := by
  let L (s : ℝ) := ((p.1,s),x)
  have c : Continuous L := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have h : ∀ᶠ s in 𝓝[≠] p.2, G (p.1,s) x = H (p.1,s) x := by
    have v : ∀ᶠ s in 𝓝[≠] p.2, s ≠ 0 := by
      by_cases e : p.2 = 0
      · rw [e]; exact self_mem_nhdsWithin
      exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e)
    filter_upwards [v] with s l
    exact (smul_right_injective F (pow_ne_zero m l)) (j (p.1,s) x)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((a.continuous.comp c).continuousAt.continuousWithinAt (s:={p.2}ᶜ))
    ((b.continuous.comp c).continuousAt.continuousWithinAt (s:={p.2}ᶜ)) h

end
end LiYau.Signature
