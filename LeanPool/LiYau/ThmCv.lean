/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ThmCScale

/-!
# Theorem C, (i) ⇔ (v) (quasi Bakry–Émery estimate), with scale-free constants

(v): volume doubling up to `R₀` and `√Γ(P_sg) ≤ C P_s√Γ(g)` a.e. for `0 < s ≤ R₀²` and bounded
Borel `g ∈ 𝓕_loc(X)`.

* `i_to_v_unif`: (i) ⇒ (v) with `C = max(1, K_{B,0})^{⌈A⌉+1}` (`i_to_qBE`), independent of `R₀`;
* `v_to_i_unif`: (v) ⇒ (iii) with `C_w = C/√2` (`v_to_wBE`), then (iii) ⇒ (i);
* `theoremC_i_iff_v`: (i) ⇔ (v) at a fixed scale `R₀`;
* `theoremC_v_scale_invariant`: `LY(A, 0, δ)` ⇔ global doubling and the quasi Bakry–Émery
  estimate at all times.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : LinkKernel X)

/-- The quasi Bakry–Émery estimate `(qBE)` with constant `C` for `0 < s ≤ T`, for bounded Borel
`g ∈ 𝓕` (the paper states Theorem C(v) for all `f ∈ 𝓕`; for bounded `g` this is the class used in
the proof of (v) ⇒ (i), which only tests `g = P_{t-s}f`, `f` bounded with compact support). -/
def QBE (T C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ T → ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) →
    G.Fd g → ∀ᵐ x ∂G.μ,
      ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x)) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (G.p s x y)
        * ENNReal.ofReal (Real.sqrt (G.Γ g y)) ∂G.μ

/-- **Theorem C, (i) ⇒ (v)**, constants depending only on `A`, `δ`. -/
theorem i_to_v_unif {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧ ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.QBE (R0 ^ 2) C := by
  set θ := thetaA A with hθ
  obtain ⟨hθ0, hθ4, hθA⟩ := thetaA_spec hA
  obtain ⟨c, Cw, hc, -, h⟩ := G.i_to_iii_unif hA hδ
  set KK : ℝ≥0∞ := max 1 (TKernel.KB0 A δ θ) ^ (⌈A⌉₊ + 1) with hKK
  have hKKtop : KK ≠ ⊤ :=
    ENNReal.pow_ne_top (max_lt ENNReal.one_lt_top (TKernel.KB0_ne_top A δ θ).lt_top).ne
  have hKK1 : 1 ≤ KK := one_le_pow₀ (le_max_left _ _)
  have hKK0 : 0 < KK.toReal := ENNReal.toReal_pos (by
    intro h0; rw [h0] at hKK1; exact absurd hKK1 (by norm_num)) hKKtop
  refine ⟨c, KK.toReal, hc, hKK0, fun R0 hR0 hLY => ⟨(h R0 hR0 hLY).1, ?_⟩⟩
  intro s hs hsR g hgm ⟨M, hM⟩ hgF
  rw [ENNReal.ofReal_toReal hKKtop]
  exact G.toTKernel.i_to_qBE hA hδ hθ0 hθ4 hθA hR0 hLY hs hsR hgm (G.Fd_Floc g hgF) hM

/-- **Theorem C, (v) ⇒ (i)**, constants depending only on `c`, `C`. -/
theorem v_to_i_unif {c C : ℝ} (hc : 1 ≤ c) (hC : 0 < C) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
      G.QBE (R0 ^ 2) C → G.LY A (A / R0 ^ 2) δ := by
  obtain ⟨A, δ, hA, hδ, h⟩ := G.iii_to_i_unif hc (by positivity : 0 ≤ C / Real.sqrt 2)
  exact ⟨A, δ, hA, hδ, fun R0 hR0 hD hq => h R0 hR0 hD fun t ht htR g hgm M hM hgc =>
    G.toVKernel.v_to_wBE hC hq ht htR hgm hM hgc⟩

/-- **Theorem C, (i) ⇔ (v)** at the scale `R₀`. -/
theorem theoremC_i_iff_v {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.QBE (R0 ^ 2) C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_v_unif hA hδ
    exact ⟨c, C, hc, hC, h R0 hR0 hLY⟩
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.v_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, h R0 hR0 hD hq⟩

/-- **Theorem C, (i) ⇔ (v), scale-invariant form**: `LY(A, 0, δ)` iff global volume doubling
and the quasi Bakry–Émery estimate at all times. -/
theorem theoremC_v_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
      (∀ (x : X) (r : ℝ), 0 < r → G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      ∀ T : ℝ, 0 < T → G.QBE T C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_v_unif hA hδ
    have hLYR : ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ := fun R0 hR0 =>
      G.LY_mono hLY le_rfl (by positivity)
    refine ⟨c, C, hc, hC, fun x r hr => (h r hr (hLYR r hr)).1 x r hr le_rfl, fun T hT => ?_⟩
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    have := (h _ hs (hLYR _ hs)).2
    rwa [Real.sq_sqrt hT.le] at this
  · rintro ⟨c, C, hc, hC, hD, hq⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.v_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, G.LY_of_forall_scales' hA.le fun R0 hR0 =>
      h R0 hR0 (fun x r hr _ => hD x r hr) (hq _ (by positivity))⟩

end LinkKernel

end LiYau
