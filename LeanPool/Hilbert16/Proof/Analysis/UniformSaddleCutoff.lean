/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmallSmoothCutoff

/-!
# A uniform spectral gap and cutoff for a smooth saddle family

Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267; explicit
Lyapunov–Perron expansion, step 1 of G09A2_ParametricInvariantGraphs.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16

/-- Prepare the saddle family on one open parameter neighborhood. The spectral
lower bound is positive and the global remainder has Lipschitz constant `m/16`.

Proof: choose `m = min (mu p₀) (lam p₀) / 2`. Continuity makes both rates greater
than `m` on a neighborhood of `p₀`. The open product topology supplies a parameter
neighborhood and a state ball lying in `Ω`. Apply `smallSmoothCutoff` with `m/16`
on the intersection of these neighborhoods. Shrink the state radius to the minimum
of the product radius and the cutoff plateau radius. Restrict every cutoff estimate
from the compact parameter closure to its interior. The joint derivative bounds
are uniform on this entire parameter neighborhood, so in particular on its compact
subsets. This is the source's local saddle preparation, with the cutoff derivative
estimate supplied by G09A2A rather than omitted.
-/
theorem uniformSaddleCutoff
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (p₀ : Q) (hp₀ : p₀ ∈ U)
    (Ω : Set (Q × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (hzero_mem : ∀ p ∈ U, (p, (0 : ℝ × ℝ)) ∈ Ω)
    (mu lam : Q → ℝ) (hmu : ContDiffOn ℝ ∞ mu U) (hlam : ContDiffOn ℝ ∞ lam U)
    (hrates : ∀ p ∈ U, 0 < mu p ∧ 0 < lam p)
    (N : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hN : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ N z.1 z.2) Ω)
    (hNzero : ∀ p ∈ U, N p 0 = 0)
    (hNderiv : ∀ p ∈ U, fderiv ℝ (N p) 0 = 0) :
    ∃ (V : Set Q) (m r : ℝ) (R : Q → (ℝ × ℝ) → (ℝ × ℝ)),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ 0 < m ∧ 0 < r ∧
      (∀ p ∈ V, m ≤ mu p ∧ m ≤ lam p) ∧
      (∀ p ∈ V, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, (p, z) ∈ Ω) ∧
      ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (V ×ˢ univ) ∧
      (∀ p ∈ V, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, R p z = N p z) ∧
      (∀ p ∈ V, R p 0 = 0 ∧ fderiv ℝ (R p) 0 = 0) ∧
      (∀ p ∈ V, LipschitzWith (Real.toNNReal (m / 16)) (R p)) ∧
      (∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ V, ∀ w,
        ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M) := by
  let m := min (mu p₀) (lam p₀) / 2
  have hm : 0 < m := div_pos (lt_min (hrates p₀ hp₀).1 (hrates p₀ hp₀).2) (by norm_num)
  have hmmu : m < mu p₀ := by
    have := min_le_left (mu p₀) (lam p₀)
    dsimp [m] at *
    linarith
  have hmlam : m < lam p₀ := by
    have := min_le_right (mu p₀) (lam p₀)
    dsimp [m] at *
    linarith
  have hrate : {p | m < mu p ∧ m < lam p} ∈ 𝓝 p₀ := by
    exact Filter.inter_mem ((hmu.continuousOn.continuousAt (hU.mem_nhds hp₀)).preimage_mem_nhds
      (Ioi_mem_nhds hmmu))
      ((hlam.continuousOn.continuousAt (hU.mem_nhds hp₀)).preimage_mem_nhds
        (Ioi_mem_nhds hmlam))
  obtain ⟨A, hAsub, hA, hpA⟩ := mem_nhds_iff.mp hrate
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.mp hΩ (p₀, 0) (hzero_mem p₀ hp₀)
  let U' := U ∩ A ∩ Metric.ball p₀ δ
  have hU' : IsOpen U' := (hU.inter hA).inter Metric.isOpen_ball
  have hpU' : p₀ ∈ U' := ⟨⟨hp₀, hpA⟩, Metric.mem_ball_self hδ⟩
  have hU'U : U' ⊆ U := fun _ hp ↦ hp.1.1
  have htube : ∀ p ∈ U', ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, (p, z) ∈ Ω := by
    intro p hp z hz
    apply hδΩ
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hp.2 hz
  obtain ⟨V, W, rho, R, hV, hpV, _, hVW, _, hWU', hrho, hR,
    hagree, _, hjet, _, hlip, hbounds, _⟩ :=
    smallSmoothCutoff U' hU' p₀ hpU' Ω hΩ (fun p hp ↦ hzero_mem p (hU'U hp))
      N hN (fun p hp ↦ hNzero p (hU'U hp))
      (fun p hp ↦ hNderiv p (hU'U hp)) (m / 16) (by positivity)
  have hVU' : V ⊆ U' := subset_closure.trans (hVW.trans hWU')
  refine ⟨V, m, min δ rho, R, hV, hpV, hVU'.trans hU'U, hm,
    lt_min hδ hrho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨(hAsub (hVU' hp).1.2).1.le, (hAsub (hVU' hp).1.2).2.le⟩
  · intro p hp z hz
    exact htube p (hVU' hp) z (Metric.ball_subset_ball (min_le_left _ _) hz)
  · exact hR.mono (Set.prod_mono (subset_closure.trans hVW) Subset.rfl)
  · intro p hp z hz
    apply hagree p (subset_closure hp) z
    have hz' : ‖z‖ < min δ rho := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact (hz'.trans_le (min_le_right _ _)).le
  · exact fun p hp ↦ hjet p (subset_closure hp)
  · intro p hp
    have heq : Real.toNNReal (m / 16) = ⟨m / 16, by positivity⟩ := by
      exact Real.toNNReal_of_nonneg (by positivity)
    rw [heq]
    exact hlip p (subset_closure hp)
  · intro n
    obtain ⟨M, hM, hb⟩ := hbounds n
    exact ⟨M, hM, fun p hp w ↦ hb p (subset_closure hp) w⟩

end Hilbert16
