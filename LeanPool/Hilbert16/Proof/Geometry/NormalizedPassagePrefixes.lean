/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Analysis.FiniteC1Composition
public import LeanPool.Hilbert16.Analysis.ScaledComposition

/-! # C¹ limits and admissibility of the actual normalized passage prefixes

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280.
DAG node: `G11_NormalizedPassagePrefixes`.
-/

@[expose] public section

namespace Hilbert16.HostCyclicPassage
open Set Filter HostSourceFamily
open scoped Topology

/-- Segment C¹ limits with strict exact-prefix margins yield C¹ limits of the actual
normalized prefixes and an admissible physical circuit on one fixed open neighborhood.

Source: §2.4, lines 269–280. Replace cyclic corner indices below S by their natural
indices and apply `finite_c1_composition` to the normalized actual passages. Induction
identifies `prefixValue` with the physical range fold; `scaled_composition` then
identifies its normalization with the normalized fold, since all boundary scales are
nonzero and the first scale equals sigma. These are equal as functions on the whole
line for every sufficiently small sigma, so their ordinary derivatives agree as well.
Transfer uniform convergence and open-neighborhood regularity by this equality.
Intersect the finite-composition threshold with the scale and physical-domain
thresholds. Every normalized intermediate value lies in its compact tube. Multiplying
it by its input scale recovers the actual prefix input, so the physical-domain
hypothesis proves `IsAdmissible`. No equality of the initial and final tubes, no
regularity in sigma and no first-return assertion are used. -/
theorem normalizedPassagePrefixes {s : ℕ} {d : Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    (R : TransitionMaps D N) (p : ℝ → Parameters s) (scale : ℝ → ℕ → ℝ)
    (a b : ℝ) (lower upper : ℕ → ℝ) (f : ℕ → ℝ → ℝ)
    (hscale : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      scale σ 0 = σ ∧ ∀ k ≤ ChebyshevGeometry.size s, scale σ k ≠ 0)
    (hregular : ∀ k < ChebyshevGeometry.size s, ∃ V : Set ℝ,
      IsOpen V ∧ Icc (lower k) (upper k) ⊆ V ∧ ContDiffOn ℝ 1 (f k) V)
    (hparam : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ k : Edge s, ∃ V : Set ℝ,
      IsOpen V ∧ Icc (lower k.val) (upper k.val) ⊆ V ∧
        ContDiffOn ℝ 1 (fun x ↦ R.passage k (p σ) (scale σ k.val * x) /
          scale σ (k.val + 1)) V)
    (hvalue : ∀ k : Edge s,
      TendstoUniformlyOn (fun σ x ↦ R.passage k (p σ) (scale σ k.val * x) /
        scale σ (k.val + 1)) (f k.val) (𝓝[>] (0 : ℝ)) (Icc (lower k.val) (upper k.val)))
    (hderivative : ∀ k : Edge s,
      TendstoUniformlyOn (fun σ ↦ deriv (fun x ↦
        R.passage k (p σ) (scale σ k.val * x) / scale σ (k.val + 1)))
        (deriv (f k.val)) (𝓝[>] (0 : ℝ)) (Icc (lower k.val) (upper k.val)))
    (hphysical : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ k : Edge s,
      ∀ x ∈ Icc (lower k.val) (upper k.val), (p σ, scale σ k.val * x) ∈ R.domain k)
    (hmargin : ∀ k ≤ ChebyshevGeometry.size s,
      MapsTo (fun x ↦ (List.range k).foldl (fun y j ↦ f j y) x)
        (Icc a b) (interior (Icc (lower k) (upper k)))) :
    let Q := fun σ k x ↦ prefixValue R (p σ) (σ * x) k / scale σ k
    let F := fun k x ↦ (List.range k).foldl (fun y j ↦ f j y) x
    (∀ k ≤ ChebyshevGeometry.size s,
      TendstoUniformlyOn (fun σ ↦ Q σ k) (F k) (𝓝[>] (0 : ℝ)) (Icc a b) ∧
      TendstoUniformlyOn (fun σ ↦ deriv (Q σ k)) (deriv (F k))
        (𝓝[>] (0 : ℝ)) (Icc a b)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧
      ∀ σ ∈ Ioo 0 ε,
        (∀ k ≤ ChebyshevGeometry.size s, ContDiffOn ℝ 1 (Q σ k) U ∧
          MapsTo (Q σ k) U (interior (Icc (lower k) (upper k)))) ∧
        ∀ x ∈ U, IsAdmissible R (p σ) (σ * x) := by
  let G := fun σ j x ↦ R.passage (cornerIndex s j) (p σ) (scale σ j * x) /
    scale σ (j + 1)
  let P := fun σ k x ↦ (List.range k).foldl (fun y j ↦ G σ j y) x
  let Q := fun σ k x ↦ prefixValue R (p σ) (σ * x) k / scale σ k
  have hindex (j : ℕ) (hj : j < ChebyshevGeometry.size s) :
      cornerIndex s j = ⟨j, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
  have hparam' : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ j < ChebyshevGeometry.size s,
      ∃ V : Set ℝ, IsOpen V ∧ Icc (lower j) (upper j) ⊆ V ∧
        ContDiffOn ℝ 1 (G σ j) V := by
    filter_upwards [hparam] with σ hσ j hj
    simpa only [G, hindex j hj] using hσ ⟨j, hj⟩
  have hvalue' (j : ℕ) (hj : j < ChebyshevGeometry.size s) :
      TendstoUniformlyOn (fun σ ↦ G σ j) (f j) (𝓝[>] (0 : ℝ))
        (Icc (lower j) (upper j)) := by
    simpa only [G, hindex j hj] using hvalue ⟨j, hj⟩
  have hderivative' (j : ℕ) (hj : j < ChebyshevGeometry.size s) :
      TendstoUniformlyOn (fun σ ↦ deriv (G σ j)) (deriv (f j))
        (𝓝[>] (0 : ℝ)) (Icc (lower j) (upper j)) := by
    simpa only [G, hindex j hj] using hderivative ⟨j, hj⟩
  obtain ⟨hlimits, ε₀, hε₀, U, hU, hIU, hprefix, _⟩ :=
    finite_c1_composition (ChebyshevGeometry.size s) a b lower upper f G
      hregular hparam' hvalue' hderivative' hmargin
  have hfold (σ x : ℝ) (k : ℕ) : prefixValue R (p σ) x k =
      (List.range k).foldl (fun y j ↦ R.passage (cornerIndex s j) (p σ) y) x := by
    induction k with
    | zero => rfl
    | succ k ih => simp [prefixValue, List.range_succ, List.foldl_append, ih]
  have heq : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ∀ k ≤ ChebyshevGeometry.size s, Q σ k = P σ k := by
    filter_upwards [hscale] with σ hσ k hk
    funext x
    dsimp [Q, P, G]
    rw [scaled_composition _ _ k (fun j hj ↦ hσ.2 j (hj.trans hk)) x, hσ.1, hfold]
  refine ⟨?_, ?_⟩
  · intro k hk
    exact ⟨(hlimits k hk).1.congr
        (heq.mono fun σ h x _ ↦ congrFun (h k hk).symm x),
      (hlimits k hk).2.congr
        (heq.mono fun σ h x _ ↦ congrFun (congrArg deriv (h k hk)).symm x)⟩
  · obtain ⟨ε₁, hε₁, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (heq.and (hscale.and hphysical))
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, U, hU, hIU, ?_⟩
    intro σ hσ
    have hσ₀ : σ ∈ Ioo 0 ε₀ := ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
    have hσ₁ : σ ∈ Ioo 0 ε₁ := ⟨hσ.1, hσ.2.trans_le (min_le_right _ _)⟩
    obtain ⟨he, hs, hdom⟩ := hsmall hσ₁
    have hQ (k) (hk : k ≤ ChebyshevGeometry.size s) :
        ContDiffOn ℝ 1 (Q σ k) U ∧
          MapsTo (Q σ k) U (interior (Icc (lower k) (upper k))) := by
      rw [he k hk]
      exact hprefix σ hσ₀ k hk
    refine ⟨hQ, ?_⟩
    intro x hx k
    have hinput := hdom k (Q σ k.val x)
      (interior_subset ((hQ k.val (Nat.le_of_lt k.isLt)).2 hx))
    simpa only [Q, mul_div_cancel₀ _ (hs.2 k.val (Nat.le_of_lt k.isLt))] using hinput

end Hilbert16.HostCyclicPassage
