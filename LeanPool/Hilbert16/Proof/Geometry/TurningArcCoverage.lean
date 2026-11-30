/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TurningArcSections
public import LeanPool.Hilbert16.Proof.Geometry.RSignBands

/-! Pointwise exhaustion of the extreme B bands by the explicit turning windows.
Source: §2.1, lines 179–193; §2.3, lines 217–222.
DAG node: `G04B_TurningArcCoverage`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- Every B zero above the last switching row belongs to a top turning arc.
Proof: monotonicity of H gives q(x)<1/4. Exterior monotonicity of q then gives
-1<x<1, including when q(x)=0. Choose the first even partition point to the
left of x. Equality at an even partition point is impossible since q=1/4 there.
Source: §2.1, lines 179–193; §2.3, line 220. -/
theorem topTurningArc_cover (s : ℕ) (hs : 2 ≤ s) (p : ℝ × ℝ)
    (hB : B s p = 0) (hy : level s ⟨2 * s - 1, by omega⟩ < p.2) :
    ∃ i, p ∈ topTurningArc s hs i := by
  have hc := heightControl s hs
  have hlev := hc.2.2.2.2.2.2.1 ⟨2*s-1, by omega⟩
  have hm := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH := hm (by change (1/4 : ℝ) ≤ _; linarith [hlev.1])
    (by change (1/4 : ℝ) ≤ _; linarith [hlev.1]) hy
  simp only [H, R_at_level, mul_zero, add_zero] at hH
  have hq : q s p.1 < 1/4 := by
    change q s p.1 + H s p.2 - 1 = 0 at hB
    dsimp [H] at hB
    nlinarith [hlev.1]
  have hl := chebyshev_levels s (by omega)
  have heven : Function.Even (q s) := hl.1
  have hmono : StrictMonoOn (q s) (Ici 1) := hl.2.2.2.1
  have hqone : q s 1 = 1/4 := hl.2.2.2.2.1
  have hx : p.1 ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · by_contra! hn
      have h := hmono.monotoneOn (show (1:ℝ) ∈ Ici 1 from Set.self_mem_Ici)
        (show -p.1 ∈ Ici 1 by change 1 ≤ -p.1; linarith) (by linarith)
      rw [heven, hqone] at h
      linarith
    · by_contra! hn
      have h := hmono.monotoneOn (show (1:ℝ) ∈ Ici 1 from Set.self_mem_Ici) hn hn
      rw [hqone] at h
      linarith
  obtain ⟨ht0, htend, _, hval, _⟩ := chebyshev_branch_core s hs
  change turningPartition s 0 = 1 at ht0
  change turningPartition s (2*s) = -1 at htend
  have hex : ∃ k : ℕ, k ≤ s ∧ turningPartition s (2*k) < p.1 :=
    ⟨s, le_rfl, by simpa only [htend] using hx.1⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  change k ≤ s ∧ turningPartition s (2*k) < p.1 at hk
  have hkpos : 0 < k := by
    by_contra! hn
    have he : k = 0 := by omega
    simp only [he, mul_zero, ht0] at hk
    linarith [hx.2]
  have hprev : p.1 ≤ turningPartition s (2*(k-1)) := by
    have h := Nat.find_min hex (show k-1 < k by omega)
    change ¬ (k-1 ≤ s ∧ turningPartition s (2*(k-1)) < p.1) at h
    exact le_of_not_gt (fun hlt ↦ h ⟨by omega, hlt⟩)
  have hne : p.1 ≠ turningPartition s (2*(k-1)) := by
    intro he
    have hv := (hval (2*(k-1)) (by omega)).1 ⟨k-1, by omega⟩
    change q s (turningPartition s (2*(k-1))) = 1/4 at hv
    rw [he, hv] at hq
    exact (lt_irrefl _) hq
  refine ⟨⟨k-1, by omega⟩, ⟨?_, lt_of_le_of_ne hprev hne⟩, hB, hy⟩
  simpa only [show 2*(k-1)+2 = 2*k by omega] using hk.2

/-- Every lower-band B zero lies in an interior valley window or one of the two
exterior windows. Proof: H(y)<H(c₁)=c₁²<1 gives q(x)>0, excluding every odd
partition point. Outside the first and last odd points use an exterior window;
inside, the first odd partition point to the left identifies a valley window.
No bound |x|<1 is imposed on the exterior arcs. Source: §2.3, line 220. -/
theorem lowTurningArc_cover (s : ℕ) (hs : 2 ≤ s) (p : ℝ × ℝ)
    (hB : B s p = 0) (hy : bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) :
    (∃ i, p ∈ valleyTurningArc s hs i) ∨ ∃ i, p ∈ outerTurningArc s hs i := by
  have hc := heightControl s hs
  have hlev := hc.2.2.2.2.2.2.1 ⟨0, by omega⟩
  have hm := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH := hm hy.1.le (by change (1/4 : ℝ) ≤ _; linarith [hlev.1]) hy.2
  simp only [H, R_at_level, mul_zero, add_zero] at hH
  have hq : 0 < q s p.1 := by
    change q s p.1 + H s p.2 - 1 = 0 at hB
    dsimp [H] at hB
    nlinarith [hlev.1, hlev.2]
  have hval := (chebyshev_branch_core s hs).2.2.2.1
  have hne (k : ℕ) (hk : k < s) : p.1 ≠ turningPartition s (2*k+1) := by
    intro he
    have hv := (hval (2*k+1) (by omega)).2 ⟨k, rfl⟩
    change q s (turningPartition s (2*k+1)) = 0 at hv
    rw [he, hv] at hq
    exact (lt_irrefl _) hq
  by_cases hr : turningPartition s 1 < p.1
  · exact Or.inr ⟨0, by simpa [outerTurningArc] using
      (show turningPartition s 1 < p.1 ∧ B s p = 0 ∧
        bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩ from ⟨hr, hB, hy⟩)⟩
  by_cases hl : p.1 < turningPartition s (2*s-1)
  · exact Or.inr ⟨1, by simpa [outerTurningArc] using
      (show p.1 < turningPartition s (2*s-1) ∧ B s p = 0 ∧
        bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩ from ⟨hl, hB, hy⟩)⟩
  have hxlo : turningPartition s (2*(s-1)+1) < p.1 := by
    have hh := hne (s-1) (by omega)
    rw [show 2*(s-1)+1 = 2*s-1 by omega] at hh ⊢
    exact lt_of_le_of_ne (le_of_not_gt hl) hh.symm
  have hex : ∃ k : ℕ, k ≤ s-1 ∧ turningPartition s (2*k+1) < p.1 :=
    ⟨s-1, le_rfl, hxlo⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  change k ≤ s-1 ∧ turningPartition s (2*k+1) < p.1 at hk
  have hkpos : 0 < k := by
    by_contra! hn
    have he : k=0 := by omega
    simp only [he, mul_zero, zero_add] at hk
    exact hr hk.2
  have hprev : p.1 ≤ turningPartition s (2*(k-1)+1) := by
    have h := Nat.find_min hex (show k-1 < k by omega)
    change ¬ (k-1 ≤ s-1 ∧ turningPartition s (2*(k-1)+1) < p.1) at h
    exact le_of_not_gt (fun hlt ↦ h ⟨by omega, hlt⟩)
  refine Or.inl ⟨⟨k-1, by omega⟩, ⟨?_, lt_of_le_of_ne hprev (hne _ (by omega))⟩,
    hB, hy⟩
  simpa only [show 2*(k-1)+3 = 2*k+1 by omega] using hk.2

end Hilbert16.SamplingData
