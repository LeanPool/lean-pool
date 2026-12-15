/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.IntegralCurveFiniteChain
public import LeanPool.Hilbert16.Proof.Geometry.TransitionSectionAvoidance
public import LeanPool.Hilbert16.Proof.Geometry.FirstReturnWitnesses

/-! # First return for admissible passages in separated neighborhoods
Source: §2.4, lines 269–280. Finite closed-trajectory pasting and whole-section
avoidance identify the scalar prefix composition as a physical first return.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostCyclicPassage
open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Separated supports and the departure/arrival clocks give pointwise first returns.
Source: §2.4, lines 269–280, expanding the first-hit argument.
Proof: admissibility supplies the matching finite chain. The existing transition
avoidance theorem excludes the initial physical section on each open leg. An
intermediate endpoint belongs to its outgoing support, which is disjoint from
that section. Apply finite closed-trajectory pasting. The cyclic predecessor
identities put both endpoints on edge `last s`, and the finite sum is precisely
`chainDuration`. No smoothness of the passage maps or their flight times is used.
-/
theorem separatedPassageFirstReturn {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
    (hcorner : ∀ k, Disjoint (N.corner k) (D.localData (last s)).crossSection.image)
    (hincoming : ∀ k, k ≠ ChebyshevGeometry.next (last s) →
      Disjoint (N.incoming k) (D.localData (last s)).crossSection.image)
    (houtgoing : ∀ k, k ≠ last s →
      Disjoint (N.outgoing k) (D.localData (last s)).crossSection.image)
    (hdepart : ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
      (∀ t ∈ Icc 0 L, path t ∈ N.incoming (ChebyshevGeometry.next (last s))) →
      path 0 ∈ (D.localData (last s)).crossSection.image →
      ∀ t ∈ Ioc 0 L, path t ∉ (D.localData (last s)).crossSection.image)
    (harrive : ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
      (∀ t ∈ Icc 0 L, path t ∈ N.outgoing (last s)) →
      path L ∈ (D.localData (last s)).crossSection.image →
      ∀ t ∈ Ico 0 L, path t ∉ (D.localData (last s)).crossSection.image)
    (p : Parameters s) (x : ℝ) (hx : IsAdmissible R p x) :
    ∃ path : ℝ → Plane, IsFirstReturn D p (last s) x (oneTurn R p x)
      (chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))) path := by
  let n := ChebyshevGeometry.size s
  have hn : 0 < n := by dsimp [n, ChebyshevGeometry.size]; omega
  let c := prefixValue R p x
  let time := fun i ↦ R.flight (cornerIndex s i) p (c i)
  let arc := fun i ↦ R.path (cornerIndex s i) p (c i)
  let z := fun i ↦ centeredParametrization D p (previous (cornerIndex s i)) (c i)
  have hidx (i : ℕ) (hi : i < n) : (cornerIndex s i).val = i := Nat.mod_eq_of_lt hi
  have hnext (i : ℕ) (hi : i < n) :
      previous (cornerIndex s (i + 1)) = cornerIndex s i := by
    apply Fin.ext
    change ((i + 1) % n + n - 1) % n = i % n
    rw [Nat.mod_eq_of_lt hi]
    by_cases h : i + 1 = n
    · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show i + 1 < n by omega),
        show i + 1 + n - 1 = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hfirst : previous (cornerIndex s 0) = last s := by
    apply Fin.ext
    simp only [cornerIndex, Nat.zero_mod, previous, zero_add, last]
    rw [Nat.mod_eq_of_lt (show ChebyshevGeometry.size s - 1 < ChebyshevGeometry.size s
      by omega)]
    unfold ChebyshevGeometry.size
    omega
  have hcycle : previous (cornerIndex s n) = last s := by
    have heq : cornerIndex s n = cornerIndex s 0 := by
      apply Fin.ext
      simp [cornerIndex, n]
    rw [heq, hfirst]
  have hchain (i : ℕ) (hi : i < n) :
      IsTransition D N p (cornerIndex s i) (c i) (c (i + 1)) (time i) (arc i) := by
    simpa only [hidx i hi] using admissible_transitionChain R p x hx (cornerIndex s i)
  have hstart (i : ℕ) (hi : i < n) : arc i 0 = z i := (hchain i hi).2.2.2.2.2.2.1
  have hend (i : ℕ) (hi : i < n) : arc i (time i) = z (i + 1) := by
    dsimp only [z]
    rw [hnext i hi]
    exact (hchain i hi).2.2.2.2.2.2.2.1
  obtain ⟨hpositive, q, hode, hqstart, hqend, hqavoid⟩ :=
    integralCurve_finiteChain (parameterField d T p)
      (D.localData (last s)).crossSection.image n hn z time arc
      (fun i hi ↦ (hchain i hi).2.2.2.2.1)
      (fun i hi ↦ (hchain i hi).2.2.2.2.2.1) hstart hend
      (fun i hi ↦ transition_avoids_initial_section D N hcorner hincoming houtgoing
        hdepart harrive (hchain i hi)) (by
        intro i hi hin
        have hip : i - 1 < n := by omega
        have hsucc : i - 1 + 1 = i := by omega
        rw [← hsucc, ← hend (i - 1) hip]
        obtain ⟨_, _, _, _, _, _, _, _, entry, exit, _, _, he, _, _, hout⟩ :=
          hchain (i - 1) hip
        apply Set.disjoint_left.mp (houtgoing (cornerIndex s (i - 1)) ?_)
          (hout (time (i - 1)) ⟨he.le, le_rfl⟩)
        intro heq
        have hv := congrArg Fin.val heq
        rw [hidx (i - 1) hip] at hv
        dsimp [last] at hv
        dsimp [n, ChebyshevGeometry.size] at hin
        omega)
  have hsum : chainDuration (fun k ↦ R.flight k p (c k.val)) =
      ∑ i ∈ Finset.range n, time i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have hk : cornerIndex s k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [time, hk]
  have hzero := hchain 0 hn
  have hlast := hchain (n - 1) (by omega)
  have hlastidx : cornerIndex s (n - 1) = last s := by
    apply Fin.ext
    rw [hidx (n - 1) (by omega)]
    dsimp [n, ChebyshevGeometry.size, last]
  refine ⟨q, hzero.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hfirst, c, prefixValue] using hzero.2.2.1
  · simpa only [hlastidx, show n - 1 + 1 = n by omega, c, oneTurn, n]
      using hlast.2.2.2.1
  · rwa [hsum]
  · rwa [hsum]
  · simpa only [z, hfirst, c, prefixValue] using hqstart
  · simpa only [hsum, z, hcycle, c, oneTurn, n] using hqend
  · change ∀ t ∈ Ioo 0 (chainDuration (fun k ↦ R.flight k p (c k.val))),
      q t ∉ (D.localData (last s)).crossSection.image
    rw [hsum]
    exact hqavoid

end Hilbert16.HostCyclicPassage
