/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Analysis.FinitePassageGluing

/-! # First-hit gluing for the existing host chain
Source: manuscript §2.4, lines 269–280. No selected passage map is used here.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Glue any supported chain, retaining equality on every closed piece.
Source: §2.4, lines 269–280; G11_SeparatedPassageDynamics, steps 4–6.
Proof: index the chain by the integers below the number of corners. The cyclic
predecessor identity matches consecutive endpoints, including the final section.
Every intermediate seam is the endpoint of a nonfinal outgoing leg, hence avoids
the initial section by support separation. Apply finitePassageGluing, and rewrite
its range sums as the corresponding finite edge sums. Positivity of all flights
makes the total duration positive. This argument allows arbitrary final output.
-/
theorem transitionChainFirstHit {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (hout : ∀ k, k ≠ last s →
      Disjoint (N.outgoing k) (D.localData (last s)).crossSection.image)
    (havoid : ∀ p k x y duration path, IsTransition D N p k x y duration path →
      ∀ t ∈ Ioo 0 duration, path t ∉ (D.localData (last s)).crossSection.image)
    (p : Parameters s) (c : ℕ → ℝ) (flight : Edge s → ℝ)
    (path : Edge s → ℝ → Plane) (hchain : IsTransitionChain D N p c flight path) :
    ∃ γ : ℝ → Plane, IsFirstReturn D p (last s) (c 0)
      (c (ChebyshevGeometry.size s)) (chainDuration flight) γ ∧
      ∀ k : Edge s, ∀ t ∈ Icc 0 (flight k),
        γ ((∑ j : Edge s, if j.val < k.val then flight j else 0) + t) = path k t := by
  classical
  let n := ChebyshevGeometry.size s
  have hn : 0 < n := by dsimp [n, ChebyshevGeometry.size]; omega
  let time := fun i ↦ flight (cornerIndex s i)
  let arc := fun i ↦ path (cornerIndex s i)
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
  have hstep (i : ℕ) (hi : i < n) :
      IsTransition D N p (cornerIndex s i) (c i) (c (i + 1)) (time i) (arc i) := by
    simpa only [hidx i hi] using hchain (cornerIndex s i)
  have hstart (i : ℕ) (hi : i < n) : arc i 0 = z i := (hstep i hi).2.2.2.2.2.2.1
  have hend (i : ℕ) (hi : i < n) : arc i (time i) = z (i + 1) := by
    dsimp only [z]
    rw [hnext i hi]
    exact (hstep i hi).2.2.2.2.2.2.2.1
  obtain ⟨γ, hode, _, hγstart, hγend, hpieces, hγavoid⟩ :=
    finitePassageGluing (parameterField d T p) univ
      (D.localData (last s)).crossSection.image n hn time z arc
      (fun i hi ↦ (hstep i hi).2.2.2.2.1)
      (fun i hi ↦ (hstep i hi).2.2.2.2.2.1) (fun _ _ _ _ ↦ mem_univ _) hstart hend
      (fun i hi ↦ havoid _ _ _ _ _ _ (hstep i hi)) (by
        intro i hi hin
        have hip : i - 1 < n := by omega
        have hsucc : i - 1 + 1 = i := by omega
        rw [← hsucc, ← hend (i - 1) hip]
        obtain ⟨_, _, _, _, _, _, _, _, entry, exit, _, _, he, _, _, ho⟩ :=
          hstep (i - 1) hip
        apply Set.disjoint_left.mp (hout (cornerIndex s (i - 1)) ?_)
          (ho (time (i - 1)) ⟨he.le, le_rfl⟩)
        intro heq
        have hv := congrArg Fin.val heq
        rw [hidx (i - 1) hip] at hv
        dsimp [last] at hv
        dsimp [n, ChebyshevGeometry.size] at hin
        omega)
  have hsum : chainDuration flight = ∑ i ∈ Finset.range n, time i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have hk : cornerIndex s k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [time, hk]
  have hzero := hstep 0 hn
  have hlast := hstep (n - 1) (by omega)
  have hlastidx : cornerIndex s (n - 1) = last s := by
    apply Fin.ext
    rw [hidx (n - 1) (by omega)]
    dsimp [n, ChebyshevGeometry.size, last]
  refine ⟨γ, ⟨hzero.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hfirst] using hzero.2.2.1
  · simpa only [hlastidx, show n - 1 + 1 = n by omega, n] using hlast.2.2.2.1
  · exact Finset.sum_pos (fun k _ ↦ (hchain k).2.2.2.2.1) ⟨last s, Finset.mem_univ _⟩
  · rwa [hsum]
  · simpa only [z, hfirst] using hγstart
  · simpa only [hsum, z, hcycle, n] using hγend
  · rw [hsum]; exact hγavoid
  · intro k t ht
    have hk : cornerIndex s k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    have hclock : (∑ j : Edge s, if j.val < k.val then flight j else 0) =
        ∑ i ∈ Finset.range k.val, time i := by
      calc
        _ = ∑ i ∈ Finset.range n, if i < k.val then time i else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          apply Finset.sum_congr rfl
          intro j _
          have hj : cornerIndex s j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
          simp only [time, hj]
        _ = ∑ i ∈ Finset.range k.val, time i := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans k.isLt, h⟩⟩
    rw [hclock]
    simpa only [time, arc, hk] using hpieces k.val k.isLt t (by simpa only [time, hk] using ht)

end Hilbert16.HostCyclicPassage
