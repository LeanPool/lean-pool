/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.CenteredSectionImage
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import Mathlib.Analysis.ODE.Transform

/-! # No initial-section hit within a supported corner transition
Source: §2.4, lines 269–280, expanding the first-hit argument in PROOF_ROUTE Section 2.
The corner and nonincident regular neighborhoods avoid the whole initial section;
the two incident regular legs use the forward/backward flow-clock avoidance clauses.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Separation of the middle pieces and clock avoidance on the two end pieces exclude
all strictly intermediate hits of the entire physical initial section.

Source: manuscript §2.4, lines 269–280; G11_FirstReturnTube steps 7–8.
DAG: G11_TransitionSectionAvoidance.
Proof: split time at the two strictly ordered corner cuts. On the closed middle piece
use sector containment and corner separation, which includes both seams. On an incoming
regular piece use separation unless it is the initial corner; there the initial point
belongs to the physical initial section and the departure-clock hypothesis applies.
For an outgoing piece use separation unless it is the last corner. In that case shift
time by the exit time, restrict the ODE to the positive final duration, and use the
arrival-clock hypothesis at the endpoint. Translation preserves the autonomous ODE.
No equality with a chosen passage or assertion of full-circuit admissibility is used.
-/
theorem transition_avoids_initial_section {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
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
    {p : Parameters s} {k : Edge s} {x y duration : ℝ} {path : ℝ → Plane}
    (h : IsTransition D N p k x y duration path) :
    ∀ t ∈ Ioo 0 duration, path t ∉ (D.localData (last s)).crossSection.image := by
  rcases h with ⟨hp, hxpos, hx, hy, hd, hode, hstart, hend,
    entry, exit, hentry, hcuts, hexit, hin, hmid, hout⟩
  have hprev : previous (ChebyshevGeometry.next (last s)) = last s := by
    apply Fin.ext
    simp only [previous, ChebyshevGeometry.next, last]
    have hn : 0 < ChebyshevGeometry.size s := by unfold ChebyshevGeometry.size; omega
    have heq : 4 * s ^ 2 + 1 + 1 = ChebyshevGeometry.size s := by
      unfold ChebyshevGeometry.size
      omega
    rw [heq, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (show ChebyshevGeometry.size s - 1 < ChebyshevGeometry.size s by omega)]
    unfold ChebyshevGeometry.size
    omega
  intro t ht
  by_cases hte : t < entry
  · by_cases hk : k = ChebyshevGeometry.next (last s)
    · have hstartmem : path 0 ∈ (D.localData (last s)).crossSection.image := by
        rw [hstart]
        simpa only [hk, hprev] using centeredParametrization_mem_image D p (previous k) hx
      exact hdepart p hp entry hentry path
        (hode.mono (Icc_subset_Icc_right (hcuts.trans hexit).le))
        (by simpa only [hk] using hin) hstartmem t ⟨ht.1, hte.le⟩
    · exact Set.disjoint_left.mp (hincoming k hk) (hin t ⟨ht.1.le, hte.le⟩)
  · by_cases htx : t ≤ exit
    · exact Set.disjoint_left.mp (hcorner k)
        (N.sector_sub p hp k (hmid t ⟨le_of_not_gt hte, htx⟩))
    · by_cases hk : k = last s
      · let tail : ℝ → Plane := fun a ↦ path (a + exit)
        have htailode : IsIntegralCurveOn tail (fun _ ↦ parameterField d T p)
            (Icc 0 (duration - exit)) := by
          apply (hode.comp_add exit).mono
          intro a ha
          rw [mem_vadd_set_iff_neg_vadd_mem]
          change 0 ≤ -(-exit) + a ∧ -(-exit) + a ≤ duration
          constructor <;> linarith [ha.1, ha.2]
        have htailmem : ∀ a ∈ Icc 0 (duration - exit), tail a ∈ N.outgoing (last s) := by
          intro a ha
          rw [← hk]
          exact hout (a + exit) ⟨by linarith [ha.1], by linarith [ha.2]⟩
        have htailend : tail (duration - exit) ∈ (D.localData (last s)).crossSection.image := by
          dsimp only [tail]
          rw [sub_add_cancel, hend]
          simpa only [hk] using centeredParametrization_mem_image D p k hy
        have havoid := harrive p hp (duration - exit) (sub_pos.mpr hexit)
          tail htailode htailmem htailend (t - exit)
          ⟨by linarith [lt_of_not_ge htx], by linarith [ht.2]⟩
        simpa only [tail, sub_add_cancel] using havoid
      · exact Set.disjoint_left.mp (houtgoing k hk)
          (hout t ⟨(lt_of_not_ge htx).le, ht.2.le⟩)

end Hilbert16.HostCyclicPassage
