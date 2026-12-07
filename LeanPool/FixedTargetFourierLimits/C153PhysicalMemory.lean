/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteTVWitness
public import LeanPool.FixedTargetFourierLimits.C153MemoryProducts

/-!
# Physical memory lower bound for the noisy shift

The exact certificate used for the finite physical TV witness is the certificate expanded
and inverted in Appendix A.4. This module identifies the certificates and proves Eq. (11).
-/

@[expose] public section

namespace C153.Memory

open Asymptotics Filter Finset
open C153.ConfluentFourier C153.FiniteSampleCH C153.FiniteTVWitness
open C153.FourierTV C153.NoisyTargetPMF C153.PhysicalTimeK C153.ShiftedLaurent
open scoped BigOperators ENNReal Topology

private theorem band_eq (q R : ℕ) : witnessBand R q = band q R := by
  simp only [witnessBand, band, Nat.cast_mul, neg_mul]

private theorem multiplicity_eq {q R : ℕ} (hR : 0 < R) (s : ℤ) :
    witnessMultiplicity R q s = C153.ConfluentFourier.multiplicity q R s := by
  unfold witnessMultiplicity C153.ConfluentFourier.multiplicity
  congr 1
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.ceil_le, div_le_iff₀ (show (0 : ℝ) < R by positivity), mul_comm (k : ℝ),
    ceilDiv_le_iff_le_mul hR]
  exact_mod_cast Iff.rfl

private theorem product_eq {q R : ℕ} (hR : 0 < R) (r : Frequency q R) :
    C153.ConfluentDual.separationProduct Finset.univ (fun s : Frequency q R =>
      multiplicity q R s.val) (fun a b => |(a.val : ℝ) - (b.val : ℝ)|) r =
        witnessProductAt R q r.val := by
  unfold C153.ConfluentDual.separationProduct witnessProductAt
  rw [band_eq]
  apply Finset.prod_bij (fun s _ => s.val)
  · intro s hs
    have hsne : s ≠ r := ne_of_mem_erase hs
    exact mem_erase.mpr ⟨fun h => hsne (Subtype.ext h), s.property⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro s hs
    have hs' := mem_erase.mp hs
    let s' : Frequency q R := ⟨s, hs'.2⟩
    exact ⟨s', mem_erase.mpr ⟨fun h => hs'.1 (congrArg Subtype.val h), mem_univ _⟩, rfl⟩
  · intro s _
    rw [multiplicity_eq hR]
    congr 1
    have h : |r.val - s.val| = ((s.val - r.val).natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_sub_comm]
    change |(r.val : ℝ) - (s.val : ℝ)| = ((s.val - r.val).natAbs : ℝ)
    rw [← Int.cast_sub, ← Int.cast_abs, h, Int.cast_natCast]

/-- The two finite-index presentations of the exact spacing minimum in (A1) agree. -/
theorem witnessProduct_eq_separationMinimum {q R : ℕ} (hR : 0 < R) :
    witnessProduct R q = separationMinimum q R := by
  unfold witnessProduct separationMinimum
  apply le_antisymm
  · apply le_inf'
    intro r _
    change _ ≤ C153.ConfluentDual.separationProduct Finset.univ (fun s : Frequency q R =>
      multiplicity q R s.val) (fun a b => |(a.val : ℝ) - (b.val : ℝ)|) r
    rw [product_eq hR]
    exact inf'_le _ (by simpa only [band_eq] using r.property)
  · apply le_inf'
    intro r hr
    let r' : Frequency q R := ⟨r, by simpa only [band_eq] using hr⟩
    refine (inf'_le _ (mem_univ r')).trans_eq ?_
    exact product_eq hR r'

/-- The scalar and physical certificates both use the literal (A2) constant. -/
theorem witnessError_eq_finiteWitnessError {q R : ℕ} (hR : 0 < R) (D : ℝ) :
    witnessError R D (witnessProduct R q) q = finiteWitnessError q R D := by
  rw [witnessProduct_eq_separationMinimum hR]
  simp only [witnessError, finiteWitnessError, witnessK, interpolationConstant, witnessNodes,
    witnessSampleCount, witnessModulus, witnessQuotient, one_div, Nat.cast_ofNat]

/-- The exact finite physical witness constant has the logarithmic expansion in Eq. (10). -/
theorem physical_error_log_expansion {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D) :
    (fun q : ℕ => Real.log (finiteWitnessError q R D)⁻¹ -
        4 * (R : ℝ) * (q : ℝ) ^ 2 * Real.log q)
      =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2) := by
  simpa only [witnessError_eq_finiteWitnessError hR D] using literal_error_log_expansion hR hD

/-- The manuscript's uniform endpoint accuracy for a fixed phase count and jump radius. -/
def PhaseFeasible (R : ℕ) (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (q : ℕ) : Prop :=
  0 < q ∧ ∃ model : Model q R, ∀ n : ℕ, 1 ≤ n →
    tvDistance (physicalTimeLaw model n) (noisyShiftLaw D hD n) ≤ ε

/-- Eq. (11) holds for every family of feasible physical models, and hence for least counts. -/
theorem physical_memory_liminf {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D) (Q : ℝ → ℕ)
    (hfeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), PhaseFeasible R D hD.le ε (Q ε)) :
    ENNReal.ofReal (1 / Real.sqrt (2 * R)) ≤
      liminf (fun ε => ENNReal.ofReal
        ((Q ε : ℝ) * Real.sqrt (Real.log (Real.log (1 / ε)) / Real.log (1 / ε))))
        (𝓝[>] (0 : ℝ)) := by
  apply literal_certificate_liminf hR hD Q
  filter_upwards [hfeas] with ε hε
  obtain ⟨hq, model, hmodel⟩ := hε
  obtain ⟨n, hn, _, hfloor⟩ := finite_tv_floor model D hq hR hD.le
  exact ⟨hq, (witnessError_eq_finiteWitnessError hR D).le.trans (hfloor.trans (hmodel n hn))⟩

/-- The least feasible physical count, taking the total value zero when the set is empty. -/
noncomputable def minimumPhases (R : ℕ) (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ q, PhaseFeasible R D hD ε q then Nat.find h else 0

/-- The quantitative lower bound at the actual least feasible physical phase count. -/
theorem minimum_phases_memory_liminf {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D)
    (hfeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ q, PhaseFeasible R D hD.le ε q) :
    ENNReal.ofReal (1 / Real.sqrt (2 * R)) ≤
      liminf (fun ε => ENNReal.ofReal
        ((minimumPhases R D hD.le ε : ℝ) *
          Real.sqrt (Real.log (Real.log (1 / ε)) / Real.log (1 / ε)))) (𝓝[>] (0 : ℝ)) := by
  classical
  apply physical_memory_liminf hR hD
  filter_upwards [hfeas] with ε hε
  rw [minimumPhases, dite_eq_left hε]
  exact Nat.find_spec hε

end C153.Memory
