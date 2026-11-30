/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Paper.ScalarSmoothStrip
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Compact restriction of a raw corner expansion

Source: manuscript §2.4, lines 257–274; PROOF_ROUTE, Section 2, items 4–5.
The original scalar functions are retained, including their total extensions. Only
the certified radius and error exponent are decreased. No physical passage is assumed
to follow merely from the scalar expansion.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16
open ForwardDulac RegularSectionTransport

/-- Package raw corner and section charts on a compact subset, retaining their exact
maps and the coefficient on the whole original parameter set.

Source: §2.4, compact uniformity in the corrected Dulac expansion and its regular
transport. Compactness gives a positive lower bound and finite upper bound for `nu`.
Choose half the minimum of the original error exponent, one and the lower bound;
restrict its input radius below one. Antitonicity in the exponent for bases in `(0,1)`
preserves the weighted bound. Smooth scalar strips supply all C² fields. At zero,
their jointly continuous scalar derivatives give continuity of `b*C*a^nu`; positive
slopes and coefficient give positivity. Neither an open parameter set nor a nonempty
compact subset is needed. The exact corner identity holds on the ORIGINAL radius. -/
theorem compactCornerTransport {m : ℕ} {W P : Set (Fin m → ℝ)}
    (hP : IsCompact P) (hPW : P ⊆ W) (nu C : (Fin m → ℝ) → ℝ)
    (corner : (Fin m → ℝ) → ℝ → ℝ) (t₀ eta K : ℝ)
    (hnu : ContinuousOn nu W) (hnupos : ∀ p ∈ W, 0 < nu p)
    (H : HasWeightedExpansion W nu (fun _ ↦ 0) C corner t₀ eta K)
    (S : RegularSectionChanges W) :
    ∃ A : TransportData m,
      A.parameters = P ∧ A.nu = nu ∧ A.incoming = S.incoming ∧
      A.outgoing = S.outgoing ∧ A.coeff = C ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀, A.corner p t = corner p t) ∧
      ContinuousOn A.kappa W ∧ (∀ p ∈ W, 0 < A.kappa p) := by
  obtain ⟨lo, hlo, hlower⟩ := hP.exists_forall_le' (hnu.mono hPW)
    (fun p hp ↦ hnupos p (hPW hp))
  obtain ⟨hi, hupper⟩ := hP.bddAbove_image (hnu.mono hPW)
  obtain ⟨e, heDiff, _, _, heEq, heBound⟩ := H.remainder
  let η := min eta (min 1 lo) / 2
  have hmin : 0 < min eta (min 1 lo) := lt_min H.eta_pos (lt_min zero_lt_one hlo)
  have hη : 0 < η := half_pos hmin
  have hηlt : η < min eta (min 1 lo) := half_lt_self hmin
  have hηeta : η ≤ eta := hηlt.le.trans (min_le_left _ _)
  have hin := scalarC2On_of_contDiffOn W S.radius S.incoming S.incoming_smooth
  have hout := scalarC2On_of_contDiffOn W S.radius S.outgoing S.outgoing_smooth
  let A : TransportData m := {
    parameters := P
    parameters_compact := hP
    nu := nu
    coeff := C
    nu_continuous := hnu.mono hPW
    coeff_continuous := H.coeff_continuous.mono hPW
    coeff_pos := fun p hp ↦ H.coeff_pos p (hPW hp)
    nuMin := lo
    nuMax := hi
    nu_min_pos := hlo
    nu_bounds := fun p hp ↦ ⟨hlower p hp, hupper (mem_image_of_mem nu hp)⟩
    t₀ := min t₀ 1
    t₀_pos := lt_min H.t₀_pos zero_lt_one
    eta := η
    eta_pos := hη
    eta_lt_one := hηlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    eta_lt_nu := hηlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    K := K
    K_nonneg := H.K_pos.le
    error := e
    error_differentiable := fun p hp ↦ (heDiff p (hPW hp)).mono
      (Ioo_subset_Ioo le_rfl (min_le_left _ _))
    error_bound := fun p hp t ht ↦ (heBound p (hPW hp) t
      ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1
          (ht.2.trans_le (min_le_right _ _)).le hηeta) H.K_pos.le)
    radius := S.radius
    radius_pos := S.radius_pos
    incoming := S.incoming
    outgoing := S.outgoing
    incoming_c2 := scalarC2On_of_contDiffOn P S.radius S.incoming
      (S.incoming_smooth.mono (prod_mono hPW Subset.rfl))
    outgoing_c2 := scalarC2On_of_contDiffOn P S.radius S.outgoing
      (S.outgoing_smooth.mono (prod_mono hPW Subset.rfl))
    incoming_zero := fun p hp ↦ S.incoming_zero p (hPW hp)
    incoming_deriv_pos := fun p hp ↦ S.incoming_deriv_pos p (hPW hp)
    outgoing_deriv_pos := fun p hp ↦ S.outgoing_deriv_pos p (hPW hp) }
  have hz : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have ha : ContinuousOn (fun p ↦ deriv (S.incoming p) 0) W :=
    hin.derivative_continuous.comp (continuousOn_id.prodMk continuousOn_const)
      (fun p hp ↦ ⟨hp, hz⟩)
  have hb : ContinuousOn (fun p ↦ deriv (S.outgoing p) 0) W :=
    hout.derivative_continuous.comp (continuousOn_id.prodMk continuousOn_const)
      (fun p hp ↦ ⟨hp, hz⟩)
  refine ⟨A, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp t ht
    change C p * t ^ nu p * (1 + e p t) = corner p t
    simpa only [zero_add] using (heEq p (hPW hp) t ht).symm
  · exact (hb.mul H.coeff_continuous).mul
      (ha.rpow hnu (fun p hp ↦ Or.inl (ne_of_gt (S.incoming_deriv_pos p hp))))
  · intro p hp
    exact mul_pos (mul_pos (S.outgoing_deriv_pos p hp) (H.coeff_pos p hp))
      (Real.rpow_pos_of_pos (S.incoming_deriv_pos p hp) _)

end Hilbert16
