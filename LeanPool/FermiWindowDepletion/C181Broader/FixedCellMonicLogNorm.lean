/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentExteriorFloor
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellBernsteinMarkov
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import all LeanPool.FermiWindowDepletion.C181Broader.ForwardTransfer
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Monic Log Norm -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Pointwise

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the monic exterior norms. -/
local instance monicSummaryHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance monicSummaryHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The polynomials in the chosen grade that are monic at the selected Laurent mode. -/
def fixedCellMonicPolys {d : ℕ} (F : Set (Fin d → ℝ)) (n : ℕ) (k : LaurentModes d) :
    Set (LaurentCoeffs d) := {p | fixedCellMonic F n k p}

/-- The exterior sup norms attained by monic polynomials of the prescribed grade. -/
def fixedCellMonicSupValues {d : ℕ} (F : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) (n : ℕ) (k : LaurentModes d) : Set ℝ :=
  (fixedCellHardSup E) '' (fixedCellMonicPolys F n k)

/-- Squared L² energy of the Laurent polynomial on the measured exterior. -/
def fixedCellExteriorEnergy {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs d) : ℝ :=
  ∫ z in E, ‖fixedCellLaurentAt z p‖^2

/-- The exterior energies attained by the prescribed monic polynomials. -/
def fixedCellMonicEnergyValues {d : ℕ} (F : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) (n : ℕ) (k : LaurentModes d) : Set ℝ :=
  (fixedCellExteriorEnergy E) '' (fixedCellMonicPolys F n k)

/-- This is the paper's log of the infimum, not the infimum of logs by definition. -/
def fixedCellPrintedT {d : ℕ} (F : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) (n : ℕ) (k : LaurentModes d) : ℝ :=
  Real.log (sInf (fixedCellMonicSupValues F E n k))

/-- The exact squared exterior-L² optimal value over the same monic competitors. -/
def fixedCellL2OptimalSq {d : ℕ} (F : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) (n : ℕ) (k : LaurentModes d) : ℝ :=
  sInf (fixedCellMonicEnergyValues F E n k)

private theorem fixedCell_monic_single {d : ℕ} {F : Set (Fin d → ℝ)} {n : ℕ}
    {k : LaurentModes d} (hk : k ∈ fixedCellLaurentGrade F n) :
    fixedCellMonic F n k (AddMonoidAlgebra.single k 1) := by
  classical
  constructor
  · simp [AddMonoidAlgebra.coeff_single]
  · intro j hj
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single k (one_ne_zero : (1 : ℂ) ≠ 0),
      Finset.mem_singleton] at hj
    subst j
    exact ⟨hk, le_rfl⟩

private theorem fixedCell_monic_sup_mem_nonempty {d : ℕ} {F : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} {n : ℕ} {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    (fixedCellMonicSupValues F E n k).Nonempty :=
  ⟨_, ⟨_, fixedCell_monic_single hk, rfl⟩⟩

private theorem fixedCell_monic_sup_one {d : ℕ} {E : Set (UnitAddTorus (Fin d))}
    (hE : E.Nonempty) (k : LaurentModes d) :
    fixedCellHardSup E (AddMonoidAlgebra.single k 1) ≤ 1 := by
  apply csSup_le (hE.image _)
  rintro _ ⟨x, hx, rfl⟩
  change ‖fixedCellLaurentAt x (AddMonoidAlgebra.single k 1)‖ ≤ 1
  rw [fixedCellLaurentAt_readback, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · rw [one_mul]
    exact ((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq (UnitAddTorus.mFourier_norm (n
      := k))
  · simp

private theorem fixedCell_monic_support_radius {d n : ℕ} {F : Set (Fin d → ℝ)}
    {M : ℝ} (radius : ∀ u ∈ F, ∀ i, |u i| ≤ M) {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    ∀ i, (k i).natAbs ≤ ⌈(n : ℝ) * M⌉₊ := by
  obtain ⟨x, hx, he⟩ := Set.mem_smul_set.mp hk
  intro i
  have eq := congrFun he i
  change (n : ℝ) * x i = (k i : ℝ) at eq
  have a : |(k i : ℝ)| ≤ (n : ℝ) * M := by
    rw [← eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (radius x hx i) (Nat.cast_nonneg n)
  have b : ((k i).natAbs : ℝ) ≤ (n : ℝ) * M := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using a
  exact_mod_cast (b.trans (Nat.le_ceil _))

private theorem fixedCell_l2_sq_le_sup_sq {d : ℕ}
    {E : Set (UnitAddTorus (Fin d))} (hE : IsCompact E) (hEm : MeasurableSet E)
    (p : LaurentCoeffs d) : fixedCellExteriorEnergy E p ≤ (fixedCellHardSup E p)^2 := by
  let f : UnitAddTorus (Fin d) → ℝ := fun z => ‖fixedCellLaurentAt z p‖
  let s := fixedCellHardSup E p
  have fc : Continuous f := (fixedCellLaurentAt_continuous p).norm
  have fint : Integrable (fun z => f z ^ 2) volume :=
    (fc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bc := (hE.image fc).bddAbove
  have hbound : ∀ z ∈ E, f z ≤ s := fun z hz => le_csSup bc ⟨z, hz, rfl⟩
  calc
    _ ≤ ∫ _z in E, s^2 := by
      apply integral_mono_ae fint.restrict (integrable_const _)
      filter_upwards [ae_restrict_mem hEm] with z hz
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) 2
    _ = volume.real E * s^2 := by
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ, univ_inter]
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (measureReal_le_one (μ := volume) (s:=E)) (sq_nonneg s)

-- Use the ordinary default heartbeat budget.
/-- From the actual monic sup product and positive infima, the printed t is
subadditive. The same E and grade; no replacing it by the L² optimal value. -/
theorem fixedCell_printed_t_subadditive {d n m : ℕ} {F : Set (Fin d → ℝ)} (cF : Convex ℝ F)
    {E : Set (UnitAddTorus (Fin d))} (hE : IsCompact E) (he : E.Nonempty)
    {k j : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) (hj : j ∈ fixedCellLaurentGrade F m)
    (hA : 0 < sInf (fixedCellMonicSupValues F E n k))
    (hB : 0 < sInf (fixedCellMonicSupValues F E m j))
    (hC : 0 < sInf (fixedCellMonicSupValues F E (n + m) (k + j))) :
    fixedCellPrintedT F E (n + m) (k + j) ≤ fixedCellPrintedT F E n k + fixedCellPrintedT F E m j
      := by
  let A := fixedCellMonicSupValues F E n k
  let B := fixedCellMonicSupValues F E m j
  let C := fixedCellMonicSupValues F E (n + m) (k + j)
  have nA : A.Nonempty := fixedCell_monic_sup_mem_nonempty hk
  have nB : B.Nonempty := fixedCell_monic_sup_mem_nonempty hj
  have bddS {l : ℕ} {i : LaurentModes d} : BddBelow (fixedCellMonicSupValues F E l i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := he
    exact (norm_nonneg _).trans
      (le_csSup (hE.image (fixedCellLaurentAt_continuous p).norm).bddAbove ⟨x, hx, rfl⟩)
  have pair (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ B) : sInf C ≤ a * b := by
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨mon, h⟩ := fixedCell_monic_mul_hard_sup cF hE he hp hq
    exact (csInf_le bddS ⟨p * q, mon, rfl⟩).trans h
  have AB : sInf C ≤ sInf A * sInf B := by
    have z (a : ℝ) (ha : a ∈ A) : sInf C ≤ a * sInf B := by
      have ap : 0 < a := hA.trans_le (csInf_le bddS ha)
      have vb : sInf C / a ≤ sInf B := le_csInf nB (fun b hb =>
        (div_le_iff₀ ap).2 (by rw [mul_comm b a]; exact pair a ha b hb))
      exact ((div_le_iff₀ ap).1 vb).trans_eq (mul_comm _ _)
    have hh : sInf C / sInf B ≤ sInf A := le_csInf nA (fun a ha => (div_le_iff₀ hB).2 (z a ha))
    exact (div_le_iff₀ hB).1 hh
  have h := Real.log_le_log hC AB
  change Real.log (sInf C) ≤ Real.log (sInf A) + Real.log (sInf B)
  rwa [Real.log_mul hA.ne' hB.ne'] at h

-- Use the ordinary default heartbeat budget.
/-- Same physical-cell, same-grade infimum comparison. All per-polynomial
analytic estimates come from the checked exact forward spread and the
actual Laurent Bernstein–Markov theorem. L² here is the real Haar energy
of the same closed exterior, with no surrogate infimum. -/
theorem fixedCell_printed_t_norm_summary {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (F : Set (Fin d → ℝ)) (k : LaurentModes d) (hk : k ∈ fixedCellLaurentGrade F n)
    {L R δ κ M A Mdeg : ℝ}
    (hL : 0 < L) (hLn : L = 2 * Real.pi * (n : ℝ))
    (hR : 1 ≤ R) (hδ : 1 ≤ δ * L / 64) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (scale : δ * L = 2 * Real.pi * κ * R)
    (rate : C182LargeR.shiftRate M A + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2)
      ≤ (Real.pi * Real.log 4) * κ / 16)
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H) (cH : Convex ℝ H)
    (hBound : ∀ x ∈ H, ‖x‖ ≤ A * R)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    (B : Set (PhysicalSpace d)) (hB : MeasurableSet B)
    (pad : ∀ u ∈ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' F,
      ∀ x : PhysicalSpace d, (∀ i, |x.ofLp i| ≤ δ) → u + x ∈ B)
    (freq : ∀ x ∈ eq10CycleBand B, ‖x‖ ≤ M)
    (box : ∀ u ∈ F, ∀ i, |u i| ≤ Mdeg) :
    let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
    let C := C182LargeR.shiftRate M A
    let t := fixedCellPrintedT F E n k
    let t₂ := Real.log (fixedCellL2OptimalSq F E n k) / 2
    let m := ⌈(n : ℝ) * Mdeg⌉₊
    let K := (2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16))^d
    0 < sInf (fixedCellMonicSupValues F E n k) ∧
      0 < fixedCellL2OptimalSq F E n k ∧
      -(C * R + Real.log 8) / 2 ≤ t ∧ t ≤ 0 ∧
      0 ≤ t-t₂ ∧ t-t₂ ≤ Real.log K / 2 := by
  classical
  dsimp only
  let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
  let m := ⌈(n : ℝ) * Mdeg⌉₊
  let K := (2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16))^d
  let C := C182LargeR.shiftRate M A
  let low := -(C * R + Real.log 8) / 2
  let V := fixedCellMonicSupValues F E n k
  let W := fixedCellMonicEnergyValues F E n k
  let U := sInf V
  let Q := fixedCellL2OptimalSq F E n k
  have ang {j : LaurentModes d} (hj : j ∈ fixedCellLaurentGrade F n) :
      (2 * Real.pi) • forwardCycleMode L⁻¹ j ∈
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' F := by
    obtain ⟨x, hx, he⟩ := Set.mem_smul_set.mp hj
    refine ⟨x, hx, ?_⟩
    apply (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
    funext i
    have him := congrFun he i
    change (n : ℝ) * x i = (j i : ℝ) at him
    change x i = 2 * Real.pi * ((j i : ℝ) * L⁻¹)
    rw [← him, hLn]
    field_simp [Real.pi_ne_zero, (Nat.cast_pos.mpr hn : (0 : ℝ)<n).ne']
  have fl (p : LaurentCoeffs d) (hp : fixedCellMonic F n k p) :
      Real.exp low ≤ fixedCellHardSup E p := by
    obtain ⟨hpos, hlog⟩ := fixedCell_hard_sup_log_lower_of_printed_padding hd hL hR hδ hM hA
      scale rate H hH hBound hSmall inside _ B hB pad freq p k hp.1
      (fun j hj => ang ((hp.2 j hj).1))
    exact (Real.le_log_iff_exp_le hpos).1 hlog
  have neV : V.Nonempty := fixedCell_monic_sup_mem_nonempty hk
  have neW : W.Nonempty := ⟨_, ⟨_, fixedCell_monic_single hk, rfl⟩⟩
  have bv : BddBelow V := ⟨Real.exp low, by
    rintro _ ⟨p, hp, rfl⟩
    exact fl p hp⟩
  have bq : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _⟩
  have loU : Real.exp low ≤ U := by
    apply le_csInf neV
    rintro _ ⟨p, hp, rfl⟩
    exact fl p hp
  have Up : 0 < U := (Real.exp_pos _).trans_le loU
  have hE : IsClosed E := isOpen_interior.isClosed_compl
  have eNE : E.Nonempty := by
    by_contra he
    have eq := Set.not_nonempty_iff_eq_empty.mp he
    have e := fl _ (fixedCell_monic_single hk)
    have : (0 : ℝ) < Real.exp low := Real.exp_pos _
    simp [eq, fixedCellHardSup] at e
    linarith
  have Uone : U ≤ 1 := (csInf_le bv ⟨_, fixedCell_monic_single hk, rfl⟩).trans
    (fixedCell_monic_sup_one eNE k)
  have Kp : 0 < K := by
    have pi := Real.pi_pos
    have cl : Real.cos (Real.pi / 16) < Real.cos ((Real.pi / 16) / 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi]) (by linarith [pi])
    have sg : 0 < Real.sin ((Real.pi / 16) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi])
    dsimp [K, fixedCellTrigArcFactor]
    exact pow_pos (mul_pos (by positivity)
      (div_pos (div_pos (by positivity) (mul_pos pi (sub_pos.mpr cl))) (sq_pos_of_pos sg))) _
  have Qa : (U^2) / K ≤ Q := by
    apply le_csInf neW
    rintro _ ⟨p, hp, rfl⟩
    have bnd := fixedCell_hard_sup_sq_le_exterior_l2 hL H cH hSmall p m
      (fun j hj => fixedCell_monic_support_radius box ((hp.2 j hj).1))
    have u := csInf_le bv ⟨p, hp, rfl⟩
    have u2 := pow_le_pow_left₀ Up.le u 2
    apply (div_le_iff₀ Kp).2
    change U^2 ≤ fixedCellExteriorEnergy E p * K
    rw [mul_comm (fixedCellExteriorEnergy E p) K]
    exact u2.trans bnd
  have Qp : 0 < Q := (div_pos (sq_pos_of_pos Up) Kp).trans_le Qa
  have hi : U^2 ≤ K * Q := by
    exact ((div_le_iff₀ Kp).1 Qa).trans_eq (mul_comm Q K)
  have lo : Q ≤ U^2 := by
    have h : Real.sqrt Q ≤ U := by
      apply le_csInf neV
      rintro _ ⟨p, hp, rfl⟩
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.exp_pos _).le.trans (fl p hp))).mp
      rw [Real.sq_sqrt Qp.le]
      exact (csInf_le bq ⟨p, hp, rfl⟩).trans
        (fixedCell_l2_sq_le_sup_sq hE.isCompact hE.measurableSet p)
    rw [← Real.sq_sqrt Qp.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have llo := Real.log_le_log Qp lo
  have lhi := Real.log_le_log (sq_pos_of_pos Up) hi
  rw [Real.log_pow] at llo
  rw [Real.log_pow, Real.log_mul Kp.ne' Qp.ne'] at lhi
  norm_num at llo lhi
  refine ⟨Up, Qp, (Real.le_log_iff_exp_le Up).2 loU, Real.log_nonpos Up.le Uone, ?_, ?_⟩
  · unfold fixedCellPrintedT
    change 0 ≤ Real.log U - Real.log Q / 2
    linarith only [llo]
  · unfold fixedCellPrintedT
    change Real.log U - Real.log Q / 2 ≤ Real.log K / 2
    linarith only [lhi]

end C181Broader
