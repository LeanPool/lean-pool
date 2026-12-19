/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

-- Import paths adapted for Lean Pool; local option overrides removed.
-- Lean Pool also streamlined proof elaboration in this file.

public import LeanPool.HyperellipticCurves.Log.Ftau.FtauBasic

import LeanPool.HyperellipticCurves.ForMathlib.Polynomial

/-!
# The chart-class layer of the translated law (blueprint `thm:Ftau-assoc`)

The **chart-class layer** of the translated law, consumed by `thm:chart-mem` and the chart
identifications:

* `ChabautyColeman.chartClass`: the Jacobian class of the chart datum at a polydisk point,
  with its congruence and presentation API (`ChabautyColeman.chartClass_congr`,
  `ChabautyColeman.chartClass_eq`) and the negated `τ`-class
  `ChabautyColeman.tauClassNeg`;
* `ChabautyColeman.map_residue_eval_eq`: evaluation commutes with passing to the residue
  field at a polydisk point.

The associativity and commutativity of `F_τ` themselves are established at the fold
(`ChabautyColeman.ftauFoldFGL`, via the fold class engine of
`LeanPool.HyperellipticCurves.Log.Fold.FoldClass`).
-/

@[expose] public section

open Polynomial

namespace ChabautyColeman

section EvalChart

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (IsLocalRing.maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O]

/-- The residues of an evaluated polynomial at a point of the maximal ideal agree with
the residues of its center. -/
theorem map_residue_eval_eq {σ : Type*} [Finite σ] {z : σ → O}
    (hz : ∀ s, z s ∈ maximalIdeal O) (P : Polynomial (MvPowerSeries σ O)) :
    (P.map (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz))).map (residue O)
      = (P.map (MvPowerSeries.constantCoeff : MvPowerSeries σ O →+* O)).map
        (residue O) := by
  ext k
  simp only [Polynomial.coeff_map, MvPSeries.evalRingHom_apply]
  have hmem := MvPSeries.eval_sub_constantCoeff_mem (MvPSeries.hasEval_of_mem hz) hz
    (P.coeff k)
  have h0 : residue O (MvPSeries.eval z (P.coeff k)
      - MvPowerSeries.constantCoeff (P.coeff k)) = 0 :=
    (residue_eq_zero_iff _).mpr hmem
  rwa [map_sub, sub_eq_zero] at h0

variable [IsDomain O] {n : ℕ} {f u v w c₁ c₂ : O[X]}
  (hu : u.Monic) (hne : u.natDegree = n) (hv : v.degree < u.degree)
  (hw : v ^ 2 - f = u * w) (hbez : c₁ * u + c₂ * (2 * v) = 1)
  [NeZero (2 : FractionRing O)]
  [Fact (Odd (f.map (algebraMap O (FractionRing O))).natDegree)]
  [Fact (Squarefree (f.map (algebraMap O (FractionRing O))))]

/-- The class represented by the disk chart at a point of the polydisk: the Mumford
ideal of the evaluated chart datum, in the class group over the fraction field. -/
noncomputable def chartClass {z : Fin n → O} (hz : ∀ j, z j ∈ maximalIdeal O) :
    ClassGroup (HypRing (FractionRing O) (f.map (algebraMap O (FractionRing O)))) :=
  ClassGroup.mk0 ⟨mumfordIdeal (f.map (algebraMap O (FractionRing O)))
      ((chartU u n).map ((algebraMap O (FractionRing O)).comp
        (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz))))
      ((chartV hu hne.ge hv hw hbez).map ((algebraMap O (FractionRing O)).comp
        (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz)))),
    mumfordIdeal_mem_nonZeroDivisors (f.map (algebraMap O (FractionRing O)))
      (((chartU_monic hu hne.ge).map ((algebraMap O (FractionRing O)).comp
        (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz)))).ne_zero)
      ((chartV hu hne.ge hv hw hbez).map ((algebraMap O (FractionRing O)).comp
        (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz))))⟩

/-- The chart class in the base-change spelling: the evaluated chart datum, mapped to the
fraction field. The presentation of the two parts is supplied as arguments, so that use
sites read off the class without rewriting inside the `mk0` argument (where the
nonzero-divisor proof depends on the polynomial). -/
theorem chartClass_eq {z : Fin n → O} (hz : ∀ j, z j ∈ maximalIdeal O)
    {U V : (FractionRing O)[X]}
    (hU : ((chartU u n).map (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz))).map
      (algebraMap O (FractionRing O)) = U)
    (hV : ((chartV hu hne.ge hv hw hbez).map
      (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz))).map
        (algebraMap O (FractionRing O)) = V) (hUne : U ≠ 0) :
    chartClass hu hne hv hw hbez hz
      = ClassGroup.mk0 ⟨mumfordIdeal (f.map (algebraMap O (FractionRing O))) U V,
        mumfordIdeal_mem_nonZeroDivisors _ hUne V⟩ := by
  rw [chartClass]
  refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
  change mumfordIdeal _ _ _ = mumfordIdeal _ _ _
  rw [← hU, ← hV, Polynomial.map_map, Polynomial.map_map]

/-- The class of the negated `τ`-datum over the fraction field. -/
noncomputable def tauClassNeg :
    ClassGroup (HypRing (FractionRing O) (f.map (algebraMap O (FractionRing O)))) :=
  ClassGroup.mk0 ⟨mumfordIdeal (f.map (algebraMap O (FractionRing O)))
      (u.map (algebraMap O (FractionRing O))) (-(v.map (algebraMap O (FractionRing O)))),
    mumfordIdeal_mem_nonZeroDivisors (f.map (algebraMap O (FractionRing O)))
      (hu.map (algebraMap O (FractionRing O))).ne_zero
      (-(v.map (algebraMap O (FractionRing O))))⟩

/-- Chart classes at equal points are equal (the membership proofs are irrelevant). -/
theorem chartClass_congr {z z' : Fin n → O} (hzz : z = z')
    (hz : ∀ j, z j ∈ maximalIdeal O) (hz' : ∀ j, z' j ∈ maximalIdeal O) :
    chartClass hu hne hv hw hbez hz = chartClass hu hne hv hw hbez hz' := by
  subst hzz
  rfl

omit [IsDomain O] [NeZero (2 : FractionRing O)] in
/-- Evaluating the chart adds the coordinate polynomial to the centre datum. -/
theorem chartU_map_evalRingHom_eq (z : Fin n → O) (hz : ∀ j, z j ∈ maximalIdeal O) :
    (chartU u n).map (MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hz))
      = u + ∑ j : Fin n, Polynomial.C (z j) * Polynomial.X ^ (j : ℕ) := by
  rw [chartU, Polynomial.map_add, Polynomial.map_map, MvPSeries.evalRingHom_comp_C,
    Polynomial.map_id, Polynomial.map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    MvPSeries.evalRingHom_apply, MvPSeries.eval_X]

/-- Reduced Mumford representatives determine their chart coordinates over any
local domain on which the chart can be evaluated. -/
theorem chartClass_injective_of_natDegree
    (hfdeg : (f.map (algebraMap O (FractionRing O))).natDegree = 2 * n + 1)
    {z z' : Fin n → O} (hz : ∀ j, z j ∈ maximalIdeal O)
    (hz' : ∀ j, z' j ∈ maximalIdeal O)
    (h : chartClass hu hne hv hw hbez hz = chartClass hu hne hv hw hbez hz') :
    z = z' := by
  let K := FractionRing O
  let coefficientMap : O →+* K := algebraMap O K
  let evaluation (p : Fin n → O) (hp : ∀ j, p j ∈ maximalIdeal O) :=
    MvPSeries.evalRingHom (MvPSeries.hasEval_of_mem hp)
  let U (p : Fin n → O) (hp : ∀ j, p j ∈ maximalIdeal O) :=
    ((chartU u n).map (evaluation p hp)).map coefficientMap
  let V (p : Fin n → O) (hp : ∀ j, p j ∈ maximalIdeal O) :=
    ((chartV hu hne.ge hv hw hbez).map (evaluation p hp)).map coefficientMap
  have monicU (p) (hp) : (U p hp).Monic := ((chartU_monic hu hne.ge).map _).map coefficientMap
  have reduced (p) (hp) :
      (V p hp).degree < (U p hp).degree ∧
      2 * (U p hp).natDegree < (f.map coefficientMap).natDegree ∧
      U p hp ∣ (V p hp) ^ 2 - f.map coefficientMap := by
    have degreeU : (U p hp).degree = u.degree := by
      dsimp only [U]
      rw [Polynomial.map_map, (chartU_monic hu hne.ge).degree_map, chartU_degree hu hne.ge]
    have natDegreeU : (U p hp).natDegree = n :=
      (natDegree_eq_of_degree_eq degreeU).trans hne
    refine ⟨?_, ?_, ?_⟩
    · rw [degreeU]
      exact Polynomial.degree_map_le.trans_lt
        (Polynomial.degree_map_le.trans_lt (chartV_degree_lt hu hne.ge hv hw hbez))
    · rw [natDegreeU, hfdeg]
      exact Nat.lt_succ_self _
    · have divisibility := Polynomial.map_dvd (coefficientMap.comp (evaluation p hp))
        (chartU_dvd_chartV_sq_sub hu hne.ge hv hw hbez)
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_map,
        RingHom.comp_assoc, MvPSeries.evalRingHom_comp_C, RingHom.comp_id] at divisibility
      simpa only [U, V, Polynomial.map_map] using divisibility
  have classes (p) (hp) := chartClass_eq hu hne hv hw hbez hp
    (U := U p hp) (V := V p hp) rfl rfl (monicU p hp).ne_zero
  obtain ⟨hv₁, hg₁, hd₁⟩ := reduced z hz
  obtain ⟨hv₂, hg₂, hd₂⟩ := reduced z' hz'
  have mappedEqual := (mumfordIdeal_reduced_unique (f.map coefficientMap)
    (monicU z hz) (monicU z' hz') hv₁ hv₂ hg₁ hg₂ hd₁ hd₂
    ((classes z hz).symm.trans (h.trans (classes z' hz')))).1
  have equal := Polynomial.map_injective coefficientMap (IsFractionRing.injective O K) mappedEqual
  change (chartU u n).map (evaluation z hz) = (chartU u n).map (evaluation z' hz') at equal
  rw [chartU_map_evalRingHom_eq z hz, chartU_map_evalRingHom_eq z' hz'] at equal
  funext j
  rw [← Polynomial.coeff_sum_C_mul_X_pow z j, ← Polynomial.coeff_sum_C_mul_X_pow z' j,
    add_left_cancel equal]

end EvalChart

end ChabautyColeman

end
