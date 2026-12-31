/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntSparseCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.IntSparse.Decay
import LeanPool.FPPFluctuations.Lattice.IntSparse.Dyadic
import LeanPool.FPPFluctuations.Lattice.IntSparse.Probability
import LeanPool.FPPFluctuations.Lattice.IntSparse.Visits
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-! The independent-layer sparse lemma from intrinsic.tex, lines 466–483. -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

private noncomputable def sparseVisitCount (D : ℕ) (v : ℝ) : ℕ := ⌈(D : ℝ) / v ^ 3⌉₊

private theorem sparse_le_visitCount_mul (D : ℕ) {v : ℝ} (hv : 0 < v) :
    (D : ℝ) ≤ sparseVisitCount D v * v ^ 3 :=
  (div_le_iff₀ (pow_pos hv _)).mp (Nat.le_ceil _)

private theorem sparse_measure_dyadic_bad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k d : ℕ} {Z : Fin k → Ω → ℤ → ℝ} (hI : iIndepFun Z P) {A b θ v : ℝ}
    (hA : 0 < A) (hv : 1 ≤ v) (hk : k ≤ 2 ^ d)
    (htail : ∀ j i (w : ℝ), 1 ≤ w →
      P {ω | w < Z j ω i} ≤ ENNReal.ofReal (A * Real.exp (-(b * w ^ θ))))
    (habsorb : (32 * v ^ 3) ^ 2 * (A * Real.exp (-(b * v ^ θ))) ≤
      Real.exp (-(b / 2 * v ^ θ))) :
    P (intSparseBad Z (sparseVisitCount (2 ^ d) v) (2 ^ d) v) ≤
      ENNReal.ofReal (Real.exp (-(b / 2 * ((sparseVisitCount (2 ^ d) v : ℝ) * v ^ θ)))) := by
  let D : ℕ := 2 ^ d
  let l := sparseVisitCount D v
  let q := A * Real.exp (-(b * v ^ θ))
  have hvpos := zero_lt_one.trans_le hv
  have hv3 : 0 < v ^ 3 := pow_pos hvpos _
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  have hl : 0 < l := Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using div_pos hD hv3)
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hbudget : (D : ℝ) ≤ l * v ^ 3 := sparse_le_visitCount_mul D hvpos
  have hratio : (D : ℝ) / l ≤ v ^ 3 := (div_le_iff₀ hl').mpr (by simpa only [mul_comm] using
    hbudget)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  refine (int_sparse_measure_bad_le P hI hq (fun j i ↦ htail j i v hv) hl hk).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hbase : 32 * (D : ℝ) / l ≤ 32 * v ^ 3 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio (by norm_num)
  calc
    _ ≤ ((32 * v ^ 3) ^ 2 * q) ^ l := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 2) hq) _
    _ ≤ Real.exp (-(b / 2 * v ^ θ)) ^ l :=
      pow_le_pow_left₀ (by positivity) habsorb _
    _ = Real.exp (-(b / 2 * ((l : ℝ) * v ^ θ))) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring

private theorem sparse_path_sum_of_good {Ω : Type*} {k d : ℕ} (Z : Fin k → Ω → ℤ → ℝ)
    (ω : Ω) (hZ : ∀ j i, 0 ≤ Z j ω i) (a : Fin (k + 1) → ℤ) (ha : a 0 = 0)
    (hd : intVariation a ≤ 2 ^ d) {V : ℝ} (hV : 0 < V)
    (hgood : ∀ m : ℕ, ω ∉ intSparseBad Z (sparseVisitCount (2 ^ d) (V * 2 ^ m))
      (2 ^ d) (V * 2 ^ m)) :
    (∑ j : Fin k, Z j ω (a j.castSucc)) ≤ V * k + 4 * ((2 : ℝ) ^ d) / V ^ 2 := by
  classical
  have hcount (m : ℕ) :
      ((Finset.univ.filter (fun j : Fin k ↦ V * 2 ^ m < Z j ω (a j.castSucc))).card : ℝ) ≤
        ((2 ^ d : ℕ) : ℝ) / (V * 2 ^ m) ^ 3 := by
    have hc : (Finset.univ.filter (fun j : Fin k ↦ V * 2 ^ m < Z j ω (a j.castSucc))).card <
        sparseVisitCount (2 ^ d) (V * 2 ^ m) := by
      by_contra! h
      obtain ⟨p, hp, hpos⟩ := int_sparse_exists_visits a ha hd _ h
      apply hgood m
      refine mem_iUnion.mpr ⟨p, mem_iInter.mpr fun j ↦ ?_⟩
      change V * 2 ^ m < Z (p.val.1 j) ω (p.val.2 j)
      rw [hpos]
      exact hp j
    exact (Nat.lt_ceil.mp hc).le
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    int_sparse_sum_le (fun j ↦ Z j ω (a j.castSucc)) (fun j ↦ hZ j _) hV (by positivity) hcount

theorem int_sparse_layers {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A b θ ε : ℝ} (hA : 0 < A) (hb : 0 < b) (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ Z : Fin k → Ω → ℤ → ℝ, (∀ j, Measurable (Z j)) →
      iIndepFun Z P → (∀ j i ω, 0 ≤ Z j ω i) →
      (∀ j i (v : ℝ), 1 ≤ v →
        P {ω | v < Z j ω i} ≤ ENNReal.ofReal (A * Real.exp (-(b * v ^ θ)))) →
      P {ω | ∃ a : Fin (k + 1) → ℤ, a 0 = 0 ∧
        C * k + ε * intVariation a < ∑ j : Fin k, Z j ω (a j.castSucc)} ≤ ENNReal.ofReal η := by
  obtain ⟨V₀, hV₀⟩ := int_sparse_eventually_absorb (A := A) hb hθ
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (max V₀ (8 / ε)) (by norm_num : (1 : ℝ) < 2)
  let V : ℝ := 2 ^ M
  have hV : 1 ≤ V := one_le_pow₀ (by norm_num)
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hsmall : 8 / V ^ 2 ≤ ε := by
    have hV' : 8 / ε ≤ V := (le_max_right V₀ _).trans hM.le
    have hsq : V ≤ V ^ 2 := by simpa only [pow_two] using le_mul_of_one_le_right hVpos.le hV
    exact (div_le_iff₀ (pow_pos hVpos _)).mpr (by
      have hh := (div_le_iff₀ hε).mp (hV'.trans hsq)
      simpa only [mul_comm] using hh)
  have hlevel (m : ℕ) : (2 : ℝ) ^ m ≤ V * 2 ^ m :=
    le_mul_of_one_le_left (by positivity) hV
  have hVlevel (m : ℕ) : V ≤ V * 2 ^ m :=
    le_mul_of_one_le_right hVpos.le (one_le_pow₀ (by norm_num))
  obtain ⟨r, hr, hr1, hgeom⟩ := int_sparse_exists_geometric_bound hb hθ
  refine ⟨V + ε, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨d₀, hunion⟩ := int_sparse_geometric_union_le hr hr1 hη
  refine ⟨2 ^ d₀, fun k hk Z _hZ hI hn htail ↦ ?_⟩
  let E (d m : ℕ) : Set Ω := if k ≤ 2 ^ d then
    intSparseBad Z (sparseVisitCount (2 ^ d) (V * 2 ^ m)) (2 ^ d) (V * 2 ^ m) else ∅
  have hE (d m : ℕ) : P (E d m) ≤ ENNReal.ofReal (r ^ d * r ^ m) := by
    by_cases h : k ≤ 2 ^ d
    · change P (if k ≤ 2 ^ d then _ else ∅) ≤ _
      rw [ite_eq_left h]
      have hv : V₀ ≤ V * 2 ^ m := ((le_max_left V₀ _).trans hM.le).trans (hVlevel m)
      have hv1 := hV.trans (hVlevel m)
      have hvpos := zero_lt_one.trans_le hv1
      have hl : 0 < sparseVisitCount (2 ^ d) (V * 2 ^ m) := by
        apply Nat.lt_ceil.mpr
        simpa only [Nat.cast_zero] using
          div_pos (by positivity : 0 < ((2 ^ d : ℕ) : ℝ)) (pow_pos hvpos 3)
      have hbudget := sparse_le_visitCount_mul (2 ^ d) hvpos
      push_cast at hbudget
      exact (sparse_measure_dyadic_bad P hI hA hv1 h htail (hV₀ _ hv hv1)).trans
        (ENNReal.ofReal_le_ofReal (hgeom d m _ _ hl (hlevel m) hbudget))
    · simp [E, h]
  refine (measure_mono ?_).trans (hunion P E hE)
  rintro ω ⟨a, ha, hbad⟩
  have hkpos : 0 < k := (pow_pos (by decide : 0 < (2 : ℕ)) d₀).trans_le hk
  obtain ⟨d, hd, hd'⟩ := int_sparse_exists_dyadic (k + intVariation a) (by omega)
  have hkd : k ≤ 2 ^ d := by omega
  have hd₀ : d₀ ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hk.trans hkd)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hd₀
  by_contra hmem
  have hgood (m : ℕ) : ω ∉ intSparseBad Z (sparseVisitCount (2 ^ d) (V * 2 ^ m))
      (2 ^ d) (V * 2 ^ m) := by
    intro hm
    apply hmem
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨m, ?_⟩⟩
    have he : j + d₀ = d := by omega
    rw [he]
    change ω ∈ (if k ≤ 2 ^ d then _ else ∅)
    rw [ite_eq_left hkd]
    exact hm
  have hsum := sparse_path_sum_of_good Z ω (fun j i ↦ hn j i ω) a ha (by omega : intVariation a ≤
    2 ^ d)
    hVpos hgood
  have hdreal : (2 : ℝ) ^ d ≤ 2 * ((k : ℝ) + intVariation a) := by exact_mod_cast hd'.le
  have htailbound : 4 * (2 : ℝ) ^ d / V ^ 2 ≤ ε * ((k : ℝ) + intVariation a) := by
    calc
      _ ≤ 4 * (2 * ((k : ℝ) + intVariation a)) / V ^ 2 := by gcongr
      _ = (8 / V ^ 2) * ((k : ℝ) + intVariation a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  linarith only [hsum, hbad, htailbound]

end FPPLattice
