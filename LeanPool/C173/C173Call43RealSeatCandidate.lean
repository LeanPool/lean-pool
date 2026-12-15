/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call43CastReadback
public import LeanPool.C173.C173Call38NativeCovariance
import LeanPool.C173.C173NativeHarmonicLinearBlock
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! # Native real-matrix seating for the exact Rook–Shrikhande projectors -/
@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal
noncomputable section
namespace C173.Call43
open C173.Call38

private theorem finSum_eq_finset {n : ℕ} (f : Fin n → ℝ) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [finSum, List.ofFn_succ, List.sum_cons]
    exact congrArg (fun x ↦ f 0 + x) (ih (fun i ↦ f i.succ))

private theorem hsixteenth : (16 : ℝ) * (1/16) = 1 := by norm_num

/-- The checked finite cast expression is exactly the Mathlib stiffness. -/
theorem real_stiffness_entry (G : PairGraph) (α κ : ℝ) (i j : Site) :
    stiffness G α κ i j = pairStiffness G α κ i j := rfl

/-- The checked column is the original Call 38 real column. -/
theorem real_column_entry (G : PairGraph) (b : Bool) (i j : Site) :
    column (1/16 : ℝ) G b i j = darkColumn G b i j := by
  cases b <;> simp [column, proj, darkColumn, div_eq_mul_inv, mul_comm]

/-- Real matrix eigen premise for the actual two native graph tables. -/
theorem real_column_eigen (G : PairGraph) (α κ : ℝ) (b : Bool) (i : Site) :
    pairStiffness G α κ *ᵥ darkColumn G b i = darkRate α κ b • darkColumn G b i := by
  funext j
  simpa only [contract, finSum_eq_finset, real_stiffness_entry, real_column_entry, rate, darkRate,
    mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using column_eigen (1/16 : ℝ) G α κ b i j

/-- Real Gram premise for the actual two native graph tables. -/
theorem real_column_gram (G : PairGraph) (b c : Bool) (i j : Site) :
    darkColumn G b i ⬝ᵥ darkColumn G c j = darkGram G b c i j := by
  simpa only [finSum_eq_finset, real_column_entry, darkGram, dotProduct] using
    column_gram (1/16 : ℝ) hsixteenth G b c i j

/-- Real row sum, with the full bright mode retained. -/
theorem real_stiffness_rows (G : PairGraph) (α κ : ℝ) (i : Site) :
    ∑ j, pairStiffness G α κ i j = α := by
  simpa only [finSum_eq_finset, real_stiffness_entry] using stiffness_rows G α κ i

/-- Real transformed state evaluation, with the original Fin 2 flags. -/
theorem real_transformed_bind (G : PairGraph) (α κ : ℝ) (a : Fin 2) (i : Site) (x : Site → ℝ) :
    literalDarkLeg G α κ a x i =
       darkRate α κ true ^ a.val * Call27.linearMode (darkColumn G true i) x +
       darkRate α κ false ^ a.val * Call27.linearMode (darkColumn G false i) x := by
  have hd (j : Site) : dark (1/16 : ℝ) x j = darkState x j := by
    simp [dark, darkState, finSum_eq_finset, div_eq_mul_inv, mul_comm]
  fin_cases a
  · have h := transformed_dark_readback (1/16 : ℝ) hsixteenth G α κ false x i
    simp only [contract, hd, finSum_eq_finset, real_column_entry] at h
    simpa [literalDarkLeg, Call27.linearMode] using h
  · have h := transformed_dark_readback (1/16 : ℝ) hsixteenth G α κ true x i
    simp only [contract, hd, finSum_eq_finset, real_column_entry, real_stiffness_entry] at h
    simpa [literalDarkLeg, rate, darkRate, mulVec, dotProduct, Call27.linearMode] using h

/-- At any pair of physical dates, the readback coefficients in the I/A/J basis. -/
theorem real_dark_covariance_IAJ (G : PairGraph) (α κ T s t : ℝ)
    (a b : Fin 2) (i j : Site) :
    darkCovEntry G α κ T s t a b i j =
      let p := temporal T (darkRate α κ true) s t a b
      let m := temporal T (darkRate α κ false) s t a b
      (p+m)/2 * (Call38.diag i j : ℝ) + (p-m)/4 * (A G i j : ℝ) + (m-2*p)/16 := by
  dsimp
  rw [darkCovEntry]
  have h := covariance_IAJ (1/16 : ℝ) (temporal T (darkRate α κ true) s t a b)
    (temporal T (darkRate α κ false) s t a b) G i j
  rw [real_column_entry, real_column_entry] at h
  rw [h]
  ring

/-- Time-zero untransformed covariance, the I/A/J handoff for the
degree-four static classifier. -/
theorem real_static_covariance_IAJ (G : PairGraph) (α κ T : ℝ) (i j : Site) :
    darkCovEntry G α κ T 0 0 0 0 i j =
      let p := T/(α+4*κ)
      let m := T/(α+8*κ)
      (p+m)/2 * (Call38.diag i j : ℝ) + (p-m)/4 * (A G i j : ℝ) + (m-2*p)/16 := by
  rw [real_dark_covariance_IAJ]
  norm_num [temporal, darkRate]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Native square-integrability of an actual modal column evaluation. -/
theorem native_column_memLp (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (b : Bool) (i : Site) (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) :
    MemLp (fun w ↦ Call27.linearMode (darkColumn G b i) (path.state s w)) 2 P :=
  ((native_harmonic_linear_block _ hK hT path hind hH
    (fun _ : Bool ↦ darkColumn G b i) (fun _ ↦ s) (fun _ ↦ hs)).eval true).memLp_two

/-- Actual native transformed dark covariance with the Call 38 deterministic
and moment premises now constructed by the caller, not left as assumptions. -/
theorem native_pair_dark_covariance (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b : Fin 2) (i j : Site) {s t : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    cov[fun w ↦ literalDarkLeg G α κ a (path.state s w) i,
        fun w ↦ literalDarkLeg G α κ b (path.state t w) j; P] =
      darkCovEntry G α κ T s t a b i j :=
  native_transformed_dark_covariance G hK hα hκ hT path hind hH
    (real_column_eigen G α κ) (real_column_gram G) (real_transformed_bind G α κ)
    (native_column_memLp G hK hT path hind hH) a b i j hs ht

end C173.Call43
