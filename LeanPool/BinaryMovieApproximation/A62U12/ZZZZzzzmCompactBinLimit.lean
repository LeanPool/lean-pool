/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzlRegularGates

/-! Supports the binary-movie formalization, beginning with `wet_a_cont`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => wetPass C b g hg
theorem wet_a_cont (i : Inside b) : Continuous (fun s => (P s).a i) := by
  apply continuous_finsetSum;intro j _
  change Continuous (fun s => (if b j then 0 else C.π j*(smoothRival C s).rate j i)*wet s (g j i))
  cases hj : b j <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · exact (continuous_const.mul (smooth_rate_cont C j i)).mul (wet_cont _)
  · simpa using (continuous_const (X:=ℝ) (y:=(0:ℝ)))
theorem wet_q_cont (i j : Inside b) : Continuous (fun s => (P s).q i j) := smooth_rate_cont C i j
theorem wet_out_cont (i : Inside b) (e : X) : Continuous (fun s => (P s).out i e) := by
  change Continuous (fun s => if b e then 0 else (smoothRival C s).rate i e)
  cases h : b e <;>
    simpa [h] using
      (by
        first
        | exact smooth_rate_cont C i e
        | exact (continuous_const (y := (0 : ℝ)) (X := ℝ)))
theorem wet_matrix_cont : Continuous (fun s => killedQ (P s)) := by
  apply continuous_matrix;intro i j
  have c : Continuous (fun s => loss (P s) i) :=
    (continuous_finsetSum _ fun j _ => wet_q_cont C b g hg i j).add (continuous_finsetSum _ fun e _
      => wet_out_cont C b g hg i e)
  change Continuous (fun s => (P s).q i j-(if i=j then loss (P s) i else 0))
  by_cases h : i=j
  · simp only [ite_eq_left h];exact (wet_q_cont C b g hg i j).sub c
  · simp only [ite_eq_right h];exact (wet_q_cont C b g hg i j).sub continuous_const
theorem wet_density_cont (a : Inside b → X → ℝ) :
    Continuous
      (fun st : ℝ × ℝ => successDensity (P st.1) (fun i e => wet st.1 (a i e)) st.2) := by
  have m : Continuous (fun st : ℝ × ℝ => propM (killedQ (P st.1)) st.2) :=
    exp_continuous.comp (continuous_snd.smul ((wet_matrix_cont C b g hg).comp continuous_fst))
  have c (i : Inside b) : Continuous (fun st : ℝ × ℝ => ageRow (P st.1) st.2 i) :=
    continuous_finsetSum _ fun j _ =>
      ((wet_a_cont C b g hg j).comp continuous_fst).mul (m.matrix_elem j i)
  exact
    continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun e _ =>
        ((c i).mul ((wet_out_cont C b g hg i e).comp continuous_fst)).mul
          ((wet_cont _).comp continuous_fst)
theorem wet_bin_cont (a : Inside b → X → ℝ) (l r : ℝ) (hl : l ≤ r) :
    Continuous (fun s => ∫ t in l..r, successDensity (P s) (fun i e => wet s (a i e)) t) := by
  simp_rw [intervalIntegral.integral_of_le hl, ← integral_Icc_eq_integral_Ioc]
  exact
    continuous_parametric_integral_of_continuous (wet_density_cont C b g hg a) isCompact_Icc
theorem wet_pass_zero : P 0=palmPass C b g hg := by simp [wetPass,smooth_zero,wet]
end A62U12.Ideal
