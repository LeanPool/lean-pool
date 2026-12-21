/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzpScoreJets

/-! Supports the binary-movie formalization, beginning with `polyAt`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Evaluate the quadratic encoded by the three coefficients at state `i` and argument `g`. -/
def polyAt (g : ℝ) (v : JetSite X → ℝ) (i : X) := v ⟨i,0⟩ + g*v ⟨i,1⟩ + g^2*v ⟨i,2⟩
/-- Jump matrix into state `j` translating the accumulated score by that edge’s current. -/
def jumpJet (j : X) : Mat (JetSite X) := fun x y =>
  if y.1=j then C.rate x.1 j*shiftJet (currentScore C x.1 j) x.2 y.2 else 0
theorem block_action (B : X → Mat (Fin 3)) (v : JetSite X → ℝ) (i : X) (k : Fin 3) :
    testM (blockDiagonal' B) v ⟨i,k⟩=testM (B i) (fun j => v ⟨i,j⟩) k := by
  simp only [testM,Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro r _ h;apply Finset.sum_eq_zero;intro j _;simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
  · simp
theorem poly_still_action (t g : ℝ) (v : JetSite X → ℝ) (i : X) :
    polyAt g (testM (propM (stillGen C) t) v) i=
    Real.exp (-exits C i*t)*polyAt (g-exitSlope C i*t) v i := by
  rw [still_flow]
  simp only [polyAt,block_action]
  simp [testM,shiftJet,Fin.sum_univ_succ];ring
theorem jump_action (i j : X) (v : JetSite X → ℝ) (k : Fin 3) :
    testM (jumpJet C j) v ⟨i,k⟩=C.rate i j*testM (shiftJet
      (currentScore C i j)) (fun l => v ⟨j,l⟩) k := by
  simp only [testM,Fintype.sum_sigma,jumpJet,ite_mul,zero_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ h;simp [h]
  · simp
theorem poly_jump_action (g : ℝ) (v : JetSite X → ℝ) (i j : X) :
    polyAt g (testM (jumpJet C j) v) i=C.rate i j*polyAt (g+currentScore C i j) v j := by
  simp only [polyAt,jump_action]
  simp [shiftJet,testM,Fin.sum_univ_succ];ring
/-- Density in the observed inter-jump gaps and discrete successor states;
r is the unspent part of the deterministic horizon after the last jump. -/
def horizonD (θ : ℝ) (r : ℝ) : X→List (ℝ×X)→ℝ
  | i,[] => Real.exp (-(exits C i+θ*exitSlope C i)*r)
  | i,(d,j)::l => Real.exp (-(exits C i+θ*exitSlope C i)*d)*perturbed C θ i j*horizonD θ r j l
/-- Accumulated current score of a route, including waiting-time slopes and its terminal
residual interval. -/
def horizonS (r : ℝ) : X→List (ℝ×X)→ℝ
  | i,[] => -exitSlope C i*r
  | i,(d,j)::l => -exitSlope C i*d+currentScore C i j+horizonS r j l
omit [DecidableEq X] in
theorem horizon_deriv (r : ℝ) (i : X) (l : List (ℝ × X)) :
    HasDerivAt (fun θ => horizonD C θ r i l) (horizonD C 0 r i l*horizonS C r i l) 0 := by
  have silent (t : ℝ) (x : X) := (((((hasDerivAt_id (0:ℝ)).mul_const (exitSlope C x)).const_add
    (exits C x)).neg).mul_const t).exp
  induction l generalizing i with
  | nil =>
    convert silent r i using 1 <;> first | rfl | (simp [horizonD,horizonS])
  | cons a l ih =>
    rcases a with ⟨d,j⟩
    have hj := ((((hasDerivAt_id (0:ℝ)).mul_const (currentScore C i j)).const_add 1).const_mul
      (C.rate i j))
    convert ((silent d i).mul hj).mul (ih
      j) using 1 <;> first | rfl | (simp [horizonD,horizonS,perturbed];ring)
/-- Indicator of the specified terminal polynomial degree. -/
def terminalJet (k : Fin 3) (x : JetSite X) : ℝ := if x.2=k then 1 else 0
omit [Fintype X] [DecidableEq X] in
theorem poly_terminal (g : ℝ) (i : X) (k : Fin 3) :
    polyAt g (terminalJet k) i=g^k.val := by
  fin_cases k <;> simp [polyAt,terminalJet]
omit [DecidableEq X] in
theorem test_product (A B : Mat (JetSite X)) (v : JetSite X → ℝ) : testM (A*B) v=testM A
    (testM B v) := funext (test_mul A B v)
theorem scored_route (g r : ℝ) (ls : List (ℝ × X)) (k : Fin 3) (i : X) :
    polyAt g (testM (stratumM (stillGen C) (jumpJet C) r ls) (terminalJet k)) i=
    horizonD C 0 r i ls*(g+horizonS C r i ls)^k.val := by
  induction ls generalizing g i with
  | nil => rw [stratumM,poly_still_action,poly_terminal];simp [horizonD,horizonS,sub_eq_add_neg]
  | cons a l ih =>
    rcases a with ⟨d,j⟩
    simp only [stratumM, test_product,poly_still_action,poly_jump_action,ih,horizonD,
        horizonS,perturbed,zero_mul,add_zero,mul_one]
    rw [show g-exitSlope C i*d+currentScore C i j+horizonS C r j l=g+(-exitSlope C i*d+currentScore
      C i j+horizonS C r j l) by ring];ring
end A62U12.Ideal
