/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call39MatrixInterpolation
public import LeanPool.C173.C173Call39NativeModalSynthesis
public import LeanPool.C173.C173HarmonicGraphReadout
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The native modal sum specialized to the actual adjacency eigenbasis
of a regular graph, at arbitrary dates and either transformed flag. -/

@[expose] public section
noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace C173.Hierarchy

open RootDensity (harmonicGraphMatrix)

variable {U Ω : Type} [MeasurableSpace Ω]

/-- Actual real adjacency matrix is Hermitian. -/
theorem adjacency_hermitian (G : SimpleGraph U) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix)

variable [Fintype U] [DecidableEq U]

/-- The actual rate over an adjacency eigenvalue of a regular graph. -/
def hierarchyRate (α κ : ℝ) (d : ℕ) (z : ℝ) : ℝ :=
  α + κ*((d:ℝ)-z)

/-- Exact real spectral function for two physical transformed flags.
The rate factors here write T K^(a+b-1) without negative-power notation. -/
def hierarchySpectralKernel (α κ T : ℝ) (d a b : ℕ) (s t z : ℝ) : ℝ :=
  let r := hierarchyRate α κ d z
  r^a * (r^b * ((T/r)*Real.exp (-r*|t-s|)))

/-- Exact harmonic stiffness expressed in the regular graph's own
adjacency matrix; no shared spectrum assumption. -/
theorem regular_stiffness_eq_adjacency (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (α κ : ℝ) :
    harmonicGraphMatrix G α κ =
      α • (1 : Matrix U U ℝ) + κ • ((d:ℝ) • 1 - G.adjMatrix ℝ) := by
  have hdeg : G.degMatrix ℝ = (d:ℝ) • (1 : Matrix U U ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [SimpleGraph.degMatrix, hd i]
    · simp [SimpleGraph.degMatrix, hij]
  rw [harmonicGraphMatrix, SimpleGraph.lapMatrix, hdeg]

/-- Columns of the actual adjacency eigenvector unitary, as spatial modes. -/
def adjacencyMode (G : SimpleGraph U) [DecidableRel G.Adj] (j : U) : U → ℝ :=
  ((adjacency_hermitian G).eigenvectorBasis j).ofLp

/-- Orthonormality of the actual modal columns. -/
theorem adjacencyMode_gram (G : SimpleGraph U) [DecidableRel G.Adj] (i j : U) :
    adjacencyMode G i ⬝ᵥ adjacencyMode G j = if i = j then 1 else 0 := by
  let W := (adjacency_hermitian G).eigenvectorUnitary
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self W) i) j
  change (star (↑W : Matrix U U ℝ) * (↑W : Matrix U U ℝ)) i j =
    (1 : Matrix U U ℝ) i j at h
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, W, Matrix.IsHermitian.eigenvectorUnitary_apply, adjacencyMode,
    Matrix.one_apply, dotProduct] using h

/-- The physical regular stiffness acts on these modes at the native rate. -/
theorem adjacencyMode_stiffness_eigen (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (α κ : ℝ) (i : U) :
    harmonicGraphMatrix G α κ *ᵥ adjacencyMode G i =
      hierarchyRate α κ d ((adjacency_hermitian G).eigenvalues i) • adjacencyMode G i := by
  rw [regular_stiffness_eq_adjacency G hd]
  have he := (adjacency_hermitian G).mulVec_eigenvectorBasis i
  change G.adjMatrix ℝ *ᵥ adjacencyMode G i =
    (adjacency_hermitian G).eigenvalues i • adjacencyMode G i at he
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he]
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hierarchyRate]
  ring

/-- All actual eigenmode rates are positive, by stiffness positivity and
the proved unit Gram diagonal. -/
theorem adjacencyMode_rate_pos (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (i : U) :
    0 < hierarchyRate α κ d ((adjacency_hermitian G).eigenvalues i) := by
  have hn : adjacencyMode G i ≠ 0 := by
    intro hz
    have h := adjacencyMode_gram G i i
    simp [hz] at h
  have hp := (RootDensity.harmonicGraphMatrix_posDef G hα hκ).dotProduct_mulVec_pos hn
  rw [star_trivial, adjacencyMode_stiffness_eigen G hd, dotProduct_smul, adjacencyMode_gram G,
    ite_eq_left rfl, smul_eq_mul, mul_one] at hp
  exact hp

private theorem mode_pow {K : Matrix U U ℝ} {v : U → ℝ} {r : ℝ}
    (h : K *ᵥ v = r • v) (a : ℕ) : K^a *ᵥ v = r^a • v := by
  induction a with
  | zero => simp
  | succ a ha =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, h, smul_smul, pow_succ]

private theorem unitary_resolve (G : SimpleGraph U) [DecidableRel G.Adj]
    (x : U → ℝ) :
    (↑(adjacency_hermitian G).eigenvectorUnitary : Matrix U U ℝ) *ᵥ
      (fun j ↦ Call27.linearMode (adjacencyMode G j) x) = x := by
  let W := (adjacency_hermitian G).eigenvectorUnitary
  have hmode : (fun j ↦ Call27.linearMode (adjacencyMode G j) x) =
      (star (↑W : Matrix U U ℝ)) *ᵥ x := by
    funext j
    simp only [Call27.linearMode, Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, W,
      Matrix.IsHermitian.eigenvectorUnitary_apply, adjacencyMode]
  have hW : (↑W : Matrix U U ℝ) * star (↑W : Matrix U U ℝ) = 1 :=
    Unitary.mul_star_self_of_mem W.property
  change (↑W : Matrix U U ℝ) *ᵥ (fun j ↦ Call27.linearMode (adjacencyMode G j) x) = x
  rw [hmode, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]

private theorem modal_eval_after_transform (G : SimpleGraph U)
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    (α κ : ℝ) (a : ℕ) (M : Matrix U U ℝ) (x : U → ℝ) (i : U) :
    (M *ᵥ ((harmonicGraphMatrix G α κ)^a *ᵥ x)) i =
      ∑ j, ((M * (↑(adjacency_hermitian G).eigenvectorUnitary : Matrix U U ℝ)) i j *
        (hierarchyRate α κ d ((adjacency_hermitian G).eigenvalues j))^a) *
        Call27.linearMode (adjacencyMode G j) x := by
  let W := (↑(adjacency_hermitian G).eigenvectorUnitary : Matrix U U ℝ)
  let K := harmonicGraphMatrix G α κ
  let rate (j : U) := hierarchyRate α κ d ((adjacency_hermitian G).eigenvalues j)
  let Y := fun j ↦ Call27.linearMode (adjacencyMode G j) x
  have he : K^a * W = W * Matrix.diagonal (fun j ↦ rate j ^ a) := by
    ext p q
    have hx := congrFun (mode_pow (adjacencyMode_stiffness_eigen G hd α κ q) a) p
    change (K^a *ᵥ adjacencyMode G q) p = rate q ^ a * adjacencyMode G q p at hx
    rw [Matrix.mul_diagonal]
    change (K^a * W) p q = W p q * rate q ^ a
    rw [Matrix.mul_apply, show (∑ k, (K^a) p k * W k q) =
      (K^a *ᵥ adjacencyMode G q) p from by
        simp only [W, Matrix.IsHermitian.eigenvectorUnitary_apply, adjacencyMode,
          Matrix.mulVec, dotProduct], hx, mul_comm]
    rfl
  have hx : W *ᵥ Y = x := unitary_resolve G x
  change (M *ᵥ (K^a *ᵥ x)) i = _
  conv_lhs => rw [← hx]
  rw [Matrix.mulVec_mulVec Y (K^a) W, he, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]

private theorem cfc_cov_entry (G : SimpleGraph U) [DecidableRel G.Adj]
    (M L : Matrix U U ℝ) (f : ℝ → ℝ) (i j : U) :
    (M * (adjacency_hermitian G).cfc f * L.transpose) i j =
      ∑ e, (M * (↑(adjacency_hermitian G).eigenvectorUnitary : Matrix U U ℝ)) i e *
        ((L * (↑(adjacency_hermitian G).eigenvectorUnitary : Matrix U U ℝ)) j e *
          f ((adjacency_hermitian G).eigenvalues e)) := by
  let W := (↑(adjacency_hermitian G).eigenvectorUnitary : Matrix U U ℝ)
  let D := Matrix.diagonal fun e ↦ f ((adjacency_hermitian G).eigenvalues e)
  have hA : (adjacency_hermitian G).cfc f = W * D * W.transpose := by
    rw [Matrix.IsHermitian.cfc]
    rfl
  have he : M * (adjacency_hermitian G).cfc f * L.transpose =
      ((M*W)*D) * (L*W).transpose := by
    rw [hA, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  change _ = (M * W) i e * ((L * W) j e * f ((adjacency_hermitian G).eigenvalues e))
  ring

/-- Exact native covariance of any two output rows applied to the original
K-transformed physical states at actual dates. In particular M,L may be
the actual global dark projector after matrix commutation. -/
theorem native_regular_modal_covariance {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph U) [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (M L : Matrix U U ℝ) (a b : ℕ) (i j : U) {s t : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    cov[fun w ↦ (M *ᵥ ((harmonicGraphMatrix G α κ)^a *ᵥ path.state s w)) i,
      fun w ↦ (L *ᵥ ((harmonicGraphMatrix G α κ)^b *ᵥ path.state t w)) j; P] =
      (M * (adjacency_hermitian G).cfc (hierarchySpectralKernel α κ T d a b s t) *
        L.transpose) i j := by
  let W := (↑(adjacency_hermitian G).eigenvectorUnitary : Matrix U U ℝ)
  let rate (k : U) := hierarchyRate α κ d ((adjacency_hermitian G).eigenvalues k)
  have hG (k l : U) := adjacencyMode_gram G k l
  have hE (k : U) := adjacencyMode_stiffness_eigen G hd α κ k
  have hP (k : U) := adjacencyMode_rate_pos G hd hα hκ k
  have hK := RootDensity.harmonicGraphMatrix_posDef G hα hκ
  simp_rw [modal_eval_after_transform G hd]
  rw [Call39.native_spectral_sum_covariance _ hK hT path hind hH (adjacencyMode G) rate
    hE hP hG (fun k ↦ (M*W) i k*(rate k)^a) (fun k ↦ (L*W) j k*(rate k)^b) hs ht,
    cfc_cov_entry]
  apply Finset.sum_congr rfl
  intro k _
  unfold hierarchySpectralKernel rate
  dsimp only
  ring

end C173.Hierarchy
