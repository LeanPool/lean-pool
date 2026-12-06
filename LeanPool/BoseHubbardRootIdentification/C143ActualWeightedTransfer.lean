/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualRootAlgebra
public import LeanPool.BoseHubbardRootIdentification.C143ActualGeneratedLie
public import LeanPool.BoseHubbardRootIdentification.C143ActualFactorialMetricReversal

/-!
# C143: actual weighted Hadamard operation and factor-four transfer

All operators below are the accepted actual endomorphisms of unrestricted
`MvPolynomial (Option V) ℂ`. The graph is the actual graph on `Option V`,
and `adjacency` restricts its adjacency relation to interior vertices.
Real weights may have either sign. Couplings are real; only the explicitly
divided quantities require a nonzero coupling. The actual drift retains
the accepted onsite coefficient U/2.

The source proves the finite-sum algebra in equations (1)--(4) of the copied
derivation plan. Its recipe theorems take an exhibited equality `eval R = b_w`;
they derive the reversed evaluations by the accepted factorial pairing and
uniqueness. There is no new drift/site seed or accessibility premise.

The scalar positive-support recurrence, iteration, interpolation, occupation
selectors, shell, analytic physical jets and word costs are later dependencies.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualWeightedTransfer

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open scoped BigOperators ComplexConjugate

universe u

variable {V : Type u} [Fintype V]

/-- The operator ring carries the Lie bracket given by the commutator. -/
local instance associativeLieRing : LieRing (Op V) :=
  LieRing.ofAssociativeRing

/-- The operator commutator is bilinear over the complex scalars. -/
local instance associativeLieAlgebra : LieAlgebra ℂ (Op V) :=
  LieAlgebra.ofAssociativeAlgebra

attribute [local instance] Classical.propDecidable

/-- Annihilation operator at interior site `i`. -/
def siteA (i : V) : Op V := annihilate (some i)
/-- Creation operator at interior site `i`. -/
def siteC (i : V) : Op V := create (some i)
/-- On-site quartic operator with two creations and two annihilations. -/
def siteK (i : V) : Op V := siteC i ^ 2 * siteA i ^ 2
/-- On-site cubic lowering operator with one creation and two annihilations. -/
def siteD (i : V) : Op V := siteC i * siteA i ^ 2
/-- On-site cubic raising operator with two creations and one annihilation. -/
def siteDPlus (i : V) : Op V := siteC i ^ 2 * siteA i

/-- A finite real weighted sum of actual operators. -/
def weighted (w : V → ℝ) (X : V → Op V) : Op V := ∑ i, (w i : ℂ) • X i

/-- Weighted sum of interior annihilation operators. -/
def bWeight (w : V → ℝ) : Op V := weighted w siteA
/-- Weighted sum of interior creation operators. -/
def bWeightPlus (w : V → ℝ) : Op V := weighted w siteC
/-- Weighted sum of the cubic lowering operators. -/
def cWeight (w : V → ℝ) : Op V := weighted w siteD
/-- Weighted sum of the cubic raising operators. -/
def cWeightPlus (w : V → ℝ) : Op V := weighted w siteDPlus
/-- Weighted sum of the squares of the site annihilation operators. -/
def squareWeightOp (w : V → ℝ) : Op V := weighted w (fun i => siteA i ^ 2)

/-- Pointwise square of the site weight. -/
def squareWeight (w : V → ℝ) (i : V) : ℝ := w i * w i
/-- Pointwise cube of the site weight. -/
def cubeWeight (w : V → ℝ) (i : V) : ℝ := squareWeight w i * w i

/-- The induced interior adjacency action; the root is excluded from both sums. -/
def adjacency (G : SimpleGraph (Option V)) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, if G.Adj (some i) (some j) then w j else 0

/-- Cubic update of the interior weights using the interior adjacency action. -/
def transferWeight (G : SimpleGraph (Option V)) (w : V → ℝ) (i : V) : ℝ :=
  2 * adjacency G (cubeWeight w) i - squareWeight w i * adjacency G w i

omit [Fintype V] in
theorem comm_add_left (A B C : Op V) :
    comm (A + B) C = comm A C + comm B C := by
  simp only [AbPhLean.C143ActualRootAlgebra.comm, add_mul, mul_add]
  abel

omit [Fintype V] in
theorem comm_smul_left (z : ℂ) (A B : Op V) :
    comm (z • A) B = z • comm A B := by
  simp only [AbPhLean.C143ActualRootAlgebra.comm, smul_mul_assoc, mul_smul_comm, smul_sub]

omit [Fintype V] in
theorem comm_sum_left {ι : Type*} (s : Finset ι) (f : ι → Op V) (B : Op V) :
    comm (∑ i ∈ s, f i) B = ∑ i ∈ s, comm (f i) B := by
  classical
  simp only [AbPhLean.C143ActualRootAlgebra.comm, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]

theorem comm_weighted_left (w : V → ℝ) (X : V → Op V) (B : Op V) :
    comm (weighted w X) B = ∑ i, (w i : ℂ) • comm (X i) B := by
  simp only [weighted, comm_sum_left, comm_smul_left]

theorem comm_weighted_right (w : V → ℝ) (A : Op V) (X : V → Op V) :
    comm A (weighted w X) = ∑ i, (w i : ℂ) • comm A (X i) := by
  simp only [weighted, comm_sum_right, comm_smul_right]

theorem weighted_add (u v : V → ℝ) (X : V → Op V) :
    weighted (fun i => u i + v i) X = weighted u X + weighted v X := by
  simp only [weighted, Complex.ofReal_add, _root_.add_smul, Finset.sum_add_distrib]

theorem weighted_sub (u v : V → ℝ) (X : V → Op V) :
    weighted (fun i => u i - v i) X = weighted u X - weighted v X := by
  simp only [weighted, Complex.ofReal_sub, _root_.sub_smul, Finset.sum_sub_distrib]

theorem weighted_scale (r : ℝ) (w : V → ℝ) (X : V → Op V) :
    weighted (fun i => r * w i) X = (r : ℂ) • weighted w X := by
  simp only [weighted, Complex.ofReal_mul, Finset.smul_sum, smul_smul]

theorem weighted_add_ops (w : V → ℝ) (X Y : V → Op V) :
    weighted w (fun i => X i + Y i) = weighted w X + weighted w Y := by
  simp only [weighted, smul_add, Finset.sum_add_distrib]

theorem weighted_smul_ops (z : ℂ) (w : V → ℝ) (X : V → Op V) :
    weighted w (fun i => z • X i) = z • weighted w X := by
  simp only [weighted, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

/-- Collapse the actual CCR delta before any larger algebraic manipulation. -/
theorem weighted_comm_diagonal (u v : V → ℝ) (X Y Z : V → Op V)
    (h : ∀ i j, comm (X i) (Y j) = if i = j then Z i else 0) :
    comm (weighted u X) (weighted v Y) =
      weighted (fun i => u i * v i) Z := by
  classical
  rw [comm_weighted_left]
  change (∑ i, (u i : ℂ) • comm (X i) (weighted v Y)) =
    ∑ i, ((u i * v i : ℝ) : ℂ) • Z i
  apply Finset.sum_congr rfl
  intro i _
  rw [comm_weighted_right v (X i) Y]
  rw [Finset.sum_eq_single i]
  · simp only [h, _root_.ite_true, smul_smul, Complex.ofReal_mul]
  · intro j _ hji
    simp [h, Ne.symm hji]
  · simp

/-! Small actual site calculations, with no oscillator hypotheses. -/

omit [Fintype V] in
theorem site_aa (i j : V) : comm (siteA i) (siteA j) = 0 :=
  annihilate_annihilate (some i) (some j)

omit [Fintype V] in
theorem site_cc (i j : V) : comm (siteC i) (siteC j) = 0 :=
  create_create (some i) (some j)

omit [Fintype V] in
theorem site_ac (i j : V) :
    comm (siteA i) (siteC j) = if i = j then 1 else 0 := by
  simpa only [siteA, siteC, Option.some.injEq] using
    annihilate_create (some i) (some j)

omit [Fintype V] in
theorem site_ca (i j : V) :
    comm (siteC i) (siteA j) = if i = j then -1 else 0 := by
  rw [comm_skew_local, site_ac]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

omit [Fintype V] in
theorem site_normal (i : V) : siteA i * siteC i = siteC i * siteA i + 1 := by
  have h : comm (siteA i) (siteC i) = 1 := by simp [site_ac]
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp h)

omit [Fintype V] in
theorem site_normal_right (i : V) (Z : Op V) :
    siteA i * (siteC i * Z) = siteC i * (siteA i * Z) + Z := by
  calc
    _ = (siteA i * siteC i) * Z := (mul_assoc _ _ _).symm
    _ = (siteC i * siteA i + 1) * Z := by rw [site_normal]
    _ = _ := by noncomm_ring

omit [Fintype V] in
theorem site_a_hopping (i j k : V) :
    comm (siteA i) (siteC j * siteA k) = if i = j then siteA k else 0 := by
  rw [comm_mul_right, site_ac, site_aa]
  by_cases h : i = j <;> simp [h]

omit [Fintype V] in
theorem site_a_kerr (i j : V) :
    comm (siteA i) (siteK j) = if i = j then (2 : ℂ) • siteD i else 0 := by
  by_cases h : i = j
  · subst j
    simp only [_root_.ite_true, siteK, siteD, AbPhLean.C143ActualRootAlgebra.comm, two_smul,
      pow_two]
    noncomm_ring [site_normal_right, site_normal]
  · simp [siteK, pow_two, comm_mul_right, site_ac, site_aa, h]

omit [Fintype V] in
theorem site_a_cubic (i j : V) :
    comm (siteA i) (siteD j) = if i = j then siteA i ^ 2 else 0 := by
  by_cases h : i = j
  · subst j
    simp [siteD, comm_mul_right, site_ac, pow_two]
  · simp [siteD, comm_mul_right, site_ac, pow_two, site_aa, h]

omit [Fintype V] in
theorem site_a_square (i j : V) : comm (siteA i) (siteA j ^ 2) = 0 := by
  simp [pow_two, comm_mul_right, site_aa]

omit [Fintype V] in
theorem site_square_c (i j : V) :
    comm (siteA i ^ 2) (siteC j) = if i = j then (2 : ℂ) • siteA i else 0 := by
  by_cases h : i = j
  · subst j
    simp [pow_two, comm_mul_left, site_ac, two_smul]
  · simp [pow_two, comm_mul_left, site_ac, h]

omit [Fintype V] in
theorem site_c_square (i j : V) :
    comm (siteC i) (siteA j ^ 2) = if i = j then (-2 : ℂ) • siteA i else 0 := by
  rw [comm_skew_local, site_square_c]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    module
  · simp [h, Ne.symm h]

omit [Fintype V] in
/-- The linear -2a correction is retained, as is the factor -4 on c a². -/
theorem site_cubicPlus_square (i j : V) :
    comm (siteDPlus i) (siteA j ^ 2) =
      if i = j then (-4 : ℂ) • siteD i + (-2 : ℂ) • siteA i else 0 := by
  by_cases h : i = j
  · subst j
    simp only [_root_.ite_true, siteDPlus, siteD, AbPhLean.C143ActualRootAlgebra.comm, pow_two,
      show (-4 : ℂ) = -(1 + 1 + 1 + 1) by norm_num,
      show (-2 : ℂ) = -(1 + 1) by norm_num,
      _root_.neg_smul, _root_.add_smul, one_smul]
    noncomm_ring [site_normal_right, site_normal]
  · simp [siteDPlus, pow_two, comm_mul_left, comm_mul_right,
      site_ca, site_aa, h]

/-! Finite sums and the actual U/2 drift. -/

theorem bWeight_hopping_site (w : V → ℝ) (j k : V) :
    comm (bWeight w) (siteC j * siteA k) = (w j : ℂ) • siteA k := by
  classical
  rw [bWeight, comm_weighted_left]
  rw [Finset.sum_eq_single j]
  · simp [site_a_hopping]
  · intro i _ hij
    simp [site_a_hopping, hij]
  · simp

theorem bWeight_hopping (G : SimpleGraph (Option V)) (w : V → ℝ) :
    comm (bWeight w) (interiorHopping G) = bWeight (adjacency G w) := by
  classical
  unfold interiorHopping
  simp only [comm_sum_right]
  change (∑ j : V, ∑ k : V,
    comm (bWeight w) (if G.Adj (some j) (some k) then siteC j * siteA k else 0)) = _
  have hs : ∀ j k : V,
      comm (bWeight w) (if G.Adj (some j) (some k) then siteC j * siteA k else 0) =
        if G.Adj (some j) (some k) then (w j : ℂ) • siteA k else 0 := by
    intro j k
    split_ifs <;> simp [bWeight_hopping_site]
  simp_rw [hs]
  rw [Finset.sum_comm]
  unfold bWeight weighted adjacency
  apply Finset.sum_congr rfl
  intro k _
  have hc : ((∑ j, if G.Adj (some k) (some j) then w j else 0 : ℝ) : ℂ) =
      ∑ j, if G.Adj (some k) (some j) then (w j : ℂ) else 0 := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp only [Complex.ofReal_zero]
  rw [hc, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [G.adj_comm]
  split_ifs <;> simp only [zero_smul]

theorem bWeight_kerr (w : V → ℝ) :
    comm (bWeight w) (interiorKerr : Op V) = cWeight w := by
  have hk : interiorKerr = ((1 : ℂ) / 2) • weighted (fun _ : V => 1) siteK := by
    simp [interiorKerr, weighted, siteK, siteC, siteA]
  rw [hk, comm_smul_right, bWeight, weighted_comm_diagonal w (fun _ => 1)
    siteA siteK (fun i => (2 : ℂ) • siteD i) site_a_kerr]
  simp only [mul_one, weighted_smul_ops, smul_smul]
  norm_num [cWeight]

/-- First commutator of the weighted annihilator with the interior drift. -/
def F (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) : Op V :=
  comm (bWeight w) (interiorDrift G (J : ℂ) (U : ℂ))

/-- Reversed first commutator using the weighted creator. -/
def FPlus (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) : Op V :=
  comm (interiorDrift G (J : ℂ) (U : ℂ)) (bWeightPlus w)

/-- Plan (1), with the accepted actual hopping and actual U/2 Kerr. -/
theorem F_expansion (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) :
    F G J U w = (J : ℂ) • bWeight (adjacency G w) + (U : ℂ) • cWeight w := by
  simp only [F, interiorDrift, comm_add_right, comm_smul_right,
    bWeight_hopping, bWeight_kerr]

theorem bWeight_bWeight (u v : V → ℝ) : comm (bWeight u) (bWeight v) = 0 := by
  rw [bWeight, bWeight, comm_weighted_left]
  simp [comm_weighted_right, site_aa]

theorem bWeight_cWeight (u v : V → ℝ) :
    comm (bWeight u) (cWeight v) = squareWeightOp (fun i => u i * v i) :=
  weighted_comm_diagonal u v siteA siteD (fun i => siteA i ^ 2) site_a_cubic

theorem squareWeightOp_bWeightPlus (u z : V → ℝ) :
    comm (squareWeightOp u) (bWeightPlus z) =
      (2 : ℂ) • bWeight (fun i => u i * z i) := by
  change comm (weighted u (fun i => siteA i ^ 2)) (weighted z siteC) =
    (2 : ℂ) • weighted (fun i => u i * z i) siteA
  rw [weighted_comm_diagonal u z (fun i => siteA i ^ 2) siteC
      (fun i => (2 : ℂ) • siteA i) site_square_c,
    weighted_smul_ops]

/-- Plan (2): the hopping part commutes with every annihilator collective. -/
theorem bWeight_F (G : SimpleGraph (Option V)) (J U : ℝ) (u v : V → ℝ) :
    comm (bWeight u) (F G J U v) =
      (U : ℂ) • squareWeightOp (fun i => u i * v i) := by
  simp only [F_expansion, comm_add_right, comm_smul_right,
    bWeight_bWeight, bWeight_cWeight, smul_zero, zero_add]

/-- Plan (3): three independently exhibited collectives yield their Hadamard triple. -/
theorem actual_hadamard (G : SimpleGraph (Option V)) (J U : ℝ)
    (u v z : V → ℝ) :
    comm (comm (bWeight u) (comm (bWeight v)
      (interiorDrift G (J : ℂ) (U : ℂ)))) (bWeightPlus z) =
      (2 * (U : ℂ)) • bWeight (fun i => u i * v i * z i) := by
  change comm (comm (bWeight u) (F G J U v)) (bWeightPlus z) = _
  rw [bWeight_F, comm_smul_left, squareWeightOp_bWeightPlus, smul_smul]
  congr 1
  ring

/-! Actual weighted pairing and explicit reversed drift. -/

theorem pair_weighted (w : V → ℝ) (X Y : V → Op V)
    (h : ∀ i, Pair (X i) (Y i)) : Pair (weighted w X) (weighted w Y) := by
  unfold weighted
  apply pair_sum
  intro i _
  simpa using pair_smul (w i : ℂ) (h i)

theorem pair_bWeight (w : V → ℝ) : Pair (bWeight w) (bWeightPlus w) :=
  pair_weighted w siteA siteC (fun i => pair_annihilate_create (some i))

theorem pair_cWeight (w : V → ℝ) : Pair (cWeight w) (cWeightPlus w) := by
  apply pair_weighted
  intro i
  exact pair_mul (pair_create_annihilate (some i))
    (pair_pow (pair_annihilate_create (some i)) 2)

theorem pair_F (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) :
    Pair (F G J U w) (FPlus G J U w) :=
  pair_comm (pair_bWeight w) (pair_interiorDrift_real G J U)

theorem FPlus_expansion (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) :
    FPlus G J U w =
      (J : ℂ) • bWeightPlus (adjacency G w) + (U : ℂ) • cWeightPlus w := by
  apply pair_unique (pair_F G J U w)
  rw [F_expansion]
  simpa using pair_add (pair_smul (J : ℂ) (pair_bWeight (adjacency G w)))
    (pair_smul (U : ℂ) (pair_cWeight w))

/-- Second drift commutator scaled by the inverse interaction strength. -/
def P (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) : Op V :=
  (U : ℂ)⁻¹ • comm (bWeight w) (F G J U w)

/-- Half the commutator of the second drift bracket with the weighted creator. -/
def Q (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) : Op V :=
  ((1 : ℂ) / 2) • comm (P G J U w) (bWeightPlus w)

theorem P_expansion (G : SimpleGraph (Option V)) (J U : ℝ) (hU : U ≠ 0)
    (w : V → ℝ) : P G J U w = squareWeightOp (squareWeight w) := by
  have hUc : (U : ℂ) ≠ 0 := by exact_mod_cast hU
  simp only [P, bWeight_F, smul_smul, inv_mul_cancel₀ hUc, one_smul]
  rfl

theorem Q_expansion (G : SimpleGraph (Option V)) (J U : ℝ) (hU : U ≠ 0)
    (w : V → ℝ) : Q G J U w = bWeight (cubeWeight w) := by
  rw [Q, P_expansion G J U hU, squareWeightOp_bWeightPlus, smul_smul]
  norm_num
  rfl

theorem bWeightPlus_squareWeightOp (v u : V → ℝ) :
    comm (bWeightPlus v) (squareWeightOp u) =
      (-2 : ℂ) • bWeight (fun i => v i * u i) := by
  change comm (weighted v siteC) (weighted u (fun i => siteA i ^ 2)) =
    (-2 : ℂ) • weighted (fun i => v i * u i) siteA
  rw [weighted_comm_diagonal v u siteC (fun i => siteA i ^ 2)
      (fun i => (-2 : ℂ) • siteA i) site_c_square,
    weighted_smul_ops]

theorem cWeightPlus_squareWeightOp (v u : V → ℝ) :
    comm (cWeightPlus v) (squareWeightOp u) =
      (-4 : ℂ) • cWeight (fun i => v i * u i) +
        (-2 : ℂ) • bWeight (fun i => v i * u i) := by
  change comm (weighted v siteDPlus) (weighted u (fun i => siteA i ^ 2)) =
    (-4 : ℂ) • weighted (fun i => v i * u i) siteD +
      (-2 : ℂ) • weighted (fun i => v i * u i) siteA
  rw [weighted_comm_diagonal v u siteDPlus (fun i => siteA i ^ 2)
      (fun i => (-4 : ℂ) • siteD i + (-2 : ℂ) • siteA i)
      site_cubicPlus_square,
    weighted_add_ops, weighted_smul_ops, weighted_smul_ops]

/-- Both onsite terms, including the linear correction, survive until cancellation. -/
theorem FPlus_P (G : SimpleGraph (Option V)) (J U : ℝ) (hU : U ≠ 0)
    (w : V → ℝ) :
    comm (FPlus G J U w) (P G J U w) =
      (-2 * (J : ℂ)) • bWeight (fun i => squareWeight w i * adjacency G w i) +
      (-4 * (U : ℂ)) • cWeight (cubeWeight w) +
      (-2 * (U : ℂ)) • bWeight (cubeWeight w) := by
  rw [FPlus_expansion, P_expansion G J U hU, comm_add_left,
    comm_smul_left, comm_smul_left, bWeightPlus_squareWeightOp,
    cWeightPlus_squareWeightOp]
  have hwa : (fun i => adjacency G w i * squareWeight w i) =
      (fun i => squareWeight w i * adjacency G w i) := by
    funext i
    ring
  have hwc : (fun i => w i * squareWeight w i) = cubeWeight w := by
    funext i
    unfold cubeWeight squareWeight
    ring
  rw [hwa, hwc]
  module

/-- Combination of drift commutators that realizes the cubic weight transfer. -/
def T (G : SimpleGraph (Option V)) (J U : ℝ) (w : V → ℝ) : Op V :=
  (2 * (J : ℂ))⁻¹ •
    (comm (FPlus G J U w) (P G J U w) +
      (4 : ℂ) • comm (Q G J U w) (interiorDrift G (J : ℂ) (U : ℂ)) +
      (2 * (U : ℂ)) • Q G J U w)

/-- Plan (4): exact factor-four cancellation on the unrestricted polynomial core. -/
theorem actual_transfer (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (w : V → ℝ) :
    T G J U w = bWeight (transferWeight G w) := by
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have h2J : 2 * (J : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hJc
  have hQ : comm (Q G J U w) (interiorDrift G (J : ℂ) (U : ℂ)) =
      (J : ℂ) • bWeight (adjacency G (cubeWeight w)) +
        (U : ℂ) • cWeight (cubeWeight w) := by
    rw [Q_expansion G J U hU]
    exact F_expansion G J U (cubeWeight w)
  have hn : comm (FPlus G J U w) (P G J U w) +
      (4 : ℂ) • comm (Q G J U w) (interiorDrift G (J : ℂ) (U : ℂ)) +
      (2 * (U : ℂ)) • Q G J U w =
      (2 * (J : ℂ)) • bWeight (transferWeight G w) := by
    rw [FPlus_P G J U hU, hQ, Q_expansion G J U hU]
    unfold transferWeight bWeight
    rw [weighted_sub, weighted_scale]
    module
  rw [T, hn, smul_smul, inv_mul_cancel₀ h2J, one_smul]

/-! Existing Recipe constructors only; drift has orientation [H_B, -]. -/

/-- Recipe for the commutator of two evaluated recipes. -/
def commRecipe (R S : Recipe) : Recipe :=
  .add (.mul R S) (.smul (-1) (.mul S R))

/-- Recipe for the first drift bracket with the annihilator on the left. -/
def FRecipe (R : Recipe) : Recipe := .smul (-1) (.drift R)

/-- Recipe for the second drift bracket scaled by the inverse interaction strength. -/
def PRecipe (U : ℝ) (R : Recipe) : Recipe :=
  .smul (U : ℂ)⁻¹ (commRecipe R (FRecipe R))

/-- Recipe for the half-commutator of the second bracket with the reverse collective. -/
def QRecipe (U : ℝ) (R : Recipe) : Recipe :=
  .smul ((1 : ℂ) / 2) (commRecipe (PRecipe U R) (reverseRecipe R))

/-- The minus four is forced by `Recipe.drift Q = [H_B,Q]`. -/
def TRecipe (J U : ℝ) (R : Recipe) : Recipe :=
  .smul (2 * (J : ℂ))⁻¹
    (.add (.add (commRecipe (reverseRecipe (FRecipe R)) (PRecipe U R))
      (.smul (-4) (.drift (QRecipe U R))))
      (.smul (2 * (U : ℂ)) (QRecipe U R)))

/-- Add a scaled copy of the current recipe to the cubic transfer recipe. -/
def successorRecipe (c J U : ℝ) (R : Recipe) : Recipe :=
  .add (.smul (c : ℂ) R) (TRecipe J U R)

theorem eval_commRecipe (G : SimpleGraph (Option V)) (J U : ℂ) (R S : Recipe) :
    Recipe.eval G J U (commRecipe R S) =
      comm (Recipe.eval G J U R) (Recipe.eval G J U S) := by
  simp only [commRecipe, Recipe.eval, AbPhLean.C143ActualRootAlgebra.comm, _root_.neg_one_smul,
    sub_eq_add_neg]

theorem reverse_eval_of_pair (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) {X Y : Op V}
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = X) (hp : Pair X Y) :
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) = Y := by
  apply pair_unique (recipe_pair_real G J U R)
  rw [hR]
  exact hp

/-- The actual reverse collective is derived from the same exhibited recipe. -/
theorem reverse_collective_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) = bWeightPlus w :=
  reverse_eval_of_pair G J U R hR (pair_bWeight w)

theorem FRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (FRecipe R) = F G J U w := by
  change (-1 : ℂ) • comm (interiorDrift G (J : ℂ) (U : ℂ))
    (Recipe.eval G (J : ℂ) (U : ℂ) R) = F G J U w
  rw [hR, _root_.neg_one_smul]
  exact (comm_skew_local (bWeight w) (interiorDrift G (J : ℂ) (U : ℂ))).symm

theorem reverse_FRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (FRecipe R)) = FPlus G J U w :=
  reverse_eval_of_pair G J U (FRecipe R) (FRecipe_eval G J U R w hR) (pair_F G J U w)

theorem PRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (PRecipe U R) = P G J U w := by
  change (U : ℂ)⁻¹ • Recipe.eval G (J : ℂ) (U : ℂ)
    (commRecipe R (FRecipe R)) = (U : ℂ)⁻¹ • comm (bWeight w) (F G J U w)
  rw [eval_commRecipe, hR, FRecipe_eval G J U R w hR]

theorem QRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (QRecipe U R) = Q G J U w := by
  change ((1 : ℂ) / 2) • Recipe.eval G (J : ℂ) (U : ℂ)
    (commRecipe (PRecipe U R) (reverseRecipe R)) =
      ((1 : ℂ) / 2) • comm (P G J U w) (bWeightPlus w)
  rw [eval_commRecipe, PRecipe_eval G J U R w hR,
    reverse_collective_eval G J U R w hR]

theorem TRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (TRecipe J U R) = T G J U w := by
  change (2 * (J : ℂ))⁻¹ •
    (Recipe.eval G (J : ℂ) (U : ℂ)
        (commRecipe (reverseRecipe (FRecipe R)) (PRecipe U R)) +
      (-4 : ℂ) • comm (interiorDrift G (J : ℂ) (U : ℂ))
        (Recipe.eval G (J : ℂ) (U : ℂ) (QRecipe U R)) +
      (2 * (U : ℂ)) • Recipe.eval G (J : ℂ) (U : ℂ) (QRecipe U R)) = T G J U w
  rw [eval_commRecipe, reverse_FRecipe_eval G J U R w hR,
    PRecipe_eval G J U R w hR]
  simp only [QRecipe_eval G J U R w hR]
  have hsign : (-4 : ℂ) • comm (interiorDrift G (J : ℂ) (U : ℂ)) (Q G J U w) =
      (4 : ℂ) • comm (Q G J U w) (interiorDrift G (J : ℂ) (U : ℂ)) := by
    rw [comm_skew_local (interiorDrift G (J : ℂ) (U : ℂ)) (Q G J U w)]
    module
  simpa only [T] using congrArg (fun X : Op V => (2 * (J : ℂ))⁻¹ •
    (comm (FPlus G J U w) (P G J U w) + X + (2 * (U : ℂ)) • Q G J U w)) hsign

/-- Explicit existing-syntax witness, with no desired-transfer/access premise. -/
theorem actual_transfer_recipe (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (TRecipe J U R) =
      bWeight (transferWeight G w) := by
  rw [TRecipe_eval G J U R w hR, actual_transfer G J U hJ hU]

theorem actual_successor_recipe (G : SimpleGraph (Option V)) (c J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (successorRecipe c J U R) =
      bWeight (fun i => c * w i + transferWeight G w i) := by
  change (c : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ) R +
    Recipe.eval G (J : ℂ) (U : ℂ) (TRecipe J U R) = _
  rw [hR, actual_transfer_recipe G J U hJ hU R w hR]
  unfold bWeight
  rw [weighted_add, weighted_scale]

/-- Both actual orientations inherit all accepted root tags and exposure. -/
theorem actual_successor_paired_access (G : SimpleGraph (Option V)) (c J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (successorRecipe c J U R) =
        bWeight (fun i => c * w i + transferWeight G w i) ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (successorRecipe c J U R)) =
        bWeightPlus (fun i => c * w i + transferWeight G w i) ∧
    Access G (J : ℂ) (U : ℂ) (bWeight (fun i => c * w i + transferWeight G w i)) ∧
    Access G (J : ℂ) (U : ℂ) (bWeightPlus (fun i => c * w i + transferWeight G w i)) := by
  have hs := actual_successor_recipe G c J U hJ hU R w hR
  have hr := reverse_collective_eval G J U (successorRecipe c J U R)
    (fun i => c * w i + transferWeight G w i) hs
  have ha := paired_recipe_accessibility G J U hJ hU (successorRecipe c J U R)
  simp only [hs, hr] at ha
  exact ⟨hs, hr, ha.2.1, ha.2.2⟩

/-- Indicator weight for interior vertices adjacent to the root. -/
def rootNeighborWeight (G : SimpleGraph (Option V)) (i : V) : ℝ :=
  if G.Adj none (some i) then 1 else 0

/-- An exhibited initial collective, using the existing neighbor seed. -/
theorem neighbor_seed_eval (G : SimpleGraph (Option V)) (J U : ℝ) :
    Recipe.eval G (J : ℂ) (U : ℂ) Recipe.neighbor = bWeight (rootNeighborWeight G) := by
  classical
  simp only [Recipe.eval, b, bWeight, weighted, rootNeighborWeight, siteA]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

end AbPhLean.C143ActualWeightedTransfer

/- Ordinary rooted requests; compilation/audit remains the supervisor's gate. -/
