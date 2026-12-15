/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# C143: actual polynomial-core root extraction and ordered tags

The representation is `MvPolynomial (Option V) ℂ`, with `none` the root.
Multiplication by a variable and its actual partial derivative act on every
polynomial. There is no occupation cap and no assumed oscillator/Fock law.

The graph Hamiltonian below lists each root edge in its two directions and
each interior edge once in each direction. Its onsite coefficient is U/2.
The common known frequency has already been removed. Connectivity, positivity
and a Hilbert-space completion are unnecessary for these algebraic identities;
nonzero J,U are required only when extracting by division.

`cubicReverse` is the literal formal reversal of creator/annihilator symbols.
No theorem about a completed-space adjoint is asserted here. Likewise the tag
identity proves an equality of actual endomorphisms. Generated-Lie inclusion,
physical response jets, occupation shells and graph identification are later
joins, not conclusions of this file.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualRootAlgebra

open scoped BigOperators

universe u

/-- The unrestricted complex polynomial core, with `none` denoting the root site. -/
abbrev Poly (V : Type u) := MvPolynomial (Option V) ℂ

/-- Complex-linear endomorphisms of the unrestricted polynomial core. -/
abbrev Op (V : Type u) := Module.End ℂ (Poly V)

variable {V : Type u}

attribute [local instance] Classical.propDecidable

/-- Products of endomorphisms act from right to left. -/
def comm (A B : Op V) : Op V := A * B - B * A

/-- Site creation, acting by multiplication by the coordinate variable. -/
def create (i : Option V) : Op V :=
  LinearMap.mulLeft ℂ (MvPolynomial.X i)

/-- Site annihilation, acting by partial differentiation in the coordinate variable. -/
def annihilate (i : Option V) : Op V :=
  (MvPolynomial.pderiv i).toLinearMap

@[simp] theorem create_apply (i : Option V) (p : Poly V) :
    create i p = MvPolynomial.X i * p := rfl

@[simp] theorem annihilate_apply (i : Option V) (p : Poly V) :
    annihilate i p = MvPolynomial.pderiv i p := rfl

@[simp] theorem comm_apply (A B : Op V) (p : Poly V) :
    comm A B p = A (B p) - B (A p) := rfl

theorem comm_add_right (A B C : Op V) :
    comm A (B + C) = comm A B + comm A C := by
  unfold comm
  noncomm_ring

theorem comm_smul_right (A B : Op V) (z : ℂ) :
    comm A (z • B) = z • comm A B := by
  simp only [comm, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem comm_mul_right (A B C : Op V) :
    comm A (B * C) = comm A B * C + B * comm A C := by
  unfold comm
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

theorem comm_mul_left (A B C : Op V) :
    comm (A * B) C = A * comm B C + comm A C * B := by
  unfold comm
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

@[simp] theorem comm_self (A : Op V) : comm A A = 0 := by simp [comm]
@[simp] theorem comm_zero_right (A : Op V) : comm A 0 = 0 := by simp [comm]
@[simp] theorem comm_one_right (A : Op V) : comm A 1 = 0 := by simp [comm]

theorem comm_sum_right {ι : Type*} (s : Finset ι) (A : Op V) (f : ι → Op V) :
    comm A (∑ i ∈ s, f i) = ∑ i ∈ s, comm A (f i) := by
  classical
  simp [comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

/-! Actual unrestricted CCR, proved from the installed `pderiv` definition/API. -/

theorem annihilate_create (i j : Option V) :
    comm (annihilate i) (create j) = if i = j then 1 else 0 := by
  classical
  apply LinearMap.ext
  intro p
  by_cases h : i = j
  · subst j
    simp [comm]
  · have hji : j ≠ i := Ne.symm h
    simp [comm, MvPolynomial.pderiv_X_of_ne hji, h]

theorem create_create (i j : Option V) :
    comm (create i) (create j) = 0 := by
  apply LinearMap.ext
  intro p
  simp only [comm_apply, create_apply, LinearMap.zero_apply]
  ring

/-- Partial derivatives commute on actual polynomials; no CCR premise is used. -/
theorem pderiv_pderiv (i j : Option V) (p : Poly V) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [MvPolynomial.pderiv_X, hki, hkj, hij, Ne.symm hij, eq_comm, hp] <;> ring

theorem annihilate_annihilate (i j : Option V) :
    comm (annihilate i) (annihilate j) = 0 := by
  apply LinearMap.ext
  intro p
  simp only [comm_apply, annihilate_apply, LinearMap.zero_apply,
    pderiv_pderiv i j p, sub_self]

/-- The root annihilation operator. -/
def a : Op V := annihilate none

/-- The root creation operator. -/
def c : Op V := create none

/-- The root occupation-number operator. -/
def number : Op V := c * a

/-- The normally ordered product of two root creators and two root annihilators. -/
def kerrTwice : Op V := c ^ 2 * a ^ 2

/-- The root onsite interaction with the Bose–Hubbard factor of one half. -/
def rootKerr : Op V := ((1 : ℂ) / 2) • kerrTwice

/-- The cubic root operator with one creation and two annihilation factors. -/
def cubic : Op V := c * a ^ 2
/-- Literal creator/annihilator reversal of `cubic`, without an adjoint axiom. -/
def cubicReverse : Op V := c ^ 2 * a

theorem root_ccr : comm (a : Op V) c = 1 := by
  simpa [a, c] using (annihilate_create (none : Option V) none)

theorem root_normal_order : (a : Op V) * c = c * a + 1 := by
  have h := root_ccr (V := V)
  unfold comm at h
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp h)

theorem root_normal_order_right (Z : Op V) :
    (a : Op V) * (c * Z) = c * (a * Z) + Z := by
  calc
    a * (c * Z) = (a * c) * Z := (mul_assoc _ _ _).symm
    _ = (c * a + 1) * Z := by rw [root_normal_order]
    _ = c * (a * Z) + Z := by noncomm_ring

/-! Small associative normal-order calculations, now joined to actual `pderiv`. -/

theorem root_local_calculus :
    comm (a : Op V) kerrTwice = 2 • cubic ∧
    comm (c : Op V) cubic = -(2 • number) ∧
    comm (number : Op V) kerrTwice = 0 ∧
    comm (number : Op V) c = c ∧
    comm (number : Op V) a = -a ∧
    comm (cubic : Op V) cubicReverse = 3 • kerrTwice + 2 • number := by
  simp only [comm, kerrTwice, cubic, cubicReverse, number]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    noncomm_ring [root_normal_order_right, root_normal_order]

theorem a_rootKerr : comm (a : Op V) rootKerr = cubic := by
  rw [rootKerr, comm_smul_right, root_local_calculus.1]
  simp only [two_smul, smul_add]
  module

theorem number_rootKerr : comm (number : Op V) rootKerr = 0 := by
  rw [rootKerr, comm_smul_right, root_local_calculus.2.2.1, smul_zero]

theorem cubic_cubicReverse :
    comm (cubic : Op V) cubicReverse = (6 : ℂ) • rootKerr + (2 : ℂ) • number := by
  rw [root_local_calculus.2.2.2.2.2]
  simp only [rootKerr, smul_smul]
  norm_num [ofNat_smul_eq_nsmul]

/-!
The root centralizer is used only as a proved property of concrete operators.
Every interior generator and every finite expression in them is shown to have
this property from distinct polynomial variables.
-/

/-- The condition that an operator commute with both root ladders. -/
def RootCommutes (X : Op V) : Prop := comm a X = 0 ∧ comm c X = 0

theorem rootCommutes_zero : RootCommutes (0 : Op V) := by
  constructor <;> simp

theorem rootCommutes_one : RootCommutes (1 : Op V) := by
  constructor <;> simp

theorem rootCommutes_add {X Y : Op V} (hX : RootCommutes X) (hY : RootCommutes Y) :
    RootCommutes (X + Y) := by
  constructor <;> simp [comm_add_right, hX.1, hX.2, hY.1, hY.2]

theorem rootCommutes_smul (z : ℂ) {X : Op V} (hX : RootCommutes X) :
    RootCommutes (z • X) := by
  constructor <;> simp [comm_smul_right, hX.1, hX.2]

theorem rootCommutes_mul {X Y : Op V} (hX : RootCommutes X) (hY : RootCommutes Y) :
    RootCommutes (X * Y) := by
  constructor <;> simp [comm_mul_right, hX.1, hX.2, hY.1, hY.2]

theorem rootCommutes_sum {ι : Type*} (s : Finset ι) (f : ι → Op V)
    (hf : ∀ i ∈ s, RootCommutes (f i)) : RootCommutes (∑ i ∈ s, f i) := by
  classical
  constructor
  · rw [comm_sum_right]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).1
  · rw [comm_sum_right]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).2

theorem rootCommutes_annihilate (v : V) : RootCommutes (annihilate (some v)) := by
  constructor
  · exact annihilate_annihilate none (some v)
  · have h : comm (annihilate (some v)) (create (none : Option V)) = 0 := by
      simpa using annihilate_create (some v) (none : Option V)
    unfold c comm
    unfold comm at h
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

theorem rootCommutes_create (v : V) : RootCommutes (create (some v)) := by
  constructor
  · simpa [a] using annihilate_create (none : Option V) (some v)
  · exact create_create none (some v)

/-- A finite associative polynomial expression in the actual interior ladders. -/
inductive InteriorExpr (V : Type u) where
  | one
  | ann (v : V)
  | cre (v : V)
  | add (X Y : InteriorExpr V)
  | smul (z : ℂ) (X : InteriorExpr V)
  | mul (X Y : InteriorExpr V)

/-- Evaluate an interior expression on the actual polynomial core. -/
def InteriorExpr.eval : InteriorExpr V → Op V
  | .one => 1
  | .ann v => annihilate (some v)
  | .cre v => create (some v)
  | .add X Y => X.eval + Y.eval
  | .smul z X => z • X.eval
  | .mul X Y => X.eval * Y.eval

theorem InteriorExpr.rootCommutes (X : InteriorExpr V) : RootCommutes X.eval := by
  induction X with
  | one => exact rootCommutes_one
  | ann v => exact rootCommutes_annihilate v
  | cre v => exact rootCommutes_create v
  | add X Y hX hY => exact rootCommutes_add hX hY
  | smul z X hX => exact rootCommutes_smul z hX
  | mul X Y hX hY => exact rootCommutes_mul hX hY

/-! Actual finite simple graph drift, with the known common frequency removed. -/

section Graph

variable [Fintype V]

/-- The sum of annihilation operators over the neighbors of the root. -/
def b (G : SimpleGraph (Option V)) : Op V := by
  classical
  exact ∑ v : V, if G.Adj none (some v) then annihilate (some v) else 0

/-- The sum of creation operators over the neighbors of the root. -/
def bReverse (G : SimpleGraph (Option V)) : Op V := by
  classical
  exact ∑ v : V, if G.Adj none (some v) then create (some v) else 0

/-- Ordered interior hopping: the two orientations of an undirected edge occur. -/
def interiorHopping (G : SimpleGraph (Option V)) : Op V := by
  classical
  exact ∑ v : V, ∑ w : V,
    if G.Adj (some v) (some w) then create (some v) * annihilate (some w) else 0

/-- The sum of onsite interactions at the nonroot sites. -/
def interiorKerr : Op V :=
  ((1 : ℂ) / 2) • ∑ v : V, (create (some v)) ^ 2 * (annihilate (some v)) ^ 2

/-- The weighted hopping and onsite interaction with all root terms removed. -/
def interiorDrift (G : SimpleGraph (Option V)) (J U : ℂ) : Op V :=
  J • interiorHopping G + U • interiorKerr

/-- A symmetric root-edge listing in actual site operators. -/
def rootHopping (G : SimpleGraph (Option V)) : Op V := by
  classical
  exact ∑ v : V, if G.Adj none (some v) then
    c * annihilate (some v) + create (some v) * a else 0

/-- The sum of the ordered root and interior hopping terms. -/
def graphHopping (G : SimpleGraph (Option V)) : Op V :=
  rootHopping G + interiorHopping G

/-- The sum of onsite interactions at all sites, including the root. -/
def graphKerr : Op V := rootKerr + interiorKerr

/-- The site listing really is the usual full ordered adjacency sum. -/
theorem graphHopping_eq_ordered_sum (G : SimpleGraph (Option V)) :
    graphHopping G = ∑ i : Option V, ∑ j : Option V,
      if G.Adj i j then create i * annihilate j else 0 := by
  classical
  have hroot : rootHopping G =
      (∑ v : V, if G.Adj none (some v) then c * annihilate (some v) else 0) +
      (∑ v : V, if G.Adj (some v) none then create (some v) * a else 0) := by
    rw [← Finset.sum_add_distrib]
    unfold rootHopping
    apply Finset.sum_congr rfl
    intro v hv
    rw [G.adj_comm (some v) none]
    split_ifs <;> simp
  unfold graphHopping interiorHopping
  rw [hroot]
  simp only [Fintype.sum_option, G.irrefl, ↓reduceIte, zero_add,
    Finset.sum_add_distrib, a, c]
  abel

/-- The onsite term includes every vertex, with exactly one factor of one half. -/
theorem graphKerr_eq_site_sum :
    (graphKerr : Op V) = ((1 : ℂ) / 2) •
      ∑ i : Option V, (create i) ^ 2 * (annihilate i) ^ 2 := by
  rw [Fintype.sum_option]
  simp [graphKerr, rootKerr, kerrTwice, interiorKerr, a, c, smul_add]

/-- The actual graph hopping plus onsite Kerr, on the unrestricted polynomial core. -/
def hamiltonian (G : SimpleGraph (Option V)) (J U : ℂ) : Op V :=
  J • graphHopping G + U • graphKerr

theorem rootHopping_split (G : SimpleGraph (Option V)) :
    rootHopping G = c * b G + a * bReverse G := by
  classical
  simp only [rootHopping, b, bReverse, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs with hadj
  · have h := (rootCommutes_create v).1
    have heq : a * create (some v) = create (some v) * a := sub_eq_zero.mp h
    simp only [heq]
  · simp

theorem hamiltonian_split (G : SimpleGraph (Option V)) (J U : ℂ) :
    hamiltonian G J U = U • rootKerr +
      J • (c * b G + a * bReverse G) + interiorDrift G J U := by
  rw [hamiltonian, graphHopping, graphKerr, rootHopping_split]
  unfold interiorDrift
  module

theorem b_rootCommutes (G : SimpleGraph (Option V)) : RootCommutes (b G) := by
  classical
  unfold b
  apply rootCommutes_sum
  intro v hv
  split_ifs
  · exact rootCommutes_annihilate v
  · exact rootCommutes_zero

theorem bReverse_rootCommutes (G : SimpleGraph (Option V)) :
    RootCommutes (bReverse G) := by
  classical
  unfold bReverse
  apply rootCommutes_sum
  intro v hv
  split_ifs
  · exact rootCommutes_create v
  · exact rootCommutes_zero

theorem interiorDrift_rootCommutes (G : SimpleGraph (Option V)) (J U : ℂ) :
    RootCommutes (interiorDrift G J U) := by
  classical
  apply rootCommutes_add
  · apply rootCommutes_smul
    unfold interiorHopping
    apply rootCommutes_sum
    intro v hv
    apply rootCommutes_sum
    intro w hw
    split_ifs
    · exact rootCommutes_mul (rootCommutes_create v) (rootCommutes_annihilate w)
    · exact rootCommutes_zero
  · apply rootCommutes_smul
    unfold interiorKerr
    apply rootCommutes_smul
    apply rootCommutes_sum
    intro v hv
    simpa only [pow_two] using
      rootCommutes_mul
        (rootCommutes_mul (rootCommutes_create v) (rootCommutes_create v))
        (rootCommutes_mul (rootCommutes_annihilate v) (rootCommutes_annihilate v))

omit [Fintype V] in
theorem number_commutes_of_rootCommutes {X : Op V} (hX : RootCommutes X) :
    comm number X = 0 := by
  simp [number, comm_mul_left, hX.1, hX.2]

theorem a_hamiltonian (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm a (hamiltonian G J U) = U • cubic + J • b G := by
  rw [hamiltonian_split]
  simp only [comm_add_right, comm_smul_right, comm_mul_right,
    a_rootKerr, root_ccr, (b_rootCommutes G).1, comm_self,
    (bReverse_rootCommutes G).1, (interiorDrift_rootCommutes G J U).1,
    one_mul, mul_zero, zero_mul, add_zero]

theorem root_number_extraction_identity (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm c (comm a (hamiltonian G J U)) = (-2 * U) • number := by
  rw [a_hamiltonian, comm_add_right, comm_smul_right, comm_smul_right,
    root_local_calculus.2.1, (b_rootCommutes G).2]
  simp only [smul_zero, add_zero, smul_neg, two_smul, smul_add]
  module

theorem number_hamiltonian (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm number (hamiltonian G J U) = J • (c * b G - a * bReverse G) := by
  rw [hamiltonian_split]
  simp only [comm_add_right, comm_smul_right, comm_mul_right, number_rootKerr,
    root_local_calculus.2.2.2.1, root_local_calculus.2.2.2.2.1,
    number_commutes_of_rootCommutes (b_rootCommutes G),
    number_commutes_of_rootCommutes (bReverse_rootCommutes G),
    number_commutes_of_rootCommutes (interiorDrift_rootCommutes G J U),
    smul_zero, mul_zero, add_zero, zero_add, neg_mul, sub_eq_add_neg]

/-- The double commutator with the root number operator, isolating root-edge hopping. -/
def extractedV (G : SimpleGraph (Option V)) (J U : ℂ) : Op V :=
  comm number (comm number (hamiltonian G J U))

theorem extractedV_identity (G : SimpleGraph (Option V)) (J U : ℂ) :
    extractedV G J U = J • (c * b G + a * bReverse G) := by
  rw [extractedV, number_hamiltonian, comm_smul_right]
  have hsub (X Y : Op V) : comm number (X - Y) = comm number X - comm number Y := by
    unfold comm
    simp only [mul_sub, sub_mul]
    abel
  rw [hsub]
  simp only [comm_mul_right, root_local_calculus.2.2.2.1,
    root_local_calculus.2.2.2.2.1,
    number_commutes_of_rootCommutes (b_rootCommutes G),
    number_commutes_of_rootCommutes (bReverse_rootCommutes G),
    mul_zero, add_zero, neg_mul, sub_neg_eq_add]

theorem a_extractedV (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm a (extractedV G J U) = J • b G := by
  rw [extractedV_identity, comm_smul_right]
  simp [comm_add_right, comm_mul_right, root_ccr,
    (b_rootCommutes G).1, (bReverse_rootCommutes G).1]

theorem extract_b (G : SimpleGraph (Option V)) (J U : ℂ) (hJ : J ≠ 0) :
    J⁻¹ • comm a (extractedV G J U) = b G := by
  rw [a_extractedV, inv_smul_smul₀ hJ]

theorem extract_cubic (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    U⁻¹ • (comm a (hamiltonian G J U) - J • b G) = cubic := by
  rw [a_hamiltonian, add_sub_cancel_right, inv_smul_smul₀ hU]

/-- The cubic numerator can be written using only the two root commutators. -/
theorem extract_cubic_from_root_commutators
    (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    U⁻¹ • (comm a (hamiltonian G J U) - comm a (extractedV G J U)) = cubic := by
  rw [a_extractedV]
  exact extract_cubic G J U hU

theorem extract_number (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    (-2 * U)⁻¹ • comm c (comm a (hamiltonian G J U)) = number := by
  rw [root_number_extraction_identity, inv_smul_smul₀]
  exact mul_ne_zero (by norm_num) hU

omit [Fintype V] in
theorem extract_rootKerr :
    (6 : ℂ)⁻¹ • (comm (cubic : Op V) cubicReverse - (2 : ℂ) • number) = rootKerr := by
  rw [cubic_cubicReverse, add_sub_cancel_right, inv_smul_smul₀ (by norm_num : (6 : ℂ) ≠ 0)]

theorem extract_interiorDrift (G : SimpleGraph (Option V)) (J U : ℂ) :
    hamiltonian G J U - U • rootKerr - extractedV G J U = interiorDrift G J U := by
  rw [hamiltonian_split, extractedV_identity]
  abel

end Graph

/-! Ordered noncommuting tags, instantiated on the actual interior representation. -/

theorem tagged_multiplication {X Y : Op V} (hX : RootCommutes X) (hY : RootCommutes Y) :
    comm (a ^ 2 * X) (c * Y) - comm (a * X) (c * a * Y) = a * (X * Y) := by
  have hXa : X * a = a * X := (sub_eq_zero.mp hX.1).symm
  have hXc : X * c = c * X := (sub_eq_zero.mp hX.2).symm
  have hYa : Y * a = a * Y := (sub_eq_zero.mp hY.1).symm
  have hYc : Y * c = c * Y := (sub_eq_zero.mp hY.2).symm
  have hXaR (Z : Op V) : X * (a * Z) = a * (X * Z) := by
    rw [← mul_assoc, hXa, mul_assoc]
  have hXcR (Z : Op V) : X * (c * Z) = c * (X * Z) := by
    rw [← mul_assoc, hXc, mul_assoc]
  have hYaR (Z : Op V) : Y * (a * Z) = a * (Y * Z) := by
    rw [← mul_assoc, hYa, mul_assoc]
  have hYcR (Z : Op V) : Y * (c * Z) = c * (Y * Z) := by
    rw [← mul_assoc, hYc, mul_assoc]
  noncomm_ring [comm, hXaR, hXcR, hYaR, hYcR, hXa, hXc, hYa, hYc,
    root_normal_order_right, root_normal_order]

theorem tagged_multiplication_interior (X Y : InteriorExpr V) :
    comm (a ^ 2 * X.eval) (c * Y.eval) -
      comm (a * X.eval) (c * a * Y.eval) = a * (X.eval * Y.eval) :=
  tagged_multiplication X.rootCommutes Y.rootCommutes

/-- Direct graph instantiation of the tag product, with both commutations proved. -/
theorem tagged_graph_neighbor_pair [Fintype V] (G : SimpleGraph (Option V)) :
    comm (a ^ 2 * b G) (c * bReverse G) -
      comm (a * b G) (c * a * bReverse G) = a * (b G * bReverse G) :=
  tagged_multiplication (b_rootCommutes G) (bReverse_rootCommutes G)

/-- A genuinely noncommuting pair to which the ordered tag theorem applies. -/
theorem interior_pair_ccr (v : V) :
    comm ((InteriorExpr.ann v).eval) ((InteriorExpr.cre v).eval) = 1 := by
  simpa [InteriorExpr.eval] using annihilate_create (some v) (some v)

theorem expose_interior {X : Op V} (hX : RootCommutes X) :
    comm (c * X) a = -X := by
  have hXa : X * a = a * X := (sub_eq_zero.mp hX.1).symm
  have hXaR (Z : Op V) : X * (a * Z) = a * (X * Z) := by
    rw [← mul_assoc, hXa, mul_assoc]
  noncomm_ring [comm, hXa, hXaR, root_normal_order_right, root_normal_order]

theorem expose_interior_expression (X : InteriorExpr V) :
    comm (c * X.eval) a = -X.eval := expose_interior X.rootCommutes

/-!
Exact local actions and the minimal no-boundary information for later jets.
These identities are unrestricted; the derivative coefficient can vanish at
zero occupation, but there is no artificial top state.
-/

theorem annihilate_monomial (i : Option V) (m : Option V →₀ ℕ) (z : ℂ) :
    annihilate i (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (z * m i) := by
  exact MvPolynomial.pderiv_monomial

theorem create_degree_le (i : Option V) (p : Poly V) :
    (create i p).totalDegree ≤ p.totalDegree + 1 := by
  simpa [Nat.add_comm] using
    (MvPolynomial.totalDegree_mul (MvPolynomial.X i : Poly V) p)

end AbPhLean.C143ActualRootAlgebra
