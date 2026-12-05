/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.C109Prime31Data

/-!
C109 DRE21 PRIME31 arithmetic, derived from the literal inputs in
C109-review-025 (DRE20). This module is included in the pinned Palomar build.
No extra trusted evaluation, true-pencil assumption, or rational-competitor premise.
-/

@[expose] public section

namespace C109DRE21.Prime31Rows
open Polynomial Matrix
open scoped BigOperators
open CXS6106n.ObservationSeparation
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31PhysicalQuadratics
open C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity
open C109DRE20.PhysicalJointPair
open C109DRE20.PhysicalFirstElimination
open C109DRE20.PhysicalSecondElimination
noncomputable section
open C109DRE21.Prime31Data

/-- Initial x root selected by the all-false address. -/
def x0 : ℝ := rootX false
/-- Initial q root selected by the all-false address. -/
def q0 : ℝ := rootQ false
/-- Initial z root selected by the all-false address. -/
def z0 : ℝ := rootZ false

/-- The branch modulus obtained by substituting the three addressed roots. -/
def branchP (bits : InitialRootAddress) : Polynomial ℝ :=
  modulus primeData (rootX (bits 0)) (rootQ (bits 1)) (rootZ (bits 2))
/-- The linear source polynomial obtained from the three addressed roots. -/
def branchL (bits : InitialRootAddress) : Polynomial ℝ :=
  linearSource primeData (rootX (bits 0)) (rootQ (bits 1)) (rootZ (bits 2))

/-- The actual data force degree two on every address, with the original
positive forest coefficient as leading term. No discarded degree-zero leaf. -/
theorem branch_degree_guard (bits : InitialRootAddress) :
    (branchP bits).natDegree = 2 ∧
    (branchP bits).leadingCoeff = (2381/5669 : ℝ) ∧
    0 < (branchP bits).leadingCoeff := by
  have h := modulus_degree_two_of_beta34_positive primeData
    (rootX (bits 0)) (rootQ (bits 1)) (rootZ (bits 2)) (by norm_num)
  simpa [branchP] using h

/-- The exact source Section7.2 row, with ell used only to recover r on survivor. -/
def survivorF : Polynomial ℝ :=
  sourceF primeData x0 q0 z0 (sourceRecoveredR primeData x0) 0 3

/-- Initial root address 000, in x, q, z order. -/
def address000 : InitialRootAddress := ![false, false, false]

/-- Literal quadratic modulus at initial root address 000. -/
def P000 : Polynomial ℝ :=
  poly [
    (883067661/728751333236 : ℝ),
    (1450029/32137561 : ℝ),
    (2381/5669 : ℝ)]

theorem P000_source : branchP address000 = P000 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address000, P000, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Initial root address 001, in x, q, z order. -/
def address001 : InitialRootAddress := ![false, false, true]

/-- Literal quadratic modulus at initial root address 001. -/
def P001 : Polynomial ℝ :=
  poly [
    (22998635913519/22722102194631862 : ℝ),
    (315621292359/8016264665596 : ℝ),
    (2381/5669 : ℝ)]

theorem P001_source : branchP address001 = P001 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address001, P001, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Division quotient for the branch linear polynomial at address 001. -/
def quotient001First : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for the branch linear polynomial at address 001. -/
def rem001First : Fin 2 → ℝ := ![(-36871632/372390941 : ℝ), (-73158/65689 : ℝ)]

theorem division001_0 : branchL address001 =
    branchP address001 * quotient001First + C (rem001First 0) + C (rem001First 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address001, modulus, linearSource, poly,
    quotient001First, rem001First, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Checked modulus division for the branch linear polynomial at address 001. -/
noncomputable def row001First : NecessaryRow (branchP address001) (branchL address001) where
  quotient := quotient001First
  r0 := rem001First 0
  r1 := rem001First 1
  identity := division001_0

/-- Division quotient for X times the branch linear polynomial at address 001. -/
def quotient001Second : Polynomial ℝ := poly [(-414732702/156405509 : ℝ)]

/-- Constant and linear remainder for X times the branch linear polynomial at address 001. -/
def rem001Second : Fin 2 → ℝ :=
  ![
    (353325116791521/131645102404583911 : ℝ),
    (45842226271785/8506370376686006 : ℝ)]

theorem division001_1 : X * branchL address001 =
    branchP address001 * quotient001Second + C (rem001Second 0) + C (rem001Second 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address001, modulus, linearSource, poly,
    quotient001Second, rem001Second, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Checked modulus division for X times the branch linear polynomial at address 001. -/
noncomputable def row001Second : NecessaryRow (branchP address001) (X * branchL address001) where
  quotient := quotient001Second
  r0 := rem001Second 0
  r1 := rem001Second 1
  identity := division001_1

theorem minor001_exact :
    rem001First 0 * rem001Second 1 - rem001Second 0 * rem001First 1 =
      (1764978429063654/718788296829967507 : ℝ) := by norm_num [rem001First, rem001Second]

/-- Rejection certificate from the two incompatible remainders at address 001. -/
noncomputable def reject001 : RejectLeaf (branchP address001)
    (branchL address001) (X * branchL address001) where
  rowA := row001First
  rowB := row001Second
  determinant_ne := by
    change rem001First 0 * rem001Second 1 - rem001Second 0 * rem001First 1 ≠ 0
    rw [minor001_exact]
    norm_num

/-- Initial root address 010, in x, q, z order. -/
def address010 : InitialRootAddress := ![false, true, false]

/-- Literal quadratic modulus at initial root address 010. -/
def P010 : Polynomial ℝ :=
  poly [
    (7763969871/4008132332798 : ℝ),
    (445083518109/8016264665596 : ℝ),
    (2381/5669 : ℝ)]

theorem P010_source : branchP address010 = P010 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address010, P010, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Division quotient for the branch linear polynomial at address 010. -/
def quotient010First : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for the branch linear polynomial at address 010. -/
def rem010First : Fin 2 → ℝ := ![(0 : ℝ), (73158/65689 : ℝ)]

theorem division010_0 : branchL address010 =
    branchP address010 * quotient010First + C (rem010First 0) + C (rem010First 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address010, modulus, linearSource, poly,
    quotient010First, rem010First, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]

/-- Checked modulus division for the branch linear polynomial at address 010. -/
noncomputable def row010First : NecessaryRow (branchP address010) (branchL address010) where
  quotient := quotient010First
  r0 := rem010First 0
  r1 := rem010First 1
  identity := division010_0

/-- Division quotient for X times the branch linear polynomial at address 010. -/
def quotient010Second : Polynomial ℝ := poly [(414732702/156405509 : ℝ)]

/-- Constant and linear remainder for X times the branch linear polynomial at address 010. -/
def rem010Second : Fin 2 → ℝ :=
  ![
    (-56203889553/10942293181963 : ℝ),
    (-16280710008909111/110582814896918078 : ℝ)]

theorem division010_1 : X * branchL address010 =
    branchP address010 * quotient010Second + C (rem010Second 0) + C (rem010Second 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address010, modulus, linearSource, poly,
    quotient010Second, rem010Second, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Checked modulus division for X times the branch linear polynomial at address 010. -/
noncomputable def row010Second : NecessaryRow (branchP address010) (X * branchL address010) where
  quotient := quotient010Second
  r0 := rem010Second 0
  r1 := rem010Second 1
  identity := division010_1

theorem minor010_exact :
    rem010First 0 * rem010Second 1 - rem010Second 0 * rem010First 1 =
      (4111764151918374/718788296829967507 : ℝ) := by norm_num [rem010First, rem010Second]

/-- Rejection certificate from the two incompatible remainders at address 010. -/
noncomputable def reject010 : RejectLeaf (branchP address010)
    (branchL address010) (X * branchL address010) where
  rowA := row010First
  rowB := row010Second
  determinant_ne := by
    change rem010First 0 * rem010Second 1 - rem010Second 0 * rem010First 1 ≠ 0
    rw [minor010_exact]
    norm_num

/-- Initial root address 011, in x, q, z order. -/
def address011 : InitialRootAddress := ![false, true, true]

/-- Literal quadratic modulus at initial root address 011. -/
def P011 : Polynomial ℝ :=
  poly [
    (202205022551109/124971562070475241 : ℝ),
    (17596374/353513171 : ℝ),
    (2381/5669 : ℝ)]

theorem P011_source : branchP address011 = P011 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address011, P011, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Division quotient for the branch linear polynomial at address 011. -/
def quotient011First : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for the branch linear polynomial at address 011. -/
def rem011First : Fin 2 → ℝ := ![(-36871632/372390941 : ℝ), (0 : ℝ)]

theorem division011_0 : branchL address011 =
    branchP address011 * quotient011First + C (rem011First 0) + C (rem011First 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address011, modulus, linearSource, poly,
    quotient011First, rem011First, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]

/-- Checked modulus division for the branch linear polynomial at address 011. -/
noncomputable def row011First : NecessaryRow (branchP address011) (branchL address011) where
  quotient := quotient011First
  r0 := rem011First 0
  r1 := rem011First 1
  identity := division011_0

/-- Division quotient for X times the branch linear polynomial at address 011. -/
def quotient011Second : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for X times the branch linear polynomial at address 011. -/
def rem011Second : Fin 2 → ℝ := ![(0 : ℝ), (-36871632/372390941 : ℝ)]

theorem division011_1 : X * branchL address011 =
    branchP address011 * quotient011Second + C (rem011Second 0) + C (rem011Second 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address011, modulus, linearSource, poly,
    quotient011Second, rem011Second, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]

/-- Checked modulus division for X times the branch linear polynomial at address 011. -/
noncomputable def row011Second : NecessaryRow (branchP address011) (X * branchL address011) where
  quotient := quotient011Second
  r0 := rem011Second 0
  r1 := rem011Second 1
  identity := division011_1

theorem minor011_exact :
    rem011First 0 * rem011Second 1 - rem011Second 0 * rem011First 1 =
      (1359517246343424/138675012938865481 : ℝ) := by norm_num [rem011First, rem011Second]

/-- Rejection certificate from the two incompatible remainders at address 011. -/
noncomputable def reject011 : RejectLeaf (branchP address011)
    (branchL address011) (X * branchL address011) where
  rowA := row011First
  rowB := row011Second
  determinant_ne := by
    change rem011First 0 * rem011Second 1 - rem011Second 0 * rem011First 1 ≠ 0
    rw [minor011_exact]
    norm_num

/-- Initial root address 100, in x, q, z order. -/
def address100 : InitialRootAddress := ![true, false, false]

/-- Literal quadratic modulus at initial root address 100. -/
def P100 : Polynomial ℝ :=
  poly [
    (12315405153177/22722102194631862 : ℝ),
    (10228776/353513171 : ℝ),
    (2381/5669 : ℝ)]

theorem P100_source : branchP address100 = P100 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address100, P100, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Division quotient for the branch linear polynomial at address 100. -/
def quotient100First : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for the branch linear polynomial at address 100. -/
def rem100First : Fin 2 → ℝ := ![(-92916/810667 : ℝ), (0 : ℝ)]

theorem division100_0 : branchL address100 =
    branchP address100 * quotient100First + C (rem100First 0) + C (rem100First 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address100, modulus, linearSource, poly,
    quotient100First, rem100First, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]

/-- Checked modulus division for the branch linear polynomial at address 100. -/
noncomputable def row100First : NecessaryRow (branchP address100) (branchL address100) where
  quotient := quotient100First
  r0 := rem100First 0
  r1 := rem100First 1
  identity := division100_0

/-- Division quotient for X times the branch linear polynomial at address 100. -/
def quotient100Second : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for X times the branch linear polynomial at address 100. -/
def rem100Second : Fin 2 → ℝ := ![(0 : ℝ), (-92916/810667 : ℝ)]

theorem division100_1 : X * branchL address100 =
    branchP address100 * quotient100Second + C (rem100Second 0) + C (rem100Second 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address100, modulus, linearSource, poly,
    quotient100Second, rem100Second, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]

/-- Checked modulus division for X times the branch linear polynomial at address 100. -/
noncomputable def row100Second : NecessaryRow (branchP address100) (X * branchL address100) where
  quotient := quotient100Second
  r0 := rem100Second 0
  r1 := rem100Second 1
  identity := division100_1

theorem minor100_exact :
    rem100First 0 * rem100Second 1 - rem100Second 0 * rem100First 1 =
      (8633383056/657180984889 : ℝ) := by norm_num [rem100First, rem100Second]

/-- Rejection certificate from the two incompatible remainders at address 100. -/
noncomputable def reject100 : RejectLeaf (branchP address100)
    (branchL address100) (X * branchL address100) where
  rowA := row100First
  rowB := row100Second
  determinant_ne := by
    change rem100First 0 * rem100Second 1 - rem100Second 0 * rem100First 1 ≠ 0
    rw [minor100_exact]
    norm_num

/-- Initial root address 101, in x, q, z order. -/
def address101 : InitialRootAddress := ![true, false, true]

/-- Literal quadratic modulus at initial root address 101. -/
def P101 : Polynomial ℝ :=
  poly [
    (2744904897/8016264665596 : ℝ),
    (185879583291/8016264665596 : ℝ),
    (2381/5669 : ℝ)]

theorem P101_source : branchP address101 = P101 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address101, P101, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Division quotient for the branch linear polynomial at address 101. -/
def quotient101First : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for the branch linear polynomial at address 101. -/
def rem101First : Fin 2 → ℝ := ![(-11214/65689 : ℝ), (-73158/65689 : ℝ)]

theorem division101_0 : branchL address101 =
    branchP address101 * quotient101First + C (rem101First 0) + C (rem101First 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address101, modulus, linearSource, poly,
    quotient101First, rem101First, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Checked modulus division for the branch linear polynomial at address 101. -/
noncomputable def row101First : NecessaryRow (branchP address101) (branchL address101) where
  quotient := quotient101First
  r0 := rem101First 0
  r1 := rem101First 1
  identity := division101_0

/-- Division quotient for X times the branch linear polynomial at address 101. -/
def quotient101Second : Polynomial ℝ := poly [(-414732702/156405509 : ℝ)]

/-- Constant and linear remainder for X times the branch linear polynomial at address 101. -/
def rem101Second : Fin 2 → ℝ :=
  ![
    (42169624623/46443853379638 : ℝ),
    (-12078691606265139/110582814896918078 : ℝ)]

theorem division101_1 : X * branchL address101 =
    branchP address101 * quotient101Second + C (rem101Second 0) + C (rem101Second 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address101, modulus, linearSource, poly,
    quotient101Second, rem101Second, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Checked modulus division for X times the branch linear polynomial at address 101. -/
noncomputable def row101Second : NecessaryRow (branchP address101) (X * branchL address101) where
  quotient := quotient101Second
  r0 := rem101Second 0
  r1 := rem101Second 1
  identity := division101_1

theorem minor101_exact :
    rem101First 0 * rem101Second 1 - rem101Second 0 * rem101First 1 =
      (14129818005709350/718788296829967507 : ℝ) := by norm_num [rem101First, rem101Second]

/-- Rejection certificate from the two incompatible remainders at address 101. -/
noncomputable def reject101 : RejectLeaf (branchP address101)
    (branchL address101) (X * branchL address101) where
  rowA := row101First
  rowB := row101Second
  determinant_ne := by
    change rem101First 0 * rem101Second 1 - rem101Second 0 * rem101First 1 ≠ 0
    rw [minor101_exact]
    norm_num

/-- Initial root address 110, in x, q, z order. -/
def address110 : InitialRootAddress := ![true, true, false]

/-- Literal quadratic modulus at initial root address 110. -/
def P110 : Polynomial ℝ :=
  poly [
    (108277585944147/124971562070475241 : ℝ),
    (315341809041/8016264665596 : ℝ),
    (2381/5669 : ℝ)]

theorem P110_source : branchP address110 = P110 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address110, P110, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Division quotient for the branch linear polynomial at address 110. -/
def quotient110First : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for the branch linear polynomial at address 110. -/
def rem110First : Fin 2 → ℝ := ![(-92916/810667 : ℝ), (73158/65689 : ℝ)]

theorem division110_0 : branchL address110 =
    branchP address110 * quotient110First + C (rem110First 0) + C (rem110First 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address110, modulus, linearSource, poly,
    quotient110First, rem110First, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Checked modulus division for the branch linear polynomial at address 110. -/
noncomputable def row110First : NecessaryRow (branchP address110) (branchL address110) where
  quotient := quotient110First
  r0 := rem110First 0
  r1 := rem110First 1
  identity := division110_0

/-- Division quotient for X times the branch linear polynomial at address 110. -/
def quotient110Second : Polynomial ℝ := poly [(414732702/156405509 : ℝ)]

/-- Constant and linear remainder for X times the branch linear polynomial at address 110. -/
def rem110Second : Fin 2 → ℝ :=
  ![
    (-1567657160598042/682350460534030717 : ℝ),
    (-24209528580709083/110582814896918078 : ℝ)]

theorem division110_1 : X * branchL address110 =
    branchP address110 * quotient110Second + C (rem110Second 0) + C (rem110Second 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address110, modulus, linearSource, poly,
    quotient110Second, rem110Second, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Checked modulus division for X times the branch linear polynomial at address 110. -/
noncomputable def row110Second : NecessaryRow (branchP address110) (X * branchL address110) where
  quotient := quotient110Second
  r0 := rem110Second 0
  r1 := rem110Second 1
  identity := division110_1

theorem minor110_exact :
    rem110First 0 * rem110Second 1 - rem110Second 0 * rem110First 1 =
      (19875446068051350/718788296829967507 : ℝ) := by norm_num [rem110First, rem110Second]

/-- Rejection certificate from the two incompatible remainders at address 110. -/
noncomputable def reject110 : RejectLeaf (branchP address110)
    (branchL address110) (X * branchL address110) where
  rowA := row110First
  rowB := row110Second
  determinant_ne := by
    change rem110First 0 * rem110Second 1 - rem110Second 0 * rem110First 1 ≠ 0
    rw [minor110_exact]
    norm_num

/-- Initial root address 111, in x, q, z order. -/
def address111 : InitialRootAddress := ![true, true, true]

/-- Literal quadratic modulus at initial root address 111. -/
def P111 : Polynomial ℝ :=
  poly [
    (24133325067/44089455660778 : ℝ),
    (11874831/353513171 : ℝ),
    (2381/5669 : ℝ)]

theorem P111_source : branchP address111 = P111 := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, address111, P111, modulus, poly, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Division quotient for the branch linear polynomial at address 111. -/
def quotient111First : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for the branch linear polynomial at address 111. -/
def rem111First : Fin 2 → ℝ := ![(-11214/65689 : ℝ), (0 : ℝ)]

theorem division111_0 : branchL address111 =
    branchP address111 * quotient111First + C (rem111First 0) + C (rem111First 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address111, modulus, linearSource, poly,
    quotient111First, rem111First, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]

/-- Checked modulus division for the branch linear polynomial at address 111. -/
noncomputable def row111First : NecessaryRow (branchP address111) (branchL address111) where
  quotient := quotient111First
  r0 := rem111First 0
  r1 := rem111First 1
  identity := division111_0

/-- Division quotient for X times the branch linear polynomial at address 111. -/
def quotient111Second : Polynomial ℝ := poly [(0 : ℝ)]

/-- Constant and linear remainder for X times the branch linear polynomial at address 111. -/
def rem111Second : Fin 2 → ℝ := ![(0 : ℝ), (-11214/65689 : ℝ)]

theorem division111_1 : X * branchL address111 =
    branchP address111 * quotient111Second + C (rem111Second 0) + C (rem111Second 1)*X := by
  apply Polynomial.funext
  intro u
  norm_num [branchP, branchL, address111, modulus, linearSource, poly,
    quotient111Second, rem111Second, rootX, rootQ, rootZ,
    c0, c1, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]

/-- Checked modulus division for X times the branch linear polynomial at address 111. -/
noncomputable def row111Second : NecessaryRow (branchP address111) (X * branchL address111) where
  quotient := quotient111Second
  r0 := rem111Second 0
  r1 := rem111Second 1
  identity := division111_1

theorem minor111_exact :
    rem111First 0 * rem111Second 1 - rem111Second 0 * rem111First 1 =
      (125753796/4315044721 : ℝ) := by norm_num [rem111First, rem111Second]

/-- Rejection certificate from the two incompatible remainders at address 111. -/
noncomputable def reject111 : RejectLeaf (branchP address111)
    (branchL address111) (X * branchL address111) where
  rowA := row111First
  rowB := row111Second
  determinant_ne := by
    change rem111First 0 * rem111Second 1 - rem111Second 0 * rem111First 1 ≠ 0
    rw [minor111_exact]
    norm_num

@[simp] theorem ell0_exact :
    sourceEll primeData x0 = (2988298755388863/23321244374500506164 : ℝ) := by
  norm_num [sourceEll, sourceP1a, sourceP1b, sourceP1c, sourceP2a, sourceP2b,
    sourceP2c, sourceC20, x0, rootX, y, Compatible31NumeratorSources.diag, prod]
@[simp] theorem m0_exact : sourceM primeData x0 = (-693931809746385/5830311093625126541 : ℝ) := by
  norm_num [sourceM, sourceP1a, sourceP1b, sourceP1c, sourceP2a, sourceP2b,
    sourceP2c, sourceC20, x0, rootX, y, Compatible31NumeratorSources.diag, prod]
theorem ell0_ne : sourceEll primeData x0 ≠ 0 := by rw [ell0_exact]; norm_num
@[simp] theorem r0_exact : sourceRecoveredR primeData x0 = (1580/1701 : ℝ) := by
  norm_num [sourceRecoveredR]

/-- Literal quadratic coefficient in survivor pair equation 03. -/
def JA03 : Polynomial ℝ :=
  poly [
    (-178185850393257/5842678732501474697 : ℝ),
    (-2828346831639/8245092584232104 : ℝ)]

theorem JA03_source :
    sourceJA primeData x0 q0 z0 0 3 = JA03 := by
  apply Polynomial.funext
  intro u
  norm_num [sourceJA, numeratorMatrix, denominator, sourceA, sourceB,
    JA03, poly, x0, q0, z0, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Literal linear coefficient in survivor pair equation 03. -/
def JB03 : Polynomial ℝ :=
  poly [
    (0 : ℝ),
    (487517220288/1030636573029013 : ℝ),
    (967296072/181802182577 : ℝ)]

theorem JB03_source :
    sourceJB primeData x0 q0 z0 (sourceRecoveredR primeData x0) 0 3 = JB03 := by
  rw [r0_exact]
  apply Polynomial.funext
  intro u
  norm_num [sourceJB, numeratorMatrix, denominator, sourceA, sourceB,
    JB03, poly, x0, q0, z0, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Literal constant term in survivor pair equation 03. -/
def JC03 : Polynomial ℝ :=
  poly [
    (0 : ℝ),
    (0 : ℝ),
    (43700580/181802182577 : ℝ),
    (173415/64139066 : ℝ)]

theorem JC03_source :
    sourceJC primeData x0 q0 z0 (sourceRecoveredR primeData x0) 0 3 = JC03 := by
  rw [r0_exact]
  apply Polynomial.funext
  intro u
  norm_num [sourceJC, numeratorMatrix, denominator, sourceA, sourceB,
    JC03, poly, x0, q0, z0, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Literal quadratic coefficient in survivor pair equation 04. -/
def JA04 : Polynomial ℝ := poly [(0 : ℝ), (-1853054820729/8245092584232104 : ℝ)]

theorem JA04_source :
    sourceJA primeData x0 q0 z0 0 4 = JA04 := by
  apply Polynomial.funext
  intro u
  norm_num [sourceJA, numeratorMatrix, denominator, sourceA, sourceB,
    JA04, poly, x0, q0, z0, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Literal linear coefficient in survivor pair equation 04. -/
def JB04 : Polynomial ℝ :=
  poly [
    (0 : ℝ),
    (249570223/727208730308 : ℝ),
    (9206130697/2181626190924 : ℝ)]

theorem JB04_source :
    sourceJB primeData x0 q0 z0 (sourceRecoveredR primeData x0) 0 4 = JB04 := by
  rw [r0_exact]
  apply Polynomial.funext
  intro u
  norm_num [sourceJB, numeratorMatrix, denominator, sourceA, sourceB,
    JB04, poly, x0, q0, z0, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Literal constant term in survivor pair equation 04. -/
def JC04 : Polynomial ℝ :=
  poly [
    (0 : ℝ),
    (-3321835/62343172152 : ℝ),
    (-964395091/654603307596 : ℝ),
    (-959563/96208599 : ℝ)]

theorem JC04_source :
    sourceJC primeData x0 q0 z0 (sourceRecoveredR primeData x0) 0 4 = JC04 := by
  rw [r0_exact]
  apply Polynomial.funext
  intro u
  norm_num [sourceJC, numeratorMatrix, denominator, sourceA, sourceB,
    JC04, poly, x0, q0, z0, rootX, rootQ, rootZ,
    c0, residualR, residualZ, Compatible31NumeratorSources.diag, prod, y]
  ring

/-- Linear coefficient of the survivor equation obtained from rows 03 and 04. -/
def lam0 : Polynomial ℝ :=
  poly [
    (0 : ℝ),
    (-44469882418089787186311/4248846982659952187142959016676 : ℝ),
    (-840078487277597547441/5995903309451334891011408032 : ℝ),
    (-266284400365295361/1057665074872346955549728 : ℝ)]

/-- Constant coefficient of the survivor equation obtained from rows 03 and 04. -/
def mu0 : Polynomial ℝ :=
  poly [
    (0 : ℝ),
    (2435818906753435665/1498975827362833722752852008 : ℝ),
    (757978874868093845659/11991806618902669782022816064 : ℝ),
    (2740108461029196257/3172995224617040866649184 : ℝ),
    (375845031271017/93284977498002024656 : ℝ)]

/-- Literal survivor polynomial from the joint elimination row 03. -/
def F0 : Polynomial ℝ :=
  poly [
    (0 : ℝ),
    (0 : ℝ),
    (-1057214736984619846122258003052234399835847750426825
      / 13128081541630185587764855879802056751554700036615697873246004108555884608 : ℝ),
    (16198450205902374317528759620224666045989742886395
      / 18526133768396804498521581767228162641107355846344255245363914776582656 : ℝ),
    (6785526266722935832903718489179050210614018412165
      / 26143776706151779147675543153611801222236522626698543299155286331392 : ℝ),
    (307268261605827744789075479872316184171233576745
      / 36893669721152625362745518650360629701515643149336452000924729344 : ℝ),
    (188391652206696708262754749035979427536953105
      / 1626991961596076264012414828468893530671884069030536779014144 : ℝ),
    (219319674853757216867206470509397200983755
      / 286998052848134814607940523631838689481722361797589835776 : ℝ),
    (24856682890651071930364399085287895265
      / 12656467315581884574349114642434233969029915408254976 : ℝ)]

theorem lambda_source : sourceLambda primeData x0 q0 z0
    (sourceRecoveredR primeData x0) = lam0 := by
  unfold sourceLambda
  rw [JA03_source, JB04_source, JA04_source, JB03_source]
  apply Polynomial.funext
  intro u
  norm_num [JA03, JB04, JA04, JB03, lam0, poly]
  ring

theorem mu_source : sourceMu primeData x0 q0 z0
    (sourceRecoveredR primeData x0) = mu0 := by
  unfold sourceMu
  rw [JA03_source, JC04_source, JA04_source, JC03_source]
  apply Polynomial.funext
  intro u
  norm_num [JA03, JC04, JA04, JC03, mu0, poly]
  ring

theorem F_source : survivorF = F0 := by
  unfold survivorF sourceF
  rw [JA03_source, JB03_source, JC03_source, lambda_source, mu_source]
  apply Polynomial.funext
  intro u
  norm_num [JA03, JB03, JC03, lam0, mu0, F0, poly]
  ring

/-- Quotient when the survivor polynomial is divided by the address 000 modulus. -/
def quotient000 : Polynomial ℝ :=
  poly [
    (233651912318830146723768739799975151984064690124634465
      / 11292345472653514626810850864069185343610013253157291965238139157259085807616 : ℝ),
    (-383664880654893508577616978325082351369564351600385
      / 995973317397558178409847491979995179362322565986707705524619788080709632 : ℝ),
    (-5207934267394855218074303214376042177625037418335
      / 87843827606064400988697079906508659319308746338570092214201780568064 : ℝ),
    (23728178161451600585729113987569756815807622975
      / 7747735721120515169227119413168870993059511936723416141665353728 : ℝ),
    (82482584442261243816442444587208511789181705
      / 683342363831408993581506386767407919655980943440061398982656 : ℝ),
    (158768795332131205644838794337635888118215
      / 120540194713601868686100967854543644321040914348220391424 : ℝ),
    (24856682890651071930364399085287895265
      / 5315760924043123508824350319921663623259874508212224 : ℝ)]

/-- Constant and linear remainders of the survivor division, in that order. -/
def rem000 : Fin 2 → ℝ :=
  ![
    (-86657054892720043647058073985754584343001896338114555013665
      / 3456241838957478942868389146569500809449889933422094122672240435568356257780212432896 : ℝ),
    (-142294014602167559354775162538184867558295396285902389185
      / 304836994086918234509471612856720833431812483103024706533095822505587957115912192 : ℝ)]

/-- Original 8187-byte certificate quotient and remainder are preserved exactly. -/
theorem division000 : survivorF = branchP address000 * quotient000 +
    C (rem000 0) + C (rem000 1) * X := by
  rw [F_source, P000_source]
  apply Polynomial.funext
  intro u
  norm_num [F0, P000, quotient000, rem000, poly]
  ring

/-- Checked division row for the joint survivor equation at address 000. -/
noncomputable def row000 : NecessaryRow (branchP address000) survivorF where
  quotient := quotient000
  r0 := rem000 0
  r1 := rem000 1
  identity := division000

/-- Isolation certificate using the nonzero linear remainder at address 000. -/
noncomputable def isolate000 : IsolateLeaf (branchP address000) survivorF where
  row := row000
  slope_ne := by change rem000 1 ≠ 0; norm_num [rem000]

theorem isolated_u_exact : isolate000.candidate = (-609/11338 : ℝ) := by
  norm_num [IsolateLeaf.candidate, isolate000, row000, rem000]

/-- Repeated P is retained. Isolation above uses the JOINT source row instead. -/
theorem repeated_modulus_exact : P000 =
    C (2381/5669 : ℝ) * (X + C (609/11338 : ℝ))^2 := by
  apply Polynomial.funext
  intro u
  norm_num [P000, poly]
  ring

/-- All seven wrong addresses are rejected by numerator sources ONLY. -/
noncomputable def rejectWrong (bits : InitialRootAddress) (hne : bits ≠ address000) :
    RejectLeaf (branchP bits) (branchL bits) (X * branchL bits) := by
  have hext : bits = ![bits 0, bits 1, bits 2] := by
    funext i
    fin_cases i <;> rfl
  cases h0 : bits 0 <;> cases h1 : bits 1 <;> cases h2 : bits 2
  all_goals simp only [h0, h1, h2] at hext
  · exact False.elim (hne (by simpa [address000] using hext))
  · simpa only [hext, address001] using reject001
  · simpa only [hext, address010] using reject010
  · simpa only [hext, address011] using reject011
  · simpa only [hext, address100] using reject100
  · simpa only [hext, address101] using reject101
  · simpa only [hext, address110] using reject110
  · simpa only [hext, address111] using reject111

end
end C109DRE21.Prime31Rows
