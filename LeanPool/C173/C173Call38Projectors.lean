/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Init.Grind

/-! # Exact Rook–Shrikhande dark projectors (C173 §5.2, Eq. 24)

Work over integer tables scaled by sixteen, so this finite certificate
introduces no float arithmetic, decision oracle, or probability axiom.
The native covariance step is separate.
-/
@[expose] public section

namespace C173.Call38

/-- The two literal frozen graph models, using the same site order. -/
inductive PairGraph
  | rook
  | shrikhande
  deriving DecidableEq

/-- Sites 4x+y on the 4×4 grid and the corresponding Cayley graph. -/
abbrev Site := Fin 16

/-- The native 0/1 adjacency test of the adopted Rook/Shrikhande pair. -/
def adj (G : PairGraph) (i j : Site) : Bool :=
  match G with
  | .rook => i.val != j.val &&
      (i.val/4 == j.val/4 || i.val%4 == j.val%4)
  | .shrikhande =>
    let dx := (i.val/4+4-j.val/4)%4
    let dy := (i.val%4+4-j.val%4)%4
    (dx == 1 && dy == 0) || (dx == 3 && dy == 0) ||
    (dx == 0 && dy == 1) || (dx == 0 && dy == 3) ||
    (dx == 1 && dy == 1) || (dx == 3 && dy == 3)

/-- Integer tables with one row and column per physical site. -/
abbrev Table := Site → Site → Int

/-- Identity matrix encoded over integers. -/
def diag (i j : Site) : Int := if i = j then 1 else 0

/-- The matrix of the native adjacency indicator. -/
def A (G : PairGraph) (i j : Site) : Int := if adj G i j then 1 else 0

/-- The all-ones matrix; this is sixteen times the bright projector. -/
def J : Table := fun _ _ ↦ 1

/-- Sixteen times the adjacency eigenvalue +2 projector. -/
def Pplus (G : PairGraph) (i j : Site) : Int := 8*diag i j + 4*A G i j-2

/-- Sixteen times the adjacency eigenvalue -2 projector. -/
def Pminus (G : PairGraph) (i j : Site) : Int := 8*diag i j - 4*A G i j+1

/-- Literal finite table product in the physical site order. -/
def product (M N : Table) (i j : Site) : Int :=
  (List.ofFn (fun k : Site ↦ M i k*N k j)).sum

/-- Exact signed weights of the two row projections sum to the dark coordinate. -/
theorem dark_rows (G : PairGraph) (i j : Site) :
    Pplus G i j + Pminus G i j = 16*diag i j-1 := by
  unfold Pplus Pminus
  grind

/-- The actual native 16-site tables have the fixed regular and strongly
regular relations required by the covariance formula. -/
theorem adjacency_relations (G : PairGraph) :
    (∀ i j, A G i j = A G j i) ∧
    (∀ i, A G i i = 0) ∧
    (∀ i j, product (A G) J i j = 6) ∧
    (∀ i j, product (A G) (A G) i j = 4*diag i j+2) := by
  cases G <;> decide

/-- The two exact dark row matrices are symmetric. -/
theorem projector_symm (G : PairGraph) (i j : Site) :
    Pplus G i j = Pplus G j i ∧ Pminus G i j = Pminus G j i := by
  have h := (adjacency_relations G).1 i j
  have hd : diag i j = diag j i := by
    unfold diag
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,Ne.symm hij]
  simp only [Pplus,Pminus,h,hd, and_self]

/-- Multiplication by the native adjacency gives exactly the three rates
6, +2 and -2, with the bright mode retained separately. -/
theorem projector_eigen (G : PairGraph) :
    (∀ i j, product (A G) (Pplus G) i j = 2*Pplus G i j) ∧
    (∀ i j, product (A G) (Pminus G) i j = -2*Pminus G i j) := by
  cases G <;> decide

/-- Exact scaled idempotence, dark orthogonality, and absence of any
bright leakage. These are entrywise statements for both actual tables. -/
theorem projector_products (G : PairGraph) :
    (∀ i j, product (Pplus G) (Pplus G) i j = 16*Pplus G i j) ∧
    (∀ i j, product (Pminus G) (Pminus G) i j = 16*Pminus G i j) ∧
    (∀ i j, product (Pplus G) (Pminus G) i j = 0) ∧
    (∀ i j, product J (Pplus G) i j = 0) ∧
    (∀ i j, product J (Pminus G) i j = 0) := by
  cases G <;> decide

/-- Diagonal entries read back the ranks 6 and 9 after division by 16.
This also fixes both variance multiplicities in Appendix E. -/
theorem projector_diagonal (G : PairGraph) (i : Site) :
    Pplus G i i = 6 ∧ Pminus G i i = 9 := by
  have h := (adjacency_relations G).2.1 i
  simp only [Pplus,Pminus,diag,ite_true,h]
  decide

section Coefficients
variable {R : Type} [Lean.Grind.CommRing R]

/-- Combining the two dark time coefficients gives the exact I,A,J
expansion with no extra normalization beyond the common factor 16. -/
theorem dark_covariance_scalars (fPlus fMinus i a j : R) :
    fPlus*(8*i+4*a-2*j) + fMinus*(8*i-4*a+j) =
      8*(fPlus+fMinus)*i + 4*(fPlus-fMinus)*a + (fMinus-2*fPlus)*j := by
  grind

/-- Adding and removing the single bright projector is exact even when
the dark eigenvalues or the physical observation times coincide. -/
theorem bright_removal_scalars (bright fPlus fMinus i a j : R) :
    (bright*j + fPlus*(8*i+4*a-2*j) + fMinus*(8*i-4*a+j)) - bright*j =
      8*(fPlus+fMinus)*i + 4*(fPlus-fMinus)*a + (fMinus-2*fPlus)*j := by
  grind

end Coefficients
end C173.Call38
