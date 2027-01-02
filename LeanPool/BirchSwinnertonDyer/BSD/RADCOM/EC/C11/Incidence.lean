/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathFacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.ThetaMat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Shear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Sigma
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathFacts.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Double.Consequences

/-! # Incidence data between parallel families -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

/-- A finite stack of path probes in one direction. -/
structure Stack (w : I → ℤ) where
  /-- The number of probes in the stack. -/
  k : ℕ
  /-- The family of points attached to each probe. -/
  a : Fin k → I → Γ
  /-- The line attached to each probe. -/
  L : Fin k → Line M
  /-- The integer degree attached to each probe. -/
  d : Fin k → ℤ
  /-- The finite set of sites attached to each probe. -/
  S : Fin k → Finset Γ

namespace Stack

variable {w : I → ℤ} (s : Stack w)

/-- The index set of all samples: a branch together with a point of its sample set. -/
abbrev ambient := (i : Fin s.k) × ↥(s.S i)

/-- The torsion tuple of a sample along its branch path. -/
def site (x : s.ambient) : I → Γ :=
  pathT (s.a x.1) w x.2.val

variable [Fintype I]

/-- The sum of the torsion lines at all sample points. -/
def Ambient [DecidableEq Γ] : Bundle (mp I) s.ambient :=
  Bundle.lines (fun x => torLine (s.site x))

variable (T : Matrix I I ℤ)

/-- The `i`-th branch line adjusted by the twist coming from `T`. -/
def twist (i : Fin s.k) : Line M := s.L i + adj (s.a i) w T
/-- The twisted degree of branch `i`: `d i` plus the value of `T` on `w`. -/
def deg (i : Fin s.k) : ℤ := s.d i + qval T w

/-- The index type of the basis of branch `i`, of size the twisted degree. -/
abbrev block (i : Fin s.k) := Fin (s.deg T i).toNat
/-- The index type of the whole source basis, over all branches. -/
abbrev src := (i : Fin s.k) × s.block T i

/-- The bundle of sections along the `i`-th path for the twisted line. -/
abbrev Block (i : Fin s.k) : Bundle (mp I) (s.block T i) :=
  pathVB (s.a i) w (s.twist T i) (s.deg T i)

/-- The direct sum of the branch bundles. -/
def Src : Bundle (mp I) (s.src T) :=
  Bundle.sigma (s.Block T)

/-- The matrix of values of the branch `i` basis at its sample points. -/
abbrev rowsBlock (i : Fin s.k) : Matrix (s.S i) (s.block T i) (mp I).Fn :=
  pathRows (s.a i) w (s.twist T i) (s.deg T i) (s.S i)

/-- The block diagonal matrix of sample evaluations over all branches. -/
def rows : Matrix s.ambient (s.src T) (mp I).Fn :=
  Matrix.blockDiagonal' (s.rowsBlock T)

/-- Validity for the twist `T`: each branch line has the stated degree, and the twisted degree is
positive and below the sample count. -/
structure ValidAt : Prop where
  twist (i : Fin s.k) : IsTwist (s.L i) (s.d i)
  pos (i : Fin s.k) : 0 < s.deg T i
  lt (i : Fin s.k) : s.deg T i < (s.S i).card

variable {s T}

lemma ValidAt.isTwist (h : s.ValidAt T) (hs : T.IsSymm) (i : Fin s.k) :
    IsTwist (s.twist T i) (s.deg T i) :=
  (h.twist i).add (isTwist_adj hs _ _)

variable (s)

lemma deg_zero (i : Fin s.k) : s.deg 0 i = s.d i := by simp [deg]
lemma twist_zero (i : Fin s.k) : s.twist 0 i = s.L i := by simp [twist]

/-- Negative target index type. -/
abbrev target (B : BMat) (q : BVec) :=
  (_ : Fin s.k) × Fin (-qval B q).toNat

end Stack

open scoped Matrix

/-- Incidence data shared across labels. -/
structure Incidence (A : Matrix I (Fin 2) ℤ) (p q : Bool → BVec) where
  /-- The stack of probes for each positive direction. -/
  pos (i : Bool) : Stack (A.mulVec (p i))
  /-- The stack of probes for each negative direction. -/
  neg (j : Bool) : Stack (A.mulVec (q j))
  /-- The coefficient matrix from the positive ambient indices to the negative ones. -/
  coeff (i j) : Matrix (neg j).ambient (pos i).ambient KB
  coeff_zero (i j x y) :
    (neg j).site x ≠ (pos i).site y → coeff i j x y = 0

variable [Fintype I] {A : Matrix I (Fin 2) ℤ} {p q : Bool → BVec}

/-- A coefficient block of an incidence, as a matrix of constant functions. -/
def Incidence.coeffMat (c : Incidence A p q) (i j : Bool) :
    Matrix (c.neg j).ambient (c.pos i).ambient (mp I).Fn :=
  (c.coeff i j).map (algebraMap KB _)

lemma Incidence.coeff_mem [DecidableEq Γ] (c : Incidence A p q) (i j : Bool) :
    c.coeffMat i j ∈ (c.pos i).Ambient.hom (c.neg j).Ambient := by
  rw [Stack.Ambient, Stack.Ambient, Bundle.mem_lines_lines]
  intro x y
  rw [coeffMat, Matrix.map_apply]
  by_cases e : (c.neg j).site x = (c.pos i).site y
  · rw [e, sub_self, Line.mem_zero]
    exact (mp I).Reg.algebraMap_mem _
  · rw [c.coeff_zero _ _ _ _ e, map_zero]
    exact Submodule.zero_mem _

/-- Middle rank index type. -/
abbrev middle (B : BMat) := Fin (-B.det).toNat

/-- Realization in bundles at a given label. -/
structure Realization [DecidableEq Γ] (c : Incidence A p q)
    (B : BMat) (T : Matrix I I ℤ) where
  valid_pos (i) : (c.pos i).ValidAt T
  valid_neg (j) : (c.neg j).ValidAt T
  /-- The bundle of middle rank over `surf` through which the maps factor. -/
  U : Bundle surf (middle B)
  shear : Shear B U
  /-- The bundle on `mp I` receiving each negative stack. -/
  Q (j : Bool) : Bundle (mp I) ((c.neg j).target B (q j))
  /-- The section matrix from the positive source into the middle bundle. -/
  f (i) : Matrix (middle B) ((c.pos i).src T) (mp I).Fn
  /-- The section matrix from the middle bundle to the negative target. -/
  g (j) : Matrix ((c.neg j).target B (q j)) (middle B) (mp I).Fn
  /-- The matrix from the negative ambient indices to the negative target. -/
  π (j) : Matrix ((c.neg j).target B (q j)) (c.neg j).ambient (mp I).Fn
  f_mem (i) : f i ∈ ((c.pos i).Src T).hom (U.pull (aff 0 Aᵀ))
  g_mem (j) : g j ∈ (U.pull (aff 0 Aᵀ)).hom (Q j)
  π_mem (j) : π j ∈ (c.neg j).Ambient.hom (Q j)
  epi (i) : Mat.SplitEpi (f i)
  mono (j) : Mat.SplitMono (g j)
  ses (j) : Mat.Split ((c.neg j).rows T) (π j)
  eqn (i j) : g j * f i = π j * c.coeffMat i j * (c.pos i).rows T

/-- The middle bundle of a realization pulled back along the affine map given by `Aᵀ`. -/
abbrev Realization.H [DecidableEq Γ] {c : Incidence A p q} {B T}
    (r : Realization c B T) : Bundle (mp I) (middle B) :=
  r.U.pull (aff 0 Aᵀ)

/-- Existence of incidence data, for primitive directions and a finite set of symmetric twists
satisfying sign conditions. -/
class IncidenceFacts : Prop where
  exists_incidence {I : Type} [Fintype I] [DecidableEq Γ]
      (A : Matrix I (Fin 2) ℤ) (p q : Bool → BVec)
      (hp : ∀ i, IsCoprime (p i 0) (p i 1))
      (hq : ∀ j, IsCoprime (q j 0) (q j 1))
      (D : BMat) (hD : D.IsSymm)
      (S : Set (Matrix I I ℤ)) (hS : S.Finite) (h0 : 0 ∈ S)
      (good : ∀ T ∈ S, T.IsSymm ∧
        let B := D + Aᵀ * T * A
        B.det < 0 ∧ (∀ i, 0 < qval B (p i)) ∧ (∀ j, qval B (q j) < 0)) :
      ∃ c : Incidence A p q, ∀ T ∈ S, Nonempty (Realization c (D + Aᵀ * T * A) T)

namespace Stack

variable {w : I → ℤ} (s : Stack w)

section
variable [DecidableEq Γ]

/-- The sum of the torsion lines at the sample points of branch `i`. -/
abbrev ambientBlock (i : Fin s.k) : Bundle (mp I) (s.S i) :=
  Bundle.lines (fun x => torLine (s.site ⟨i,x⟩))

lemma Ambient_eq_sigma : s.Ambient = Bundle.sigma s.ambientBlock := by
  apply Bundle.ext
  intro R t
  simp only [Ambient,Bundle.lines_act, Bundle.sigma_act, ambientBlock]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    simp [Matrix.diagonal_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    simp [hij]

variable {s} {T : Matrix I I ℤ}

lemma ValidAt.rowsBlock_mem (h : s.ValidAt T) (hs : T.IsSymm) (i : Fin s.k) :
    s.rowsBlock T i ∈ (s.Block T i).hom (s.ambientBlock i) :=
  Bundle.mem_lines_right.mpr (fun x => PathFacts.pathRow_mem (h.isTwist hs i) (h.pos i)
    (s.a i) w x.val)

lemma ValidAt.rows_mem (h : s.ValidAt T) (hs : T.IsSymm) :
    s.rows T ∈ (s.Src T).hom s.Ambient := by
  rw [Ambient_eq_sigma]
  exact Bundle.blockDiagonal_mem (h.rowsBlock_mem hs)

end

variable {s} {T : Matrix I I ℤ}

lemma ValidAt.rowsBlock_mono (h : s.ValidAt T) (hs : T.IsSymm) (i : Fin s.k) :
    Mat.SplitMono (s.rowsBlock T i) :=
  PathFacts.pathRows_left (h.isTwist hs i) (h.pos i) (s.a i) w (h.lt i)

lemma ValidAt.rows_mono (h : s.ValidAt T) (hs : T.IsSymm) :
    Mat.SplitMono (s.rows T) := by
  choose g hg using h.rowsBlock_mono hs
  refine ⟨Matrix.blockDiagonal' g,?_⟩
  rw [rows, ← Matrix.blockDiagonal'_mul]
  simp_rw [hg]
  exact Matrix.blockDiagonal'_one

end Stack
end OAI.NumberTheory.BSD.RADCOM.C11EC
