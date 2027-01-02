/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Graph.Power
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Listen
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.DivFilter
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Literal arrays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open scoped Classical in
/-- The index type with `D^2` elements. -/
abbrev Block (D : ℕ) := Fin (D ^ 2)

open scoped Classical in
/-- Rows in the literal power. -/
@[instance_reducible]
def Word : (n D : ℕ) → Type
  | 0, _ => Unit
  | n+1, D => Block D × Word n D

open scoped Classical in
instance wordFin : (n D : ℕ) → Fintype (Word n D)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | n+1, D =>
    let := wordFin n D
    inferInstanceAs (Fintype (Block D × Word n D))

open scoped Classical in
/-- Pairs of a slot in `I` and a word of length `n` over `D`. -/
abbrev Ix (I : Slots) (n D : ℕ) := I × Word n D

open scoped Classical in
/-- Concatenating literal coordinates. -/
def zip : (n m k : ℕ) → n + m = k → (D : ℕ) →
    Word n D × Word m D ≃ Word k D
  | 0, m, k, h, D =>
    (show m = k from Nat.zero_add m ▸ h) ▸ Equiv.punitProd (Word m D)
  | _+1, _, 0, _, _ => by omega
  | n+1, m, k+1, _, D =>
    (Equiv.prodAssoc (Block D) (Word n D) (Word m D)).trans
      (Equiv.prodCongr (Equiv.refl _) (zip n m k (by omega) D))

open scoped Classical in
/-- The permutation of words of length `k = n + m` exchanging the two blocks. -/
def twist (n m k : ℕ) (h : n + m = k) (D : ℕ) : Equiv.Perm (Word k D) :=
  (zip n m k h D).symm.trans ((Equiv.prodComm ..).trans (zip m n k (by omega) D))

open scoped Classical in
/-- Matrix with support from a chosen subset of slots to the complement.
Strictly global bounds are OK: data given with eventual bounds can always
be truncated, and used on a filter-large set. -/
structure Code (K : Type) [Field K] (I : Slots) (n : ℕ) where
  /-- The Boolean marking of slots into sources and targets. -/
  src : I → Bool
  /-- The integral matrix over `K` at each depth `D`. -/
  mat (D : ℕ) : Matrix (Ix I n D) (Ix I n D) K
  support (D i j) : mat D i j ≠ 0 → src i.1 = false ∧ src j.1 = true
  integral (D i j) : IsIntegral ℤ (mat D i j)
  /-- The nonnegative fee controlling the growth of matrix entries. -/
  fee : ℝ
  nonneg : 0 ≤ fee
  bound (D i j) (σ : K →+* ℂ) : ‖σ (mat D i j)‖ ≤ Real.exp ((D : ℝ)^2 * fee)

variable {K : Type} [Field K]

namespace Code
variable {I J L : Slots} {n : ℕ}

open scoped Classical in
/-- Matrix of equations for the graph. -/
def eqns (c : Code K I n) (D : ℕ) : Matrix (Ix I n D) (Ix I n D) K :=
  Matrix.diagonal (fun i => if c.src i.1 then 0 else 1) - c.mat D

open scoped Classical in
/-- Literal graph. -/
def literal (c : Code K I n) (D : ℕ) : Submodule K (Ix I n D → K) :=
  LinearMap.ker (c.eqns D).mulVecLin

open scoped Classical in
/-- The dimension of the intersection of the two literal spaces divided by the number of indices. -/
def overlap (c c' : Code K I n) (D : ℕ) : ℝ :=
  (Module.finrank K ↥(c.literal D ⊓ c'.literal D) : ℝ) / Fintype.card (Ix I n D)

open scoped Classical in
/-- The proportion of indices of the code that are sources. -/
def mass (c : Code K I n) : ℝ :=
  (Fintype.card {i // c.src i} : ℝ) / Fintype.card I

open scoped Classical in
/-- The source proportion times `fee / r`. -/
def price (c : Code K I n) (r : ℝ) : ℝ := c.mass * (c.fee / r)

open scoped Classical in
/-- Literal block sum condition. -/
structure Sum (e : (J × I) ≃ L) (c : J → Code K I n) (u : Code K L n) : Prop where
  src (j i) : u.src (e (j,i)) = (c j).src i
  mat (D j i x j' i' y) :
    u.mat D (e (j,i), x) (e (j',i'), y) =
      if j = j' then (c j).mat D (i,x) (i',y) else 0

open scoped Classical in
/-- The code `u` is the cylinder extension of `c` by identity on the last `m` letters. -/
structure Cyl (n m k : ℕ) (h : n + m = k)
    (c : Code K I n) (u : Code K I k) : Prop where
  src : u.src = c.src
  mat (D i x y i' x' y') :
    u.mat D (i, zip n m k h D (x,y)) (i', zip n m k h D (x',y')) =
      if y = y' then c.mat D (i,x) (i',x') else 0

open scoped Classical in
/-- The two-slot code `u` encodes the block twist from the first slot to the second. -/
structure Swap (n m k : ℕ) (h : n + m = k) (u : Code K .two k) : Prop where
  src : u.src = Bool.not
  mat (D x y) : u.mat D (true,y) (false,x) = if y = twist n m k h D x then 1 else 0

open scoped Classical in
/-- The codes have equal sources and their matrices differ by at most `exp (-d D^2)` for eventually
all `D`. -/
def Close (v : K → ℝ) (d : ℝ) (c c' : Code K I n) : Prop :=
  c.src = c'.src ∧
  ∀ᶠ D in divFilter, ∀ i j,
    v (c.mat D i j - c'.mat D i j) ≤ Real.exp ((D : ℝ)^2 * (-d))

end Code

/-! ## Graph arrays on a web -/

open scoped Classical in
/-- The shear on two slots sending `(x, y)` to `(x - y, y)`. -/
def dualShear : Slots.two.GLQ where
  toFun x
    | false => x false - x true
    | true => x true
  invFun x
    | false => x false + x true
    | true => x true
  left_inv x := by funext b; cases b <;> simp
  right_inv x := by funext b; cases b <;> simp
  map_add' x y := by funext b; cases b <;> simp; ring
  map_smul' c x := by funext b; cases b <;> simp [mul_sub]

variable {F : Frame} [Copies F]

open scoped Classical in
/-- The register of `I` copies of the `n`-th power of `A`. -/
abbrev reg (A : F) (I : Slots) (n : ℕ) := F.copy I ▣ powReg A n

open scoped Classical in
/-- The gate merging a `J`-copy of `I`-registers into an `L`-register along `e : J × I ≃ L`. -/
def sumGate (A : F) (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) :
    F.copy J ▣ reg A I n ⟶ᵍ reg A L n :=
  ((F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse J I ⊠ᵍ F.id _) ≫ᵍ F.perm (J.prod I) L e ⊠ᵍ F.id _

open scoped Classical in
/-- The gate appending an `m`-th power factor to an `n`-register. -/
def cylGate (A : F) (I : Slots) (n m k : ℕ) (h : n + m = k) :
    reg A I n ▣ powReg A m ⟶ᵍ reg A I k :=
  F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ powGlue A n m k h

open scoped Classical in
/-- The controlled gate exchanging the `n` and `m` blocks in the second slot of a two-slot register.
-/
def swapGate (A : F) (n m k : ℕ) (h : n + m = k) :
    reg A .two k ⟶ᵍ reg A .two k :=
  F.ctrl .two fun
    | false => F.id _
    | true => (powGlue A n m k h)⁻¹ᵍ ≫ᵍ F.swap _ _ ≫ᵍ powGlue A m n k (by omega)

open scoped Classical in
/-- A graph family in the web, on powers of A. -/
abbrev Plots (K : Type) [Field K] (W : Web F) (A : F) :=
  ∀ {I n}, Code K I n → W (reg A I n)

open scoped Classical in
/-- Equational laws at a fixed time (indicator shape and covariance).
All laws are probability-normalized. -/
structure Laws {W : Web F} [Lat W] [BlockData W] {A : F}
    (t : ℝ) (g : Plots K W A) : Prop where
  range {I n} (c : Code K I n) : anchor (-t) ≤ g c ∧ g c ≤ 0
  shape {I n} (c : Code K I n) : size (g c)^2 = -t * len (g c)

  axes {I n} (c : Code K I n) : (∀ D, c.mat D = 0) →
    g c = stack I (fun i => if c.src i then anchor (-t) else 0)
  sum (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) (c : J → Code K I n) (u : Code K L n) :
    Code.Sum e c u → g u = sumGate A J I L n e ▷ᵍ stack J (fun j => g (c j))
  cyl (I n m k) (h : n + m = k) (c : Code K I n) (u : Code K I k) :
    Code.Cyl n m k h c u → g u = cylGate A I n m k h ▷ᵍ (g c ⊗ᵍ 0)
  swap (n m k) (h : n + m = k) (u : Code K .two k) :
    Code.Swap n m k h u →
      g u = swapGate A n m k h ▷ᵍ mix .two dualShear (anchor (-t) ⊕ᵍ 0)

/-! ## Stage -/

variable {P : Type} {ν : P → ℝ}

open scoped Classical in
/-- Witness on a stage, at scale r. -/
structure Witness (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop)
    (S : Stage ν) (r : ℝ) where
  /-- The ultrafilter on depths refining `divFilter`. -/
  U : Ultrafilter ℕ
  fine : (U : Filter ℕ) ≤ divFilter
  /-- The register of the stage carrying the witness. -/
  A : S.F
  /-- The plots in the stage assigned to codes. -/
  g : Plots K S.X A
  bound {I n} (c : Code K I n) : S.h (g c) ≤ ↑(c.price r)
  laws : Laws 1 g
  rank {I n} (c c' : Code K I n) :
    Tendsto (c.overlap c') U (𝓝 (-len (g c ⊔ g c')))
  spec (p : P) {I n} (c c' : Code K I n) (d t : ℝ) :
    active p → Code.Close (v p) d c c' → 0 < t → r * t < d →
    S.R p (dil t (g c)) = S.R p (dil t (g c'))

open scoped Classical in
/-- Availability of global graphs at all positive scales. -/
def Has (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop) (S : Stage ν) : Prop :=
  ∀ r : ℝ, 0 < r → Nonempty (Witness K v active S r)

/-! ## Samples -/

open C02

variable {σ : Type*} {S : Signals F}

open scoped Classical in
/-- Sample witness in final units. All places active. -/
structure Sample (K : Type) [Field K] (v : P → K → ℝ) (place : σ → P)
    (room : σ → Room S) (r : ℝ) where
  /-- The ultrafilter on depths refining `divFilter`. -/
  U : Ultrafilter ℕ
  fine : (U : Filter ℕ) ≤ divFilter
  /-- The frame carrying the sample signals. -/
  A : F
  /-- The signal assigned to each code on the register built from `A`. -/
  signal {I n} : Code K I n → S.Var (reg A I n)
  bound {I n} (c : Code K I n) : S.cost (signal c) ≤ c.price r
  laws (a : σ) (t : ℝ) : 0 < t →
    Laws t (fun c => (room a).play (signal c) t)
  rank {I n} (c c' : Code K I n) :
    ∃ x B : ℝ, Tendsto (c.overlap c') U (𝓝 x) ∧
      ∀ (a : σ) (t : ℝ), 0 < t →
        |len ((room a).play (signal c) t ⊔ (room a).play (signal c') t) + t * x| ≤ B
  spec (a : σ) {I n} (c c' : Code K I n) (d t : ℝ) :
    Code.Close (v (place a)) d c c' → 0 < t → r * t < d →
    (room a).play (signal c) t = (room a).play (signal c') t

open scoped Classical in
/-- For every positive `r` there is a graph `Sample` at rate `r`. -/
def HasSample (K : Type) [Field K] (v : P → K → ℝ) (place : σ → P)
    (room : σ → Room S) : Prop :=
  ∀ r : ℝ, 0 < r → Nonempty (Sample K v place room r)

end OAI.NumberTheory.BSD.RADCOM.Graph
