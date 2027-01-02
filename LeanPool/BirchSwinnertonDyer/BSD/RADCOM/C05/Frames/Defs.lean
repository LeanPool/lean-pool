/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Gauss.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Basic definitions for Gaussian frames -/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss

universe u v w

/-- Metric cone of admissible flags. The inequality in `sector` uses an implicit
sector sum `s` of `a,b`:
`D` bounds `dist x s ^ 2`; the conclusion uses `dot s y ≥ dot a y + dot b y`.
No admissibility claim about `s` is needed. -/
structure Room where
  /-- The metric space with zero underlying the room. -/
  F : Type u
  [metric : MetricSpace F]
  [zero : Zero F]
  /-- The finite-dimensional inner product space serving as the central factor. -/
  Z : Type w
  [group : NormedAddCommGroup Z]
  [ips : InnerProductSpace ℝ Z]
  [fidi : FiniteDimensional ℝ Z]
  /-- The real-valued pairing on points of `F`. -/
  dot : F → F → ℝ
  /-- The scaling of a point of `F` by a real number. -/
  scale : ℝ → F → F
  /-- The projection from `F` to `Z`. -/
  proj : F → Z
  /-- The map embedding `Z` into `F`. -/
  embed : Z → F
  /-- The action of an element of `Z` on a point of `F` by shifting. -/
  shift : Z → F → F
  dot_self (a) : dot a a = dist a 0 ^ 2
  dot_symm (a b) : dot a b = dot b a
  dist_sq (a b) : dist a b ^ 2 = dot a a + dot b b - 2 * dot a b
  cs4 (a b c d) : dot a c - dot a d - dot b c + dot b d ≤ dist a b * dist c d
  sector (a b x) :
    let D := dot a a + dot b b + 2 * dot a b + dot x x - 2 * (dot a x + dot b x)
    0 ≤ D ∧ ∀ y, dot a y + dot b y ≤ dot x y + Real.sqrt D * dist y 0
  dot_scale {t : ℝ} (ht : 0 ≤ t) (a b) : dot (scale t a) b = t * dot a b
  proj_embed (z) : proj (embed z) = z
  dot_embed (z a) : dot (embed z) a = ⟪z, proj a⟫
  dot_shift (z a b) : dot (shift z a) b = dot a b + ⟪z, proj b⟫

attribute [instance] Room.metric Room.zero Room.group Room.ips Room.fidi

instance {R : Room} : Norm R.F := ⟨fun a => dist a 0⟩

/-- Real vectors of length `r`. -/
abbrev Half (r : ℕ) := Fin r → ℝ
/-- Pairs of real vectors of length `r`. -/
abbrev Param (r : ℕ) := Half r × Half r
/-- Two families of `l` columns, each column of length `r`. -/
abbrev Col (r l : ℕ) := (Fin l → Half r) × (Fin l → Half r)

variable {r l : ℕ}

/-- Evaluate column list. -/
def eval (w : Col r l) (s : Param l) : Param r :=
  (∑ k, s.1 k • w.1 k, ∑ k, s.2 k • w.2 k)

/-- The split form: dot product of first components minus dot product of second components. -/
def J (s t : Param l) : ℝ := dotProduct s.1 t.1 - dotProduct s.2 t.2

/-- Arena data for given pair of parameters. -/
structure Arena (_κ : Bool → ℝ) where
  /-- Input dimension (each half). -/
  r : ℕ
  /-- Space of tests; `good` marks the allowed cone. -/
  T : Type
  [tGrp : NormedAddCommGroup T]
  [tSp : NormedSpace ℝ T]
  [tFin : FiniteDimensional ℝ T]
  /-- The predicate marking the allowed cone of tests. -/
  good : T → Prop
  /-- The two quadratic maps from parameters to tests, indexed by `Bool`. -/
  test : Bool → QuadraticMap ℝ (Param r) T
  /-- The real bilinear pairing on the space of tests. -/
  e : T →ₗ[ℝ] T →ₗ[ℝ] ℝ
  /-- The inner product space in which the crossed error terms take values. -/
  U : Type
  [uGrp : NormedAddCommGroup U]
  [uIPS : InnerProductSpace ℝ U]
  [uFin : FiniteDimensional ℝ U]
  /-- Error envelope; used on halves crossed between two probes. -/
  env : Param r → ℝ
  /-- The bilinear map from two parameter halves into `U`. -/
  cxy : Half r →ₗ[ℝ] Half r →ₗ[ℝ] U
  /-- Arbitrary nonnegative moments, indexed by j ≥ 0. Homogeneity degree 2j+2. -/
  moment : ℕ → U → ℝ
  /-- Allowed gradings; output uses one of these. -/
  Grade : Type v
  /-- The room associated with each grading. -/
  room : Grade → Room.{u,w}
  /-- The linear functional on tests given by a grading and a point of its room. -/
  d : (h : Grade) → (room h).F → T →ₗ[ℝ] ℝ
  /-- The linear map from tests to the central factor of the room. -/
  g : (h : Grade) → T →ₗ[ℝ] (room h).Z
  /-- The map from `U` into the room of each grading. -/
  p : (h : Grade) → U → (room h).F
  /-- The real bilinear form on tests attached to each grading. -/
  b : Grade → T →ₗ[ℝ] T →ₗ[ℝ] ℝ
  /-- Optimizer at a good test with three charges (which may be zero). -/
  opt : (h : Grade) → T → (room h).F → (room h).F → (room h).F → (room h).F

attribute [instance] Arena.tGrp Arena.tSp Arena.tFin Arena.uGrp Arena.uIPS Arena.uFin

/-- `κ i` if `i = j`, and `0` otherwise. -/
def kij (κ : Bool → ℝ) (i j : Bool) : ℝ := if i = j then κ i else 0

variable {κ : Bool → ℝ}

namespace Arena

variable (A : Arena κ)

/-- The bilinear map `cxy` evaluated on the two halves of `z`. -/
def c (z : Param A.r) : A.U := A.cxy z.1 z.2

/-- Half the sum of the mixed values of `cxy` on the halves of `z` and `u`. -/
def cpolar (z u : Param A.r) : A.U :=
  (2⁻¹ : ℝ) • (A.cxy z.1 u.2 + A.cxy u.1 z.2)

/-- The optimizer `A.opt` at test `X` with all charges zero. -/
def G (h : A.Grade) (X : A.T) := A.opt h X 0 0 0

/-- The degree of `y` at `X` plus the pairings of `y` with the charges `a`, `b`, `c`. -/
def score (h : A.Grade) (X : A.T) (a b c y : (A.room h).F) : ℝ :=
  A.d h y X + (A.room h).dot a y + (A.room h).dot b y + (A.room h).dot c y

/-- Refinement move. No closure-under-composition axiom needed. -/
structure Move (h h' : A.Grade) where
  /-- The transport of points from the room of `h` to the room of `h'`. -/
  tr : (A.room h).F → (A.room h').F
  /-- The linear map between the central factors of the two rooms. -/
  inc : (A.room h).Z →ₗ[ℝ] (A.room h').Z
  norm_tr (y) : ‖tr y‖ = ‖y‖
  dot_tr (y z) : (A.room h).dot y z ≤ (A.room h').dot (tr y) (tr z)
  tr_embed (z) : tr ((A.room h).embed z) = (A.room h').embed (inc z)
  tr_p (v) : tr (A.p h v) = A.p h' v
  d_tr {X} (hX : A.good X) (y) : A.d h y X ≤ A.d h' (tr y) X

/-- Arena laws, used at one finite instance. -/
class Valid : Prop where
  k_pos (i) : 0 < κ i
  good_zero : A.good 0
  good_add {X Y} : A.good X → A.good Y → A.good (X + Y)
  good_smul {t : ℝ} {X} : 0 ≤ t → A.good X → A.good (t • X)
  good_test (i z) : A.good (A.test i z)
  d_scale (h) {t : ℝ} (ht : 0 ≤ t) (a X) :
    A.d h ((A.room h).scale t a) X = t * A.d h a X
  d_shift (h z a X) :
    A.d h ((A.room h).shift z a) X = A.d h a X + ⟪A.g h X, z⟫
  norm_p (h v) : ‖A.p h v‖ = ‖v‖
  dist_p (h v w) : dist (A.p h v) (A.p h w) ≤ dist v w
  d_p (h i z v) : ⟪A.c z, v⟫ ≤ A.d h (A.p h v) (A.test i z)
  score_opt (h) {X} (hX : A.good X) (a b c) :
    A.score h X a b c (A.opt h X a b c) = ‖A.opt h X a b c‖ ^ 2
  support (h) {X} (hX : A.good X) (a b c y) :
    A.score h X a b c y ≤ (A.room h).dot (A.opt h X a b c) y
  bonus (h) {X Y} (hX : A.good X) (hY : A.good Y) :
    A.b h X Y ≤ A.d h (A.G h X) Y
  b_test (h i j z u) :
    A.b h (A.test i z) (A.test j u) =
      A.e (A.test i z) (A.test j u) +
        kij κ i j * ‖A.g h ((A.test i).associated z u)‖ ^ 2
  cont_probe (h i) : Continuous (fun z => A.G h (A.test i z))
  sharp (h i) {m : ℕ} (L : Param m →ₗ[ℝ] Param A.r) :
    let μ := gauss (Param m)
    let X := fun z => A.test i (L z)
    let T := avg μ X
    κ i / 2 * avg μ (fun z => ‖A.G h (X z)‖ ^ 2) + A.e T T ≤
      (1 + κ i / 2) * avg μ (fun z => (A.room h).dot (A.G h T) (A.G h (X z)))
  refine (h) {X} (hX : A.good X) (a b c) {ε : ℝ} (hε : 0 < ε) :
    let P := A.opt h X a b c
    ∃ (h' : A.Grade) (m : A.Move h h') (H : (A.room h').Z),
      dist (A.opt h' X (m.tr a) (m.tr b) (m.tr c)) (m.tr P) ≤ ε ∧
      dist (m.tr P) ((A.room h').embed H) ≤ ε ∧
      ∀ y, (A.room h').dot (m.tr P) (m.tr y) ≤ (A.room h).dot P y + ε * ‖y‖
  env_nonneg (z) : 0 ≤ A.env z
  env_scale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y) :
    A.env (a • x, b • y) ≤ (a^4 + b^4) * A.env (x,y)
  cont_env : Continuous A.env
  moment_nonneg (j v) : 0 ≤ A.moment j v
  cont_moment (j) : Continuous (A.moment j)
  moment_smul (j) {t : ℝ} (ht : 0 ≤ t) (v) :
    A.moment j (t • v) = t ^ (2*j+2) * A.moment j v

/-- The Euler form on two tests minus the model value given by the inner product and the polar term.
-/
def err (i j : Bool) (z u : Param A.r) : ℝ :=
  A.e (A.test i z) (A.test j u) -
    (⟪A.c z, A.c u⟫ - kij κ i j * ‖A.cpolar z u‖ ^ 2)

/-- The sum of the Gaussian averages of the two tests. -/
def K : A.T :=
  avg (gauss (Param A.r)) (fun z => A.test false z) +
    avg (gauss (Param A.r)) (fun z => A.test true z)

/-- The Gaussian average of the squared norm of `c z` plus the pairing of the flags of `c z` and `-c
z`. -/
def B (h : A.Grade) : ℝ :=
  avg (gauss (Param A.r)) fun z =>
    ‖A.c z‖ ^ 2 + (A.room h).dot (A.p h (A.c z)) (A.p h (-A.c z))

/-- The embedding into the room of the central vector `g` of the test at `z`. -/
def center (h : A.Grade) (i : Bool) (z : Param A.r) : (A.room h).F :=
  (A.room h).embed (A.g h (A.test i z))

end Arena

/-- Asymptotic hypotheses on a sequence of arenas: defect gap, vanishing slope and envelope, and
bounded moments. -/
structure Input (l : Filter ℕ) (A : ℕ → Arena κ) (h : ∀ n, (A n).Grade) : Prop where
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l, δ ≤ (A n).B (h n)
  slope : Tendsto (fun n => ‖(A n).G (h n) (A n).K‖) l (𝓝 0)
  fourth : ∃ M, ∀ᶠ n in l, avg (gauss _) (fun z => ‖(A n).c z‖ ^ 4) ≤ M
  moment (j : ℕ) : ∃ M, ∀ᶠ n in l, avg (gauss _) (fun z => (A n).moment j ((A n).c z)) ≤ M
  env : Tendsto (fun n => avg (gauss _) (A n).env) l (𝓝 0)
  err : ∀ᶠ n in l, ∀ i j z u,
    |(A n).err i j z u| ≤ (A n).env (z.1, u.2) + (A n).env (u.1, z.2)

/-- Properties of column choices `W`: eventual boundedness of values and control of moments and
covariances. -/
structure Output (l : Filter ℕ) (A : ℕ → Arena κ) (α : ℝ) (M : ℕ → ℝ) {m : ℕ}
    (h : ∀ n, (A n).Grade) (W : ∀ n, Col (A n).r m) : Prop where
  c_bound (s : Param m) :
    ∃ C, ∀ᶠ n in l, ‖(A n).c (eval (W n) s)‖ ≤ C
  g_bound (i : Bool) (s : Param m) :
    ∃ C, ∀ᶠ n in l, ‖(A n).g (h n) ((A n).test i (eval (W n) s))‖ ≤ C
  moment (j : ℕ) (k k' : Fin m) :
    ∀ᶠ n in l, (A n).moment j ((A n).cxy ((W n).1 k) ((W n).2 k')) ≤ M j
  err (i j : Bool) (s t : Param m) :
    Tendsto (fun n => (A n).err i j (eval (W n) s) (eval (W n) t)) l (𝓝 0)
  covariance (i j : Bool) (s t : Param m) :
    Tendsto (fun n =>
      ⟪(A n).g (h n) ((A n).test i (eval (W n) s)),
        (A n).g (h n) ((A n).test j (eval (W n) t))⟫ -
      ⟪(A n).c (eval (W n) s), (A n).c (eval (W n) t)⟫)
    l (𝓝 (α * (J s t ^ 2 + kij κ i j / 2 * J s s * J t t)))
  residual (i : Bool) (s : Param m) :
    Tendsto (fun n => dist ((A n).G (h n) ((A n).test i (eval (W n) s)))
      ((A n).center (h n) i (eval (W n) s))) l (𝓝 0)
  comparison (i : Bool) (s : Param m) (hs : J s s = 0) :
    Tendsto (fun n => dist ((A n).center (h n) i (eval (W n) s))
      ((A n).p (h n) ((A n).c (eval (W n) s)))) l (𝓝 0)

/-- Simultaneous Gaussian frames (form used in this proof). -/
def Claim : Prop :=
  ∀ (l : Ultrafilter ℕ), (l : Filter ℕ) ≤ atTop →
  ∀ {κ : Bool → ℝ} (A : ℕ → Arena.{u,v,w} κ), (∀ n, (A n).Valid) →
  ∀ (h : ∀ n, (A n).Grade), Input l A h →
  ∃ (α : ℝ) (M : ℕ → ℝ), 0 < α ∧
    ∀ m : ℕ, 2 ≤ m →
    ∀ S : (n : ℕ) → Set (Col (A n).r m), (∀ n, Dense (S n)) →
      ∃ (h' : ∀ n, (A n).Grade) (W : ∀ n, Col (A n).r m), (∀ n, W n ∈ S n) ∧
        Output l A α M h' W

end OAI.NumberTheory.BSD.RADCOM.Frames
