/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Words
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Exterior.Eta
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Drop

/-! # Queries and pools -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Exterior

variable {E : Env}

/-- A query: an integer vector for each color, a test, and a real rate. -/
structure Query (J : Job E) (C I : Type*) where
  /-- The integer vector in `I → ℤ` assigned to each color in `C`. -/
  vec : C → I → ℤ
  /-- The test of the query. -/
  test : Test J
  /-- The real rate of the query. -/
  rate : ℝ

variable {J : Job E} {X C I A B : Type*}

/-- The query with the test flipped. -/
def Query.reverse (u : Query J C I) : Query J C I :=
  { u with test := u.test.flip }

/-- A pool: a coloring of `X`, grid-valued roots indexed by `I`, and a real rate for each index. -/
structure Pool (J : Job E) (X C I : Type*) where
  /-- The coloring of `X` by colors in `C`. -/
  color : X → C
  /-- The grid-valued root function on `X` for each index in `I`. -/
  root : I → X → Grid J.d
  /-- The real rate attached to each index in `I`. -/
  rate : I → ℝ

namespace Pool

variable (P : Pool J X C I)

/-- The grid element `∑ᶠ i, v (P.color x) i • P.root i x`. -/
def rod (v : C → I → ℤ) (x : X) : Grid J.d :=
  ∑ᶠ i, v (P.color x) i • P.root i x

/-- The reading of the test of `u` applied to `P.rod u.vec`. -/
def line (u : Query J C I) : X → J.K :=
  u.test.read ∘ P.rod u.vec

/-- The family of lines of the queries `a`. -/
def lines (a : A → Query J C I) : A → X → J.K := P.line ∘ a

open Classical in
/-- The query with vector `Pi.single p.1 1`, test `basic J p.2` and rate `P.rate p.1`. -/
def peg (p : I × Bool) : Query J C I where
  vec _ := Pi.single p.1 1
  test := basic J p.2
  rate := P.rate p.1

/-- Repeat each peg pair by a count depending on the axis. -/
def pairs (k : I → ℕ) (p : Σ i : I × Bool, Fin (k i.1)) : Query J C I :=
  P.peg p.1

/-- The subtype of points of color `b`. -/
abbrev Fiber (b : C) := {x // P.color x = b}

/-- The inclusion into `ℂ` of the line of `u` restricted to the fiber over `b`. -/
def read (b : C) (u : Query J C I) : P.Fiber b → ℂ :=
  J.incl ∘ P.line u ∘ Subtype.val

/-- The reading over `b` of the peg `(i,s)`. -/
def bases (b : C) (s : Bool) (i : I) := P.read b (P.peg (i,s))

/-- The coordinates of a fiber point: the lifts of its roots to `Z`. -/
def coords (b : C) (x : P.Fiber b) (i : I) : Z := (P.root i x).val.up

variable [Fintype I]

omit [Fintype I] in
theorem peg_rod [Finite I] (p : I × Bool) : P.rod (P.peg p).vec = P.root p.1 := by
  cases nonempty_fintype I
  classical
  funext x
  simp [rod,peg,finsum_eq_sum_of_fintype,Pi.single_apply]

theorem pr_pair {b : C} (x : P.Fiber b) (v : C → I → ℤ) :
    pr (pair (v b) (P.coords b x)) = P.rod v x := by
  rw [pair,rod,finsum_eq_sum_of_fintype,x.property,map_sum]
  change _ = (grid _).subtype _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_zsmul,coords,pr_up]; rfl)

theorem reads (b : C) (u : Query J C I) :
    u.test.toPencil.Reads (fun x => pair (u.vec b) (P.coords b x)) (P.read b u) :=
  u.test.reads _ _ (fun x => P.pr_pair x u.vec)

theorem tests (b : C) (a : A → Query J C I) :
    Tests E.T (P.coords b) (fun j => (a j).vec b) (fun j => P.read b (a j)) :=
  fun _ => ⟨_, P.reads _ _⟩

omit [Fintype I] in
theorem basis [Finite I] (b : C) :
    BasisPairs E.T (P.coords b) (P.bases b true) (P.bases b false) := by
  cases nonempty_fintype I
  intro i
  have e (s : Bool) : (basic J s).toPencil.Reads (fun x => P.coords b x i) (P.bases b s i) := by
    rw [bases,read,line,peg_rod]
    exact (basic J s).reads _ _ (fun _ => pr_up _)
  exact ⟨_,_,e _,e _,basic_label_neg J,(basic_label_ne J).symm⟩

theorem cells_pairs (b : C) (k : I → ℕ) :
    ∏ p, cell (P.read b (P.pairs k p)) =
      ∏ i, (cell (P.bases b true i) * cell (P.bases b false i)) ^ k i := by
  simp [Fintype.prod_sigma,Fintype.prod_prod_type,pairs,bases,mul_pow]

variable [Finite C] [Finite X] [Fintype A]

theorem compare [Fintype B] (L : I → ℕ)
    (a : A → Query J C I) (d : B → Query J C I)
    (gap : ∀ b i j, |gram (fun z => (d z).vec b) i j - gram (fun z => (a z).vec b) i j| ≤
      (L i : ℤ) * L j)
    (small : ∀ b z i, |(d z).vec b i| ≤ (L i : ℤ)) :
    Pays J.incl P.color (P.lines a) (P.lines (Sum.elim d (P.pairs (copies L)))) := by
  classical
  apply Pays.by_color
  intro b p
  rw [Fintype.prod_sum_type]
  change Below _ (_ * ∏ p, cell (P.read b (P.pairs (copies L) p)))
  rw [P.cells_pairs]
  exact Exterior.compare (P.basis b) L (P.tests b a) (P.tests b d) (gap b) (small b)

/-- The query `a p.1` if `p.2` is true, and its reverse otherwise. -/
def double (a : A → Query J C I) (p : A × Bool) :=
  if p.2 then a p.1 else (a p.1).reverse

omit [Fintype I] in
theorem circuit [Finite I] [DecidableEq I] (k : I → ℕ) (a : A → Query J C I)
    (diag : ∀ b, gram (fun z => (a z).vec b) = Matrix.diagonal (fun i => (k i : ℤ))) :
    Pays J.incl P.color (P.lines (double a)) (P.lines (P.pairs k)) := by
  cases nonempty_fintype I
  apply Pays.by_color
  intro b p
  change Below _ (∏ p, cell (P.read b (P.pairs k p)))
  rw [P.cells_pairs,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change Below (∏ z, cell (P.read b (a z)) * cell (P.read b (a z).reverse)) _
  exact diagonal_compare (P.basis b) k
    (fun z => ⟨_, P.reads b (a z), P.reads b (a z).reverse⟩) (diag b)

/-- The difference between `J.drop` of the rod and the sum of `v * J.drop` of the roots. -/
def flaw (v : C → I → ℤ) (x : X) : J.K :=
  J.drop (P.rod v x) - ∑ᶠ i, v (P.color x) i * J.drop (P.root i x)

omit [Finite X] [Finite C] in
private theorem clear (z : Grid J.d) : z.val + pr J.b.up ≠ 0 := by
  rw [pr_up]
  intro e
  have h : J.b = -z.val := (neg_eq_of_add_eq_zero_right e).symm
  exact J.b_not_main (by rw [h]; exact (grid_le_main J ((grid _).neg_mem z.property)))

omit [Finite C] in
theorem below_flaw (L : I → ℕ) (v : C → I → ℤ)
    (small : ∀ b i, |v b i| + 1 ≤ (L i : ℤ)) (b : C) :
    Below (cell (J.incl ∘ P.flaw v ∘ (Subtype.val : P.Fiber b → X)))
      (∏ i, (cell (P.bases b true i) * cell (P.bases b false i)) ^ copies L i) := by
  let p : P.Fiber b → X := Subtype.val
  change Below (cell (J.incl ∘ P.flaw v ∘ p))
    _
  let k := J.incl J.float
  have e : (J.incl ∘ P.flaw v ∘ p) =
      (fun x => defect E.T (v b) J.b.up (P.coords b x) + (k - ∑ i, v b i * k)) := by
    funext x
    rw [defect,P.pr_pair,pr_up]
    simp only [Function.comp_apply,p,flaw,finsum_eq_sum_of_fintype,x.property,map_sub,map_sum,
      map_mul,map_intCast,J.incl_drop,mul_add,Finset.sum_add_distrib,coords,pr_up,k]
    abel
  rw [e]
  exact below_defect _ _ (P.basis b) _ L (small b)
    fun x => ⟨by rw [P.pr_pair]; exact clear _, fun i => by rw [coords,pr_up]; exact clear _⟩

theorem pays_flaw (L : I → ℕ) (v : C → I → ℤ)
    (small : ∀ b i, |v b i| + 1 ≤ (L i : ℤ)) :
    Pays J.incl P.color (fun _ : Unit => P.flaw v) (P.lines (P.pairs (copies L))) := by
  apply Pays.by_color
  intro b p
  rw [Fintype.prod_unique]
  change Below _ (∏ p, cell (P.read b (P.pairs (copies L) p)))
  rw [P.cells_pairs]
  exact P.below_flaw L v small b

end Pool
end OAI.NumberTheory.RankCircuits.Spectral
