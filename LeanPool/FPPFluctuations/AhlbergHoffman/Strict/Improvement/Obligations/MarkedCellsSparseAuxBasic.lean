/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAuxBasic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Basic facts on marked cells for `markedCells_sparse`

* `inWindow_coord_le`: the vertices of the enlargement of a cell lie in a box of side `C₁ n` of the
plane, `C₁` depending on
  `g` and `C_K` only (`boxRadius`, `boxCenter`).
* `measurableSet_isMarkedCell`, `dependsOn_isMarkedCell`: the mark of a cell is a measurable event
of the weights of the
  bonds confined to the enlargement.
* `exists_coloring`, `windowEdges_disjoint`: a coloring of the cell lattice by `(2 C_K + 1)²` colors
such that the
  enlargements of two distinct cells of one color share no bond.
* `iIndepSet_isMarkedCell`: the marks of cells of one color are mutually independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (frame_apply_zero frame_apply_one s_lt'
  s_pos')

namespace AhlbergHoffman.Strict.Improvement.MarkedCellsSparseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### The enlargement of a cell lies in a box -/

/-- The box constant `C₁ = ‖[v w]⁻¹‖ · 2 (C_K + 1) + 1` for the enlargement of a cell by `C_K`. -/
noncomputable def boxRadius (g : RoadGeometry f) (CK : ℕ) : ℝ :=
  ‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * ((CK : ℝ) + 1)) + 1

theorem boxRadius_pos (g : RoadGeometry f) (CK : ℕ) : 0 < boxRadius g CK := by
  unfold boxRadius
  positivity

/-- The microscopic center `n · [v w]⁻¹ (z₁ + s z₂, z₂ + s z₁)` of the enlargement of the cell `z`
(the point of the plane with
`(A,B)` coordinates `z`, scaled by `n`). -/
noncomputable def boxCenter (g : RoadGeometry f) (n : ℕ+) (z : ℤ × ℤ) : Plane :=
  (n : ℝ) • g.frame.symm ![(z.1 : ℝ) + g.s * z.2, (z.2 : ℝ) + g.s * z.1]

/-- A vertex of the enlargement of the cell `z` is within `boxRadius g CK * n` of the center in each
plane coordinate.
-/
theorem inWindow_coord_le (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) {z v : ℤ × ℤ} (hv : inWindow g n CK
z v)
    (i : Fin 2) : |toPlane v i - boxCenter g n z i| ≤ boxRadius g CK * (n : ℝ) := by
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  set y : Plane := (1 / (n : ℝ)) • toPlane v with hy
  set w : Fin 2 → ℝ := g.frame y - ![(z.1 : ℝ) + g.s * z.2, (z.2 : ℝ) + g.s * z.1] with hw
  have hξ : ∀ j : Fin 2, |abCoord g y j - cellCoord z j| ≤ (CK : ℝ) + 1 := by
    intro j
    have h := hv j
    have hab : abPos g n v j = abCoord g y j := rfl
    rw [hab] at h
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, (Nat.cast_nonneg CK : (0 : ℝ) ≤ CK)]
  have h0 := hξ 0
  have h1 := hξ 1
  have hz0 : cellCoord z 0 = z.1 := rfl
  have hz1 : cellCoord z 1 = z.2 := rfl
  rw [hz0] at h0
  rw [hz1] at h1
  have hCK : (0 : ℝ) ≤ CK := Nat.cast_nonneg CK
  have hw0 : |w 0| ≤ 2 * ((CK : ℝ) + 1) := by
    have : w 0 = (abCoord g y 0 - z.1) + g.s * (abCoord g y 1 - z.2) := by
      simp only [hw, Pi.sub_apply, Matrix.cons_val_zero, frame_apply_zero]
      ring
    rw [this]
    calc |(abCoord g y 0 - z.1) + g.s * (abCoord g y 1 - z.2)|
        ≤ |abCoord g y 0 - z.1| + |(g.s : ℝ) * (abCoord g y 1 - z.2)| := abs_add_le _ _
      _ = |abCoord g y 0 - z.1| + g.s * |abCoord g y 1 - z.2| := by rw [abs_mul, abs_of_pos hs0]
      _ ≤ ((CK : ℝ) + 1) + g.s * ((CK : ℝ) + 1) := by gcongr
      _ ≤ 2 * ((CK : ℝ) + 1) := by nlinarith
  have hw1 : |w 1| ≤ 2 * ((CK : ℝ) + 1) := by
    have : w 1 = g.s * (abCoord g y 0 - z.1) + (abCoord g y 1 - z.2) := by
      simp only [hw, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, frame_apply_one]
      ring
    rw [this]
    calc |g.s * (abCoord g y 0 - z.1) + (abCoord g y 1 - z.2)|
        ≤ |(g.s : ℝ) * (abCoord g y 0 - z.1)| + |abCoord g y 1 - z.2| := abs_add_le _ _
      _ = g.s * |abCoord g y 0 - z.1| + |abCoord g y 1 - z.2| := by rw [abs_mul, abs_of_pos hs0]
      _ ≤ g.s * ((CK : ℝ) + 1) + ((CK : ℝ) + 1) := by gcongr
      _ ≤ 2 * ((CK : ℝ) + 1) := by nlinarith
  have hwn : ‖w‖ ≤ 2 * ((CK : ℝ) + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    fin_cases j
    · simpa using hw0
    · simpa using hw1
  have hdiff : toPlane v - boxCenter g n z = (n : ℝ) • g.frame.symm w := by
    have hv' : toPlane v = (n : ℝ) • y := by
      rw [hy, smul_smul, mul_one_div_cancel hn.ne', one_smul]
    rw [hv', boxCenter, ← smul_sub, hw, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have hnorm : ‖toPlane v - boxCenter g n z‖ ≤ boxRadius g CK * (n : ℝ) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hn.le]
    have hop : ‖g.frame.symm w‖ ≤ ‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖w‖ :=
      (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm w
    have hop' : ‖g.frame.symm w‖ ≤ boxRadius g CK := by
      refine hop.trans ?_
      unfold boxRadius
      have := norm_nonneg (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)
      nlinarith
    nlinarith
  have hcoord : |toPlane v i - boxCenter g n z i| ≤ ‖toPlane v - boxCenter g n z‖ := by
    have := PiLp.norm_apply_le (toPlane v - boxCenter g n z) i
    simpa using this
  exact hcoord.trans hnorm

/-! ### The mark of a cell is a local measurable event -/

private instance countableGridWalk (a b : ℤ × ℤ) : Countable (grid.Walk a b) :=
  SimpleGraph.Walk.support_injective.countable

/-- The restricted passage time between two fixed vertices is a measurable function of the
configuration.
-/
theorem measurable_restrictedPassage (E : Set Edge) (a b : ℤ × ℤ) :
    Measurable (fun ω : Config => restrictedPassage ω E a b) := by
  unfold restrictedPassage
  refine Measurable.iInf fun γ => ?_
  exact Measurable.iInf_Prop _ (Shape.measurable_walkCost γ).coe_nnreal_ennreal

/-- The restricted passage time depends only on the weights of the bonds of the restricting set. -/
theorem restrictedPassage_congr {ω ω' : Config} {E : Set Edge} (h : ∀ e ∈ E, ω e = ω' e) (a b : ℤ ×
ℤ) :
    restrictedPassage ω E a b = restrictedPassage ω' E a b := by
  unfold restrictedPassage
  refine iInf_congr fun γ => iInf_congr fun hγ => ?_
  have : walkCost ω γ = walkCost ω' γ := by
    unfold walkCost
    rw [List.map_congr_left fun d hd => h _ (hγ d hd)]
  rw [this]

/-- The restricted passage time dominates the passage time. -/
theorem passageTime_le_restrictedPassage (ω : Config) (E : Set Edge) (a b : ℤ × ℤ) :
    (passageTime ω a b : ℝ≥0∞) ≤ restrictedPassage ω E a b :=
  le_iInf₂ fun γ _ => by
    exact_mod_cast ciInf_le (OrderBot.bddBelow _) γ

/-- The event that a cell is marked is measurable. -/
theorem measurableSet_isMarkedCell (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (z : ℤ × ℤ) :
    MeasurableSet {ω : Config | IsMarkedCell g n CK z ω} := by
  have h : {ω : Config | IsMarkedCell g n CK z ω} = ⋃ x : ℤ × ℤ, ⋃ y : ℤ × ℤ,
      ⋃ (_ : inWindow g n CK z x ∧ inWindow g n CK z y),
        {ω : Config | restrictedPassage ω (windowEdges g n CK z) x y <
          ENNReal.ofReal (μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, IsMarkedCell, exists_prop, and_assoc]
  rw [h]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (measurable_restrictedPassage _ _ _) measurable_const

/-- The mark of a cell depends only on the weights of the bonds confined to its enlargement. -/
theorem dependsOn_isMarkedCell (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (z : ℤ × ℤ) :
    DependsOn (· ∈ {ω : Config | IsMarkedCell g n CK z ω}) (windowEdges g n CK z) := by
  intro ω ω' h
  have hrp := fun x y => restrictedPassage_congr (E := windowEdges g n CK z) h x y
  simp only [mem_ofPred_eq, IsMarkedCell, hrp]

/-! ### Independent classes of cells -/

/-- Two cells whose lower corners differ by at least `2 C_K + 1` in some coordinate have
enlargements with no common bond.
-/
theorem windowEdges_disjoint (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) {z z' : ℤ × ℤ}
    (h : 2 * (CK : ℤ) + 1 ≤ |z.1 - z'.1| ∨ 2 * (CK : ℤ) + 1 ≤ |z.2 - z'.2|) :
    Disjoint (windowEdges g n CK z) (windowEdges g n CK z') := by
  rw [Set.disjoint_left]
  intro e he he'
  have hv := Sym2.out_fst_mem (e : Sym2 (ℤ × ℤ))
  have h1 := he _ hv
  have h2 := he' _ hv
  generalize (e : Sym2 (ℤ × ℤ)).out.1 = v at h1 h2
  have key : ∀ (a b : ℤ) (x : ℝ), 2 * (CK : ℤ) + 1 ≤ |a - b| →
      (a : ℝ) - CK ≤ x → x < a + CK + 1 → (b : ℝ) - CK ≤ x → x < b + CK + 1 → False := by
    intro a b x hab h1 h2 h3 h4
    have hab' : (2 * (CK : ℝ) + 1) ≤ |(a : ℝ) - b| := by exact_mod_cast hab
    rcases le_abs'.1 hab' with h5 | h5 <;> linarith
  rcases h with h | h
  · exact key z.1 z'.1 _ h (h1 0).1 (h1 0).2 (h2 0).1 (h2 0).2
  · exact key z.2 z'.2 _ h (h1 1).1 (h1 1).2 (h2 1).1 (h2 1).2

/-- The residue of an integer modulo `m`, as an element of `Fin m`. -/
def residue (m : ℕ+) (a : ℤ) : Fin (m : ℕ) :=
  ⟨(a % (m : ℤ)).toNat, by
    have h1 := Int.emod_nonneg a (by exact_mod_cast m.ne_zero : (m : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos a (by exact_mod_cast m.pos : (0 : ℤ) < m)
    omega⟩

/-- Distinct integers with the same residue modulo `m` are at distance at least `m`. -/
theorem residue_sep (m : ℕ+) {a b : ℤ} (h : residue m a = residue m b) (hne : a ≠ b) : (m : ℤ) ≤ |a
- b| := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast m.ne_zero
  have h0 : ∀ c : ℤ, 0 ≤ c % (m : ℤ) := fun c => Int.emod_nonneg c hm
  have hab : a % (m : ℤ) = b % (m : ℤ) := by
    have := congrArg Fin.val h
    simp only [residue] at this
    have h1 := h0 a
    have h2 := h0 b
    omega
  obtain ⟨t, ht⟩ : (m : ℤ) ∣ a - b := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hab)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hne (by linarith [ht])
  rw [ht, abs_mul, abs_of_pos (by exact_mod_cast m.pos : (0 : ℤ) < m)]
  have := Int.one_le_abs ht0
  nlinarith [(by exact_mod_cast m.pos : (0 : ℤ) < m)]

/-- A coloring of the cell lattice by `m²` colors such that distinct cells of one color are `m`
apart in some coordinate.
-/
theorem exists_coloring (m : ℕ+) :
    ∃ col : ℤ × ℤ → Fin ((m * m : ℕ+) : ℕ), ∀ z z' : ℤ × ℤ, col z = col z' → z ≠ z' →
      (m : ℤ) ≤ |z.1 - z'.1| ∨ (m : ℤ) ≤ |z.2 - z'.2| := by
  refine ⟨fun z => finProdFinEquiv (residue m z.1, residue m z.2), fun z z' hcol hne => ?_⟩
  have h := Prod.mk.inj (finProdFinEquiv.injective hcol :
    (residue m z.1, residue m z.2) = (residue m z'.1, residue m z'.2))
  by_cases h1 : z.1 = z'.1
  · right
    refine residue_sep m h.2 fun h2 => hne ?_
    exact Prod.ext h1 h2
  · exact Or.inl (residue_sep m h.1 h1)

/-- The marks of the cells of one color class are mutually independent. -/
theorem iIndepSet_isMarkedCell {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    (hPF : IsIIDWeights P F) (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) {q : ℕ+} (col : ℤ × ℤ → Fin (q :
    ℕ))
    (hcol : ∀ z z' : ℤ × ℤ, col z = col z' → z ≠ z' →
      2 * (CK : ℤ) + 1 ≤ |z.1 - z'.1| ∨ 2 * (CK : ℤ) + 1 ≤ |z.2 - z'.2|)
    (r : Fin (q : ℕ)) :
    iIndepSet (fun z : {z : ℤ × ℤ // col z = r} => {ω : Config | IsMarkedCell g n CK z ω}) P := by
  rw [iIndepSet_iff_meas_biInter
    (fun z : {z : ℤ × ℤ // col z = r} => measurableSet_isMarkedCell g n CK z.val)]
  intro s
  refine Shape.measure_biInter_eq_prod hPF s (S := fun z => windowEdges g n CK z) ?_ ?_
  · intro a _ b _ hab
    exact windowEdges_disjoint g n CK
      (hcol a b (a.property.trans b.property.symm) fun h => hab (Subtype.ext h))
  · intro z _
    exact Shape.measurableSet_cylinderEvents_of_dependsOn (measurableSet_isMarkedCell g n CK z)
      (dependsOn_isMarkedCell g n CK z)

end AhlbergHoffman.Strict.Improvement.MarkedCellsSparseAux
