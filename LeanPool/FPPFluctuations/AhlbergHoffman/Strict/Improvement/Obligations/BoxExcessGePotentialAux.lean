/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessGePotentialAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrable

/-!
# Helpers for `boxExcess_ge_potential`: the walk along the bottom and right roads lies in the box

Source: Part V, Section 7.1. For `n` divisible enough the rounding of the origins of the grid roads
is exact, so the
`(A, B)` coordinates of the scaled origin of the `A`-road on `ξ₂ = j` are `(0, j)` and those of the
`B`-road on
`ξ₁ = i` are `(i, 0)`. A vertex occurrence `k` of a tracked road is within `4r/3` of its nominal
line at its clock
(`vertex_coord`); the clocks of the vertices between two occurrences lie between their clocks
(monotone clock). Hence the
vertices of the bottom `A`-road between the canonical corners `(i₀, j₀)` and `(i₁, j₀)`, and of the
right `B`-road between
`(i₁, j₀)` and `(i₁, j₁)`, lie in the box `z + [-S/2-2, S/2+2]²`; they form a chain of adjacent
vertices of the box from
the southwest to the northeast corner, so the restricted passage time is finite and at least the
passage time.

* `reflTransGen_occ`: consecutive occurrences of a parametrized walk in a vertex set `V` are
connected inside `V`.
* `vertex_coord`: the `(A, B)` coordinates of a vertex occurrence of a tracked copy.
* `boxExcess_ge_of_crossings`: the pathwise inequality from three canonical crossings and the
tracking of two roads.
* `boxExcess_ge_potential_aux`: the statement of `boxExcess_ge_potential`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_A coord_B
  abCoord_le
  s_lt' s_pos')

namespace AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Chains of occurrences -/

theorem reflTransGen_forward (p : ParametrizedWalk) (V : Set (ℤ × ℤ)) :
    ∀ (m : ℕ) (a : ℤ), (∀ k : ℤ, a ≤ k → k ≤ a + m → p.val.1 k ∈ V) →
      Relation.ReflTransGen (fun x y : ℤ × ℤ => grid.Adj x y ∧ x ∈ V ∧ y ∈ V) (p.val.1 a)
        (p.val.1 (a + m)) := by
  intro m
  induction m with
  | zero =>
    intro a _
    simpa using Relation.ReflTransGen.refl
  | succ m ih =>
    intro a hV
    have h1 := ih a fun k hk1 hk2 => hV k hk1 (by push_cast; linarith)
    have e : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
    rw [e]
    exact Relation.ReflTransGen.tail h1
      ⟨p.property.1 (a + m), hV _ (by omega) (by push_cast; omega),
          hV _ (by omega) (by push_cast; omega)⟩

theorem reflTransGen_occ (p : ParametrizedWalk) (V : Set (ℤ × ℤ)) (a b : ℤ)
    (h : ∀ k : ℤ, (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a) → p.val.1 k ∈ V) :
    Relation.ReflTransGen (fun x y : ℤ × ℤ => grid.Adj x y ∧ x ∈ V ∧ y ∈ V) (p.val.1 a)
        (p.val.1 b) :=
      by
  have key : ∀ a b : ℤ, a ≤ b → (∀ k, a ≤ k → k ≤ b → p.val.1 k ∈ V) →
      Relation.ReflTransGen (fun x y : ℤ × ℤ => grid.Adj x y ∧ x ∈ V ∧ y ∈ V) (p.val.1 a)
          (p.val.1 b)
        := by
    intro a b hab hV
    have := reflTransGen_forward p V (b - a).toNat a fun k h1 h2 => hV k h1 (by omega)
    have e : a + (((b - a).toNat : ℕ) : ℤ) = b := by omega
    rwa [e] at this
  rcases le_total a b with hab | hab
  · exact key a b hab fun k h1 h2 => h k (Or.inl ⟨h1, h2⟩)
  · have : Std.Symm (fun x y : ℤ × ℤ => grid.Adj x y ∧ x ∈ V ∧ y ∈ V) :=
      ⟨fun x y hxy => ⟨hxy.1.symm, hxy.2.2, hxy.2.1⟩⟩
    exact Std.Symm.symm _ _ (key b a hab fun k h1 h2 => h k (Or.inr ⟨h1, h2⟩))

/-! ### Coordinates along a tracked copy -/

theorem coord_add (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    abCoord g (x + y) i = abCoord g x i + abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

theorem walkPoint_int (p : ParametrizedWalk) (k : ℤ) : walkPoint p (k : ℝ) =
    toPlane (p.val.1 k) := by
  simp [walkPoint]

/-- The `(A, B)` coordinates of a vertex occurrence of a tracked copy are within `4r/3` of its
nominal line at the
clock of the occurrence. -/
theorem vertex_coord {Λ : Type} (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u -
        (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤
        (g.s : ℝ) / 1000) (k : ℤ) (i : Fin 2) :
    |abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π c x).val.1 k)) i -
        (abCoord g ((1 / (n : ℝ)) • toPlane c.shift) i +
          (copyWalk π c x).val.2 k * abCoord g (copyDirection g c) i)| ≤ 4 / 3 *
              ((g.s : ℝ) / 1000) :=
          by
  have h := htrack (k : ℝ)
  rw [walkPoint_int] at h
  have h2 := abCoord_le g ((1 / (n : ℝ)) • toPlane ((copyWalk π c x).val.1 k) -
    (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 k • copyDirection g c) i
  have e : abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π c x).val.1 k) -
      (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 k • copyDirection g c) i =
      abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π c x).val.1 k)) i -
        (abCoord g ((1 / (n : ℝ)) • toPlane c.shift) i +
          (copyWalk π c x).val.2 k * abCoord g (copyDirection g c) i) := by
    rw [coord_sub, coord_sub, coord_smul g ((copyWalk π c x).val.2 (k : ℝ))]
    ring
  rw [e] at h2
  exact h2.trans (by linarith)

/-! ### Exact rounding of the grid origins -/

theorem toPlane_shift_A (g : RoadGeometry f) (n : ℕ+) (j : ℤ)
    (hq : ∀ k : Fin 2, ∃ b : ℤ, (n : ℝ) * ((j : ℝ) * directionB g k) = b) :
    toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g) := by
  have e : (gridRoad g n 0 (false, j)).shift = latticeFloor ((n : ℝ) • ((j : ℝ) • directionB g)) :=
  by
    simp [gridRoad]
  rw [e]
  exact toPlane_latticeFloor_eq _ (by simpa using hq 0) (by simpa using hq 1)

theorem toPlane_shift_B (g : RoadGeometry f) (n : ℕ+) (i : ℤ)
    (hq : ∀ k : Fin 2, ∃ a : ℤ, (n : ℝ) * ((i : ℝ) * directionA g k) = a) :
    toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g) := by
  have e : (gridRoad g n 0 (true, i)).shift = latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g)) :=
  by
    simp [gridRoad]
  rw [e]
  exact toPlane_latticeFloor_eq _ (by simpa using hq 0) (by simpa using hq 1)

theorem abCoord_shift_A (g : RoadGeometry f) (n : ℕ+) (j : ℤ)
    (hex : toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g)) (i : Fin
    2) :
    abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, j)).shift) i = ![0, (j : ℝ)] i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [hex, smul_smul, one_div, inv_mul_cancel₀ hn0, one_smul, coord_smul, coord_B]
  fin_cases i <;> simp

theorem abCoord_shift_B (g : RoadGeometry f) (n : ℕ+) (i : ℤ)
    (hex : toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g)) (k : Fin
    2) :
    abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, i)).shift) k = ![(i : ℝ), 0] k := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [hex, smul_smul, one_div, inv_mul_cancel₀ hn0, one_smul, coord_smul, coord_A]
  fin_cases k <;> simp

theorem copyParameterAt_A_eq (g : RoadGeometry f) (n : ℕ+) (i j : ℤ)
    (hex : toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g)) :
    copyParameterAt g n (gridRoad g n 0 (false, j)) ((i : ℝ) • directionA g + (j : ℝ) • directionB
    g) =
      (i : ℝ) := by
  have hb : (gridRoad g n 0 (false, j)).isB = false := by simp [gridRoad]
  unfold copyParameterAt
  rw [hb, Bool.cond_false, coord_sub, coord_add, coord_smul, coord_smul, coord_A, coord_B,
    abCoord_shift_A g n j hex]
  simp

theorem copyParameterAt_B_eq (g : RoadGeometry f) (n : ℕ+) (i j : ℤ)
    (hex : toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g)) :
    copyParameterAt g n (gridRoad g n 0 (true, i)) ((i : ℝ) • directionA g + (j : ℝ) • directionB g)
    =
      (j : ℝ) := by
  have hb : (gridRoad g n 0 (true, i)).isB = true := by simp [gridRoad]
  unfold copyParameterAt
  rw [hb, Bool.cond_true, coord_sub, coord_add, coord_smul, coord_smul, coord_A, coord_B,
    abCoord_shift_B g n i hex]
  simp

theorem exists_nominal_A (g : RoadGeometry f) (n : ℕ+) (i j : ℤ)
    (hex : toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g)) :
    ∃ t : ℝ, copyNominal g n (gridRoad g n 0 (false, j)) t =
      (i : ℝ) • directionA g + (j : ℝ) • directionB g := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  refine ⟨i, ?_⟩
  have hd : copyDirection g (gridRoad g n 0 (false, j)) = directionA g := by
    simp [copyDirection, gridRoad]
  rw [copyNominal, hd, hex, smul_smul, one_div, inv_mul_cancel₀ hn0, one_smul, add_comm]

theorem exists_nominal_B (g : RoadGeometry f) (n : ℕ+) (i j : ℤ)
    (hex : toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g)) :
    ∃ t : ℝ, copyNominal g n (gridRoad g n 0 (true, i)) t =
      (i : ℝ) • directionA g + (j : ℝ) • directionB g := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  refine ⟨j, ?_⟩
  have hd : copyDirection g (gridRoad g n 0 (true, i)) = directionB g := by
    simp [copyDirection, gridRoad]
  rw [copyNominal, hd, hex, smul_smul, one_div, inv_mul_cancel₀ hn0, one_smul]

/-! ### The vertices of the bottom and right roads lie in the box -/

theorem radius_small (g : RoadGeometry f) : 6 * ((g.s : ℝ) / 1000) ≤ 1 / 2 := by
  have := s_lt' g
  have := s_pos' g
  linarith

theorem clock_mem (p : ParametrizedWalk) {a b k : ℤ} {t₀ t₁ ρ : ℝ} (ht : t₀ ≤ t₁)
    (ha : |p.val.2 a - t₀| ≤ ρ) (hb : |p.val.2 b - t₁| ≤ ρ)
    (hk : (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a)) :
    t₀ - ρ ≤ p.val.2 k ∧ p.val.2 k ≤ t₁ + ρ := by
  have hmono : Monotone p.val.2 := p.property.2.1
  rw [abs_le] at ha hb
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have c1 : p.val.2 (a : ℝ) ≤ p.val.2 (k : ℝ) := hmono (by exact_mod_cast h1)
    have c2 : p.val.2 (k : ℝ) ≤ p.val.2 (b : ℝ) := hmono (by exact_mod_cast h2)
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · have c1 : p.val.2 (b : ℝ) ≤ p.val.2 (k : ℝ) := hmono (by exact_mod_cast h1)
    have c2 : p.val.2 (k : ℝ) ≤ p.val.2 (a : ℝ) := hmono (by exact_mod_cast h2)
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The vertices of the `A`-road on `ξ₂ = j` between the occurrences `a₁, a₂` with clocks near `i₀ ≤
i₁` lie in the box.
-/
theorem A_road_in_box (π : RoadPair P g n) (x : World π.U (Bool × ℤ)) (S : ℕ) (z : ℤ × ℤ) (i₀ i₁ j :
ℤ)
    (hex : toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g))
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n 0 (false, j))
    x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, j)).shift -
        (copyWalk π (gridRoad g n 0 (false, j)) x).val.2 u •
          copyDirection g (gridRoad g n 0 (false, j)))‖ ≤ (g.s : ℝ) / 1000)
    (hi : i₀ ≤ i₁) (hi₀ : |(i₀ : ℝ) - z.1| ≤ ((S / 2 : ℕ) : ℝ)) (hi₁ : |(i₁ : ℝ) - z.1| ≤ ((S / 2 :
    ℕ) : ℝ))
    (hj : |(j : ℝ) - z.2| ≤ ((S / 2 : ℕ) : ℝ)) {a₁ a₂ : ℤ}
    (h₁ : |(copyWalk π (gridRoad g n 0 (false, j)) x).val.2 a₁ - i₀| ≤ 6 * ((g.s : ℝ) / 1000))
    (h₂ : |(copyWalk π (gridRoad g n 0 (false, j)) x).val.2 a₂ - i₁| ≤ 6 * ((g.s : ℝ) / 1000))
    (k : ℤ) (hk : (a₁ ≤ k ∧ k ≤ a₂) ∨ (a₂ ≤ k ∧ k ≤ a₁)) :
    (copyWalk π (gridRoad g n 0 (false, j)) x).val.1 k ∈ boxVertices g n S z := by
  intro i
  have hr := radius_small g
  have hr0 : 0 ≤ (g.s : ℝ) / 1000 := by
    have := s_pos' g
    positivity
  obtain ⟨hc1, hc2⟩ := clock_mem _ (by exact_mod_cast hi) h₁ h₂ hk
  have hv := vertex_coord π _ x htrack k i
  have hd : copyDirection g (gridRoad g n 0 (false, j)) = directionA g := by
    simp [copyDirection, gridRoad]
  rw [abCoord_shift_A g n j hex i, hd, coord_A] at hv
  rw [abs_le] at hv hi₀ hi₁ hj ⊢
  fin_cases i
  · simp only [cellCoord] at hv ⊢
    simp at hv ⊢
    constructor <;> linarith [hv.1, hv.2, hi₀.1, hi₀.2, hi₁.1, hi₁.2]
  · simp only [cellCoord] at hv ⊢
    simp at hv ⊢
    constructor <;> linarith [hv.1, hv.2, hj.1, hj.2]

/-- The vertices of the `B`-road on `ξ₁ = i` between the occurrences `b₁, b₂` with clocks near `j₀ ≤
j₁` lie in the box.
-/
theorem B_road_in_box (π : RoadPair P g n) (x : World π.U (Bool × ℤ)) (S : ℕ) (z : ℤ × ℤ) (i j₀ j₁ :
ℤ)
    (hex : toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g))
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n 0 (true, i)) x)
    u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, i)).shift -
        (copyWalk π (gridRoad g n 0 (true, i)) x).val.2 u •
          copyDirection g (gridRoad g n 0 (true, i)))‖ ≤ (g.s : ℝ) / 1000)
    (hj : j₀ ≤ j₁) (hj₀ : |(j₀ : ℝ) - z.2| ≤ ((S / 2 : ℕ) : ℝ)) (hj₁ : |(j₁ : ℝ) - z.2| ≤ ((S / 2 :
    ℕ) : ℝ))
    (hi : |(i : ℝ) - z.1| ≤ ((S / 2 : ℕ) : ℝ)) {b₁ b₂ : ℤ}
    (h₁ : |(copyWalk π (gridRoad g n 0 (true, i)) x).val.2 b₁ - j₀| ≤ 6 * ((g.s : ℝ) / 1000))
    (h₂ : |(copyWalk π (gridRoad g n 0 (true, i)) x).val.2 b₂ - j₁| ≤ 6 * ((g.s : ℝ) / 1000))
    (k : ℤ) (hk : (b₁ ≤ k ∧ k ≤ b₂) ∨ (b₂ ≤ k ∧ k ≤ b₁)) :
    (copyWalk π (gridRoad g n 0 (true, i)) x).val.1 k ∈ boxVertices g n S z := by
  intro l
  have hr := radius_small g
  have hr0 : 0 ≤ (g.s : ℝ) / 1000 := by
    have := s_pos' g
    positivity
  obtain ⟨hc1, hc2⟩ := clock_mem _ (by exact_mod_cast hj) h₁ h₂ hk
  have hv := vertex_coord π _ x htrack k l
  have hd : copyDirection g (gridRoad g n 0 (true, i)) = directionB g := by
    simp [copyDirection, gridRoad]
  rw [abCoord_shift_B g n i hex l, hd, coord_B] at hv
  rw [abs_le] at hv hj₀ hj₁ hi ⊢
  fin_cases l
  · simp only [cellCoord] at hv ⊢
    simp at hv ⊢
    constructor <;> linarith [hv.1, hv.2, hi.1, hi.2]
  · simp only [cellCoord] at hv ⊢
    simp at hv ⊢
    constructor <;> linarith [hv.1, hv.2, hj₀.1, hj₀.2, hj₁.1, hj₁.2]

/-! ### The pathwise inequality -/

/-- The conclusion of `crossingVertex_spec` for the grid crossing `(i, j)` (the `A`-road on `ξ₂ =
j`, the `B`-road on
`ξ₁ = i`), with the occurrence indices `a, b`. -/
def CrossingData (π : RoadPair P g n) (i j : ℤ) (x : World π.U (Bool × ℤ)) (a b : ℤ) : Prop :=
  crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) x = some (a, b) ∧
    (copyWalk π (gridRoad g n 0 (true, i)) x).val.1 b =
        (copyWalk π (gridRoad g n 0 (false, j)) x).val.1
    a ∧
    |(copyWalk π (gridRoad g n 0 (false, j)) x).val.2 a -
        copyParameterAt g n (gridRoad g n 0 (false, j))
          ((i : ℝ) • directionA g + (j : ℝ) • directionB g)| ≤ 6 * ((g.s : ℝ) / 1000) ∧
    |(copyWalk π (gridRoad g n 0 (true, i)) x).val.2 b -
        copyParameterAt g n (gridRoad g n 0 (true, i))
          ((i : ℝ) • directionA g + (j : ℝ) • directionB g)| ≤ 6 * ((g.s : ℝ) / 1000)

theorem abs_corner_sub (a : ℤ) (m : ℕ) : |((a - (m : ℤ) : ℤ) : ℝ) - a| ≤ m := by
  push_cast
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem abs_corner_add (a : ℤ) (m : ℕ) : |((a + (m : ℤ) : ℤ) : ℝ) - a| ≤ m := by
  push_cast
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Pathwise, the box excess is at least the potential difference of its corners, if the three
canonical crossings
exist, the two roads along the bottom and the right of the box track their lines,
  and the potentials are finite. -/
theorem boxExcess_ge_of_crossings
    (hexA : ∀ j : ℤ, toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g))
    (hexB : ∀ i : ℤ, toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g))
    (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (x : World π.U (Bool × ℤ))
    (hpot : ∀ v : ℤ × ℤ, potential f.h n x.1 v < ⊤)
    (htA : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
        walkPoint (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))).shift -
        (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) x).val.2 u •
          copyDirection g (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))))‖ ≤ (g.s : ℝ) / 1000)
    (htB : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
        walkPoint (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))).shift -
        (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) x).val.2 u •
          copyDirection g (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))))‖ ≤ (g.s : ℝ) / 1000)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (h00 : CrossingData π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) x a₁ b₁)
    (h10 : CrossingData π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) x a₂ b₂)
    (h11 : CrossingData π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) x a₃ b₃) :
    ((northEastCorner π S z x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
        ((southWestCorner π S z x).map fun v => (potential f.h n x.1 v).toReal).getD 0 ≤
      boxExcess π S z x := by
  obtain ⟨c00, -, k00, -⟩ := h00
  obtain ⟨c10, e10, k10, l10⟩ := h10
  obtain ⟨c11, e11, -, l11⟩ := h11
  set m : ℕ := S / 2 with hm
  set pv : ℤ × ℤ := (copyWalk π (gridRoad g n 0 (false, z.2 - (m : ℤ))) x).val.1 a₁ with hpv
  set qv : ℤ × ℤ := (copyWalk π (gridRoad g n 0 (false, z.2 + (m : ℤ))) x).val.1 a₃ with hqv
  have hSW : southWestCorner π S z x = some pv := by
    simp only [southWestCorner, gridCrossingVertex, ← hm, c00, Option.map_some, hpv]
  have hNE : northEastCorner π S z x = some qv := by
    simp only [northEastCorner, gridCrossingVertex, ← hm, c11, Option.map_some, hqv]
  have hpar0 := copyParameterAt_A_eq g n (z.1 - (m : ℤ)) (z.2 - (m : ℤ)) (hexA _)
  have hpar1 := copyParameterAt_A_eq g n (z.1 + (m : ℤ)) (z.2 - (m : ℤ)) (hexA _)
  have hpar2 := copyParameterAt_B_eq g n (z.1 + (m : ℤ)) (z.2 - (m : ℤ)) (hexB _)
  have hpar3 := copyParameterAt_B_eq g n (z.1 + (m : ℤ)) (z.2 + (m : ℤ)) (hexB _)
  rw [hpar0] at k00
  rw [hpar1] at k10
  rw [hpar2] at l10
  rw [hpar3] at l11
  have hle : z.1 - (m : ℤ) ≤ z.1 + (m : ℤ) := by omega
  have hle' : z.2 - (m : ℤ) ≤ z.2 + (m : ℤ) := by omega
  have hA : Relation.ReflTransGen
      (fun u v : ℤ × ℤ => grid.Adj u v ∧ u ∈ boxVertices g n S z ∧ v ∈ boxVertices g n S z) pv
      ((copyWalk π (gridRoad g n 0 (false, z.2 - (m : ℤ))) x).val.1 a₂) :=
    reflTransGen_occ _ _ a₁ a₂ fun k hk =>
      A_road_in_box π x S z (z.1 - (m : ℤ)) (z.1 + (m : ℤ)) (z.2 - (m : ℤ)) (hexA _) htA hle
        (abs_corner_sub _ _) (abs_corner_add _ _) (abs_corner_sub _ _) k00 k10 k hk
  have hB : Relation.ReflTransGen
      (fun u v : ℤ × ℤ => grid.Adj u v ∧ u ∈ boxVertices g n S z ∧ v ∈ boxVertices g n S z)
      ((copyWalk π (gridRoad g n 0 (true, z.1 + (m : ℤ))) x).val.1 b₂)
      ((copyWalk π (gridRoad g n 0 (true, z.1 + (m : ℤ))) x).val.1 b₃) :=
    reflTransGen_occ _ _ b₂ b₃ fun k hk =>
      B_road_in_box π x S z (z.1 + (m : ℤ)) (z.2 - (m : ℤ)) (z.2 + (m : ℤ)) (hexB _) htB hle'
        (abs_corner_sub _ _) (abs_corner_add _ _) (abs_corner_add _ _) l10 l11 k hk
  rw [e10] at hB
  have hqe : (copyWalk π (gridRoad g n 0 (true, z.1 + (m : ℤ))) x).val.1 b₃ = qv := e11
  rw [hqe] at hB
  have hrt := hA.trans hB
  have hfin := restrictedPassage_ne_top_of_reflTransGen (g := g) (n := n) (S := S) (z := z) x.1 hrt
  have hT := passageTime_le_restrictedPassage_toReal x.1 (boxEdges g n S z) pv qv hfin
  have hpp := potential_sub_le f.h n x.1 pv qv (hpot pv).ne
  have hbox : boxExcess π S z x =
      (restrictedPassage x.1 (boxEdges g n S z) pv qv).toReal -
        tilt n * f.h (toPlane qv - toPlane pv) := by
    simp only [boxExcess, hSW, hNE]
  rw [hbox, hSW, hNE]
  simp only [Option.map_some, Option.getD_some]
  linarith

theorem measurePreserving_fst_worldLaw (π : RoadPair P g n) {Λ : Type} :
    letI := worldMeasurableSpace π.U Λ
    MeasurePreserving (fun x : World π.U Λ => x.1) (worldLaw P π.U Λ) P := by
  let _ := worldMeasurableSpace π.U Λ
  let _ := π.U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
  unfold worldLaw
  exact measurePreserving_fst

end AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux

namespace AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux

/-- The statement of `boxExcess_ge_potential`. -/
theorem boxExcess_ge_potential_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ (S : ℕ) (z : ℤ × ℤ),
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ((northEastCorner π S z x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
            ((southWestCorner π S z x).map fun v => (potential f.h n x.1 v).toReal).getD 0 ≤
          boxExcess π S z x := by
  obtain ⟨N, hN⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q, hq⟩ := exists_den g
  refine ⟨q, N, fun n hqn hNn π S z => ?_⟩
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have hexA : ∀ j : ℤ, toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB
  g) :=
    fun j => toPlane_shift_A g n j fun k => (hq n hqn j k).2
  have hexB : ∀ i : ℤ, toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g)
  :=
    fun i => toPlane_shift_B g n i fun k => (hq n hqn i k).1
  have hcross : ∀ i j : ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∃ a b : ℤ, CrossingData π i j x a b :=
  by
    intro i j
    exact hN n hNn π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i)) _ (by simp [gridRoad])
      (by simp [gridRoad]) (exists_nominal_A g n i j (hexA j)) (exists_nominal_B g n i j (hexB i))
  have hpotP := (potential_integrable P F hPF p hp hMoment hAtom μ hμ f n).2.2
  have hpot : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ v : ℤ × ℤ, potential f.h n x.1 v < ⊤ :=
    (measurePreserving_fst_worldLaw (g := g) π).quasiMeasurePreserving.ae hpotP
  filter_upwards [hcross (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)),
    hcross (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)),
    hcross (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)),
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
      (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))),
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
      (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))), hpot] with x h00 h10 h11 htA htB hpx
  obtain ⟨a₁, b₁, h00⟩ := h00
  obtain ⟨a₂, b₂, h10⟩ := h10
  obtain ⟨a₃, b₃, h11⟩ := h11
  exact boxExcess_ge_of_crossings hexA hexB π S z x hpx htA htB h00 h10 h11

end AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux
