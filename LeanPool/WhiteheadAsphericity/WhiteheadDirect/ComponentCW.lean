/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RetainedCW
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.QuotientMoves
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.EdgeMap

/-!
# Cellular structure of a component collapse

Each path component of the collapsed subcomplex contains a vertex.
Consequently one may take the images of the original vertices as the
new vertices, and retain exactly the positive-dimensional cells outside
the subcomplex. This also applies when all components are sent to a single
point.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.ComponentCW
open EdgeMap RelCWComplex

universe u
variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y]

/-- The image of the original vertices under the quotient map. -/
def vertexImage (q : C(X, Y)) : Set Y := Set.range fun v : vertex X => q (point v).val

/-- The dimension-indexed cells to retain in the quotient CW structure. -/
def K (D : CWComplex.Subcomplex (univ : Set X)) (q : C(X, Y)) : ℕ → Type u
  | 0 => vertexImage q
  | n+1 => {i : OldCell X (n+1) // i ∉ D.I (n+1)}

variable (D : CWComplex.Subcomplex (univ : Set X)) (q : C(X, Y))

/-- Choose an original cell representing each of the retained quotient cells. -/
def keep : ∀ n, K D q n → OldCell X n
  | 0, v => (show ∃ i : vertex X, q (point i).val = (v : vertexImage q).val from
      (v : vertexImage q).property).choose
  | n+1, i => (i : {j : OldCell X (n+1) // j ∉ D.I (n+1)}).val

theorem keep_eq (v : vertexImage q) : q (point (keep D q 0 v)).val = v.val :=
  v.property.choose_spec

theorem keep_inj (n : ℕ) : Function.Injective (keep D q n) := by
  match n with
  | 0 =>
    intro i j h
    apply Subtype.ext
    exact (keep_eq D q i).symm.trans
      ((congrArg (fun v => q (point v).val) h).trans (keep_eq D q j))
  | _+1 => exact fun _ _ he => Subtype.ext he

private theorem vertex_eq {x : X} {v : vertex X} (hx : x ∈ openCell 0 v) :
    x = (point v).val := by
  obtain ⟨z, _, rfl⟩ := hx
  rw [Subsingleton.elim z 0]
  rfl

omit [T2Space X] in
private theorem below {n : ℕ} {i : OldCell X n} {x : X} (hx : x ∈ cellFrontier n i) :
    ∃ k < n, ∃ j : OldCell X k, x ∈ openCell k j := by
  obtain ⟨_, hh⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hh hx)
  obtain ⟨lt, hk⟩ := mem_iUnion.mp hk
  obtain ⟨j, hj⟩ := mem_iUnion.mp hk
  exact ⟨k, lt, j, (mem_iUnion.mp hj).choose_spec⟩

omit [T2Space X] in
private theorem open_cover (x : X) : ∃ n, ∃ i : OldCell X n, x ∈ openCell n i := by
  have hx : x ∈ ⋃ n, ⋃ i : OldCell X n, openCell n i := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ _
  simpa only [mem_iUnion] using hx

private theorem reach_vertex {n : ℕ} {i : OldCell X n} {x : X}
    (hx : x ∈ openCell n i) (hd : x ∈ D) :
    ∃ v : vertex X, JoinedIn (D : Set X) (point v).val x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases n with
    | zero =>
      rw [vertex_eq hx] at hd ⊢
      exact ⟨i, JoinedIn.refl hd⟩
    | succ n =>
      have hi : i ∈ D.I (n+1) := by
        by_contra hn
        exact disjoint_left.mp (D.disjoint_openCell_subcomplex_of_notMem hn) hx hd
      let z := TwoSphere.pack (fun _ : Fin (n+1) => (0 : I))
      let y := RelCWComplex.map (n+1) i z.val
      have hf : y ∈ cellFrontier (n+1) i :=
        ⟨z.val, TwoSphere.pack_rim ⟨0, .inl rfl⟩, rfl⟩
      have hy := cellFrontier_subset_closedCell _ _ hf
      obtain ⟨k, hk, j, hj⟩ := below hf
      obtain ⟨v, hv⟩ := ih k hk hj (D.closedCell_subset_of_mem hi hy)
      have pc : IsPathConnected (closedCell (n+1) i) :=
        (isPathConnected_closedBall zero_le_one).image' (RelCWComplex.continuousOn _ _)
      exact ⟨v, hv.trans ((pc.joinedIn y hy x (openCell_subset_closedCell _ _ hx)).mono
        (D.closedCell_subset_of_mem hi))⟩

/-- Every point of the subcomplex can be joined to a vertex within it. -/
theorem vertex_in_component {x : X} (hd : x ∈ D) :
    ∃ v : vertex X, JoinedIn (D : Set X) (point v).val x := by
  obtain ⟨n, i, hi⟩ := open_cover x
  exact reach_vertex D hi hd

private theorem replace_cell
    (along : ∀ x y, JoinedIn (D : Set X) x y → q x = q y)
    {n : ℕ} {i : OldCell X n} {x : X} (hx : x ∈ openCell n i) :
    ∃ k ≤ n, ∃ j : K D q k, ∃ y ∈ openCell k (keep D q k j), q y = q x := by
  have via (v : vertex X) (hv : q (point v).val = q x) :
      ∃ k ≤ n, ∃ j : K D q k, ∃ y ∈ openCell k (keep D q k j), q y = q x := by
    let j : vertexImage q := ⟨_, Set.mem_range_self v⟩
    exact ⟨0, Nat.zero_le n, j, _, map_zero_mem_openCell 0 _, (keep_eq D q j).trans hv⟩
  by_cases hd : x ∈ D
  · obtain ⟨v, hv⟩ := vertex_in_component D hd
    exact via v (along _ _ hv)
  cases n with
  | zero => exact via i (congrArg q (vertex_eq hx).symm)
  | succ n =>
    have hi : i ∉ D.I (n+1) :=
      fun h => hd (D.closedCell_subset_of_mem h (openCell_subset_closedCell _ _ hx))
    exact ⟨n+1, le_rfl, (⟨i, hi⟩ : {j : OldCell X (n+1) // j ∉ D.I (n+1)}), x, hx, rfl⟩

private theorem retained_in_D {n : ℕ} {i : K D q n} {x : X}
    (hx : x ∈ openCell n (keep D q n i)) (hd : x ∈ D) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have hi : keep D q (n+1) i ∉ D.I (n+1) :=
      (i : {j : OldCell X (n+1) // j ∉ D.I (n+1)}).property
    exact (disjoint_left.mp (D.disjoint_openCell_subcomplex_of_notMem hi) hx hd).elim

variable [CWComplex.Finite (univ : Set X)]

/-- The common cellular construction for collapsing a subcomplex or its
path components. Cells of positive dimension survive with their original
characteristic maps followed by the projection. -/
theorem retained (hd : DimLETwo (univ : Set X))
    (D : CWComplex.Subcomplex (univ : Set X)) (q : C(X, Y))
    (sur : Function.Surjective q) (fib : ∀ x y, q x = q y → x = y ∨ x ∈ D ∧ y ∈ D)
    (along : ∀ x y, JoinedIn (D : Set X) x y → q x = q y) :
    RetainedCW q (K D q) (keep D q) where
  finite n := by
    let : _root_.Finite (OldCell X n) := FiniteType.finite_cell n
    exact _root_.Finite.of_injective _ (keep_inj D q n)
  dim n hn := ⟨fun i => (hd n hn).false (keep D q n i)⟩
  cover x := by
    obtain ⟨n, i, hx⟩ := open_cover x
    obtain ⟨k, _, hr⟩ := replace_cell D q along hx
    exact ⟨k, hr⟩
  lower n i x hx := by
    obtain ⟨k, hk, j, hj⟩ := below hx
    obtain ⟨l, hl, hr⟩ := replace_cell D q along hj
    exact ⟨l, lt_of_le_of_lt hl hk, hr⟩
  inj n i k j x y hx hy he := by
    rcases fib x y he with eq|⟨dx, dy⟩
    · exact eq
    have hn := retained_in_D D q hx dx
    have hk := retained_in_D D q hy dy
    subst n k
    have hu := vertex_eq hx
    have hv := vertex_eq hy
    erw [hu, hv, keep_eq, keep_eq] at he
    obtain rfl : i = j := Subtype.ext he
    exact hu.trans hv.symm
  emb := keep_inj D q
  onto := sur

theorem retained_components (hd : DimLETwo (univ : Set X))
    (D : CWComplex.Subcomplex (univ : Set X)) (q : C(X, Y))
    (sur : Function.Surjective q)
    (fib : ∀ x y, q x = q y ↔ x = y ∨ JoinedIn (D : Set X) x y) :
    RetainedCW q (K D q) (keep D q) :=
  retained hd D q sur
    (fun x y h => ((fib x y).mp h).imp_right fun p => ⟨p.source_mem, p.target_mem⟩)
    (fun x y p => (fib x y).mpr (.inr p))

theorem retained_single (hd : DimLETwo (univ : Set X))
    (D : CWComplex.Subcomplex (univ : Set X)) (q : C(X, Y)) (h : Collapses q D) :
    RetainedCW q (K D q) (keep D q) :=
  retained hd D q h.1 (fun x y => (h.2 x y).mp)
    (fun x y p => (h.2 x y).mpr (.inr ⟨p.source_mem, p.target_mem⟩))

end WhiteheadDirect.ComponentCW
