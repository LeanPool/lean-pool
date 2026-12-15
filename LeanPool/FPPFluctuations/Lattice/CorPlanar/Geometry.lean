/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.Planar.Rectangle
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.FinCases

/-! Exterior horizontal paths, truncation at first entry, and the rectangular obstruction. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- Two strip walks of the same type, both starting on one chart face. -/
structure CorPlanarArm (k N face : ℤ) where
  /-- Starting height of the first arm at the sheared face. -/
  i : ℤ
  /-- Starting height of the second arm at the sheared face. -/
  j : ℤ
  /-- Endpoint of the first arm. -/
  p : Vertex 1
  /-- Endpoint of the second arm. -/
  q : Vertex 1
  /-- First walk from the sheared face to an interior endpoint. -/
  left : (latticeGraph 1).Walk (corVtx k face i) p
  /-- Second walk from the sheared face to an interior endpoint. -/
  right : (latticeGraph 1).Walk (corVtx k face j) q

namespace CorPlanarArm

variable {k N face : ℤ}

/-- The two supports before first-entry truncation. -/
def inside (A : CorPlanarArm k N face) : Set (Vertex 1) :=
  {x | x ∈ A.left.support ∨ x ∈ A.right.support}

end CorPlanarArm

private theorem cor_line_walk_up (f : ℤ → Vertex 1)
    (hf : ∀ s, (latticeGraph 1).Adj (f s) (f (s + 1))) (s : ℤ) (n : ℕ) :
    ∃ w : (latticeGraph 1).Walk (f s) (f (s + n)),
      ∀ x ∈ w.support, x ∈ f '' Icc s (s + n) := by
  induction n with
  | zero =>
    have he : s + (0 : ℕ) = s := by simp
    let w : (latticeGraph 1).Walk (f s) (f s) := .nil
    refine ⟨w.copy rfl (congrArg f he.symm), ?_⟩
    intro x hx
    have hx' : x ∈ w.support := by simpa only [Walk.support_copy] using hx
    exact ⟨s, ⟨le_rfl, by rw [he]⟩, (Walk.mem_support_nil_iff.mp hx').symm⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    have hs : s + (n : ℤ) + 1 = s + (↑(n + 1) : ℤ) := by omega
    have ha := hf (s + n)
    rw [hs] at ha
    refine ⟨w.append ha.toWalk, ?_⟩
    intro x hx
    rw [Walk.support_append, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := hw x hx
      exact ⟨y, ⟨hy.1, by have := hy.2; omega⟩, rfl⟩
    · simp only [Adj.support_toWalk, List.tail_cons, List.mem_singleton] at hx
      exact ⟨_, ⟨by omega, le_rfl⟩, hx.symm⟩

private theorem cor_line_walk (f : ℤ → Vertex 1)
    (hf : ∀ s, (latticeGraph 1).Adj (f s) (f (s + 1))) (i j : ℤ) :
    ∃ w : (latticeGraph 1).Walk (f i) (f j),
      ∀ x ∈ w.support, x ∈ f '' Icc (min i j) (max i j) := by
  have up (s t : ℤ) (hst : s ≤ t) :
      ∃ w : (latticeGraph 1).Walk (f s) (f t), ∀ x ∈ w.support, x ∈ f '' Icc s t := by
    have he : s + (Int.toNat (t - s) : ℤ) = t := by omega
    obtain ⟨w, hw⟩ := cor_line_walk_up f hf s (t - s).toNat
    refine ⟨w.copy rfl (congrArg f he), ?_⟩
    intro x hx
    have hx' := hw x (by simpa only [Walk.support_copy] using hx)
    rwa [he] at hx'
  rcases le_total i j with hij | hji
  · simpa only [min_eq_left hij, max_eq_right hij] using up i j hij
  · obtain ⟨w, hw⟩ := up j i hji
    refine ⟨w.reverse, ?_⟩
    simpa only [Walk.support_reverse, List.mem_reverse, min_eq_right hji, max_eq_left hji] using hw

private theorem cor_horizontal_walk (i a b : ℤ) :
    ∃ w : (latticeGraph 1).Walk (vtx a i) (vtx b i),
      ∀ x ∈ w.support, x ∈ (fun t => vtx t i) '' Icc (min a b) (max a b) := by
  refine cor_line_walk (fun t => vtx t i) ?_ a b
  intro t
  rw [latticeGraph_adj_iff]
  change |t - (t + 1)| + |i - i| = 1
  simp [show t - (t + 1) = -1 by omega]

private theorem cor_vertical_walk (a i j : ℤ) :
    ∃ w : (latticeGraph 1).Walk (vtx a i) (vtx a j),
      ∀ x ∈ w.support, x ∈ vtx a '' Icc (min i j) (max i j) := by
  apply cor_line_walk
  intro t
  rw [latticeGraph_adj_iff]
  change |a - a| + |t - (t + 1)| = 1
  simp [show t - (t + 1) = -1 by omega]

private theorem cor_append_support {u v w : Vertex 1} (a : (latticeGraph 1).Walk u v)
    (b : (latticeGraph 1).Walk v w) {S : Set (Vertex 1)}
    (ha : ∀ x ∈ a.support, x ∈ S) (hb : ∀ x ∈ b.support, x ∈ S) :
    ∀ x ∈ (a.append b).support, x ∈ S := by
  intro x hx
  rw [Walk.support_append, List.mem_append] at hx
  exact hx.elim (ha x) (fun h => hb x (List.mem_of_mem_tail h))

private def corExterior (k N L R : ℤ) (left : Bool) (i j : ℤ) : Set (Vertex 1) :=
  {x | InRect L R (min i j) (max i j) x ∧
    if left then corColumn k x < 0 else N < corColumn k x}

private theorem corExterior_not_inStrip {k N L R i j : ℤ} {left : Bool} {x : Vertex 1}
    (hx : x ∈ corExterior k N L R left i j) (hs : corInStrip k 0 N x) : False := by
  cases left
  · exact (show N < corColumn k x from hx.2).not_ge hs.2
  · exact (show corColumn k x < 0 from hx.2).not_ge hs.1

private theorem corExterior_disjoint_of_order {k N L R i j s t : ℤ} {left : Bool}
    (h : max i j < min s t) :
    Disjoint (corExterior k N L R left i j) (corExterior k N L R left s t) :=
  disjoint_left.mpr fun _ hx hy => h.not_ge (hy.1.2.2.1.trans hx.1.2.2.2)

private theorem corExterior_disjoint_sides {k N L R i j s t : ℤ} (hN : 0 ≤ N) :
    Disjoint (corExterior k N L R true i j) (corExterior k N L R false s t) :=
  disjoint_left.mpr fun _ hx hy =>
    (show N < corColumn k _ from hy.2).not_ge ((show corColumn k _ < 0 from hx.2).le.trans hN)

private theorem cor_exterior_walks {k N L R : ℤ} (left : Bool)
    (A : CorPlanarArm k N (if left then 0 else N))
    (hi : L < (corVtx k (if left then 0 else N) A.i).1 ∧
      (corVtx k (if left then 0 else N) A.i).1 < R)
    (hj : L < (corVtx k (if left then 0 else N) A.j).1 ∧
      (corVtx k (if left then 0 else N) A.j).1 < R) :
    let root := vtx (if left then L else R) A.i
    let E := corExterior k N L R left A.i A.j
    root ∈ E ∧
      (∃ w : (latticeGraph 1).Walk root A.p,
        ∀ x ∈ w.support, x ∈ E ∪ {x | x ∈ A.left.support}) ∧
      (∃ w : (latticeGraph 1).Walk root A.q,
        ∀ x ∈ w.support, x ∈ E ∪ {x | x ∈ A.right.support}) := by
  let e := if left then L else R
  let face := if left then 0 else N
  let E := corExterior k N L R left A.i A.j
  have he (y : ℤ) (hy : y ∈ Icc (min A.i A.j) (max A.i A.j))
      (hs : L < face - k * y ∧ face - k * y < R) : vtx e y ∈ E := by
    change InRect L R (min A.i A.j) (max A.i A.j) (vtx e y) ∧
      (if left then e + k * y < 0 else N < e + k * y)
    change (L ≤ e ∧ e ≤ R ∧ min A.i A.j ≤ y ∧ y ≤ max A.i A.j) ∧ _
    -- The face inequalities supply the strict corridor inequality on the exterior column.
    cases left <;> simp only [e, face, Bool.false_eq_true, ite_false, ite_true] at hs ⊢
    all_goals exact ⟨⟨by omega, by omega, hy.1, hy.2⟩, by omega⟩
  have hm (y : ℤ) (hy : y ∈ Icc (min A.i A.j) (max A.i A.j)) :
      L < face - k * y ∧ face - k * y < R := by
    have hi' : L < face - k * A.i ∧ face - k * A.i < R := hi
    have hj' : L < face - k * A.j ∧ face - k * A.j < R := hj
    have between (s t : ℤ) (hy : s ≤ y ∧ y ≤ t)
        (hs : L < face - k * s ∧ face - k * s < R)
        (ht : L < face - k * t ∧ face - k * t < R) :
        L < face - k * y ∧ face - k * y < R := by
      rcases le_total 0 k with hk | hk
      · have h₁ := mul_le_mul_of_nonneg_left hy.1 hk
        have h₂ := mul_le_mul_of_nonneg_left hy.2 hk
        omega
      · have h₁ := mul_le_mul_of_nonpos_left hy.1 hk
        have h₂ := mul_le_mul_of_nonpos_left hy.2 hk
        omega
    rcases le_total A.i A.j with hij | hji
    · exact between A.i A.j (by simpa only [min_eq_left hij, max_eq_right hij] using (show min A.i
      A.j ≤ y ∧ y ≤ max A.i A.j from hy)) hi' hj'
    · exact between A.j A.i (by simpa only [min_eq_right hji, max_eq_left hji] using (show min A.i
      A.j ≤ y ∧ y ≤ max A.i A.j from hy)) hj' hi'
  have path (y : ℤ) (hy : y ∈ Icc (min A.i A.j) (max A.i A.j)) {p : Vertex 1}
      (w : (latticeGraph 1).Walk (corVtx k face y) p) :
      ∃ w' : (latticeGraph 1).Walk (vtx e y) p,
        ∀ x ∈ w'.support, x ∈ E ∪ {x | x ∈ w.support} := by
    obtain ⟨v, hv⟩ := cor_horizontal_walk y e (face - k * y)
    refine ⟨v.append w, cor_append_support v w ?_ (fun _ hz => Or.inr hz)⟩
    intro z hz
    obtain ⟨s, hs, rfl⟩ := hv _ hz
    by_cases h : s = face - k * y
    · subst s
      exact Or.inr w.start_mem_support
    · have hb := hm y hy
      change min e (face - k * y) ≤ s ∧ s ≤ max e (face - k * y) at hs
      refine Or.inl ⟨⟨?_, ?_, hy.1, hy.2⟩, ?_⟩
      · change L ≤ s
        cases left <;> simp only [e, face, Bool.false_eq_true, ite_false, ite_true] at hs hb <;>
          omega
      · change s ≤ R
        cases left <;> simp only [e, face, Bool.false_eq_true, ite_false, ite_true] at hs hb <;>
          omega
      · change if left then s + k * y < 0 else N < s + k * y
        cases left <;> simp only [e, face, Bool.false_eq_true, ite_false, ite_true] at hs hb h ⊢
          <;> omega
  have hii : A.i ∈ Icc (min A.i A.j) (max A.i A.j) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hjj : A.j ∈ Icc (min A.i A.j) (max A.i A.j) := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨v, hv⟩ := cor_vertical_walk e A.i A.j
  obtain ⟨w, hw⟩ := path A.j hjj A.right
  refine ⟨he _ hii (hm _ hii), path A.i hii A.left, v.append w, cor_append_support v w ?_ hw⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hv _ hx
  exact Or.inl (he y hy (hm y hy))

private def corArmComponent (root : Vertex 1) (E : Set (Vertex 1)) : Set (Vertex 1) :=
  {x | ∃ w : (latticeGraph 1).Walk root x, ∀ z ∈ w.support, z ∈ E}

private theorem corArmComponent_subset (root : Vertex 1) (E : Set (Vertex 1)) :
    corArmComponent root E ⊆ E :=
  fun _ ⟨w, hw⟩ => hw _ w.end_mem_support

private theorem corArmComponent_connected (root : Vertex 1) (E : Set (Vertex 1)) :
    IsWalkConnected (corArmComponent root E) := by
  classical
  rintro x ⟨u, hu⟩ y ⟨v, hv⟩
  refine ⟨u.reverse.append v, cor_append_support _ _ ?_ ?_⟩
  · intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact ⟨u.takeUntil z hz, fun w hw => hu w (u.support_takeUntil_subset_support hz hw)⟩
  · exact fun z hz => ⟨v.takeUntil z hz, fun w hw => hv w (v.support_takeUntil_subset_support hz
    hw)⟩

private theorem cor_component_adj {E B : Set (Vertex 1)} {u v : Vertex 1}
    (w : (latticeGraph 1).Walk u v) (hw : ∀ z ∈ w.support, z ∈ E)
    (hu : u ∉ B) (hv : v ∈ B) :
    IsAdjSets (corArmComponent u (E \ B)) B := by
  induction w with
  | nil => exact (hu hv).elim
  | @cons u t v e w ih =>
    have hstart : u ∈ E \ B := ⟨hw u (Walk.start_mem_support _), hu⟩
    by_cases ht : t ∈ B
    · exact ⟨u, ⟨.nil, fun z hz => (Walk.mem_support_nil_iff.mp hz).symm ▸ hstart⟩, t, ht, e⟩
    · obtain ⟨x, ⟨w', hw'⟩, y, hy, hxy⟩ :=
        ih (fun z hz => hw z (Walk.support_subset_support_cons w e hz)) ht hv
      refine ⟨x, ⟨.cons e w', ?_⟩, y, hy, hxy⟩
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hstart
      · exact hw' z hz

private theorem corArmComponent_mono (root : Vertex 1) {E F : Set (Vertex 1)} (h : E ⊆ F) :
    corArmComponent root E ⊆ corArmComponent root F :=
  fun _ ⟨w, hw⟩ => ⟨w, fun z hz => h (hw z hz)⟩

private def corJoinedArm {k N : ℤ} (L R : ℤ) (left : Bool)
    (A : CorPlanarArm k N (if left then 0 else N)) (B C : Set (Vertex 1)) :
    Set (Vertex 1) :=
  corArmComponent (vtx (if left then L else R) A.i)
    ((A.inside ∪ corExterior k N L R left A.i A.j) \ (B ∪ C))

private theorem cor_joined_arm_enclosed {k N L R lo hi : ℤ} (left : Bool)
    (A : CorPlanarArm k N (if left then 0 else N)) {B C : Set (Vertex 1)}
    (hB : B ⊆ {x | corInStrip k 0 N x}) (hC : C ⊆ {x | corInStrip k 0 N x})
    (hA : ∀ x ∈ A.inside, InRect (L + 1) (R - 1) lo hi x)
    (hp : A.p ∈ B) (hq : A.q ∈ C)
    (hl : Disjoint {x | x ∈ A.left.support} C) (hr : Disjoint {x | x ∈ A.right.support} B) :
    let K := corJoinedArm L R left A B C
    (∀ x ∈ K, InRect L R lo hi x) ∧ Disjoint K (B ∪ C) ∧
      IsAdjSets K B ∧ IsAdjSets K C ∧
      ∃ x ∈ K, ¬ InRect (L + 1) (R - 1) lo hi x := by
  let root := vtx (if left then L else R) A.i
  let E := corExterior k N L R left A.i A.j
  let K := corJoinedArm L R left A B C
  have hiA := hA _ (Or.inl A.left.start_mem_support)
  have hjA := hA _ (Or.inr A.right.start_mem_support)
  obtain ⟨hroot, ⟨u, hu⟩, ⟨v, hv⟩⟩ := cor_exterior_walks (L := L) (R := R) left A
    ⟨by have := hiA.1; omega, by have := hiA.2.1; omega⟩
    ⟨by have := hjA.1; omega, by have := hjA.2.1; omega⟩
  have hnB {x : Vertex 1} (hx : x ∈ E) : x ∉ B := fun h => corExterior_not_inStrip hx (hB h)
  have hnC {x : Vertex 1} (hx : x ∈ E) : x ∉ C := fun h => corExterior_not_inStrip hx (hC h)
  have hKB : IsAdjSets K B := by
    obtain ⟨x, hx, y, hy, hxy⟩ := cor_component_adj u hu (hnB hroot) hp
    refine ⟨x, corArmComponent_mono root ?_ hx, y, hy, hxy⟩
    intro z ⟨hz, hzB⟩
    exact ⟨hz.elim Or.inr (fun h => Or.inl (Or.inl h)),
      fun h => h.elim hzB (hz.elim hnC (fun hz => disjoint_left.mp hl hz))⟩
  have hKC : IsAdjSets K C := by
    obtain ⟨x, hx, y, hy, hxy⟩ := cor_component_adj v hv (hnC hroot) hq
    refine ⟨x, corArmComponent_mono root ?_ hx, y, hy, hxy⟩
    intro z ⟨hz, hzC⟩
    exact ⟨hz.elim Or.inr (fun h => Or.inl (Or.inr h)),
      fun h => h.elim (hz.elim hnB (fun hz => disjoint_left.mp hr hz)) hzC⟩
  have hsub : K ⊆ (A.inside ∪ E) \ (B ∪ C) := corArmComponent_subset _ _
  refine ⟨?_, disjoint_left.mpr (fun _ hx => (hsub hx).2), hKB, hKC, root, ?_, ?_⟩
  · intro x hx
    rcases (hsub hx).1 with hx | hx
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hA x hx
      exact ⟨by omega, by omega, h₃, h₄⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx.1
      have hyi : lo ≤ A.i ∧ A.i ≤ hi := hiA.2.2
      have hyj : lo ≤ A.j ∧ A.j ≤ hi := hjA.2.2
      exact ⟨h₁, h₂, by omega, by omega⟩
  · exact ⟨.nil, fun z hz => by
      rw [Walk.mem_support_nil_iff.mp hz]
      exact ⟨Or.inr hroot, fun h => h.elim (hnB hroot) (hnC hroot)⟩⟩
  · intro h
    have hrx : root.1 = if left then L else R := rfl
    obtain ⟨h₁, h₂, _, _⟩ := h
    cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hrx <;> omega

private theorem cor_joined_arms_disjoint {k N L R : ℤ} {s t : Bool}
    {A : CorPlanarArm k N (if s then 0 else N)}
    {D : CorPlanarArm k N (if t then 0 else N)} {B C : Set (Vertex 1)}
    (hA : A.inside ⊆ {x | corInStrip k 0 N x})
    (hD : D.inside ⊆ {x | corInStrip k 0 N x})
    (hi : Disjoint (A.inside \ (B ∪ C)) (D.inside \ (B ∪ C)))
    (he : Disjoint (corExterior k N L R s A.i A.j) (corExterior k N L R t D.i D.j)) :
    Disjoint (corJoinedArm L R s A B C) (corJoinedArm L R t D B C) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx, hx₀⟩ := corArmComponent_subset _ _ hx
  obtain ⟨hy, hy₀⟩ := corArmComponent_subset _ _ hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact disjoint_left.mp hi ⟨hx, hx₀⟩ ⟨hy, hy₀⟩
  · exact corExterior_not_inStrip hy (hA hx)
  · exact corExterior_not_inStrip hx (hD hy)
  · exact disjoint_left.mp he hx hy

private theorem cor_arm_inside_finite {k N face : ℤ} (A : CorPlanarArm k N face) :
    A.inside.Finite :=
  A.left.support.finite_toSet.union A.right.support.finite_toSet

/-- Two finite connected strip sets cannot each attach to the same three exterior arms. -/
theorem cor_not_three_contact_arms {k N : ℤ} (hN : 0 ≤ N) {B C : Set (Vertex 1)}
    (A D : CorPlanarArm k N 0) (T : CorPlanarArm k N N)
    (hB : B ⊆ {x | corInStrip k 0 N x}) (hC : C ⊆ {x | corInStrip k 0 N x})
    (hfB : B.Finite) (hfC : C.Finite) (hcB : IsWalkConnected B) (hcC : IsWalkConnected C)
    (hBC : Disjoint B C)
    (hsA : A.inside ⊆ {x | corInStrip k 0 N x})
    (hsD : D.inside ⊆ {x | corInStrip k 0 N x})
    (hsT : T.inside ⊆ {x | corInStrip k 0 N x})
    (hp : A.p ∈ B ∧ D.p ∈ B ∧ T.p ∈ B) (hq : A.q ∈ C ∧ D.q ∈ C ∧ T.q ∈ C)
    (hl : Disjoint {x | x ∈ A.left.support} C ∧ Disjoint {x | x ∈ D.left.support} C ∧
      Disjoint {x | x ∈ T.left.support} C)
    (hr : Disjoint {x | x ∈ A.right.support} B ∧ Disjoint {x | x ∈ D.right.support} B ∧
      Disjoint {x | x ∈ T.right.support} B)
    (hAD : Disjoint (A.inside \ (B ∪ C)) (D.inside \ (B ∪ C)))
    (hAT : Disjoint (A.inside \ (B ∪ C)) (T.inside \ (B ∪ C)))
    (hDT : Disjoint (D.inside \ (B ∪ C)) (T.inside \ (B ∪ C)))
    (hord : max A.i A.j < min D.i D.j) : False := by
  let U := (B ∪ C) ∪ (A.inside ∪ (D.inside ∪ T.inside))
  have hU : U.Finite := (hfB.union hfC).union
    ((cor_arm_inside_finite A).union ((cor_arm_inside_finite D).union (cor_arm_inside_finite T)))
  obtain ⟨a, ha⟩ := (hU.image Prod.fst).bddBelow
  obtain ⟨b, hb⟩ := (hU.image Prod.fst).bddAbove
  obtain ⟨lo, hlo⟩ := (hU.image vtxY).bddBelow
  obtain ⟨hi, hhi⟩ := (hU.image vtxY).bddAbove
  let L := a - 1
  let R := b + 1
  have hrect (x : Vertex 1) (hx : x ∈ U) : InRect (L + 1) (R - 1) lo hi x := by
    simpa only [L, R, sub_add_cancel, add_sub_cancel_right] using
      (show InRect a b lo hi x from
        ⟨ha ⟨x, hx, rfl⟩, hb ⟨x, hx, rfl⟩, hlo ⟨x, hx, rfl⟩, hhi ⟨x, hx, rfl⟩⟩)
  let A' := corJoinedArm L R true A B C
  let D' := corJoinedArm L R true D B C
  let T' := corJoinedArm L R false T B C
  let K : Fin 3 → Set (Vertex 1) := ![A', D', T']
  have hAD' : Disjoint A' D' :=
    cor_joined_arms_disjoint hsA hsD hAD (corExterior_disjoint_of_order hord)
  have hAT' : Disjoint A' T' :=
    cor_joined_arms_disjoint hsA hsT hAT (corExterior_disjoint_sides hN)
  have hDT' : Disjoint D' T' :=
    cor_joined_arms_disjoint hsD hsT hDT (corExterior_disjoint_sides hN)
  have hall (i : Fin 3) : (∀ x ∈ K i, InRect L R lo hi x) ∧ Disjoint (K i) (B ∪ C) ∧
      IsAdjSets (K i) B ∧ IsAdjSets (K i) C ∧
      ∃ x ∈ K i, ¬ InRect (L + 1) (R - 1) lo hi x := by
    fin_cases i
    · exact cor_joined_arm_enclosed true A hB hC (fun x hx => hrect x (Or.inr (Or.inl hx)))
        hp.1 hq.1 hl.1 hr.1
    · exact cor_joined_arm_enclosed true D hB hC (fun x hx => hrect x (Or.inr (Or.inr (Or.inl hx))))
        hp.2.1 hq.2.1 hl.2.1 hr.2.1
    · exact cor_joined_arm_enclosed false T hB hC (fun x hx => hrect x (Or.inr (Or.inr (Or.inr
      hx))))
        hp.2.2 hq.2.2 hl.2.2 hr.2.2
  have hconn (i : Fin 3) : IsWalkConnected (K i) := by
    fin_cases i <;> exact corArmComponent_connected _ _
  have hdis : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact hAD'
    | exact hAT'
    | exact hDT'
    | exact hAD'.symm
    | exact hAT'.symm
    | exact hDT'.symm
  have hin {S : Set (Vertex 1)} (hS : S ⊆ U) (x : Vertex 1) (hx : x ∈ S) :
      InRect (L + 1) (R - 1) (lo - 1 + 1) (hi + 1 - 1) x := by
    simpa only [sub_add_cancel, add_sub_cancel_right] using hrect x (hS hx)
  refine not_three_arms_rect L R (lo - 1) (hi + 1) B C K hcB hcC
    (hin fun _ hx => Or.inl (Or.inl hx)) (hin fun _ hx => Or.inl (Or.inr hx)) hBC hconn
    ?_ hdis (fun i => (hall i).2.1) (fun i => (hall i).2.2.1) (fun i => (hall i).2.2.2.1) ?_
  · intro i x hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hall i).1 x hx
    exact ⟨h₁, h₂, by omega, by omega⟩
  · intro i
    simpa only [sub_add_cancel, add_sub_cancel_right] using (hall i).2.2.2.2

end FPPLattice
