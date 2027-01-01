/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Defs, Walkup
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Combinatorial Hypermap Definitions, Orbits, and Connectivity

Core definitions and foundational properties of finite combinatorial hypermaps
ported from Flyspeck `hypermap/hypermap.hl`.
-/

@[expose] public section

/-! ### Section: `Defs` -/
section
namespace Kepler.Text

section Res

variable {α : Type*} [DecidableEq α]

/-- `hypermap.hl`:29 `res`. -/
def res (f : α → α) (s : Finset α) (x : α) : α := if x ∈ s then f x else x

end Res

section Permutations

variable {α : Type*}

/-- `f permutes s`: `Equiv.Perm` that is identity outside `s`. -/
def PermutesOn (f : Equiv.Perm α) (s : Finset α) : Prop := ∀ x ∉ s, f x = x

namespace PermutesOn

variable {f : Equiv.Perm α} {s : Finset α} {x : α}

theorem apply_mem (hf : PermutesOn f s) (hx : x ∈ s) : f x ∈ s :=
  by_contra fun h => h ((f.injective (hf (f x) h)).symm ▸ hx)

theorem symm (hf : PermutesOn f s) : PermutesOn f.symm s := fun x hx => by
  conv_lhs => rw [← hf x hx]
  exact f.symm_apply_apply x

theorem symm_apply_mem (hf : PermutesOn f s) (hx : x ∈ s) : f.symm x ∈ s :=
  hf.symm.apply_mem hx

/-- `hypermap.hl`:222 `iterate_orbit`. -/
theorem pow_apply_mem (hf : PermutesOn f s) (n : ℕ) (hx : x ∈ s) : (f ^ n) x ∈ s := by
  induction n with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hf.apply_mem ih

end PermutesOn

/-- `hypermap.hl`:49 `orbit_map`. -/
def orbitMap (f : Equiv.Perm α) (x : α) : Set α := {y | ∃ n : ℕ, (f ^ n) x = y}

variable {f : Equiv.Perm α} {s : Finset α} {x : α}

theorem mem_orbitMap_self (f : Equiv.Perm α) (x : α) : x ∈ orbitMap f x := ⟨0, rfl⟩

theorem pow_apply_mem_orbitMap (f : Equiv.Perm α) (n : ℕ) (x : α) :
    (f ^ n) x ∈ orbitMap f x := ⟨n, rfl⟩

theorem orbitMap_subset_of_permutesOn (hf : PermutesOn f s) (hx : x ∈ s) :
    orbitMap f x ⊆ ↑s := fun _ ⟨n, h⟩ => h ▸ hf.pow_apply_mem n hx

theorem orbitMap_eq_singleton (h : f x = x) : orbitMap f x = {x} := by
  have key : ∀ n : ℕ, (f ^ n) x = x := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
  exact Set.ext fun _ => ⟨fun ⟨n, hy⟩ => hy ▸ key n, fun hy => hy ▸ mem_orbitMap_self _ _⟩

theorem orbitMap_singleton_iff (f : Equiv.Perm α) (x : α) :
    orbitMap f x = {x} ↔ f x = x :=
  ⟨fun h => by simpa [h] using pow_apply_mem_orbitMap f 1 x, orbitMap_eq_singleton⟩

theorem orbitMap_finite (hf : PermutesOn f s) (x : α) : (orbitMap f x).Finite := by
  by_cases hx : x ∈ s
  · exact s.finite_toSet.subset (orbitMap_subset_of_permutesOn hf hx)
  · rw [orbitMap_eq_singleton (hf x hx)]; exact Set.finite_singleton x

end Permutations

/-- `hypermap.hl`:637 `glue`. -/
def gluePaths {α : Type*} (p q : ℕ → α) (n : ℕ) : ℕ → α :=
  fun i => if i ≤ n then p i else q (i - n)

theorem gluePaths_apply_le {α : Type*} {p q : ℕ → α} {n i : ℕ} (h : i ≤ n) :
    gluePaths p q n i = p i := by simp [gluePaths, h]

theorem gluePaths_apply_add {α : Type*} {p q : ℕ → α} {n : ℕ} (h : p n = q 0) (i : ℕ) :
    gluePaths p q n (n + i) = q i := by
  rcases i with _ | i
  · simpa [gluePaths] using h
  · simp [gluePaths, show ¬n + (i + 1) ≤ n by omega]

/-- `hypermap.hl`:92 `hypermap`. -/
structure Hypermap (α : Type*) [DecidableEq α] where
  /-- Finite set on which the hypermap permutations act. -/
  darts : Finset α
  /-- Permutation whose orbits are edges. -/
  edgeMap : Equiv.Perm α
  /-- Permutation whose orbits are nodes. -/
  nodeMap : Equiv.Perm α
  /-- Permutation whose orbits are faces. -/
  faceMap : Equiv.Perm α
  edgeMap_permutes : PermutesOn edgeMap darts
  nodeMap_permutes : PermutesOn nodeMap darts
  faceMap_permutes : PermutesOn faceMap darts
  comp_eq_one : edgeMap * nodeMap * faceMap = 1

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

theorem hypermap_lemma (H : Hypermap α) :
    PermutesOn H.edgeMap H.darts ∧ PermutesOn H.nodeMap H.darts ∧
      PermutesOn H.faceMap H.darts ∧ H.edgeMap * H.nodeMap * H.faceMap = 1 :=
  ⟨H.edgeMap_permutes, H.nodeMap_permutes, H.faceMap_permutes, H.comp_eq_one⟩

theorem edgeMap_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) : H.edgeMap x ∈ H.darts :=
  H.edgeMap_permutes.apply_mem hx

theorem nodeMap_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) : H.nodeMap x ∈ H.darts :=
  H.nodeMap_permutes.apply_mem hx

theorem faceMap_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) : H.faceMap x ∈ H.darts :=
  H.faceMap_permutes.apply_mem hx

theorem edgeMap_symm_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) :
    H.edgeMap.symm x ∈ H.darts := H.edgeMap_permutes.symm_apply_mem hx

theorem nodeMap_symm_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) :
    H.nodeMap.symm x ∈ H.darts := H.nodeMap_permutes.symm_apply_mem hx

theorem faceMap_symm_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) :
    H.faceMap.symm x ∈ H.darts := H.faceMap_permutes.symm_apply_mem hx

theorem faceMap_eq_inv (H : Hypermap α) : H.faceMap = (H.edgeMap * H.nodeMap)⁻¹ :=
  eq_inv_of_mul_eq_one_right H.comp_eq_one

theorem edgeMap_mul_nodeMap (H : Hypermap α) : H.edgeMap * H.nodeMap = H.faceMap⁻¹ :=
  eq_inv_of_mul_eq_one_left H.comp_eq_one

theorem nodeMap_mul_faceMap (H : Hypermap α) : H.nodeMap * H.faceMap = H.edgeMap⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact H.comp_eq_one)

/-- Darts in the edge orbit of the supplied dart. -/
def edge (H : Hypermap α) (x : α) : Set α := orbitMap H.edgeMap x
/-- Darts in the node orbit of the supplied dart. -/
def node (H : Hypermap α) (x : α) : Set α := orbitMap H.nodeMap x
/-- Darts in the face orbit of the supplied dart. -/
def face (H : Hypermap α) (x : α) : Set α := orbitMap H.faceMap x

theorem edge_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) : H.edge x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.edgeMap_permutes hx

theorem node_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) : H.node x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.nodeMap_permutes hx

theorem face_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) : H.face x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.faceMap_permutes hx

theorem mem_edge_self (H : Hypermap α) (x : α) : x ∈ H.edge x := mem_orbitMap_self _ _
theorem mem_node_self (H : Hypermap α) (x : α) : x ∈ H.node x := mem_orbitMap_self _ _
theorem mem_face_self (H : Hypermap α) (x : α) : x ∈ H.face x := mem_orbitMap_self _ _

theorem edge_finite (H : Hypermap α) (x : α) : (H.edge x).Finite :=
  orbitMap_finite H.edgeMap_permutes x

theorem node_finite (H : Hypermap α) (x : α) : (H.node x).Finite :=
  orbitMap_finite H.nodeMap_permutes x

theorem face_finite (H : Hypermap α) (x : α) : (H.face x).Finite :=
  orbitMap_finite H.faceMap_permutes x

/-- A step along one of the hypermap permutations. -/
def goOneStep (H : Hypermap α) (x y : α) : Prop :=
  y = H.edgeMap x ∨ y = H.nodeMap x ∨ y = H.faceMap x

/-- A sequence of darts related by successive hypermap steps. -/
def isPath (H : Hypermap α) (p : ℕ → α) : ℕ → Prop
  | 0 => True
  | n + 1 => isPath H p n ∧ goOneStep H (p n) (p (n + 1))

theorem isPath_succ (H : Hypermap α) (p : ℕ → α) (n : ℕ) :
    H.isPath p (n + 1) ↔ H.isPath p n ∧ H.goOneStep (p n) (p (n + 1)) := Iff.rfl

theorem isPath_mono (H : Hypermap α) {p : ℕ → α} {n m : ℕ}
    (h : H.isPath p n) (hmn : m ≤ n) : H.isPath p m := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn; exact h
  | succ k ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with hle | rfl
    · exact ih h.1 hle
    · exact h

theorem goOneStep_of_isPath (H : Hypermap α) {p : ℕ → α} {n j : ℕ}
    (h : H.isPath p n) (hj : j + 1 ≤ n) : H.goOneStep (p j) (p (j + 1)) :=
  (H.isPath_mono h hj).2

/-- `hypermap.hl`:1292 `lemma_def_path`. -/
theorem isPath_iff (H : Hypermap α) (p : ℕ → α) (n : ℕ) :
    H.isPath p n ↔ ∀ i < n, H.goOneStep (p i) (p (i + 1)) := by
  refine ⟨fun h i hi => H.goOneStep_of_isPath h hi, fun h => ?_⟩
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- `hypermap.hl`:1329 `lemma_glue_paths`. -/
theorem isPath_gluePaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isPath p n) (hq : H.isPath q m) (h : p n = q 0) :
    H.isPath (gluePaths p q n) (n + m) := by
  rw [H.isPath_iff] at hp hq ⊢
  intro i hi
  by_cases hin : i < n
  · rw [gluePaths_apply_le hin.le, gluePaths_apply_le hin]; exact hp i hin
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    rw [gluePaths_apply_add h j, add_assoc, gluePaths_apply_add h (j + 1)]
    exact hq j (by omega)

/-- Relation of lying in the same combinatorial component. -/
def isInComponent (H : Hypermap α) (x y : α) : Prop :=
  ∃ p : ℕ → α, ∃ n : ℕ, p 0 = x ∧ p n = y ∧ H.isPath p n

/-- Darts reachable from the chosen dart by a hypermap path. -/
def combComponent (H : Hypermap α) (x : α) : Set α := {y | H.isInComponent x y}

theorem isInComponent_refl (H : Hypermap α) (x : α) : H.isInComponent x x :=
  ⟨fun _ => x, 0, rfl, rfl, trivial⟩

theorem mem_combComponent_self (H : Hypermap α) (x : α) : x ∈ H.combComponent x :=
  H.isInComponent_refl x

theorem isInComponent_trans (H : Hypermap α)
    (hxy : H.isInComponent x y) (hyz : H.isInComponent y z) : H.isInComponent x z := by
  obtain ⟨p, n, hp0, hpn, hp⟩ := hxy; obtain ⟨q, m, hq0, hqm, hq⟩ := hyz
  have hjoin : p n = q 0 := hpn.trans hq0.symm
  exact ⟨gluePaths p q n, n + m, (gluePaths_apply_le (Nat.zero_le n)).trans hp0,
    (gluePaths_apply_add hjoin m).trans hqm, H.isPath_gluePaths hp hq hjoin⟩

end Hypermap

section OrbitSets

variable {α : Type*}

/-- Orbits of a permutation that meet the chosen set. -/
def setOfOrbits (D : Finset α) (f : Equiv.Perm α) : Set (Set α) := {orbitMap f x | x ∈ D}

theorem setOfOrbits_finite (D : Finset α) (f : Equiv.Perm α) : (setOfOrbits D f).Finite :=
  D.finite_toSet.image (orbitMap f)

end OrbitSets

namespace Hypermap

variable {α : Type*} [DecidableEq α]

/-- Collection of the edge orbits of darts in the hypermap. -/
def edgeSet (H : Hypermap α) : Set (Set α) := setOfOrbits H.darts H.edgeMap
/-- Collection of the node orbits of darts in the hypermap. -/
def nodeSet (H : Hypermap α) : Set (Set α) := setOfOrbits H.darts H.nodeMap
/-- Collection of the face orbits of darts in the hypermap. -/
def faceSet (H : Hypermap α) : Set (Set α) := setOfOrbits H.darts H.faceMap

theorem edgeSet_finite (H : Hypermap α) : H.edgeSet.Finite := setOfOrbits_finite H.darts H.edgeMap
theorem nodeSet_finite (H : Hypermap α) : H.nodeSet.Finite := setOfOrbits_finite H.darts H.nodeMap
theorem faceSet_finite (H : Hypermap α) : H.faceSet.Finite := setOfOrbits_finite H.darts H.faceMap

/-- Number of distinct edge orbits. -/
noncomputable def numberOfEdges (H : Hypermap α) : ℕ := H.edgeSet.ncard
/-- Number of distinct node orbits. -/
noncomputable def numberOfNodes (H : Hypermap α) : ℕ := H.nodeSet.ncard
/-- Number of distinct face orbits. -/
noncomputable def numberOfFaces (H : Hypermap α) : ℕ := H.faceSet.ncard

/-- Combinatorial components meeting the specified dart set. -/
def setPartComponents (H : Hypermap α) (D : Finset α) : Set (Set α) :=
  {H.combComponent x | x ∈ D}

/-- Collection of the combinatorial components of the hypermap. -/
def setOfComponents (H : Hypermap α) : Set (Set α) := H.setPartComponents H.darts

theorem setPartComponents_finite (H : Hypermap α) (D : Finset α) :
    (H.setPartComponents D).Finite := D.finite_toSet.image H.combComponent

theorem setOfComponents_finite (H : Hypermap α) : H.setOfComponents.Finite :=
  H.setPartComponents_finite H.darts

/-- Number of combinatorial components of the hypermap. -/
noncomputable def numberOfComponents (H : Hypermap α) : ℕ := H.setOfComponents.ncard

/-- The edge permutation reverses a dart when applied a second time. -/
def Plain (H : Hypermap α) : Prop := H.edgeMap * H.edgeMap = 1

/-- Planarity in the combinatorial Euler-characteristic formulation. -/
def Planar (H : Hypermap α) : Prop :=
  H.numberOfNodes + H.numberOfEdges + H.numberOfFaces =
    H.darts.card + 2 * H.numberOfComponents

/-- Any face and any node share at most one dart. -/
def Simple (H : Hypermap α) : Prop := ∀ x ∈ H.darts, H.node x ∩ H.face x = {x}

/-- The dart is fixed by at least one of the hypermap permutations. -/
def DartDegenerate (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x = x ∨ H.nodeMap x = x ∨ H.faceMap x = x

/-- The chosen dart is moved by all three hypermap permutations. -/
def DartNondegenerate (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x ≠ x ∧ H.nodeMap x ≠ x ∧ H.faceMap x ≠ x

/-- No hypermap dart is fixed by the edge permutation. -/
def EdgeNondegenerate (H : Hypermap α) : Prop := ∀ x ∈ H.darts, H.edgeMap x ≠ x
/-- No hypermap dart is fixed by the node permutation. -/
def NodeNondegenerate (H : Hypermap α) : Prop := ∀ x ∈ H.darts, H.nodeMap x ≠ x

end Hypermap

/-! ## Orbit Iteration and Finite Order (`hypermap.hl`:308–881) -/

section PermIteration

variable {α : Type*} {f : Equiv.Perm α} {s : Finset α} {x y z : α}

theorem PermutesOn.pow (hf : PermutesOn f s) : ∀ n : ℕ, PermutesOn (f ^ n) s
  | 0 => fun _ _ => rfl
  | k + 1 => fun x hx => by rw [pow_succ', Equiv.Perm.mul_apply, hf.pow k x hx, hf x hx]

theorem pow_fix_pow (f : Equiv.Perm α) {m : ℕ} (h : (f ^ m) x = x) :
    ∀ q : ℕ, ((f ^ m) ^ q) x = x
  | 0 => rfl
  | q + 1 => by rw [pow_succ', Equiv.Perm.mul_apply, pow_fix_pow f h q, h]

theorem orbit_cyclic (f : Equiv.Perm α) {m : ℕ} (hm : m ≠ 0) (h : (f ^ m) x = x) :
    orbitMap f x = (fun k => (f ^ k) x) '' ↑(Finset.range m) := by
  ext y; refine ⟨fun ⟨n, hy⟩ => ?_, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
  refine ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hm)), ?_⟩
  rw [← hy]; conv_rhs => rw [← Nat.mod_add_div n m]
  rw [pow_add, Equiv.Perm.mul_apply, pow_mul, pow_fix_pow f h]

theorem card_orbit_le (f : Equiv.Perm α) {n : ℕ} (hn : n ≠ 0) (h : (f ^ n) x = x) :
    (orbitMap f x).ncard ≤ n := by
  rw [orbit_cyclic f hn h]
  exact (Set.ncard_image_le (Finset.range n).finite_toSet).trans
    (by rw [Set.ncard_coe_finset, Finset.card_range])

theorem PermutesOn.exists_pow_eq_one (hf : PermutesOn f s) : ∃ n : ℕ, n ≠ 0 ∧ f ^ n = 1 := by
  classical
  let fs : Equiv.Perm s := Equiv.subtypeEquiv f fun a =>
    ⟨hf.apply_mem, fun h => by_contra fun ha => ha (hf a ha ▸ h)⟩
  have hpow : ∀ k : ℕ, ∀ a : ↥s, ((fs ^ k) a : α) = (f ^ k) a := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro a; simp only [pow_succ', Equiv.Perm.mul_apply, ← ih a]; rfl
  refine ⟨Fintype.card (Equiv.Perm ↥s), Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨1⟩), ?_⟩
  ext x; rw [Equiv.Perm.one_apply]
  by_cases hx : x ∈ s
  · have := hpow (Fintype.card (Equiv.Perm ↥s)) ⟨x, hx⟩
    rw [pow_card_eq_one] at this; exact this.symm
  · exact hf.pow _ x hx

theorem PermutesOn.exists_pow_eq_inv (hf : PermutesOn f s) : ∃ j : ℕ, f⁻¹ = f ^ j := by
  obtain ⟨n, hn, hfn⟩ := hf.exists_pow_eq_one
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨k, (eq_inv_of_mul_eq_one_right (by rw [← pow_succ']; exact hfn)).symm⟩

theorem PermutesOn.exists_pow_apply_eq (hf : PermutesOn f s) (h : y = f x) :
    ∃ k : ℕ, x = (f ^ k) y := by
  obtain ⟨j, hj⟩ := hf.exists_pow_eq_inv
  exact ⟨j, by rw [← hj, h, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩

theorem PermutesOn.exists_pow_apply_eq_of_pow {n : ℕ} (hf : PermutesOn f s) (h : (f ^ n) x = y) :
    ∃ j : ℕ, x = (f ^ j) y := by
  obtain ⟨j, hj⟩ := (hf.pow n).exists_pow_apply_eq h.symm
  exact ⟨n * j, by rwa [pow_mul]⟩

theorem pow_apply_iff_inv_pow_apply (f : Equiv.Perm α) (n : ℕ) (x y : α) :
    y = (f ^ n) x ↔ x = (f⁻¹ ^ n) y := by
  rw [inv_pow]
  exact ⟨fun h => by rw [h, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply],
    fun h => by rw [h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]⟩

theorem orbitMap_sym (hf : PermutesOn f s) (h : x ∈ orbitMap f y) : y ∈ orbitMap f x := by
  obtain ⟨n, hn⟩ := h; obtain ⟨j, hj⟩ := hf.exists_pow_apply_eq_of_pow hn; exact ⟨j, hj.symm⟩

theorem orbitMap_trans (h₁ : x ∈ orbitMap f y) (h₂ : y ∈ orbitMap f z) : x ∈ orbitMap f z := by
  obtain ⟨n, rfl⟩ := h₁; obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, by rw [pow_add, Equiv.Perm.mul_apply, hm]⟩

theorem orbitMap_eq_of_mem (hf : PermutesOn f s) (h : x ∈ orbitMap f y) :
    orbitMap f x = orbitMap f y :=
  Set.ext fun _ => ⟨fun ht => orbitMap_trans ht h, fun ht => orbitMap_trans ht (orbitMap_sym hf h)⟩

theorem orbitMap_disjoint_or_eq (hf : PermutesOn f s) (x y : α) :
    orbitMap f x ∩ orbitMap f y = ∅ ∨ orbitMap f x = orbitMap f y := by
  by_cases h : (orbitMap f x ∩ orbitMap f y).Nonempty
  · obtain ⟨_, htx, hty⟩ := h
    exact Or.inr ((orbitMap_eq_of_mem hf htx).symm.trans (orbitMap_eq_of_mem hf hty))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

theorem perm_mul_eq_one_rotate {a b c : Equiv.Perm α} (h : a * b * c = 1) : b * c * a = 1 := by
  have hbc : b * c = a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
  rw [hbc, inv_mul_cancel]

end PermIteration

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

theorem nodeMap_inverse_representation (H : Hypermap α) (x y : α) :
    y = H.nodeMap x ↔ x = H.nodeMap.symm y :=
  ⟨fun h => h ▸ (Equiv.symm_apply_apply _ _).symm, fun h => h ▸ (Equiv.apply_symm_apply _ _).symm⟩

theorem dart_invariant_power_node (H : Hypermap α) (hx : x ∈ H.darts) (n : ℕ) :
    (H.nodeMap ^ n) x ∈ H.darts := H.nodeMap_permutes.pow_apply_mem n hx

theorem dart_invariant_power_face (H : Hypermap α) (hx : x ∈ H.darts) (n : ℕ) :
    (H.faceMap ^ n) x ∈ H.darts := H.faceMap_permutes.pow_apply_mem n hx

theorem hypermap_cyclic (H : Hypermap α) :
    H.nodeMap * H.faceMap * H.edgeMap = 1 ∧ H.faceMap * H.edgeMap * H.nodeMap = 1 :=
  ⟨perm_mul_eq_one_rotate H.comp_eq_one,
   perm_mul_eq_one_rotate (perm_mul_eq_one_rotate H.comp_eq_one)⟩

theorem inverse_hypermap_maps (H : Hypermap α) :
    H.edgeMap⁻¹ = H.nodeMap * H.faceMap ∧ H.nodeMap⁻¹ = H.faceMap * H.edgeMap ∧
      H.faceMap⁻¹ = H.edgeMap * H.nodeMap :=
  ⟨H.nodeMap_mul_faceMap.symm,
   (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact H.hypermap_cyclic.1)).symm,
   by rw [H.faceMap_eq_inv, inv_inv]⟩

theorem inverse2_hypermap_maps (H : Hypermap α) :
    H.edgeMap = H.faceMap⁻¹ * H.nodeMap⁻¹ ∧ H.nodeMap = H.edgeMap⁻¹ * H.faceMap⁻¹ ∧
      H.faceMap = H.nodeMap⁻¹ * H.edgeMap⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := H.inverse_hypermap_maps
  exact ⟨by rw [← mul_inv_rev, ← h1, inv_inv], by rw [← mul_inv_rev, ← h2, inv_inv],
    by rw [← mul_inv_rev, ← h3, inv_inv]⟩

/-- Sequence obtained by iterating the edge permutation from a dart. -/
def edgePath (H : Hypermap α) (x : α) (i : ℕ) : α := (H.edgeMap ^ i) x
/-- Sequence obtained by iterating the node permutation from a dart. -/
def nodePath (H : Hypermap α) (x : α) (i : ℕ) : α := (H.nodeMap ^ i) x
/-- Sequence obtained by iterating the face permutation from a dart. -/
def facePath (H : Hypermap α) (x : α) (i : ℕ) : α := (H.faceMap ^ i) x

theorem edgePath_zero (H : Hypermap α) (x : α) : H.edgePath x 0 = x := rfl
theorem nodePath_zero (H : Hypermap α) (x : α) : H.nodePath x 0 = x := rfl
theorem facePath_zero (H : Hypermap α) (x : α) : H.facePath x 0 = x := rfl

theorem isPath_edgePath (H : Hypermap α) (x : α) (k : ℕ) : H.isPath (H.edgePath x) k :=
  (H.isPath_iff _ _).mpr fun i _ =>
    Or.inl (by rw [edgePath, edgePath, pow_succ', Equiv.Perm.mul_apply])

theorem isPath_nodePath (H : Hypermap α) (x : α) (k : ℕ) : H.isPath (H.nodePath x) k :=
  (H.isPath_iff _ _).mpr fun i _ =>
    Or.inr (Or.inl (by rw [nodePath, nodePath, pow_succ', Equiv.Perm.mul_apply]))

theorem isPath_facePath (H : Hypermap α) (x : α) (k : ℕ) : H.isPath (H.facePath x) k :=
  (H.isPath_iff _ _).mpr fun i _ =>
    Or.inr (Or.inr (by rw [facePath, facePath, pow_succ', Equiv.Perm.mul_apply]))

theorem path_mem_darts (H : Hypermap α) (hx : x ∈ H.darts) {p : ℕ → α} {n : ℕ}
    (hp0 : p 0 = x) (hp : H.isPath p n) : p n ∈ H.darts := by
  induction n with
  | zero => exact hp0.symm ▸ hx
  | succ k ih =>
    rcases hp.2 with h | h | h
    · exact h ▸ H.edgeMap_apply_mem (ih hp.1)
    · exact h ▸ H.nodeMap_apply_mem (ih hp.1)
    · exact h ▸ H.faceMap_apply_mem (ih hp.1)

theorem combComponent_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) :
    H.combComponent x ⊆ ↑H.darts := fun _ ⟨_, _, hp0, hpn, hp⟩ => hpn ▸ H.path_mem_darts hx hp0 hp

theorem concatenate_two_paths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isPath p n) (hq : H.isPath q m) (h : p n = q 0) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m) = q m ∧ H.isPath g (n + m) ∧
      (∀ i ≤ n, g i = p i) ∧ (∀ i ≤ m, g (n + i) = q i) :=
  ⟨gluePaths p q n, gluePaths_apply_le (Nat.zero_le n), gluePaths_apply_add h m,
   H.isPath_gluePaths hp hq h, fun _ hi => gluePaths_apply_le hi,
   fun i _ => gluePaths_apply_add h i⟩

theorem concatenate_paths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isPath p n) (hq : H.isPath q m) (h : p n = q 0) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m) = q m ∧ H.isPath g (n + m) :=
  let ⟨g, h0, hm, hg, _, _⟩ := H.concatenate_two_paths hp hq h; ⟨g, h0, hm, hg⟩

theorem reverse_path (H : Hypermap α) {p : ℕ → α} {n : ℕ} (hp : H.isPath p n) :
    ∃ q : ℕ → α, ∃ m : ℕ, q 0 = p n ∧ q m = p 0 ∧ H.isPath q m := by
  induction n with
  | zero => exact ⟨p, 0, rfl, rfl, hp⟩
  | succ k ih =>
    obtain ⟨q, m, hq0, hqm, hq⟩ := ih hp.1
    rcases hp.2 with hstep | hstep | hstep
    · obtain ⟨j, hj⟩ := H.edgeMap_permutes.exists_pow_apply_eq hstep
      obtain ⟨g, hg0, hgm, hg⟩ :=
        H.concatenate_paths (H.isPath_edgePath (p (k + 1)) j) hq (hj.symm.trans hq0.symm)
      exact ⟨g, j + m, hg0.trans (H.edgePath_zero _), hgm.trans hqm, hg⟩
    · obtain ⟨j, hj⟩ := H.nodeMap_permutes.exists_pow_apply_eq hstep
      obtain ⟨g, hg0, hgm, hg⟩ :=
        H.concatenate_paths (H.isPath_nodePath (p (k + 1)) j) hq (hj.symm.trans hq0.symm)
      exact ⟨g, j + m, hg0.trans (H.nodePath_zero _), hgm.trans hqm, hg⟩
    · obtain ⟨j, hj⟩ := H.faceMap_permutes.exists_pow_apply_eq hstep
      obtain ⟨g, hg0, hgm, hg⟩ :=
        H.concatenate_paths (H.isPath_facePath (p (k + 1)) j) hq (hj.symm.trans hq0.symm)
      exact ⟨g, j + m, hg0.trans (H.facePath_zero _), hgm.trans hqm, hg⟩

theorem isInComponent_symm (H : Hypermap α) (h : H.isInComponent x y) :
    H.isInComponent y x := by
  obtain ⟨p, n, hp0, hpn, hp⟩ := h
  obtain ⟨q, m, hq0, hqm, hq⟩ := H.reverse_path hp
  exact ⟨q, m, hq0.trans hpn, hqm.trans hp0, hq⟩

theorem combComponent_symmetry (H : Hypermap α) (h : y ∈ H.combComponent x) :
    x ∈ H.combComponent y := H.isInComponent_symm h

theorem partition_components (H : Hypermap α) (x y : α) :
    H.combComponent x = H.combComponent y ∨ H.combComponent x ∩ H.combComponent y = ∅ := by
  by_cases h : (H.combComponent x ∩ H.combComponent y).Nonempty
  · obtain ⟨_, htx, hty⟩ := h
    exact Or.inl <| Set.ext fun _ =>
      ⟨fun hu => H.isInComponent_trans (H.isInComponent_trans hty (H.isInComponent_symm htx)) hu,
       fun hu => H.isInComponent_trans (H.isInComponent_trans htx (H.isInComponent_symm hty)) hu⟩
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp h)

end Hypermap

/-! ## Orbit Counting (`hypermap.hl`:1051–1201) -/

section OrbitCounting

variable {α : Type*} {f : Equiv.Perm α} {s : Finset α} {x : α}

theorem sUnion_setOfOrbits (hf : PermutesOn f s) : (↑s : Set α) = ⋃₀ setOfOrbits s f :=
  Set.ext fun x => ⟨fun hx => ⟨orbitMap f x, ⟨x, hx, rfl⟩, mem_orbitMap_self f x⟩,
    fun ⟨_, ⟨_, hy, rfl⟩, hxt⟩ => orbitMap_subset_of_permutesOn hf hy hxt⟩

end OrbitCounting

namespace Hypermap

variable {α : Type*} [DecidableEq α]

/-- Any two darts lie in the same combinatorial component. -/
def Connected (H : Hypermap α) : Prop := H.numberOfComponents = 1

end Hypermap
end Kepler.Text
end

/-! ### Section: `Walkup` -/
section
/-!
# Contour Paths, Walkup Operations, and Injective Orbits

Contour-path and walkup foundations ported from Flyspeck `hypermap/hypermap.hl`:
* Contour paths (`oneStepContour`, `isContour`, `isInjContour`, `nodeContour`, `faceContour`).
* Isolated and degenerate darts, cyclic `shift`, and single/double `edgeWalkup`,
  `nodeWalkup`, and `faceWalkup` constructions.
* Fine structure of injective permutation orbits (`InjOrbit`).
-/

namespace Kepler.Text

/-! ## Contour Paths (`hypermap.hl`:1453–1628) -/

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/--
`hypermap.hl`: 1455 `one_step_contour`: one step along `faceMap` or one step along `nodeMap.symm`.
-/
def oneStepContour (H : Hypermap α) (x y : α) : Prop :=
  y = H.faceMap x ∨ y = H.nodeMap.symm x

/-- `hypermap.hl`:1457 `is_contour`. -/
def isContour (H : Hypermap α) (p : ℕ → α) : ℕ → Prop
  | 0 => True
  | n + 1 => isContour H p n ∧ oneStepContour H (p n) (p (n + 1))

theorem isContour_succ (H : Hypermap α) (p : ℕ → α) (n : ℕ) :
    H.isContour p (n + 1) ↔ H.isContour p n ∧ H.oneStepContour (p n) (p (n + 1)) := Iff.rfl

/-- `hypermap.hl`:1460 `lemma_subcontour`. -/
theorem isContour_mono (H : Hypermap α) {p : ℕ → α} {n m : ℕ}
    (h : H.isContour p n) (hmn : m ≤ n) : H.isContour p m := by
  induction n generalizing m with
  | zero => cases hmn; exact h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact h
    · exact ih h.1 (Nat.le_of_lt_succ hlt)

/--
Long contour's `j` step is legal (`j + 1 ≤ n`).
-/
theorem oneStepContour_of_isContour (H : Hypermap α) {p : ℕ → α} {n j : ℕ}
    (h : H.isContour p n) (hj : j + 1 ≤ n) : H.oneStepContour (p j) (p (j + 1)) :=
  (H.isContour_mono h hj).2

/-- `hypermap.hl`:1468 `lemma_def_contour`. -/
theorem isContour_iff (H : Hypermap α) (p : ℕ → α) (n : ℕ) :
    H.isContour p n ↔ ∀ i < n, H.oneStepContour (p i) (p (i + 1)) := by
  refine ⟨fun h i hi => H.oneStepContour_of_isContour h hi, fun h => ?_⟩
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)⟩

/-- `hypermap.hl`:1473 `lemma_glue_contours`. -/
theorem isContour_gluePaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isContour p n) (hq : H.isContour q m) (h : p n = q 0) :
    H.isContour (gluePaths p q n) (n + m) := by
  rw [H.isContour_iff] at hp hq ⊢
  intro i hi
  by_cases hin : i < n
  · rw [gluePaths_apply_le hin.le, gluePaths_apply_le (by omega)]
    exact hp i hin
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = n + j := ⟨i - n, by omega⟩
    rw [gluePaths_apply_add h j, add_assoc, gluePaths_apply_add h (j + 1)]
    exact hq j (by omega)

/-- `hypermap.hl`:1508 `node_contour`. -/
def nodeContour (H : Hypermap α) (x : α) (i : ℕ) : α := (H.nodeMap.symm ^ i) x

/--
`hypermap.hl`: 1512 `face_contour` (i.e. `face_path`).
-/
def faceContour (H : Hypermap α) (x : α) (i : ℕ) : α := (H.faceMap ^ i) x

theorem nodeContour_zero (H : Hypermap α) (x : α) : H.nodeContour x 0 = x := rfl

/-- `hypermap.hl`:1514 `lemma_node_contour`. -/
theorem isContour_nodeContour (H : Hypermap α) (x : α) (k : ℕ) :
    H.isContour (H.nodeContour x) k := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih, Or.inr (by simp [nodeContour, pow_succ', Equiv.Perm.mul_apply])⟩

/-- `hypermap.hl`:1597 `is_inj_contour`. -/
def isInjContour (H : Hypermap α) (p : ℕ → α) : ℕ → Prop
  | 0 => True
  | n + 1 => isInjContour H p n ∧ oneStepContour H (p n) (p (n + 1)) ∧
      (∀ i ≤ n, p i ≠ p (n + 1))

/-- `hypermap.hl`:1601 `lemma_sub_inj_contour`. -/
theorem isInjContour_mono (H : Hypermap α) {p : ℕ → α} {n m : ℕ}
    (h : H.isInjContour p n) (hmn : m ≤ n) : H.isInjContour p m := by
  induction n generalizing m with
  | zero => cases hmn; exact h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact h
    · exact ih h.1 (Nat.le_of_lt_succ hlt)

theorem isContour_of_isInjContour (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (h : H.isInjContour p n) : H.isContour p n := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih h.1, h.2.1⟩

/-- `hypermap.hl`:1608 `lemma_def_inj_contour`. -/
theorem isInjContour_iff (H : Hypermap α) (p : ℕ → α) (n : ℕ) :
    H.isInjContour p n ↔
      H.isContour p n ∧ (∀ i j : ℕ, i ≤ n → j < i → p j ≠ p i) := by
  constructor
  · intro h
    induction n with
    | zero => exact ⟨trivial, fun _ _ hi hj => by omega⟩
    | succ k ih =>
      obtain ⟨hcont, hinj⟩ := ih h.1
      refine ⟨⟨hcont, h.2.1⟩, fun i j hi hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact h.2.2 j (by omega)
      · exact hinj i j (Nat.le_of_lt_succ hlt) hj
  · rintro ⟨hcont, hinj⟩
    induction n with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih (H.isContour_mono hcont k.le_succ) fun i j hi hj =>
        hinj i j (hi.trans k.le_succ) hj,
        hcont.2, fun i hi => hinj (k + 1) i le_rfl (by omega)⟩

end Hypermap

/-! ## Walkup Fundamentals (`hypermap.hl`:1632–1978) -/

/-- `hypermap.hl`:1854 `fixed_point_lemma`. -/
theorem Perm_apply_eq_self_iff_symm {α : Type*} (f : Equiv.Perm α) (x : α) :
    f x = x ↔ f.symm x = x :=
  eq_comm.trans f.symm_apply_eq.symm

/-- `hypermap.hl`:1864 `non_fixed_point_lemma`. -/
theorem Perm_apply_ne_self_iff_symm {α : Type*} (f : Equiv.Perm α) (x : α) :
    f x ≠ x ↔ f.symm x ≠ x := not_congr (Perm_apply_eq_self_iff_symm f x)

/-- `hypermap.hl`:1748 `PERMUTES_COMPOSITION`. -/
theorem PermutesOn.mul {α : Type*} {f g : Equiv.Perm α} {s : Finset α}
    (hf : PermutesOn f s) (hg : PermutesOn g s) : PermutesOn (f * g) s := fun x hx => by
  rw [Equiv.Perm.mul_apply, hg x hx, hf x hx]

/-- `hypermap.hl`:1733 `walkup_permutes`. -/
theorem PermutesOn.swap_mul_erase {α : Type*} [DecidableEq α] {f : Equiv.Perm α} {s : Finset α}
    (hf : PermutesOn f s) (x : α) :
    PermutesOn (Equiv.swap x (f x) * f) (s.erase x) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  · have hys : y ∉ s := fun h => hy (Finset.mem_erase.mpr ⟨hyx, h⟩)
    rw [Equiv.Perm.mul_apply, hf y hys,
      Equiv.swap_apply_of_ne_of_ne hyx fun h => hyx (f.injective ((hf y hys).trans h))]

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/-- `hypermap.hl`:1632 `isolated_dart`. -/
def IsolatedDart (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x = x ∧ H.nodeMap x = x ∧ H.faceMap x = x

/-- `hypermap.hl`:1634 `is_edge_degenerate`. -/
def IsEdgeDegenerate (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x = x ∧ H.nodeMap x ≠ x ∧ H.faceMap x ≠ x

/-- `hypermap.hl`:1637 `is_node_degenerate`. -/
def IsNodeDegenerate (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x ≠ x ∧ H.nodeMap x = x ∧ H.faceMap x ≠ x

/-- `hypermap.hl`:1640 `is_face_degenerate`. -/
def IsFaceDegenerate (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x ≠ x ∧ H.nodeMap x ≠ x ∧ H.faceMap x = x

/-- `hypermap.hl`:1644 `degenerate_lemma`. -/
theorem dartDegenerate_iff (H : Hypermap α) (x : α) :
    H.DartDegenerate x ↔ H.IsolatedDart x ∨ H.IsEdgeDegenerate x ∨
      H.IsNodeDegenerate x ∨ H.IsFaceDegenerate x := by
  have fix_of_two {a b c : Equiv.Perm α} (hinv : a⁻¹ = b * c)
      (hb : b x = x) (hc : c x = x) : a x = x :=
    (Perm_apply_eq_self_iff_symm a⁻¹ x).mp (by rw [hinv, Equiv.Perm.mul_apply, hc, hb])
  have fixF : H.edgeMap x = x → H.nodeMap x = x → H.faceMap x = x :=
    fix_of_two H.inverse_hypermap_maps.2.2
  have fixN : H.edgeMap x = x → H.faceMap x = x → H.nodeMap x = x :=
    fun he hf => fix_of_two H.inverse_hypermap_maps.2.1 hf he
  have fixE : H.nodeMap x = x → H.faceMap x = x → H.edgeMap x = x :=
    fix_of_two H.inverse_hypermap_maps.1
  unfold DartDegenerate IsolatedDart IsEdgeDegenerate IsNodeDegenerate IsFaceDegenerate
  by_cases he : H.edgeMap x = x <;> by_cases hn : H.nodeMap x = x <;>
    by_cases hf : H.faceMap x = x <;> simp_all

/-- `hypermap.hl`:1670 `lemma_category_darts`. -/
theorem dartNondegenerate_or_dartDegenerate (H : Hypermap α) (x : α) :
    H.DartNondegenerate x ∨ H.DartDegenerate x := by
  by_cases he : H.edgeMap x = x
  · exact Or.inr (Or.inl he)
  · by_cases hn : H.nodeMap x = x
    · exact Or.inr (Or.inr (Or.inl hn))
    · by_cases hf : H.faceMap x = x
      · exact Or.inr (Or.inr (Or.inr hf))
      · exact Or.inl ⟨he, hn, hf⟩

/--
`hypermap.hl`: 1706 `shift`: Rotating three map roles (`hypermap_cyclic` guarantees remain
hypermap).
-/
def shift (H : Hypermap α) : Hypermap α where
  darts := H.darts
  edgeMap := H.nodeMap
  nodeMap := H.faceMap
  faceMap := H.edgeMap
  edgeMap_permutes := H.nodeMap_permutes
  nodeMap_permutes := H.faceMap_permutes
  faceMap_permutes := H.edgeMap_permutes
  comp_eq_one := H.hypermap_cyclic.1

/--
`hypermap.hl`: 1721 `edge_walkup`: delete dart `x` and connect it to a "short road" hypermap.
-/
def edgeWalkup (H : Hypermap α) (x : α) : Hypermap α where
  darts := H.darts.erase x
  edgeMap := (Equiv.swap x (H.faceMap x) * H.faceMap)⁻¹ *
    (Equiv.swap x (H.nodeMap x) * H.nodeMap)⁻¹
  nodeMap := Equiv.swap x (H.nodeMap x) * H.nodeMap
  faceMap := Equiv.swap x (H.faceMap x) * H.faceMap
  edgeMap_permutes :=
    (H.faceMap_permutes.swap_mul_erase x).symm.mul (H.nodeMap_permutes.swap_mul_erase x).symm
  nodeMap_permutes := H.nodeMap_permutes.swap_mul_erase x
  faceMap_permutes := H.faceMap_permutes.swap_mul_erase x
  comp_eq_one := by
    rw [mul_assoc _ _ (Equiv.swap x (H.nodeMap x) * H.nodeMap), inv_mul_cancel, mul_one,
      inv_mul_cancel]

/-- `hypermap.hl`:1723 `node_walkup`. -/
def nodeWalkup (H : Hypermap α) (x : α) : Hypermap α := (H.shift.edgeWalkup x).shift.shift

/-- `hypermap.hl`:1725 `face_walkup`. -/
def faceWalkup (H : Hypermap α) (x : α) : Hypermap α := (H.shift.shift.edgeWalkup x).shift

private theorem perm_swap_mul_spec (f : Equiv.Perm α) (x y : α) :
    (Equiv.swap x (f x) * f) x = x ∧
    (Equiv.swap x (f x) * f) (f.symm x) = f x ∧
    (y ≠ x ∧ y ≠ f.symm x → (Equiv.swap x (f x) * f) y = f y) := by
  refine ⟨by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right],
    by rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left],
    fun ⟨hyx, hys⟩ => ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
    (fun h => hys ((Equiv.symm_apply_eq f).mpr h.symm).symm)
    (fun h => hyx (f.injective h))]

/-- `hypermap.hl`:1781 `node_map_walkup`. -/
theorem nodeMap_walkup (H : Hypermap α) (x y : α) :
    (H.edgeWalkup x).nodeMap x = x ∧
    (H.edgeWalkup x).nodeMap (H.nodeMap.symm x) = H.nodeMap x ∧
    (y ≠ x ∧ y ≠ H.nodeMap.symm x → (H.edgeWalkup x).nodeMap y = H.nodeMap y) :=
  perm_swap_mul_spec H.nodeMap x y

/-- `hypermap.hl`:1798 `face_map_walkup`. -/
theorem faceMap_walkup (H : Hypermap α) (x y : α) :
    (H.edgeWalkup x).faceMap x = x ∧
    (H.edgeWalkup x).faceMap (H.faceMap.symm x) = H.faceMap x ∧
    (y ≠ x ∧ y ≠ H.faceMap.symm x → (H.edgeWalkup x).faceMap y = H.faceMap y) :=
  perm_swap_mul_spec H.faceMap x y

/--
The `edgeMap * nodeMap * faceMap` function is constant at any point (`comp_eq_one` application
form).
-/
theorem enf_apply (H : Hypermap α) (x : α) : H.edgeMap (H.nodeMap (H.faceMap x)) = x := by
  simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm α => p x) H.comp_eq_one

/--
`hypermap_cyclic` for the first rotation application.
-/
theorem nfe_apply (H : Hypermap α) (x : α) : H.nodeMap (H.faceMap (H.edgeMap x)) = x := by
  simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm α => p x) H.hypermap_cyclic.1

omit [DecidableEq α] in
private theorem perm_fixed_iff_of_cycle {a b c : Equiv.Perm α}
    (hcyc : ∀ z, a (b (c z)) = z) (x : α) : a x = x ↔ c x = b.symm x := by
  constructor
  · intro h
    have h1 : b (c x) = x := a.injective (by rw [hcyc, h])
    exact (Equiv.symm_apply_eq b).mpr h1.symm |>.symm
  · intro h
    have h1 := hcyc x
    rwa [h, Equiv.apply_symm_apply] at h1

/-- `hypermap.hl`:1815 `lemma_edge_degenerate`. -/
theorem edgeMap_fixed_iff (H : Hypermap α) (x : α) :
    H.edgeMap x = x ↔ H.faceMap x = H.nodeMap.symm x :=
  perm_fixed_iff_of_cycle H.enf_apply x

/--
`hypermap.hl`: 1872 `aux_permutes_conversion` (`Equiv.Perm` version does not require permutes).
-/
theorem Perm_inv_apply_inv_apply_iff {α : Type*} (f g : Equiv.Perm α) (x y : α) :
    f⁻¹ (g⁻¹ x) = y ↔ g (f y) = x := by
  change f.symm (g.symm x) = y ↔ g (f y) = x
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, eq_comm]

/-- `hypermap.hl`:1880 `edge_map_walkup`. -/
theorem edgeMap_walkup (H : Hypermap α) (x y : α) :
    (H.edgeWalkup x).edgeMap x = x ∧
    (H.nodeMap x ≠ x ∧ H.edgeMap x ≠ x →
      (H.edgeWalkup x).edgeMap (H.nodeMap x) = H.edgeMap x) ∧
    (H.faceMap⁻¹ x ≠ x ∧ H.edgeMap⁻¹ x ≠ x →
      (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x) = H.faceMap⁻¹ x) ∧
    (y ≠ x ∧ y ≠ H.edgeMap⁻¹ x ∧ y ≠ H.nodeMap x →
      (H.edgeWalkup x).edgeMap y = H.edgeMap y) := by
  set n' := Equiv.swap x (H.nodeMap x) * H.nodeMap
  set f' := Equiv.swap x (H.faceMap x) * H.faceMap
  have key : ∀ z w : α, (H.edgeWalkup x).edgeMap z = w ↔ n' (f' w) = z := fun z w => by
    change (f'⁻¹ * n'⁻¹) z = w ↔ n' (f' w) = z
    rw [Equiv.Perm.mul_apply, Perm_inv_apply_inv_apply_iff]
  have hNx : n' x = x := (H.nodeMap_walkup x y).1
  have hFx : f' x = x := (H.faceMap_walkup x y).1
  have hNsy : n' (H.nodeMap.symm x) = H.nodeMap x := (H.nodeMap_walkup x y).2.1
  have hFsy : f' (H.faceMap.symm x) = H.faceMap x := (H.faceMap_walkup x y).2.1
  have hN : ∀ z, z ≠ x → z ≠ H.nodeMap.symm x → n' z = H.nodeMap z :=
    fun z h1 h2 => (H.nodeMap_walkup x z).2.2 ⟨h1, h2⟩
  have hF : ∀ z, z ≠ x → z ≠ H.faceMap.symm x → f' z = H.faceMap z :=
    fun z h1 h2 => (H.faceMap_walkup x z).2.2 ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, hFx, hNx]
  · intro ⟨hn, he⟩
    have hfe : H.faceMap (H.edgeMap x) = H.nodeMap.symm x :=
      ((Equiv.symm_apply_eq H.nodeMap).mpr (H.nfe_apply x).symm).symm
    have hey : H.edgeMap x ≠ H.faceMap.symm x := fun hcon => hn (by
      calc H.nodeMap x = H.nodeMap (H.faceMap (H.edgeMap x)) := by rw [hcon, Equiv.apply_symm_apply]
        _ = x := H.nfe_apply x)
    rw [key, hF (H.edgeMap x) he hey, hfe, hNsy]
  · intro ⟨hf, he⟩
    have hfx : H.faceMap x ≠ x := fun hcon => hf ((Perm_apply_eq_self_iff_symm _ _).mp hcon)
    have hfx2 : H.faceMap x ≠ H.nodeMap.symm x := fun hcon => he (by
      have h1 : H.edgeMap x = x := by
        have h2 := H.enf_apply x; rwa [hcon, Equiv.apply_symm_apply] at h2
      exact (Perm_apply_eq_self_iff_symm _ _).mp h1)
    have hFsy' : f' (H.faceMap⁻¹ x) = H.faceMap x := hFsy
    rw [key, hFsy', hN (H.faceMap x) hfx hfx2, H.inverse_hypermap_maps.1, Equiv.Perm.mul_apply]
  · intro ⟨hy1, hy2, hy3⟩
    have hey1 : H.edgeMap y ≠ x :=
      fun hcon => hy2 ((Equiv.symm_apply_eq H.edgeMap).mpr hcon.symm).symm
    have hey2 : H.edgeMap y ≠ H.faceMap.symm x := fun hcon => hy3 (by
      calc y = H.nodeMap (H.faceMap (H.edgeMap y)) := (H.nfe_apply y).symm
        _ = H.nodeMap x := by rw [hcon, Equiv.apply_symm_apply])
    have hfey1 : H.faceMap (H.edgeMap y) ≠ x := fun hcon => hy3 (by rw [← H.nfe_apply y, hcon])
    have hfey2 : H.faceMap (H.edgeMap y) ≠ H.nodeMap.symm x := fun hcon => hy1 (by
      have h1 := H.nfe_apply y
      rw [hcon, Equiv.apply_symm_apply] at h1
      exact h1.symm)
    rw [key, hF (H.edgeMap y) hey1 hey2, hN (H.faceMap (H.edgeMap y)) hfey1 hfey2]
    exact H.nfe_apply y

end Hypermap

/-! ## Fine Structure of Injective Orbits (`hypermap.hl`:1982–2097) -/

section InjOrbit

variable {α : Type*} {p : Equiv.Perm α} {s : Finset α} {x y : α}

/--
`hypermap.hl`: 1984 `inj_orbit` (without `is_inj_list`, directly in the definition).
-/
def injOrbit (p : Equiv.Perm α) (x : α) : ℕ → Prop
  | 0 => True
  | n + 1 => injOrbit p x n ∧ (∀ j ≤ n, (p ^ (n + 1)) x ≠ (p ^ j) x)

/-- `hypermap.hl`:1995 `lemma_def_inj_orbit`. -/
theorem injOrbit_iff (p : Equiv.Perm α) (x : α) (n : ℕ) :
    injOrbit p x n ↔ ∀ i j : ℕ, i ≤ n → j < i → (p ^ i) x ≠ (p ^ j) x := by
  constructor
  · intro h
    induction n with
    | zero => intro _ _ hi hj; omega
    | succ k ih =>
      intro i j hi hj
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact h.2 j (by omega)
      · exact ih h.1 i j (Nat.le_of_lt_succ hlt) hj
  · intro h
    induction n with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih fun i j hi hj => h i j (hi.trans k.le_succ) hj,
        fun j hj => h (k + 1) j le_rfl (by omega)⟩

/-- `hypermap.hl`:2000 `lemma_inj_orbit`. -/
theorem injOrbit_iff_pairwise (p : Equiv.Perm α) (x : α) (n : ℕ) :
    injOrbit p x n ↔ ∀ i j : ℕ, i ≤ n → j ≤ n → (p ^ i) x = (p ^ j) x → i = j := by
  rw [injOrbit_iff]
  refine ⟨fun h i j hi hj heq => ?_, fun h i j hi hj hcon => ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq.symm (h j i hj hlt)
    · rfl
    · exact absurd heq (h i j hi hgt)
  · have := h i j hi (hj.le.trans hi) hcon; omega

/-- `hypermap.hl`:820 `elim_power_function`. -/
theorem Perm.pow_apply_eq_pow_apply_cancel (p : Equiv.Perm α) {m k : ℕ} {x : α}
    (h : (p ^ (m + k)) x = (p ^ m) x) : (p ^ k) x = x := by
  rw [pow_add, Equiv.Perm.mul_apply] at h
  exact (p ^ m).injective h

/-- `hypermap.hl`:2003 `inj_orbit_step`. -/
theorem PermutesOn.injOrbit_step {n : ℕ} (_hp : PermutesOn p s) (h : injOrbit p x n)
    (hne : (p ^ (n + 1)) x ≠ x) : injOrbit p x (n + 1) := by
  refine ⟨h, fun j hj hcon => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; exact hne (by simpa using hcon)
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = d + 1 := ⟨j - 1, by omega⟩
    have hfix : (p ^ (n - d)) x = x :=
      Perm.pow_apply_eq_pow_apply_cancel p (m := d + 1) (k := n - d)
        (by rw [show d + 1 + (n - d) = n + 1 by omega]; exact hcon)
    exact ((injOrbit_iff p x n).mp h) (n - d) 0 (by omega) (by omega) hfix

/-- `hypermap.hl`:2022 `lemma_subset_orbit`. -/
theorem image_range_le_subset_orbitMap (p : Equiv.Perm α) (x : α) (n : ℕ) :
    (fun i => (p ^ i) x) '' ↑(Finset.range (n + 1)) ⊆ orbitMap p x := by
  rintro y ⟨i, -, rfl⟩
  exact pow_apply_mem_orbitMap p i x

/--
Flyspeck references: `injOrbit`, `n + 1`, `hypermap.hl`, `lemma_size_list`.
-/
theorem ncard_image_range_le_of_injOrbit (p : Equiv.Perm α) (x : α) {n : ℕ}
    (h : injOrbit p x n) :
    ((fun i => (p ^ i) x) '' ↑(Finset.range (n + 1))).ncard = n + 1 := by
  rw [injOrbit_iff_pairwise] at h
  have hinj : Set.InjOn (fun i => (p ^ i) x) ↑(Finset.range (n + 1)) := by
    intro i hi j hj hij
    exact h i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hij
  rw [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- `hypermap.hl`:2027 `lemma_segment_orbit`. -/
theorem PermutesOn.injOrbit_of_lt_ncard (hp : PermutesOn p s) :
    ∀ {m : ℕ}, m < (orbitMap p x).ncard → injOrbit p x m := by
  intro m
  induction m with
  | zero => intro _; trivial
  | succ k ih =>
    intro hkm
    refine hp.injOrbit_step (ih (by omega)) fun hcon => ?_
    have := card_orbit_le p (by omega : k + 1 ≠ 0) hcon
    omega

/-- `hypermap.hl`:2039 `lemma_cycle_orbit`. -/
theorem PermutesOn.pow_ncard_orbitMap_apply_self (hp : PermutesOn p s) (x : α) :
    (p ^ ((orbitMap p x).ncard)) x = x := by
  have hfin := orbitMap_finite hp x
  have hpos : 0 < (orbitMap p x).ncard := (Set.ncard_pos hfin).mpr ⟨x, mem_orbitMap_self p x⟩
  set c := (orbitMap p x).ncard
  by_contra hne
  have hm : injOrbit p x (c - 1) := hp.injOrbit_of_lt_ncard (by omega)
  have hstep : injOrbit p x c := by
    have h := hp.injOrbit_step hm (by rwa [show c - 1 + 1 = c by omega])
    rwa [show c - 1 + 1 = c by omega] at h
  have hle := Set.ncard_le_ncard (image_range_le_subset_orbitMap p x c) hfin
  rw [ncard_image_range_le_of_injOrbit p x hstep] at hle
  omega

/-- `hypermap.hl`:2064 `lemma_index_on_orbit`. -/
theorem PermutesOn.exists_lt_ncard_pow_apply (hp : PermutesOn p s)
    (hy : y ∈ orbitMap p x) : ∃ n : ℕ, n < (orbitMap p x).ncard ∧ y = (p ^ n) x := by
  have hpos : 0 < (orbitMap p x).ncard :=
    (Set.ncard_pos (orbitMap_finite hp x)).mpr ⟨x, mem_orbitMap_self p x⟩
  rw [orbit_cyclic p hpos.ne' (hp.pow_ncard_orbitMap_apply_self x)] at hy
  obtain ⟨n, hn, rfl⟩ := hy
  exact ⟨n, Finset.mem_range.mp hn, rfl⟩

/--
`hypermap.hl`: 2115 `INVERSE_EVALUATION` (`⁻¹` format).
-/
theorem PermutesOn.exists_pow_inv_apply (hp : PermutesOn p s) (x : α) :
    ∃ j : ℕ, p⁻¹ x = (p ^ j) x := by
  obtain ⟨j, hj⟩ := hp.exists_pow_eq_inv
  exact ⟨j, by rw [← hj]⟩

/--
`hypermap.hl`: 2115 `INVERSE_EVALUATION` (`symm` format).
-/
theorem PermutesOn.exists_pow_symm_apply (hp : PermutesOn p s) (x : α) :
    ∃ j : ℕ, p.symm x = (p ^ j) x := hp.exists_pow_inv_apply x

/-- `hypermap.hl`:2159 `lemma_inverse_in_orbit`. -/
theorem PermutesOn.symm_apply_mem_orbitMap (hp : PermutesOn p s) (x : α) :
    p.symm x ∈ orbitMap p x := by
  obtain ⟨j, hj⟩ := hp.exists_pow_symm_apply x
  rw [hj]
  exact pow_apply_mem_orbitMap p j x

/-- `hypermap.hl`:2258 `in_orbit_map1`. -/
theorem apply_mem_orbitMap (f : Equiv.Perm α) (x : α) : f x ∈ orbitMap f x :=
  pow_apply_mem_orbitMap f 1 x

/-- `hypermap.hl`:2263 `lemma_orbit_eq`. -/
theorem orbitMap_eq_of_pow_apply_eq (p q : Equiv.Perm α) (x : α)
    (h : ∀ n : ℕ, (p ^ n) x = (q ^ n) x) : orbitMap p x = orbitMap q x := by
  ext y
  exact ⟨fun ⟨n, hy⟩ => ⟨n, hy ▸ (h n).symm⟩, fun ⟨n, hy⟩ => ⟨n, hy ▸ h n⟩⟩

end InjOrbit
end Kepler.Text
end
