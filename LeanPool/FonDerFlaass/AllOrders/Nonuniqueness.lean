/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Construction

/-!
# Distinct orientations and triple systems attaining the exact bound

In the balanced complete cyclic tripartite graph on `N` vertices, reverse the
three arcs on a single transversal directed triangle. All outdegrees and the
entire undirected shadow are preserved, so the FDF triple count is unchanged.

* For every `N ≥ 4`, the largest part has size at least two, so the reversed
  orientation contains a transitive triangle and is not isomorphic to the
  original orientation (`fdf_arc_nonuniqueness_all_N`).
* For every `N ≥ 9`, every part has size at least three, so every vertex in the
  balanced construction has a hypergraph twin while a marked vertex in the
  reversed construction has none; hence the two resulting 3 - uniform hypergraphs
  are nonisomorphic at every order `N ≥ 9`, including `N = 10`
  (`fdf_triple_nonuniqueness_all_N`).
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {N a b c : ℕ}

open scoped Classical in
/-- Relabellings of the vertices preserving the arc relation. -/
def ArcIsomorphic (G H : Fin N → Fin N → Prop) : Prop :=
  ∃ f : Fin N ≃ Fin N, ∀ u v, G u v ↔ H (f u) (f v)

open scoped Classical in
/-- Reverse exactly those arcs with both endpoints in the selected set. -/
def reverseWithin (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) (u v : Fin N) : Prop :=
  if u ∈ S ∧ v ∈ S then G v u else G u v

open scoped Classical in
theorem reverseWithin_oriented {G : Fin N → Fin N → Prop} (ho : oriented G)
    (S : Finset (Fin N)) : oriented (reverseWithin G S) := by
  constructor
  · intro u
    simp [reverseWithin, ho.1]
  · intro u v
    by_cases h : u ∈ S ∧ v ∈ S
    · rw [reverseWithin, reverseWithin, ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
      exact ho.2 _ _
    · have h' : ¬ (v ∈ S ∧ u ∈ S) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
      rw [reverseWithin, reverseWithin, ite_eq_right h, ite_eq_right h']
      exact ho.2 _ _

open scoped Classical in
theorem reverseWithin_adj (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) :
    adj (reverseWithin G S) = adj G := by
  funext u v
  apply propext
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [adj, reverseWithin, hu, hv, or_comm]

open scoped Classical in
private def Closes (G : Fin N → Fin N → Prop) : Prop :=
  ∀ u v w, G u v → G v w → G w u

open scoped Classical in
private theorem cyclic_closes (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) :
    Closes (cyclic e) := by
  intro u v w h k
  unfold cyclic at *
  rw [← k, ← h]
  rcases e u with _ | (_ | _) <;> rfl

open scoped Classical in
/-- Without a diagonal, each vertex in the middle of a directed path has
to be selected. Three consecutive selected vertices force the diagonal. -/
private theorem reverseWithin_clean {G : Fin N → Fin N → Prop} (hc : Closes G)
    (S : Finset (Fin N)) : clean (reverseWithin G S) := by
  have middle (x y z : Fin N) (h : reverseWithin G S x y) (k : reverseWithin G S y z)
      (l : ¬ reverseWithin G S z x) (m : ¬ reverseWithin G S x z) : y ∈ S := by
    by_contra hy
    simp only [reverseWithin, hy, and_false, ↓reduceIte, false_and] at h k
    have ht : adj (reverseWithin G S) z x := by
      rw [reverseWithin_adj]
      exact Or.inl (hc x y z h k)
    exact ht.elim l m
  rintro ⟨u, v, w, x, _, _, _, _, _, _, huv, hvw, hwx, hxu, huw, hwu, hvx, hxv⟩
  have hu := middle x u v hxu huv hvx hxv
  have hv := middle u v w huv hvw hwu huw
  have hw := middle v w x hvw hwx hxv hvx
  simp only [reverseWithin, hu, hv, and_self, ↓reduceIte, hw] at huv hvw hwu
  exact hwu (hc w v u hvw huv)

open scoped Classical in
private theorem reverse_triangle_deg {G : Fin N → Fin N → Prop} (ho : oriented G)
    {x y z : Fin N} (hxy : G x y) (hyz : G y z) (hzx : G z x) (u : Fin N) :
    deg (reverseWithin G {x, y, z}) univ u = deg G univ u := by
  have nxy : x ≠ y := fun h => ho.1 y (h ▸ hxy)
  have nyz : y ≠ z := fun h => ho.1 z (h ▸ hyz)
  have nxz : x ≠ z := fun h => ho.1 z (h ▸ hzx)
  let S : Finset (Fin N) := {x, y, z}
  have hS : S ⊆ univ := subset_univ _
  change deg (reverseWithin G S) univ u = _
  unfold deg
  rw [← sum_sdiff (f := fun v => Fdf.bit (reverseWithin G S u v)) hS,
      ← sum_sdiff (f := fun v => Fdf.bit (G u v)) hS]
  congr 1
  · apply sum_congr rfl
    intro v hv
    simp [reverseWithin, (mem_sdiff.mp hv).2]
  · by_cases hu : u ∈ S
    · simp only [S, mem_insert, mem_singleton] at hu
      simp only [S, sum_insert (show x ∉ ({y, z} : Finset (Fin N)) by simp [nxy, nxz]),
        sum_insert (show y ∉ ({z} : Finset (Fin N)) by simp [nyz]), sum_singleton]
      rcases hu with rfl | rfl | rfl <;>
        simp [reverseWithin, Fdf.bit, ho.1, hxy, hyz, hzx,
          ho.2 _ _ hxy, ho.2 _ _ hyz, ho.2 _ _ hzx]
    · simp [reverseWithin, hu]

open scoped Classical in
theorem reverse_triangle_card {G : Fin N → Fin N → Prop} (ho : oriented G)
    {x y z : Fin N} (hxy : G x y) (hyz : G y z) (hzx : G z x) :
    (FDF N (reverseWithin G {x, y, z})).card = (FDF N G).card := by
  have h := globalSum3_eq univ _ (reverseWithin_oriented ho {x, y, z})
  have k := globalSum3_eq univ G ho
  rw [globalCount_eq, reverseWithin_adj] at h
  rw [globalCount_eq] at k
  simp only [squares, arcs, reverse_triangle_deg ho hxy hyz hzx] at h k
  unfold FDF
  omega

open scoped Classical in
private theorem transitive_obstruction {G H : Fin N → Fin N → Prop} (hc : Closes G)
    (ho : oriented H) {x y z : Fin N} (hxy : H x y) (hyz : H y z) (hxz : H x z) :
    ¬ ArcIsomorphic G H := by
  rintro ⟨f, hf⟩
  obtain ⟨u, rfl⟩ := f.surjective x
  obtain ⟨v, rfl⟩ := f.surjective y
  obtain ⟨w, rfl⟩ := f.surjective z
  exact ho.2 _ _ hxz ((hf w u).mp (hc _ _ _ ((hf u v).mpr hxy) ((hf v w).mpr hyz)))

open scoped Classical in
private def X (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin a) : Fin N := e.symm (.inl i)
open scoped Classical in
private def Y (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin b) : Fin N := e.symm (.inr (.inl i))
open scoped Classical in
private def Z (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin c) : Fin N := e.symm (.inr (.inr i))

open scoped Classical in
private theorem xy (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin a) (j : Fin b) :
    cyclic e (X e i) (Y e j) := by
  simp only [cyclic, X, Y, Equiv.apply_symm_apply]; rfl

open scoped Classical in
private theorem yz (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin b) (j : Fin c) :
    cyclic e (Y e i) (Z e j) := by
  simp only [cyclic, Y, Z, Equiv.apply_symm_apply]; rfl

open scoped Classical in
private theorem zx (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin c) (j : Fin a) :
    cyclic e (Z e i) (X e j) := by
  simp only [cyclic, Z, X, Equiv.apply_symm_apply]; rfl

open scoped Classical in
private def selected (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c))
    (ia : Fin a) (ib : Fin b) (ic : Fin c) : Finset (Fin N) :=
  {X e ia, Y e ib, Z e ic}

open scoped Classical in
private theorem reverse_noniso_gen (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c))
    (ia ia' : Fin a) (ib : Fin b) (ic : Fin c) (hne : ia' ≠ ia) :
    ¬ ArcIsomorphic (cyclic e) (reverseWithin (cyclic e) (selected e ia ib ic)) := by
  have h1 : X e ia' ∉ selected e ia ib ic := by simp [selected, X, Y, Z, hne]
  apply transitive_obstruction (cyclic_closes e)
    (reverseWithin_oriented (cyclic_oriented e) (selected e ia ib ic))
    (x := Z e ic) (y := X e ia') (z := Y e ib)
  · simpa [reverseWithin, h1] using zx e ic ia'
  · simpa [reverseWithin, h1] using xy e ia' ib
  · simpa [reverseWithin, selected] using yz e ib ic

open scoped Classical in
/-- For every order `N ≥ 4`, two nonisomorphic clean oriented graphs attain
the exact all - order maximum. -/
theorem fdf_arc_nonuniqueness_all_N (N : ℕ) (hN : 4 ≤ N) :
    ∃ G H : Fin N → Fin N → Prop,
      oriented G ∧ clean G ∧ oriented H ∧ clean H ∧
      2 * (FDF N G).card = fdfExactBound2 N ∧
      2 * (FDF N H).card = fdfExactBound2 N ∧ ¬ ArcIsomorphic G H := by
  let e := balancedSplit N
  let ia0 : Fin ((N + 2) / 3) := ⟨0, by omega⟩
  let ia1 : Fin ((N + 2) / 3) := ⟨1, by omega⟩
  let ib0 : Fin ((N + 1) / 3) := ⟨0, by omega⟩
  let ic0 : Fin (N / 3) := ⟨0, by omega⟩
  have hne : ia1 ≠ ia0 := by simp [ia0, ia1]
  refine ⟨cyclic e, reverseWithin (cyclic e) (selected e ia0 ib0 ic0),
    cyclic_oriented e, cyclic_clean e,
    reverseWithin_oriented (cyclic_oriented e) _, reverseWithin_clean (cyclic_closes e) _,
    balancedSplit_card N, ?_, reverse_noniso_gen e ia0 ia1 ib0 ic0 hne⟩
  unfold selected
  rw [reverse_triangle_card (cyclic_oriented e) (xy e ia0 ib0) (yz e ib0 ic0) (zx e ic0 ia0)]
  exact balancedSplit_card N

open scoped Classical in
/-- Specialization to orders divisible by three (`n ≥ 2`). -/
theorem fdf_arc_nonuniqueness (n : ℕ) (hn : 2 ≤ n) :
    ∃ G H : Fin (3 * n) → Fin (3 * n) → Prop,
      oriented G ∧ clean G ∧ oriented H ∧ clean H ∧
      2 * (FDF (3 * n) G).card = fdfExactBound2 (3 * n) ∧
      2 * (FDF (3 * n) H).card = fdfExactBound2 (3 * n) ∧ ¬ ArcIsomorphic G H :=
  fdf_arc_nonuniqueness_all_N (3 * n) (by omega)

open scoped Classical in
/-- Isomorphism of the families of triples. This relation only tests
three - element sets and makes no reference to arcs. -/
def TripleIsomorphic (A B : Finset (Finset (Fin N))) : Prop :=
  ∃ f : Fin N ≃ Fin N, ∀ x y z, ({x, y, z} ∈ A ↔ {f x, f y, f z} ∈ B)

open scoped Classical in
private def Twins (A : Finset (Finset (Fin N))) (x y : Fin N) : Prop :=
  x ≠ y ∧ ∀ v w, x ≠ v → x ≠ w → y ≠ v → y ≠ w → v ≠ w →
    ({x, v, w} ∈ A ↔ {y, v, w} ∈ A)

open scoped Classical in
private theorem triple_mem {G : Fin N → Fin N → Prop} (ho : oriented G)
    {x y z : Fin N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    {x, y, z} ∈ FDF N G ↔
    (adj G x y ∨ adj G x z) ∧ (adj G y x ∨ adj G y z) ∧ (adj G z x ∨ adj G z y) ∧
    ¬ (G x y ∧ G x z) ∧ ¬ (G y x ∧ G y z) ∧ ¬ (G z x ∧ G z y) := by
  simp only [FDF, globalFDF, globalGood, mem_filter, mem_powersetCard, subset_univ, mem_insert,
    hxy, mem_singleton, hxz, or_self, not_false_eq_true, card_insert_of_notMem, hyz,
    card_singleton, Nat.reduceAdd, and_self, exists_eq_or_imp, ↓existsAndEq, true_and,
    forall_eq_or_imp, ho.1, false_or, forall_eq, or_false, implies_true, imp_false, Ne.symm hxy,
    Ne.symm hxz, Ne.symm hyz, and_true, IsEmpty.forall_iff, adj, not_and]
  constructor
  · rintro ⟨⟨p1, p2, p3⟩, ⟨q1, _⟩, ⟨q2, _⟩, q3, _⟩
    exact ⟨p1, p2, p3, q1, q2, q3⟩
  · rintro ⟨p1, p2, p3, q1, q2, q3⟩
    exact ⟨⟨p1, p2, p3⟩, ⟨q1, fun h k => q1 k h⟩, ⟨q2, fun h k => q2 k h⟩, q3, fun h k => q3 k h⟩

open scoped Classical in
private theorem graph_twins {G : Fin N → Fin N → Prop} (ho : oriented G)
    {u v : Fin N} (hne : u ≠ v) (hout : ∀ w, G u w = G v w) (hin : ∀ w, G w u = G w v) :
    Twins (FDF N G) u v := by
  refine ⟨hne, ?_⟩
  intro x y hux huy hvx hvy hxy
  rw [triple_mem ho hux huy hxy, triple_mem ho hvx hvy hxy]
  simp only [adj, hout, hin]

open scoped Classical in
private theorem three_parts (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (u : Fin N) :
    (∃ i, u = X e i) ∨ (∃ i, u = Y e i) ∨ (∃ i, u = Z e i) := by
  obtain ⟨w, rfl⟩ := e.symm.surjective u
  rcases w with i | (i | i)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

open scoped Classical in
private theorem avoid_two {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) : ∃ k, k ≠ i ∧ k ≠ j := by
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  let p2 : Fin m := ⟨2, by omega⟩
  by_cases h0 : p0 ≠ i ∧ p0 ≠ j
  · exact ⟨p0, h0⟩
  by_cases h1 : p1 ≠ i ∧ p1 ≠ j
  · exact ⟨p1, h1⟩
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have h20 : p2 ≠ p0 := by simp [p2, p0]
  have h21 : p2 ≠ p1 := by simp [p2, p1]
  exact ⟨p2, by grind⟩

open scoped Classical in
private theorem cyclic_twins_gen (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (x : Fin N) :
    ∃ y, Twins (FDF N (cyclic e)) x y := by
  rcases three_parts e x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨j, h, _⟩ := avoid_two ha i i
    refine ⟨X e j, graph_twins (cyclic_oriented e) (by simp [X, Ne.symm h]) ?_ ?_⟩ <;>
      intro w <;> simp only [cyclic, X, Equiv.apply_symm_apply] <;> rfl
  · obtain ⟨j, h, _⟩ := avoid_two hb i i
    refine ⟨Y e j, graph_twins (cyclic_oriented e) (by simp [Y, Ne.symm h]) ?_ ?_⟩ <;>
      intro w <;> simp only [cyclic, Y, Equiv.apply_symm_apply] <;> rfl
  · obtain ⟨j, h, _⟩ := avoid_two hc i i
    refine ⟨Z e j, graph_twins (cyclic_oriented e) (by simp [Z, Ne.symm h]) ?_ ?_⟩ <;>
      intro w <;> simp only [cyclic, Z, Equiv.apply_symm_apply] <;> rfl

open scoped Classical in
private theorem twins_preserved {A B : Finset (Finset (Fin N))}
    (hi : TripleIsomorphic A B) (ht : ∀ x, ∃ y, Twins A x y) (u : Fin N) :
    ∃ v, Twins B u v := by
  obtain ⟨f, hf⟩ := hi
  obtain ⟨x, rfl⟩ := f.surjective u
  obtain ⟨y, hxy, htxy⟩ := ht x
  refine ⟨f y, f.injective.ne hxy, ?_⟩
  intro u1 u2
  obtain ⟨v, rfl⟩ := f.surjective u1
  obtain ⟨w, rfl⟩ := f.surjective u2
  simp only [ne_eq, Equiv.apply_eq_iff_eq, ← hf]
  exact htxy v w

open scoped Classical in
private theorem xx (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i j : Fin a) :
    ¬ cyclic e (X e i) (X e j) := by
  simp only [cyclic, X, Equiv.apply_symm_apply]; intro h; cases h

open scoped Classical in
private theorem yy (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i j : Fin b) :
    ¬ cyclic e (Y e i) (Y e j) := by
  simp only [cyclic, Y, Equiv.apply_symm_apply]; intro h; cases h

open scoped Classical in
private theorem zz (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i j : Fin c) :
    ¬ cyclic e (Z e i) (Z e j) := by
  simp only [cyclic, Z, Equiv.apply_symm_apply]; intro h; cases h

open scoped Classical in
private theorem yx (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin b) (j : Fin a) :
    ¬ cyclic e (Y e i) (X e j) := (cyclic_oriented e).2 _ _ (xy e j i)

open scoped Classical in
private theorem zy (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin c) (j : Fin b) :
    ¬ cyclic e (Z e i) (Y e j) := (cyclic_oriented e).2 _ _ (yz e j i)

open scoped Classical in
private theorem xz (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (i : Fin a) (j : Fin c) :
    ¬ cyclic e (X e i) (Z e j) := (cyclic_oriented e).2 _ _ (zx e j i)

open scoped Classical in
private theorem x_marked (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c))
    (ia j : Fin a) (ib : Fin b) (ic : Fin c) :
    X e j ∈ selected e ia ib ic ↔ j = ia := by simp [selected, X, Y, Z]

open scoped Classical in
private theorem y_marked (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c))
    (ia : Fin a) (ib j : Fin b) (ic : Fin c) :
    Y e j ∈ selected e ia ib ic ↔ j = ib := by simp [selected, X, Y, Z]

open scoped Classical in
private theorem z_marked (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c))
    (ia : Fin a) (ib : Fin b) (ic j : Fin c) :
    Z e j ∈ selected e ia ib ic ↔ j = ic := by simp [selected, X, Y, Z]

attribute [local simp] xx yy zz xy yz zx yx zy xz x_marked y_marked z_marked

open scoped Classical in
/-- A marked vertex has no hypergraph twin once every part has size at least
three. Independent avoidance indices inside each part cover all orders `N ≥ 9`,
including `N = 10`. -/
private theorem no_reversed_twin_gen (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (ia : Fin a) (ib : Fin b) (ic : Fin c) :
    ¬ ∃ y, Twins (FDF N (reverseWithin (cyclic e) (selected e ia ib ic))) (X e ia) y := by
  rintro ⟨y, hne, ht⟩
  have ho := reverseWithin_oriented (cyclic_oriented e) (selected e ia ib ic)
  rcases three_parts e y with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨k, hki, hkj⟩ := avoid_two ha ia j
    have hji : j ≠ ia := fun h => hne (congrArg (X e) h.symm)
    have h1 : X e ia ≠ X e k := by simp [X, Ne.symm hki]
    have h2 : X e ia ≠ Z e ic := by simp [X, Z]
    have h3 : X e j ≠ X e k := by simp [X, Ne.symm hkj]
    have h4 : X e j ≠ Z e ic := by simp [X, Z]
    have h5 : X e k ≠ Z e ic := by simp [X, Z]
    have h := ht _ _ h1 h2 h3 h4 h5
    rw [triple_mem ho h1 h2 h5, triple_mem ho h3 h4 h5] at h
    simp [adj, reverseWithin, hki, hji] at h
  · obtain ⟨ka, hka, _⟩ := avoid_two ha ia ia
    obtain ⟨kb, hkb, hkbj⟩ := avoid_two hb ib j
    have h1 : X e ia ≠ X e ka := by simp [X, Ne.symm hka]
    have h2 : X e ia ≠ Y e kb := by simp [X, Y]
    have h3 : Y e j ≠ X e ka := by simp [X, Y]
    have h4 : Y e j ≠ Y e kb := by simp [Y, Ne.symm hkbj]
    have h5 : X e ka ≠ Y e kb := by simp [X, Y]
    have h := ht _ _ h1 h2 h3 h4 h5
    rw [triple_mem ho h1 h2 h5, triple_mem ho h3 h4 h5] at h
    simp [adj, reverseWithin, hka, hkb] at h
  · obtain ⟨ka, hka, _⟩ := avoid_two ha ia ia
    obtain ⟨kc, hkc, hkcj⟩ := avoid_two hc ic j
    have h1 : X e ia ≠ X e ka := by simp [X, Ne.symm hka]
    have h2 : X e ia ≠ Z e kc := by simp [X, Z]
    have h3 : Z e j ≠ X e ka := by simp [X, Z]
    have h4 : Z e j ≠ Z e kc := by simp [Z, Ne.symm hkcj]
    have h5 : X e ka ≠ Z e kc := by simp [X, Z]
    have h := ht _ _ h1 h2 h3 h4 h5
    rw [triple_mem ho h1 h2 h5, triple_mem ho h3 h4 h5] at h
    simp [adj, reverseWithin, hka, hkc] at h

open scoped Classical in
/-- For every order `N ≥ 9` (all three residue classes, including `N = 10`),
two extremal clean oriented graphs produce nonisomorphic 3 - uniform hypergraphs. -/
theorem fdf_triple_nonuniqueness_all_N (N : ℕ) (hN : 9 ≤ N) :
    ∃ G H : Fin N → Fin N → Prop,
      oriented G ∧ clean G ∧ oriented H ∧ clean H ∧
      2 * (FDF N G).card = fdfExactBound2 N ∧
      2 * (FDF N H).card = fdfExactBound2 N ∧
      ¬ ArcIsomorphic G H ∧ ¬ TripleIsomorphic (FDF N G) (FDF N H) := by
  let e := balancedSplit N
  let ia0 : Fin ((N + 2) / 3) := ⟨0, by omega⟩
  let ia1 : Fin ((N + 2) / 3) := ⟨1, by omega⟩
  let ib0 : Fin ((N + 1) / 3) := ⟨0, by omega⟩
  let ic0 : Fin (N / 3) := ⟨0, by omega⟩
  have hne : ia1 ≠ ia0 := by simp [ia0, ia1]
  have ha : 3 ≤ (N + 2) / 3 := by omega
  have hb : 3 ≤ (N + 1) / 3 := by omega
  have hc : 3 ≤ N / 3 := by omega
  refine ⟨cyclic e, reverseWithin (cyclic e) (selected e ia0 ib0 ic0),
    cyclic_oriented e, cyclic_clean e,
    reverseWithin_oriented (cyclic_oriented e) _, reverseWithin_clean (cyclic_closes e) _,
    balancedSplit_card N, ?_, reverse_noniso_gen e ia0 ia1 ib0 ic0 hne, ?_⟩
  · unfold selected
    rw [reverse_triangle_card (cyclic_oriented e) (xy e ia0 ib0) (yz e ib0 ic0) (zx e ic0 ia0)]
    exact balancedSplit_card N
  · intro h
    exact no_reversed_twin_gen ha hb hc e ia0 ib0 ic0
      (twins_preserved h (cyclic_twins_gen ha hb hc e) (X e ia0))

open scoped Classical in
/-- Specialization to orders divisible by three (`n ≥ 3`). -/
theorem fdf_triple_nonuniqueness (n : ℕ) (hn : 3 ≤ n) :
    ∃ G H : Fin (3 * n) → Fin (3 * n) → Prop,
      oriented G ∧ clean G ∧ oriented H ∧ clean H ∧
      2 * (FDF (3 * n) G).card = fdfExactBound2 (3 * n) ∧
      2 * (FDF (3 * n) H).card = fdfExactBound2 (3 * n) ∧
      ¬ ArcIsomorphic G H ∧ ¬ TripleIsomorphic (FDF (3 * n) G) (FDF (3 * n) H) :=
  fdf_triple_nonuniqueness_all_N (3 * n) (by omega)

end FonDerFlaassV2
