/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.MultipartiteRealizability

/-!
# Labelled-triple-preserving balancing of multipartite extremizers

For every clean oriented graph `G` of order `N ≥ 7` with a complete
multipartite undirected shadow attaining `2 |FDF(G)| = fdfExactBound2 N`,
`MultipartiteRealizability.multipartite_equality_realizable_iff` restricts the
ordered part sizes to eight exact rows. This module proves that at most two
single - vertex part transfers (`ReachableInAtMostTwoTransfers`) convert any such
orientation into a clean orientation `H` on a * balanced* complete tripartite
shadow on the same vertex set while preserving the * entire labelled triple set*
`FDF N H = FDF N G` (`balanced_representation_of_multipartite_extremizer`).

We also construct the explicit `K_{4, 2, 1}` extremizer at `N = 7` proving that
it is neither balanced nor balanced after any single `TransferStep` in any
direction (`two_moves_needed_at_7`), and characterize all clean balanced
`K_{n, n, n}` extremizers as the `2 ^ n` self - conjugate Ferrers diagrams inside an
`n × n` square (`balanced_mul3_self_conjugate_ferrers`,
`selfConjFerrers_is_extremizer`, `card_selfConjFerrers`).
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {N : ℕ}

/-! ### Single-vertex uniform transfer move -/

open scoped Classical in
/-- Eligibility predicate for transferring `x` from `X` to `Y` in a complete
tripartite orientation on `(X, Y, Z)`: `x ∈ X` beats all of `Y` and loses to
all of `Z`. -/
def TransferEligible (G : Fin N → Fin N → Prop) (X Y Z : Finset (Fin N)) (x : Fin N) : Prop :=
  TripartiteClasses G X Y Z ∧ x ∈ X ∧ (∀ y ∈ Y, G x y) ∧ (∀ z ∈ Z, G z x)

open scoped Classical in
/-- Reoriented graph after moving `x` from `X` to `Y`: `x` now beats `X \ {x}`,
is nonadjacent to `Y`, keeps losing to `Z`, and all pairs not incident to `x`
are unchanged. -/
def transferVertex (G : Fin N → Fin N → Prop) (X : Finset (Fin N)) (x : Fin N)
    (u v : Fin N) : Prop :=
  if u = x then v ∈ X ∧ v ≠ x
  else if v = x then G u x
  else G u v

open scoped Classical in
/-- One single-vertex uniform transfer step from `G` to `H`: there exist a complete
tripartite shadow partition `(X, Y, Z)` of `G` and an eligible vertex `x ∈ X` such
that `H = transferVertex G X x`. -/
def TransferStep (G H : Fin N → Fin N → Prop) : Prop :=
  ∃ (X Y Z : Finset (Fin N)) (x : Fin N),
    TransferEligible G X Y Z x ∧ H = transferVertex G X x

open scoped Classical in
/-- `H` is obtained from `G` by at most two single-vertex uniform transfer steps. -/
def ReachableInAtMostTwoTransfers (G H : Fin N → Fin N → Prop) : Prop :=
  H = G ∨ TransferStep G H ∨ ∃ G₁, TransferStep G G₁ ∧ TransferStep G₁ H

open scoped Classical in
theorem transferVertex_oriented {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) :
    oriented (transferVertex G X x) := by
  obtain ⟨ht, hxX, _, _⟩ := he
  constructor
  · intro u
    unfold transferVertex
    by_cases h1 : u = x
    · simp [h1]
    · simp [h1, ho.1 u]
  · intro u v huv hvu
    unfold transferVertex at huv hvu
    by_cases hux : u = x
    · subst hux
      simp only [ite_true] at huv
      have hvx : v ≠ u := huv.2
      simp only [hvx, ite_false, ite_true] at hvu
      exact ht.indepA huv.1 hxX (.inl hvu)
    · by_cases hvx : v = x
      · subst hvx
        simp only [hux, ite_false, ite_true] at huv
        simp only [ite_true] at hvu
        exact ht.indepA hvu.1 hxX (.inl huv)
      · simp only [hux, hvx, ite_false] at huv hvu
        exact ho.2 u v huv hvu

open scoped Classical in
theorem transferVertex_adj {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) (u v : Fin N) :
    adj (transferVertex G X x) u v ↔
      if u = x then v ∉ insert x Y
      else if v = x then u ∉ insert x Y
      else adj G u v := by
  obtain ⟨ht, hxX, hxY, hZx⟩ := he
  have hmem : ∀ w : Fin N, w ∈ X ∨ w ∈ Y ∨ w ∈ Z := by
    intro w
    have hw : w ∈ X ∪ Y ∪ Z := by rw [← ht.1]; exact mem_univ w
    rcases mem_union.mp hw with hXY | hZ
    · rcases mem_union.mp hXY with hX | hY
      · exact Or.inl hX
      · exact Or.inr (Or.inl hY)
    · exact Or.inr (Or.inr hZ)
  by_cases hux : u = x
  · subst hux
    simp only [ite_true, adj, transferVertex, mem_insert, not_or]
    constructor
    · rintro (⟨hvX, hvu⟩ | hvu)
      · refine ⟨hvu, fun hvY => disjoint_left.mp ht.2.1 hvX hvY⟩
      · by_cases hvu' : v = u
        · subst hvu'; simp only [ite_true] at hvu; exact absurd rfl hvu.2
        · simp only [hvu', ite_false] at hvu
          exact ⟨hvu', fun hvY => ho.2 u v (hxY v hvY) hvu⟩
    · rintro ⟨hvu, hvY⟩
      rcases hmem v with hvX | hvY' | hvZ
      · exact Or.inl ⟨hvX, hvu⟩
      · exact False.elim (hvY hvY')
      · refine Or.inr ?_; simp [hvu, hZx v hvZ]
  · by_cases hvx : v = x
    · subst hvx
      simp only [hux, ite_false, ite_true, adj, transferVertex, mem_insert, not_or,
        not_false_eq_true, true_and]
      constructor
      · rintro (huv | ⟨huX, _⟩)
        · exact fun huY => ho.2 v u (hxY u huY) huv
        · exact fun huY => disjoint_left.mp ht.2.1 huX huY
      · intro huY
        rcases hmem u with huX | huY' | huZ
        · exact Or.inr ⟨huX, hux⟩
        · exact False.elim (huY huY')
        · exact Or.inl (hZx u huZ)
    · simp [adj, transferVertex, hux, hvx]

open scoped Classical in
theorem transferVertex_classes {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) :
    TripartiteClasses (transferVertex G X x) (X.erase x) (insert x Y) Z := by
  have ⟨ht, hxX, _, _⟩ := he
  have hxY : x ∉ Y := disjoint_left.mp ht.2.1 hxX
  have hxZ : x ∉ Z := disjoint_left.mp ht.2.2.1 (mem_union_left Y hxX)
  have hU : univ = X.erase x ∪ insert x Y ∪ Z := by
    rw [ht.1]
    ext w
    simp only [mem_union, mem_erase, mem_insert]
    by_cases hwx : w = x
    · subst hwx; simp [hxX]
    · simp [hwx]
  have hd : Disjoint (X.erase x) (insert x Y) := by
    rw [disjoint_left]
    intro w hwX hwY
    obtain ⟨hwx, hwX'⟩ := mem_erase.mp hwX
    rcases mem_insert.mp hwY with rfl | hwY'
    · exact hwx rfl
    · exact disjoint_left.mp ht.2.1 hwX' hwY'
  have hu : Disjoint (X.erase x ∪ insert x Y) Z := by
    rw [disjoint_left]
    intro w hw hwZ
    rcases mem_union.mp hw with hwX | hwY
    · exact disjoint_left.mp ht.2.2.1 (mem_union_left Y (erase_subset _ _ hwX)) hwZ
    · rcases mem_insert.mp hwY with rfl | hwY'
      · exact hxZ hwZ
      · exact disjoint_left.mp ht.2.2.1 (mem_union_right X hwY') hwZ
  refine ⟨hU, hd, hu, ?_, ?_, ?_⟩
  · intro u huX
    have hux : u ≠ x := (mem_erase.mp huX).1
    have huX' : u ∈ X := (mem_erase.mp huX).2
    ext v
    simp only [coordClass, mem_filter, mem_univ, true_and, transferVertex_adj ho he]
    by_cases hvx : v = x
    · subst hvx
      have huY : u ∉ insert v Y := by
        simp only [mem_insert, not_or]
        exact ⟨hux, disjoint_left.mp ht.2.1 huX'⟩
      simp [hux, huY]
    · simp only [hux, hvx, ite_false, mem_erase]
      have hc := congrArg (fun S => v ∈ S) (ht.2.2.2.1 u huX')
      simpa [coordClass, hvx] using hc
  · intro u huY
    ext v
    simp only [coordClass, mem_filter, mem_univ, true_and, transferVertex_adj ho he]
    by_cases hux : u = x
    · subst hux; by_cases hvx : v = u <;> simp [hvx]
    · have huY' : u ∈ Y := (mem_insert.mp huY).resolve_left hux
      by_cases hvx : v = x
      · subst hvx; simp [hux, huY]
      · simp only [hux, hvx, ite_false, mem_insert, false_or]
        have hc := congrArg (fun S => v ∈ S) (ht.2.2.2.2.1 u huY')
        simpa [coordClass] using hc
  · intro u huZ
    have hux : u ≠ x := fun h => hxZ (h ▸ huZ)
    ext v
    simp only [coordClass, mem_filter, mem_univ, true_and, transferVertex_adj ho he]
    by_cases hvx : v = x
    · subst hvx
      have huY : u ∉ insert v Y := by
        simp only [mem_insert, not_or]
        exact ⟨hux, fun h => disjoint_left.mp ht.2.2.1 (mem_union_right X h) huZ⟩
      simp [hux, huY, hxZ]
    · simp only [hux, hvx, ite_false]
      have hc := congrArg (fun S => v ∈ S) (ht.2.2.2.2.2 u huZ)
      simpa [coordClass] using hc

open scoped Classical in
private theorem transferVertex_no_c4_at_x {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)}
    {x b d : Fin N} (ho : oriented G) (he : TransferEligible G X Y Z x)
    (hxb : x ≠ b) (hxd : x ≠ d)
    (g1 : transferVertex G X x x b) (g4 : transferVertex G X x d x)
    (nbd : ¬transferVertex G X x b d) (ndb : ¬transferVertex G X x d b) : False := by
  have ⟨ht, hxX, hxY, _⟩ := he
  simp only [transferVertex, ite_true] at g1
  simp only [transferVertex, hxd.symm, ite_false, ite_true] at g4
  have hdZ : d ∈ Z := by
    have hdU : d ∈ X ∪ Y ∪ Z := by rw [← ht.1]; exact mem_univ d
    rcases mem_union.mp hdU with hdXY | hdZ
    · rcases mem_union.mp hdXY with hdX | hdY
      · exact False.elim (ht.indepA hdX hxX (.inl g4))
      · exact False.elim (ho.2 x d (hxY d hdY) g4)
    · exact hdZ
  have hadj : adj G b d := ht.adjAC g1.1 hdZ
  rcases hadj with hbd | hdb
  · exact nbd (by simp [transferVertex, hxb.symm, hxd.symm, hbd])
  · exact ndb (by simp [transferVertex, hxb.symm, hxd.symm, hdb])

open scoped Classical in
theorem transferVertex_clean {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (hc : clean G) (he : TransferEligible G X Y Z x) :
    clean (transferVertex G X x) := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, g1, g2, g3, g4, n1, n2, n3, n4⟩
  by_cases ha : a = x
  · subst ha; exact transferVertex_no_c4_at_x ho he hab had g1 g4 n3 n4
  by_cases hb : b = x
  · subst hb; exact transferVertex_no_c4_at_x ho he hbc hab.symm g2 g1 n2 n1
  by_cases hc' : c = x
  · subst hc'; exact transferVertex_no_c4_at_x ho he hcd hbc.symm g3 g2 n4 n3
  by_cases hd : d = x
  · subst hd; exact transferVertex_no_c4_at_x ho he had.symm hcd.symm g4 g3 n1 n2
  simp only [transferVertex, ha, hb, hc', hd, ite_false] at g1 g2 g3 g4 n1 n2 n3 n4
  exact hc ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, g1, g2, g3, g4, n1, n2, n3, n4⟩

open scoped Classical in
private theorem transferVertex_triple_of_mem_X
    {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x u v : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (huX : u ∈ X) (hv : v ∈ X ∨ v ∈ Y ∨ v ∈ Z) :
    globalGood (transferVertex G X x) {x, u, v} ↔ globalGood G {x, u, v} := by
  have ⟨ht, hxX, hxY, hZx⟩ := he
  let G' := transferVertex G X x
  have ho' := transferVertex_oriented ho he
  have hux : u ≠ x := hxu.symm
  have hvx : v ≠ x := hxv.symm
  have hvu : v ≠ u := huv.symm
  have hG'_uv : G' u v ↔ G u v := by simp [G', transferVertex, hux, hvx]
  have hG'_vu : G' v u ↔ G v u := by simp [G', transferVertex, hux, hvx]
  have hG'_ux : G' u x ↔ G u x := by simp [G', transferVertex, hux]
  have hG'_vx : G' v x ↔ G v x := by simp [G', transferVertex, hvx]
  have hG'_xu : G' x u ↔ u ∈ X := by simp [G', transferVertex, hux]
  have hG'_xv : G' x v ↔ v ∈ X := by simp [G', transferVertex, hvx]
  rcases hv with hvX | hvY | hvZ
  · -- `u, v ∈ X`: excluded in both (isolated in `G`, out - degree 2 at `x` in `G'`)
    have h1 : ¬G x u := fun h => ht.indepA hxX huX (.inl h)
    have h2 : ¬G u x := fun h => ht.indepA huX hxX (.inl h)
    have h3 : ¬G x v := fun h => ht.indepA hxX hvX (.inl h)
    have h4 : ¬G v x := fun h => ht.indepA hvX hxX (.inl h)
    constructor
    · intro hg; exact absurd (hg.2 x (by simp) u (by simp) v (by simp)
        (hG'_xu.mpr huX) (hG'_xv.mpr hvX)) huv
    · intro hg
      obtain ⟨w, hw, hxw | hwx⟩ := hg.1 x (by simp)
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho.1 _ hxw)
        · exact False.elim (h1 hxw)
        · exact False.elim (h3 hxw)
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho.1 _ hwx)
        · exact False.elim (h2 hwx)
        · exact False.elim (h4 hwx)
  · -- `u ∈ X, v ∈ Y`: included in both (in - star or directed path)
    have h1 : ¬G x u := fun h => ht.indepA hxX huX (.inl h)
    have h2 : ¬G u x := fun h => ht.indepA huX hxX (.inl h)
    have h3 : G x v := hxY v hvY
    have h4 : ¬G v x := ho.2 x v h3
    have h5 : G' x u := hG'_xu.mpr huX
    have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
    have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.1 (hG'_xv.mp h) hvY
    have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
    have hadj : G u v ∨ G v u := ht.adjAB huX hvY
    constructor <;> intro _
    · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨v, by simp, Or.inl h3⟩
        · rcases hadj with h | h
          · exact ⟨v, by simp, Or.inl h⟩
          · exact ⟨v, by simp, Or.inr h⟩
        · exact ⟨x, by simp, Or.inr h3⟩
      · simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
            exact False.elim (h1 hab) | exact False.elim (h1 hac) |
            exact False.elim (h2 hab) | exact False.elim (h2 hac) |
            exact False.elim (h4 hab) | exact False.elim (h4 hac)
    · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨u, by simp, Or.inl h5⟩
        · exact ⟨x, by simp, Or.inr h5⟩
        · rcases hadj with h | h
          · exact ⟨u, by simp, Or.inr (hG'_uv.mpr h)⟩
          · exact ⟨u, by simp, Or.inl (hG'_vu.mpr h)⟩
      · simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
            exact False.elim (h6 hab) | exact False.elim (h6 hac) |
            exact False.elim (h7 hab) | exact False.elim (h7 hac) |
            exact False.elim (h8 hab) | exact False.elim (h8 hac)
  · -- `u ∈ X, v ∈ Z`: both equivalent to `G u v`
    have h1 : ¬G x u := fun h => ht.indepA hxX huX (.inl h)
    have h2 : ¬G u x := fun h => ht.indepA huX hxX (.inl h)
    have h4 : G v x := hZx v hvZ
    have h3 : ¬G x v := ho.2 v x h4
    have h5 : G' x u := hG'_xu.mpr huX
    have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
    have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xv.mp h)) hvZ
    have h8 : G' v x := hG'_vx.mpr h4
    have hadj : G u v ∨ G v u := ht.adjAC huX hvZ
    have hiff1 : globalGood G' {x, u, v} ↔ G u v := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h8 (hG'_vu.mpr h)))
      · intro huv_g
        have hvu_ng : ¬G' v u := fun h => ho.2 u v huv_g (hG'_vu.mp h)
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inl h5⟩
          · exact ⟨x, by simp, Or.inr h5⟩
          · exact ⟨x, by simp, Or.inl h8⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
              exact False.elim (h6 hab) | exact False.elim (h6 hac) |
              exact False.elim (h7 hab) | exact False.elim (h7 hac) |
              exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
    have hiff2 : globalGood G {x, u, v} ↔ G u v := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h4 h))
      · intro huv_g
        have hvu_ng : ¬G v u := ho.2 u v huv_g
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨v, by simp, Or.inr h4⟩
          · exact ⟨v, by simp, Or.inl huv_g⟩
          · exact ⟨x, by simp, Or.inl h4⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
              exact False.elim (h1 hab) | exact False.elim (h1 hac) |
              exact False.elim (h2 hab) | exact False.elim (h2 hac) |
              exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
    exact hiff1.trans hiff2.symm

open scoped Classical in
private theorem transferVertex_triple_of_mem_Y
    {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x u v : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (huY : u ∈ Y) (hv : v ∈ X ∨ v ∈ Y ∨ v ∈ Z) :
    globalGood (transferVertex G X x) {x, u, v} ↔ globalGood G {x, u, v} := by
  have ⟨ht, hxX, hxY, hZx⟩ := he
  let G' := transferVertex G X x
  have ho' := transferVertex_oriented ho he
  have hux : u ≠ x := hxu.symm
  have hvx : v ≠ x := hxv.symm
  have hvu : v ≠ u := huv.symm
  have hG'_uv : G' u v ↔ G u v := by simp [G', transferVertex, hux, hvx]
  have hG'_vu : G' v u ↔ G v u := by simp [G', transferVertex, hux, hvx]
  have hG'_ux : G' u x ↔ G u x := by simp [G', transferVertex, hux]
  have hG'_vx : G' v x ↔ G v x := by simp [G', transferVertex, hvx]
  have hG'_xu : G' x u ↔ u ∈ X := by simp [G', transferVertex, hux]
  have hG'_xv : G' x v ↔ v ∈ X := by simp [G', transferVertex, hvx]
  rcases hv with hvX | hvY | hvZ
  · -- `u ∈ Y, v ∈ X`: symmetric to `u ∈ X, v ∈ Y`
    have h1 : G x u := hxY u huY
    have h2 : ¬G u x := ho.2 x u h1
    have h3 : ¬G x v := fun h => ht.indepA hxX hvX (.inl h)
    have h4 : ¬G v x := fun h => ht.indepA hvX hxX (.inl h)
    have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.1 (hG'_xu.mp h) huY
    have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
    have h7 : G' x v := hG'_xv.mpr hvX
    have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
    have hadj : G v u ∨ G u v := ht.adjAB hvX huY
    constructor <;> intro _
    · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨u, by simp, Or.inl h1⟩
        · exact ⟨x, by simp, Or.inr h1⟩
        · rcases hadj with h | h
          · exact ⟨u, by simp, Or.inl h⟩
          · exact ⟨u, by simp, Or.inr h⟩
      · simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
            exact False.elim (h2 hab) | exact False.elim (h2 hac) |
            exact False.elim (h3 hab) | exact False.elim (h3 hac) |
            exact False.elim (h4 hab) | exact False.elim (h4 hac)
    · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨v, by simp, Or.inl h7⟩
        · rcases hadj with h | h
          · exact ⟨v, by simp, Or.inr (hG'_vu.mpr h)⟩
          · exact ⟨v, by simp, Or.inl (hG'_uv.mpr h)⟩
        · exact ⟨x, by simp, Or.inr h7⟩
      · simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
            exact False.elim (h5 hab) | exact False.elim (h5 hac) |
            exact False.elim (h6 hab) | exact False.elim (h6 hac) |
            exact False.elim (h8 hab) | exact False.elim (h8 hac)
  · -- `u, v ∈ Y`: excluded in both (out - degree 2 at `x` in `G`, isolated in `G'`)
    have h1 : G x u := hxY u huY
    have h2 : G x v := hxY v hvY
    have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.1 (hG'_xu.mp h) huY
    have h6 : ¬G' u x := fun h => ho.2 x u h1 (hG'_ux.mp h)
    have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.1 (hG'_xv.mp h) hvY
    have h8 : ¬G' v x := fun h => ho.2 x v h2 (hG'_vx.mp h)
    constructor
    · intro hg
      obtain ⟨w, hw, hxw | hwx⟩ := hg.1 x (by simp)
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho'.1 _ hxw)
        · exact False.elim (h5 hxw)
        · exact False.elim (h7 hxw)
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho'.1 _ hwx)
        · exact False.elim (h6 hwx)
        · exact False.elim (h8 hwx)
    · intro hg; exact absurd (hg.2 x (by simp) u (by simp) v (by simp) h1 h2) huv
  · -- `u ∈ Y, v ∈ Z`: both equivalent to `G u v`
    have h1 : G x u := hxY u huY
    have h2 : ¬G u x := ho.2 x u h1
    have h4 : G v x := hZx v hvZ
    have h3 : ¬G x v := ho.2 v x h4
    have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.1 (hG'_xu.mp h) huY
    have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
    have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xv.mp h)) hvZ
    have h8 : G' v x := hG'_vx.mpr h4
    have hadj : G u v ∨ G v u := ht.adjBC huY hvZ
    have hiff1 : globalGood G' {x, u, v} ↔ G u v := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h8 (hG'_vu.mpr h)))
      · intro huv_g
        have hvu_ng : ¬G' v u := fun h => ho.2 u v huv_g (hG'_vu.mp h)
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨v, by simp, Or.inr h8⟩
          · exact ⟨v, by simp, Or.inl (hG'_uv.mpr huv_g)⟩
          · exact ⟨x, by simp, Or.inl h8⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
              exact False.elim (h5 hab) | exact False.elim (h5 hac) |
              exact False.elim (h6 hab) | exact False.elim (h6 hac) |
              exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
    have hiff2 : globalGood G {x, u, v} ↔ G u v := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h4 h))
      · intro huv_g
        have hvu_ng : ¬G v u := ho.2 u v huv_g
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inl h1⟩
          · exact ⟨x, by simp, Or.inr h1⟩
          · exact ⟨x, by simp, Or.inl h4⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
              exact False.elim (h2 hab) | exact False.elim (h2 hac) |
              exact False.elim (h3 hab) | exact False.elim (h3 hac) |
              exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
    exact hiff1.trans hiff2.symm

open scoped Classical in
private theorem transferVertex_triple_of_mem_Z
    {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x u v : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (huZ : u ∈ Z) (hv : v ∈ X ∨ v ∈ Y ∨ v ∈ Z) :
    globalGood (transferVertex G X x) {x, u, v} ↔ globalGood G {x, u, v} := by
  have ⟨ht, hxX, hxY, hZx⟩ := he
  let G' := transferVertex G X x
  have ho' := transferVertex_oriented ho he
  have hux : u ≠ x := hxu.symm
  have hvx : v ≠ x := hxv.symm
  have hvu : v ≠ u := huv.symm
  have hG'_uv : G' u v ↔ G u v := by simp [G', transferVertex, hux, hvx]
  have hG'_vu : G' v u ↔ G v u := by simp [G', transferVertex, hux, hvx]
  have hG'_ux : G' u x ↔ G u x := by simp [G', transferVertex, hux]
  have hG'_vx : G' v x ↔ G v x := by simp [G', transferVertex, hvx]
  have hG'_xu : G' x u ↔ u ∈ X := by simp [G', transferVertex, hux]
  have hG'_xv : G' x v ↔ v ∈ X := by simp [G', transferVertex, hvx]
  rcases hv with hvX | hvY | hvZ
  · -- `u ∈ Z, v ∈ X`: both equivalent to `G v u`
    have h2 : G u x := hZx u huZ
    have h1 : ¬G x u := ho.2 u x h2
    have h3 : ¬G x v := fun h => ht.indepA hxX hvX (.inl h)
    have h4 : ¬G v x := fun h => ht.indepA hvX hxX (.inl h)
    have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xu.mp h)) huZ
    have h6 : G' u x := hG'_ux.mpr h2
    have h7 : G' x v := hG'_xv.mpr hvX
    have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
    have hadj : G v u ∨ G u v := ht.adjAC hvX huZ
    have hiff1 : globalGood G' {x, u, v} ↔ G v u := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h6 (hG'_uv.mpr h)))
      · intro hvu_g
        have huv_ng : ¬G' u v := fun h => ho.2 v u hvu_g (hG'_uv.mp h)
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨v, by simp, Or.inl h7⟩
          · exact ⟨x, by simp, Or.inl h6⟩
          · exact ⟨x, by simp, Or.inr h7⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
              exact False.elim (h5 hab) | exact False.elim (h5 hac) |
              exact False.elim (h8 hab) | exact False.elim (h8 hac) |
              exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
    have hiff2 : globalGood G {x, u, v} ↔ G v u := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h2 h))
      · intro hvu_g
        have huv_ng : ¬G u v := ho.2 v u hvu_g
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inr h2⟩
          · exact ⟨x, by simp, Or.inl h2⟩
          · exact ⟨u, by simp, Or.inl hvu_g⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
              exact False.elim (h1 hab) | exact False.elim (h1 hac) |
              exact False.elim (h4 hab) | exact False.elim (h4 hac) |
              exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
    exact hiff1.trans hiff2.symm
  · -- `u ∈ Z, v ∈ Y`: both equivalent to `G v u`
    have h2 : G u x := hZx u huZ
    have h1 : ¬G x u := ho.2 u x h2
    have h3 : G x v := hxY v hvY
    have h4 : ¬G v x := ho.2 x v h3
    have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xu.mp h)) huZ
    have h6 : G' u x := hG'_ux.mpr h2
    have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.1 (hG'_xv.mp h) hvY
    have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
    have hadj : G v u ∨ G u v := ht.adjBC hvY huZ
    have hiff1 : globalGood G' {x, u, v} ↔ G v u := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h6 (hG'_uv.mpr h)))
      · intro hvu_g
        have huv_ng : ¬G' u v := fun h => ho.2 v u hvu_g (hG'_uv.mp h)
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inr h6⟩
          · exact ⟨x, by simp, Or.inl h6⟩
          · exact ⟨u, by simp, Or.inl (hG'_vu.mpr hvu_g)⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
              exact False.elim (h5 hab) | exact False.elim (h5 hac) |
              exact False.elim (h8 hab) | exact False.elim (h8 hac) |
              exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
    have hiff2 : globalGood G {x, u, v} ↔ G v u := by
      constructor
      · intro hg
        rcases hadj with h | h
        · exact h
        · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h2 h))
      · intro hvu_g
        have huv_ng : ¬G u v := ho.2 v u hvu_g
        refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨v, by simp, Or.inl h3⟩
          · exact ⟨x, by simp, Or.inl h2⟩
          · exact ⟨x, by simp, Or.inr h3⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
              exact False.elim (h1 hab) | exact False.elim (h1 hac) |
              exact False.elim (h4 hab) | exact False.elim (h4 hac) |
              exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
    exact hiff1.trans hiff2.symm
  · -- `u, v ∈ Z`: in - star at `x` in both `G` and `G'`
    have h2 : G u x := hZx u huZ
    have h1 : ¬G x u := ho.2 u x h2
    have h4 : G v x := hZx v hvZ
    have h3 : ¬G x v := ho.2 v x h4
    have huv_n : ¬G u v := fun h => ht.indepC huZ hvZ (.inl h)
    have hvu_n : ¬G v u := fun h => ht.indepC hvZ huZ (.inl h)
    have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xu.mp h)) huZ
    have h6 : G' u x := hG'_ux.mpr h2
    have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xv.mp h)) hvZ
    have h8 : G' v x := hG'_vx.mpr h4
    have huv_n' : ¬G' u v := fun h => huv_n (hG'_uv.mp h)
    have hvu_n' : ¬G' v u := fun h => hvu_n (hG'_vu.mp h)
    constructor <;> intro _
    · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨u, by simp, Or.inr h2⟩
        · exact ⟨x, by simp, Or.inl h2⟩
        · exact ⟨x, by simp, Or.inl h4⟩
      · simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
            exact False.elim (h1 hab) | exact False.elim (h1 hac) |
            exact False.elim (huv_n hab) | exact False.elim (huv_n hac) |
            exact False.elim (hvu_n hab) | exact False.elim (hvu_n hac)
    · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨u, by simp, Or.inr h6⟩
        · exact ⟨x, by simp, Or.inl h6⟩
        · exact ⟨x, by simp, Or.inl h8⟩
      · simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
            exact False.elim (h5 hab) | exact False.elim (h5 hac) |
            exact False.elim (huv_n' hab) | exact False.elim (huv_n' hac) |
            exact False.elim (hvu_n' hab) | exact False.elim (hvu_n' hac)

open scoped Classical in
/-- The single-vertex transfer move preserves the *entire labelled triple set*
`FDF N G` (not merely its cardinality). -/
theorem transferVertex_FDF_eq {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) :
    FDF N (transferVertex G X x) = FDF N G := by
  have ht := he.1
  have hpart : ∀ w : Fin N, w ∈ X ∨ w ∈ Y ∨ w ∈ Z := by
    intro w
    have hw : w ∈ X ∪ Y ∪ Z := by rw [← ht.1]; exact mem_univ w
    rcases mem_union.mp hw with hXY | hZ
    · rcases mem_union.mp hXY with hX | hY
      · exact Or.inl hX
      · exact Or.inr (Or.inl hY)
    · exact Or.inr (Or.inr hZ)
  let G' := transferVertex G X x
  have htriple (u v : Fin N) (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) :
      globalGood G' {x, u, v} ↔ globalGood G {x, u, v} := by
    rcases hpart u with hu | hu | hu
    · exact transferVertex_triple_of_mem_X ho he hxu hxv huv hu (hpart v)
    · exact transferVertex_triple_of_mem_Y ho he hxu hxv huv hu (hpart v)
    · exact transferVertex_triple_of_mem_Z ho he hxu hxv huv hu (hpart v)
  -- Compare membership in `FDF` for every 3-element subset `e`
  ext e
  simp only [FDF, globalFDF, mem_filter, mem_powersetCard, subset_univ, true_and]
  refine and_congr_right fun hcard => ?_
  by_cases hxe : x ∈ e
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl | rfl
    · exact htriple b c hab hac hbc
    · rw [show ({a, x, c} : Finset (Fin N)) = {x, a, c} by ext w; simp; tauto]
      exact htriple a c hab.symm hbc hac
    · rw [show ({a, b, x} : Finset (Fin N)) = {x, a, b} by ext w; simp; tauto]
      exact htriple a b hac.symm hbc.symm hab
  · have heq : ∀ u ∈ e, ∀ v ∈ e, G' u v ↔ G u v := fun u hu v hv => by
      have hux : u ≠ x := fun h => hxe (h ▸ hu)
      have hvx : v ≠ x := fun h => hxe (h ▸ hv)
      simp [G', transferVertex, hux, hvx]
    unfold globalGood
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun u hu => let ⟨v, hv, h⟩ := h1 u hu; ⟨v, hv, h.elim (fun g => .inl
        ((heq u hu v hv).mp g))
              (fun g => .inr ((heq v hv u hu).mp g))⟩,
             fun u hu v hv w hw g1 g2 => h2 u hu v hv w hw ((heq u hu v hv).mpr g1)
               ((heq u hu w hw).mpr g2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun u hu => let ⟨v, hv, h⟩ := h1 u hu; ⟨v, hv, h.elim (fun g => .inl
        ((heq u hu v hv).mpr g))
              (fun g => .inr ((heq v hv u hu).mpr g))⟩,
             fun u hu v hv w hw g1 g2 => h2 u hu v hv w hw ((heq u hu v hv).mp g1)
               ((heq u hu w hw).mp g2)⟩

/-! ### Converting balanced `TripartiteClasses` to `Balanced` and `Tripartite` -/

open scoped Classical in
private theorem TripartiteClasses.swapAB {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) : TripartiteClasses G B A C := by
  obtain ⟨hU, hd, hu, hA, hB, hC⟩ := ht
  refine ⟨?_, hd.symm, ?_, hB, hA, hC⟩
  · rw [hU, union_comm A B]
  · rwa [union_comm B A]

open scoped Classical in
private theorem TripartiteClasses.rot {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) : TripartiteClasses G B C A :=
  ht.swapAB.swapBC

open scoped Classical in
private theorem balanced_of_classes {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C)
    (h1 : C.card ≤ B.card) (h2 : B.card ≤ A.card) (h3 : A.card ≤ C.card + 1) :
    ∃ p : Fin N → Fin 3, Balanced p ∧ Tripartite G p := by
  have hsum : A.card + B.card + C.card = N := by
    have := congrArg Finset.card ht.1
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint ht.2.2.1,
      card_union_of_disjoint ht.2.1] at this
    exact this.symm
  let p : Fin N → Fin 3 := fun v => if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hp0 : (univ.filter fun v => p v = 0) = A := by
    ext v; simp only [mem_filter, mem_univ, true_and, p]
    split_ifs with hA hB <;> simp [hA]
  have hp1 : (univ.filter fun v => p v = 1) = B := by
    ext v; simp only [mem_filter, mem_univ, true_and, p]
    split_ifs with hA hB
    · simp only [Fin.zero_ne_one, false_iff]
      exact disjoint_left.mp ht.2.1 hA
    · simp [hB]
    · simp [hB]
  have hp2 : (univ.filter fun v => p v = 2) = C := by
    ext v; simp only [mem_filter, mem_univ, true_and, p]
    have hvU : v ∈ A ∪ B ∪ C := by rw [← ht.1]; exact mem_univ v
    split_ifs with hA hB
    · simp only [show (0 : Fin 3) ≠ 2 by decide, false_iff]
      exact disjoint_left.mp ht.2.2.1 (mem_union_left B hA)
    · simp only [show (1 : Fin 3) ≠ 2 by decide, false_iff]
      exact disjoint_left.mp ht.2.2.1 (mem_union_right A hB)
    · simp only [true_iff]
      rcases mem_union.mp hvU with hAB | hC
      · rcases mem_union.mp hAB with h | h
        · exact False.elim (hA h)
        · exact False.elim (hB h)
      · exact hC
  refine ⟨p, ?_, ?_⟩
  · intro i
    obtain ⟨h0, h1', h2', _⟩ := partSizes_eq N
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · rw [hp0, h0]; omega
    · rw [hp1, h1']; omega
    · rw [hp2, h2']; omega
  · intro u v
    have hp_val : ∀ w : Fin N,
        (w ∈ A → p w = 0) ∧ (w ∈ B → p w = 1) ∧ (w ∈ C → p w = 2) := by
      intro w
      refine ⟨fun h => by simp [p, h],
              fun h => by simp [p, h, disjoint_right.mp ht.2.1 h],
              fun h => ?_⟩
      have h1' : w ∉ A := fun hA => disjoint_left.mp ht.2.2.1 (mem_union_left B hA) h
      have h2' : w ∉ B := fun hB => disjoint_left.mp ht.2.2.1 (mem_union_right A hB) h
      simp [p, h1', h2']
    have huU : u ∈ A ∪ B ∪ C := by rw [← ht.1]; exact mem_univ u
    have hvU : v ∈ A ∪ B ∪ C := by rw [← ht.1]; exact mem_univ v
    rcases mem_union.mp huU with huAB | huC <;> rcases mem_union.mp hvU with hvAB | hvC
    · rcases mem_union.mp huAB with huA | huB <;> rcases mem_union.mp hvAB with hvA | hvB
      · rw [(hp_val u).1 huA, (hp_val v).1 hvA]; simp [ht.indepA huA hvA]
      · rw [(hp_val u).1 huA, (hp_val v).2.1 hvB]; simp [ht.adjAB huA hvB]
      · rw [(hp_val u).2.1 huB, (hp_val v).1 hvA]
        have hba : adj G u v := Or.symm (ht.adjAB hvA huB)
        simp [hba]
      · rw [(hp_val u).2.1 huB, (hp_val v).2.1 hvB]; simp [ht.indepB huB hvB]
    · rcases mem_union.mp huAB with huA | huB
      · rw [(hp_val u).1 huA, (hp_val v).2.2 hvC]; simp [ht.adjAC huA hvC]
      · rw [(hp_val u).2.1 huB, (hp_val v).2.2 hvC]; simp [ht.adjBC huB hvC]
    · rcases mem_union.mp hvAB with hvA | hvB
      · rw [(hp_val u).2.2 huC, (hp_val v).1 hvA]
        have hca : adj G u v := Or.symm (ht.adjAC hvA huC)
        simp [hca]
      · rw [(hp_val u).2.2 huC, (hp_val v).2.1 hvB]
        have hcb : adj G u v := Or.symm (ht.adjBC hvB huC)
        simp [hcb]
    · rw [(hp_val u).2.2 huC, (hp_val v).2.2 hvC]; simp [ht.indepC huC hvC]

open scoped Classical in
private theorem balanced_of_classes_any_order {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)}
    (ht : TripartiteClasses G X Y Z)
    (hXY : X.card ≤ Y.card + 1) (hYX : Y.card ≤ X.card + 1)
    (hXZ : X.card ≤ Z.card + 1) (hZX : Z.card ≤ X.card + 1)
    (hYZ : Y.card ≤ Z.card + 1) (hZY : Z.card ≤ Y.card + 1) :
    ∃ p : Fin N → Fin 3, Balanced p ∧ Tripartite G p := by
  by_cases h1 : Y.card ≤ X.card
  · by_cases h2 : Z.card ≤ Y.card
    · exact balanced_of_classes ht h2 h1 hXZ
    · by_cases h3 : Z.card ≤ X.card
      · exact balanced_of_classes ht.swapBC (by omega) h3 hXY
      · exact balanced_of_classes ht.swapBC.swapAB h1 (by omega) hZY
  · by_cases h2 : Z.card ≤ X.card
    · exact balanced_of_classes ht.swapAB h2 (by omega) hYZ
    · by_cases h3 : Z.card ≤ Y.card
      · exact balanced_of_classes ht.swapAB.swapBC (by omega) h3 hYX
      · exact balanced_of_classes ht.swapAB.swapBC.swapAB (by omega) (by omega) hZX

/-! ### Main balancing theorem (at most two transfer moves) -/

open scoped Classical in
/-- Every clean complete multipartite extremizer of order `N ≥ 7` admits a
clean orientation `H` on a balanced complete tripartite shadow on the * same*
labelled vertex set with `FDF N H = FDF N G`, obtained in at most two single - vertex
transfer moves. -/
theorem balanced_representation_of_multipartite_extremizer (hN : 7 ≤ N)
    (G : Fin N → Fin N → Prop) (ho : oriented G) (hc : clean G)
    (hf : coordFlat G univ) (he : 2 * (FDF N G).card = fdfExactBound2 N) :
    ∃ (H : Fin N → Fin N → Prop) (p : Fin N → Fin 3),
      ReachableInAtMostTwoTransfers G H ∧
      oriented H ∧ clean H ∧ Balanced p ∧ Tripartite H p ∧
      FDF N H = FDF N G := by
  obtain ⟨A, B, C, ht, hC1, hCB, hBA, hpat, hD⟩ :=
    (multipartite_equality_realizable_iff hN G ho hc).mp ⟨hf, he⟩
  by_cases hbal : A.card ≤ C.card + 1
  · obtain ⟨p, hp, htp⟩ := balanced_of_classes ht hCB hBA hbal
    exact ⟨G, p, Or.inl rfl, ho, hc, hp, htp, rfl⟩
  -- Five unbalanced realizable rows
  have hh3 : 3 ≤ high N := by unfold high; omega
  have hunbal :
      ((C.card : ℤ) = high N - 1 ∨ (C.card : ℤ) = high N - 2) ∧
      (((A.card : ℤ) = high N ∧ (B.card : ℤ) = high N) ∨
       ((A.card : ℤ) = high N + 1 ∧ ((B.card : ℤ) = high N - 1 ∨ (B.card : ℤ) = high N))) := by
    rcases hpat with ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ |
      ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ |
      ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;> omega
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hCne : C.Nonempty := card_pos.mp (by omega)
  -- Choose a sink `x` on `(A, B)`
  obtain ⟨x, hxAB, hx_noA, hx_noB⟩ :
      ∃ x : Fin N, (x ∈ A ∨ x ∈ B) ∧ (∀ a ∈ A, ¬G x a) ∧ (∀ b ∈ B, ¬G x b) := by
    rcases clean_bipartite_exists_sink ho hc hAne hBne
      (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepB hu hv)
      (fun _ hu _ hv => ht.adjAB hu hv) with ⟨x, hx, hno⟩ | ⟨x, hx, hno⟩
    · exact ⟨x, Or.inl hx, fun a ha hg => ht.indepA hx ha (.inl hg), hno⟩
    · exact ⟨x, Or.inr hx, hno, fun b hb hg => ht.indepB hx hb (.inl hg)⟩
  have hx_le : deg G univ x ≤ (C.card : ℤ) := by
    rw [ht.deg_split x, deg_eq_zero_of_none hx_noA, deg_eq_zero_of_none hx_noB]
    have := deg_le_card_part G C x
    omega
  -- `x` beats all of `C`, and every `v ≠ x` has degree in `{h - 1, h}`
  have hx_info : (∀ c ∈ C, G x c) ∧
      (∀ v : Fin N, v ≠ x → deg G univ v = high N ∨ deg G univ v = high N - 1) := by
    rcases hunbal.1 with hC' | hC'
    · rw [ite_eq_right (by omega : ¬(high N - (C.card : ℤ) = 2))] at hD
      have hall : ∀ v : Fin N, deg G univ v = high N ∨ deg G univ v = high N - 1 := by
        intro v
        have hz := (sum_eq_zero_iff_of_nonneg (fun w _ => deficit_term_nonneg (high N)
          (deg G univ w))).mp hD v (mem_univ _)
        rcases mul_eq_zero.mp hz with h1 | h1 <;> omega
      refine ⟨all_of_deg_eq_card ?_, fun v _ => hall v⟩
      have hx_deg := hall x
      have hsp := ht.deg_split x
      rw [deg_eq_zero_of_none hx_noA, deg_eq_zero_of_none hx_noB] at hsp
      omega
    · rw [ite_eq_left (by omega : high N - (C.card : ℤ) = 2)] at hD
      have htx : 2 ≤ (high N - deg G univ x) * (high N - deg G univ x - 1) := by nlinarith
      have hle_x : (high N - deg G univ x) * (high N - deg G univ x - 1) ≤ deficit G univ
        (high N) :=
        single_le_sum (fun w _ => deficit_term_nonneg (high N) (deg G univ w)) (mem_univ x)
      have htx_eq : (high N - deg G univ x) * (high N - deg G univ x - 1) = 2 := by omega
      have hx_deg : deg G univ x = high N - 2 := by nlinarith
      have hother : ∀ v : Fin N, v ≠ x → deg G univ v = high N ∨ deg G univ v = high N - 1 := by
        intro v hvx
        have hpair := sum_le_sum_of_subset_of_nonneg (subset_univ ({x, v} : Finset (Fin N)))
          (fun w _ _ => deficit_term_nonneg (high N) (deg G univ w))
        rw [sum_pair hvx.symm] at hpair
        change (high N - deg G univ x) * (high N - deg G univ x - 1) +
          (high N - deg G univ v) * (high N - deg G univ v - 1) ≤ deficit G univ (high N) at hpair
        have h0 : (high N - deg G univ v) * (high N - deg G univ v - 1) = 0 := by
          have := deficit_term_nonneg (high N) (deg G univ v)
          omega
        rcases mul_eq_zero.mp h0 with h1 | h1 <;> omega
      refine ⟨all_of_deg_eq_card ?_, hother⟩
      have hsp := ht.deg_split x
      rw [deg_eq_zero_of_none hx_noA, deg_eq_zero_of_none hx_noB] at hsp
      omega
  rcases hxAB with hxA | hxB
  · -- Case 1: `x ∈ A` — one move from `A` to `C` balances all 5 rows
    have helig : TransferEligible G A C B x :=
      ⟨ht.swapBC, hxA, hx_info.1, fun b hb => (ht.adjAB hxA hb).resolve_left (hx_noB b hb)⟩
    have ho1 := transferVertex_oriented ho helig
    have hc1 := transferVertex_clean ho hc helig
    have hcl1 := transferVertex_classes ho helig
    have hF1 := transferVertex_FDF_eq ho helig
    have hAc : (A.erase x).card = A.card - 1 := card_erase_of_mem hxA
    have hCc : (insert x C).card = C.card + 1 :=
      card_insert_of_notMem (disjoint_left.mp ht.2.2.1 (mem_union_left B hxA))
    obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨transferVertex G A x, p, Or.inr (Or.inl ⟨A, C, B, x, helig, rfl⟩),
      ho1, hc1, hp, htp, hF1⟩
  · -- `x ∈ B`
    rcases hunbal.2 with ⟨hAe, hBe⟩ | ⟨hAe, hBe⟩
    · -- Case 2: `A.card = B.card = h` — one move from `B` to `C` balances
      have helig : TransferEligible G B C A x :=
        ⟨ht.rot, hxB, hx_info.1, fun a ha => (ht.adjAB ha hxB).resolve_right (hx_noA a ha)⟩
      have ho1 := transferVertex_oriented ho helig
      have hc1 := transferVertex_clean ho hc helig
      have hcl1 := transferVertex_classes ho helig
      have hF1 := transferVertex_FDF_eq ho helig
      have hBc : (B.erase x).card = B.card - 1 := card_erase_of_mem hxB
      have hCc : (insert x C).card = C.card + 1 :=
        card_insert_of_notMem (disjoint_left.mp ht.2.2.1 (mem_union_right A hxB))
      obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨transferVertex G B x, p, Or.inr (Or.inl ⟨B, C, A, x, helig, rfl⟩),
        ho1, hc1, hp, htp, hF1⟩
    · -- Case 3: find `y ∈ A` beating all of `B` and losing to all of `C`.
      obtain ⟨y, hyA, hyB, hCy⟩ : ∃ y ∈ A, (∀ b ∈ B, G y b) ∧ (∀ c ∈ C, G c y) := by
        rcases hBe with hBh1 | hBh
        · -- `B.card = h - 1`: take a sink `y` on `(A, C)`
          rcases clean_bipartite_exists_sink ho hc hAne hCne
            (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepC hu hv)
            (fun _ hu _ hv => ht.adjAC hu hv) with ⟨y, hyA, hnoC⟩ | ⟨y, hyC, hnoA⟩
          · have hyx : y ≠ x := fun h => disjoint_left.mp ht.2.1 (h ▸ hyA) hxB
            have hy_deg := hx_info.2 y hyx
            have hyB : ∀ b ∈ B, G y b := all_of_deg_eq_card (by
              have hsp := ht.deg_split y
              rw [deg_eq_zero_of_none (fun a ha hg => ht.indepA hyA ha (.inl hg)),
                deg_eq_zero_of_none hnoC] at hsp
              have := deg_le_card_part G B y
              omega)
            exact ⟨y, hyA, hyB, fun c hc' => (ht.adjAC hyA hc').resolve_left (hnoC c hc')⟩
          · exfalso
            have hyx : y ≠ x := fun h => disjoint_left.mp ht.2.2.1 (mem_union_right A hxB) (h ▸ hyC)
            have hy_deg := hx_info.2 y hyx
            have hsp := ht.deg_split y
            rw [deg_eq_zero_of_none hnoA,
              deg_eq_zero_of_none (fun c hc' hg => ht.indepC hyC hc' (.inl hg))] at hsp
            have hB_le : deg G B y ≤ ((B.erase x).card : ℤ) :=
              deg_erase_le hxB (ho.2 x y (hx_info.1 y hyC))
            have hBe' : (B.erase x).card = B.card - 1 := card_erase_of_mem hxB
            omega
        · -- `B.card = h`: take a source `y` on `(A, B)`
          rcases clean_bipartite_exists_source ho hc hAne hBne
            (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepB hu hv)
            (fun _ hu _ hv => ht.adjAB hu hv) with ⟨y, hyA, hyB⟩ | ⟨y, hyB, hyA⟩
          · have hyx : y ≠ x := fun h => disjoint_left.mp ht.2.1 (h ▸ hyA) hxB
            have hy_deg := hx_info.2 y hyx
            have hnoC : ∀ c ∈ C, ¬G y c := by
              intro c hc' hyc
              have hsp := ht.deg_split y
              rw [deg_eq_zero_of_none (fun a ha hg => ht.indepA hyA ha (.inl hg)),
                deg_eq_card_of_all hyB] at hsp
              have h1 : 1 ≤ deg G C y := by
                have := single_le_sum (f := fun z => bit (G y z)) (fun _ _ => bit_nonneg _) hc'
                unfold deg; unfold bit at this; simp only [hyc, ite_true] at this; exact this
              omega
            exact ⟨y, hyA, hyB, fun c hc' => (ht.adjAC hyA hc').resolve_left (hnoC c hc')⟩
          · exfalso
            have hyx : y ≠ x := by
              intro h; subst h
              obtain ⟨a, haA⟩ := hAne
              exact hx_noA a haA (hyA a haA)
            have hy_deg := hx_info.2 y hyx
            have hsp := ht.deg_split y
            rw [deg_eq_card_of_all hyA] at hsp
            have h1 := deg_nonneg G B y
            have h2 := deg_nonneg G C y
            omega
      -- Move 1: transfer `y` from `A` to `B`
      have helig1 : TransferEligible G A B C y := ⟨ht, hyA, hyB, hCy⟩
      let G₁ := transferVertex G A y
      have ho1 := transferVertex_oriented ho helig1
      have hc1 := transferVertex_clean ho hc helig1
      have hcl1 := transferVertex_classes ho helig1
      have hF1 := transferVertex_FDF_eq ho helig1
      have hAc1 : (A.erase y).card = A.card - 1 := card_erase_of_mem hyA
      have hBc1 : (insert y B).card = B.card + 1 :=
        card_insert_of_notMem (disjoint_left.mp ht.2.1 hyA)
      by_cases hBC_eq : B.card = C.card
      · -- Row `(1, -1, -1)`: Move 1 already yields balanced sizes `(h, h, h - 1)`
        obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨G₁, p, Or.inr (Or.inl ⟨A, B, C, y, helig1, rfl⟩), ho1, hc1, hp, htp, hF1⟩
      · -- Move 2: transfer `x ∈ insert y B` to `C`
        have hxy : x ≠ y := fun h => disjoint_left.mp ht.2.1 (h ▸ hyA) hxB
        have helig2 : TransferEligible G₁ (insert y B) C (A.erase y) x := by
          refine ⟨hcl1.rot, mem_insert_of_mem hxB, ?_, ?_⟩
          · intro c hc'
            have hcy : c ≠ y := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left B hyA) (h ▸ hc')
            simp only [G₁, transferVertex, hxy, hcy, ite_false]
            exact hx_info.1 c hc'
          · intro a ha
            have hay : a ≠ y := (mem_erase.mp ha).1
            have haA : a ∈ A := (mem_erase.mp ha).2
            simp only [G₁, transferVertex, hay, hxy, ite_false]
            exact (ht.adjAB haA hxB).resolve_right (hx_noA a haA)
        let G₂ := transferVertex G₁ (insert y B) x
        have ho2 := transferVertex_oriented ho1 helig2
        have hc2 := transferVertex_clean ho1 hc1 helig2
        have hcl2 := transferVertex_classes ho1 helig2
        have hF2 := (transferVertex_FDF_eq ho1 helig2).trans hF1
        have hBc2 : ((insert y B).erase x).card = B.card := by
          rw [card_erase_of_mem (mem_insert_of_mem hxB), hBc1]; omega
        have hCc2 : (insert x C).card = C.card + 1 :=
          card_insert_of_notMem (disjoint_left.mp ht.2.2.1 (mem_union_right A hxB))
        obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨G₂, p, Or.inr (Or.inr ⟨G₁, ⟨A, B, C, y, helig1, rfl⟩,
          ⟨insert y B, C, A.erase y, x, helig2, rfl⟩⟩), ho2, hc2, hp, htp, hF2⟩

/-! ### Sharpness: two transfer moves are strictly necessary at `N = 7` -/

open scoped Classical in
private theorem tripartiteClasses_of_tripartite {G : Fin N → Fin N → Prop} {p : Fin N → Fin 3}
    (ht : Tripartite G p) :
    TripartiteClasses G (univ.filter fun v => p v = 0)
      (univ.filter fun v => p v = 1) (univ.filter fun v => p v = 2) := by
  have hcoord : ∀ (i : Fin 3) (u : Fin N), u ∈ univ.filter (fun v => p v = i) →
      coordClass G univ u = univ.filter (fun v => p v = i) := by
    intro i u hu
    have hpu : p u = i := (mem_filter.mp hu).2
    ext v
    simp [coordClass, ht u v, hpu, eq_comm]
  refine ⟨?_, ?_, ?_, hcoord 0, hcoord 1, hcoord 2⟩
  · ext v
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    omega
  · rw [disjoint_left]
    intro v h0 h1
    have hp0 := (mem_filter.mp h0).2
    have hp1 := (mem_filter.mp h1).2
    omega
  · rw [disjoint_left]
    intro v h01 h2
    have hp2 := (mem_filter.mp h2).2
    rcases mem_union.mp h01 with h0 | h1
    · have hp0 := (mem_filter.mp h0).2; omega
    · have hp1 := (mem_filter.mp h1).2; omega

open scoped Classical in
/-- If `G` admits a complete tripartite partition `(A, B, C)` into three nonempty
classes, then every complete tripartite partition `(X, Y, Z)` of `G` is a permutation
of `(A, B, C)`. -/
theorem tripartiteClasses_perm_of_nonempty {G : Fin N → Fin N → Prop}
    {A B C X Y Z : Finset (Fin N)}
    (h1 : TripartiteClasses G A B C) (h2 : TripartiteClasses G X Y Z)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (X = A ∧ Y = B ∧ Z = C) ∨ (X = A ∧ Y = C ∧ Z = B) ∨
    (X = B ∧ Y = A ∧ Z = C) ∨ (X = B ∧ Y = C ∧ Z = A) ∨
    (X = C ∧ Y = A ∧ Z = B) ∨ (X = C ∧ Y = B ∧ Z = A) := by
  have hmem : ∀ v : Fin N, v ∈ X ∨ v ∈ Y ∨ v ∈ Z := by
    intro v
    have hv : v ∈ X ∪ Y ∪ Z := by rw [← h2.1]; exact mem_univ v
    rcases mem_union.mp hv with hXY | hZ
    · rcases mem_union.mp hXY with hX | hY
      · exact Or.inl hX
      · exact Or.inr (Or.inl hY)
    · exact Or.inr (Or.inr hZ)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  have hAB : A ≠ B := fun h => disjoint_left.mp h1.2.1 ha (h ▸ ha)
  have hAC : A ≠ C := fun h => disjoint_left.mp h1.2.2.1 (mem_union_left B ha) (h ▸ ha)
  have hBC : B ≠ C := fun h => disjoint_left.mp h1.2.2.1 (mem_union_right A hb) (h ▸ hb)
  have eqX : ∀ {S : Finset (Fin N)} {v : Fin N}, coordClass G univ v = S → v ∈ X → X = S :=
    fun hS hv => (h2.2.2.2.1 _ hv).symm.trans hS
  have eqY : ∀ {S : Finset (Fin N)} {v : Fin N}, coordClass G univ v = S → v ∈ Y → Y = S :=
    fun hS hv => (h2.2.2.2.2.1 _ hv).symm.trans hS
  have eqZ : ∀ {S : Finset (Fin N)} {v : Fin N}, coordClass G univ v = S → v ∈ Z → Z = S :=
    fun hS hv => (h2.2.2.2.2.2 _ hv).symm.trans hS
  have hcA := h1.2.2.2.1 a ha
  have hcB := h1.2.2.2.2.1 b hb
  have hcC := h1.2.2.2.2.2 c hc
  rcases hmem a with haX | haY | haZ <;>
    rcases hmem b with hbX | hbY | hbZ <;>
    rcases hmem c with hcX | hcY | hcZ
  all_goals
    first
    | exact False.elim (hAB ((eqX hcA haX).symm.trans (eqX hcB hbX)))
    | exact False.elim (hAB ((eqY hcA haY).symm.trans (eqY hcB hbY)))
    | exact False.elim (hAB ((eqZ hcA haZ).symm.trans (eqZ hcB hbZ)))
    | exact False.elim (hAC ((eqX hcA haX).symm.trans (eqX hcC hcX)))
    | exact False.elim (hAC ((eqY hcA haY).symm.trans (eqY hcC hcY)))
    | exact False.elim (hAC ((eqZ hcA haZ).symm.trans (eqZ hcC hcZ)))
    | exact False.elim (hBC ((eqX hcB hbX).symm.trans (eqX hcC hcX)))
    | exact False.elim (hBC ((eqY hcB hbY).symm.trans (eqY hcC hcY)))
    | exact False.elim (hBC ((eqZ hcB hbZ).symm.trans (eqZ hcC hcZ)))
    | exact Or.inl ⟨eqX hcA haX, eqY hcB hbY, eqZ hcC hcZ⟩
    | exact Or.inr (Or.inl ⟨eqX hcA haX, eqY hcC hcY, eqZ hcB hbZ⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨eqX hcB hbX, eqY hcA haY, eqZ hcC hcZ⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eqX hcB hbX, eqY hcC hcY, eqZ hcA haZ⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eqX hcC hcX, eqY hcA haY, eqZ hcB hbZ⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨eqX hcC hcX, eqY hcB hbY, eqZ hcA haZ⟩))))

open scoped Classical in
private theorem tripartiteClasses_cards_of_balanced_7 {H : Fin 7 → Fin 7 → Prop}
    {X Y Z : Finset (Fin 7)} (hX : TripartiteClasses H X Y Z)
    {p : Fin 7 → Fin 3} (hp : Balanced p) (ht : Tripartite H p) :
    2 ≤ X.card ∧ X.card ≤ 3 ∧ 2 ≤ Y.card ∧ Y.card ≤ 3 ∧ 2 ≤ Z.card ∧ Z.card ≤ 3 := by
  have hp0 : (univ.filter fun v => p v = 0).card = 3 := by rw [hp 0]; unfold partSize; omega
  have hp1 : (univ.filter fun v => p v = 1).card = 2 := by rw [hp 1]; unfold partSize; omega
  have hp2 : (univ.filter fun v => p v = 2).card = 2 := by rw [hp 2]; unfold partSize; omega
  have hperm := tripartiteClasses_perm_of_nonempty (tripartiteClasses_of_tripartite ht) hX
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) (card_pos.mp (by omega))
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

open scoped Classical in
/-- Sharpness witness on `K_{4,2,1}` (`N = 7`): an explicit clean extremizer
attaining `2 |FDF(G)| = 46 = B_7` that is neither balanced nor balanced after
any single uniform transfer step `TransferStep G H` in any direction. -/
theorem two_moves_needed_at_7 :
    ∃ (G : Fin 7 → Fin 7 → Prop) (A B C : Finset (Fin 7)),
      oriented G ∧ clean G ∧ TripartiteClasses G A B C ∧
      A.card = 4 ∧ B.card = 2 ∧ C.card = 1 ∧
      2 * (FDF 7 G).card = fdfExactBound2 7 ∧
      (¬∃ p : Fin 7 → Fin 3, Balanced p ∧ Tripartite G p) ∧
      (∀ H : Fin 7 → Fin 7 → Prop, TransferStep G H →
        ¬∃ p : Fin 7 → Fin 3, Balanced p ∧ Tripartite H p) := by
  have hsum : 4 + 2 + 1 = 7 := rfl
  let r : Fin 4 → ℕ := fun i => if i.val < 3 then 1 else 0
  let s : Fin 2 → ℕ := fun j => if j.val = 0 then 1 else 0
  let u : Fin 1 → ℕ := fun _ => 3
  have hr_anti : Antitone r := by intro i j hij; dsimp [r]; split_ifs <;> omega
  have hs_anti : Antitone s := by intro i j hij; dsimp [s]; split_ifs <;> omega
  have hu_anti : Antitone u := fun _ _ _ => le_rfl
  obtain ⟨ho, hcl, htri, hA4, hB2, hC1, hdef⟩ :=
    ferrersOnFin_props hsum hr_anti hs_anti hu_anti
  let G := ferrersOnFin hsum r s u
  let e := equivSum3 hsum
  let A : Finset (Fin 7) := univ.filter fun x => triTag (e x) = 0
  let B : Finset (Fin 7) := univ.filter fun x => triTag (e x) = 1
  let C : Finset (Fin 7) := univ.filter fun x => triTag (e x) = 2
  change A.card = 4 at hA4
  change B.card = 2 at hB2
  change C.card = 1 at hC1
  have hD2 : deficit G univ (high 7) = 2 := by
    have hh7 : high 7 = 3 := by unfold high; norm_num
    rw [hh7, hdef]
    have hd_all : ∀ z : Fin 4 ⊕ (Fin 2 ⊕ Fin 1),
        deg (ferrersTri r s u) univ z =
        match z with
        | .inl _ => 2
        | .inr (.inl ⟨0, _⟩) => 3
        | .inr (.inl ⟨1, _⟩) => 1
        | .inr (.inr _) => 2 := by
      rintro (i | j | l)
      · rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;>
          (unfold deg; rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
             Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one]
           simp [ferrersTri, r, u, bit])
      · rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;>
          (unfold deg; rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
             Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one]
           simp [ferrersTri, r, s, bit])
      · rcases show l = 0 by omega with rfl
        unfold deg; rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [ferrersTri, s, u, bit]
    simp_rw [hd_all]
    simp [Fin.sum_univ_two]
  have hF : 2 * (FDF 7 G).card = fdfExactBound2 7 := by
    have hiff := (multipartite_equality_realizable_iff (by omega : 7 ≤ 7) G ho hcl).mpr
      ⟨A, B, C, htri, by omega, by omega, by omega, ?_, ?_⟩
    · exact hiff.2
    · unfold realizableSizePatterns shift high
      rw [hA4, hB2, hC1]; norm_num
    · rw [hD2, hC1]; unfold high; norm_num
  have hnoAC : ∀ x ∈ A, ¬TransferEligible G A C B x := by
    intro x hxA hElig
    have hxe : ∃ i : Fin 4, e x = .inl i := by
      have h0 := (mem_filter.mp hxA).2
      cases hx : e x with
      | inl i => exact ⟨i, rfl⟩
      | inr y => rw [hx] at h0; cases y <;> simp [triTag] at h0
    obtain ⟨i, hi⟩ := hxe
    let b1 : Fin 7 := e.symm (.inr (.inl 1))
    have hb1B : b1 ∈ B := mem_filter.mpr ⟨mem_univ _, by simp [b1, triTag]⟩
    have hxb1 : G x b1 := by
      dsimp [G, ferrersOnFin, b1]; rw [hi, Equiv.apply_symm_apply]
      simp only [ferrersTri, r]; split_ifs <;> omega
    exact ho.2 x b1 hxb1 (hElig.2.2.2 b1 hb1B)
  change TripartiteClasses G A B C at htri
  refine ⟨G, A, B, C, ho, hcl, htri, hA4, hB2, hC1, hF, ?_, ?_⟩
  · rintro ⟨p, hp, htp⟩
    have := tripartiteClasses_cards_of_balanced_7 htri hp htp
    omega
  · rintro H ⟨X, Y, Z, x, helig, rfl⟩ ⟨p, hp, htp⟩
    have hcl' := transferVertex_classes ho helig
    have hcards := tripartiteClasses_cards_of_balanced_7 hcl' hp htp
    have hXcard : (X.erase x).card = X.card - 1 := card_erase_of_mem helig.2.1
    have hYcard : (insert x Y).card = Y.card + 1 :=
      card_insert_of_notMem (disjoint_left.mp helig.1.2.1 helig.2.1)
    have hperm := tripartiteClasses_perm_of_nonempty htri helig.1
      (card_pos.mp (by omega)) (card_pos.mp (by omega)) (card_pos.mp (by omega))
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · omega
    · exact hnoAC x helig.2.1 helig
    · omega
    · omega
    · omega
    · omega

/-! ### Self-conjugate Ferrers characterization of balanced `K_{n,n,n}` extremizers -/

open scoped Classical in
/-- Conjugate Ferrers profile on `Fin n`: `ferrersConj lam j` counts indices `i`
with `j.val < lam i`. -/
def ferrersConj {n : ℕ} (lam : Fin n → ℕ) (j : Fin n) : ℕ :=
  ((univ : Finset (Fin n)).filter fun i => j.val < lam i).card

open scoped Classical in
/-- A self-conjugate Ferrers diagram inside an `n × n` square, represented by its
weakly decreasing row - length sequence `lam : Fin n → ℕ`. -/
def IsSelfConjFerrers (n : ℕ) (lam : Fin n → ℕ) : Prop :=
  Antitone lam ∧ (∀ i : Fin n, lam i ≤ n) ∧ ∀ i : Fin n, ferrersConj lam i = lam i

open scoped Classical in
private theorem card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    ((univ : Finset (Fin n)).filter fun k => k.val < m).card = m := by
  have heq : (univ.filter fun k : Fin n => k.val < m) =
      (univ : Finset (Fin m)).map
        ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hm⟩, fun _ _ h => Fin.ext (by simpa using h)⟩ := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [heq, card_map, card_univ, Fintype.card_fin]

open scoped Classical in
private theorem card_fin_filter_le {n : ℕ} (i : Fin n) :
    ((univ : Finset (Fin n)).filter fun k => k.val ≤ i.val).card = i.val + 1 := by
  have heq : (univ.filter fun k : Fin n => k.val ≤ i.val) =
      (univ.filter fun k : Fin n => k.val < i.val + 1) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [heq, card_fin_filter_lt (by omega)]

open scoped Classical in
private theorem fin_downward_closed_iff_lt_card {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : (univ.filter fun k : Fin n => k.val ≤ i.val) ⊆ S := by
      intro k hk
      exact hdown k i (Fin.le_def.mpr (mem_filter.mp hk).2) hi
    have hcard := card_le_card hsub
    rw [card_fin_filter_le i] at hcard
    omega
  · intro hlt
    by_contra hi
    have hsub : S ⊆ (univ.filter fun k : Fin n => k.val < i.val) := by
      intro k hk
      refine mem_filter.mpr ⟨mem_univ k, ?_⟩
      by_contra hge
      exact hi (hdown i k (Fin.le_def.mpr (by omega)) hk)
    have hcard := card_le_card hsub
    rw [card_fin_filter_lt (le_of_lt i.isLt)] at hcard
    omega

open scoped Classical in
private theorem ferrersConj_lt_iff {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (j k : Fin n) :
    k.val < ferrersConj f j ↔ j.val < f k := by
  have hdown : ∀ a b : Fin n, a ≤ b →
      b ∈ (univ.filter fun i : Fin n => j.val < f i) →
      a ∈ (univ.filter fun i : Fin n => j.val < f i) := by
    intro a b hab hb
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    have hfb := (mem_filter.mp hb).2
    have hle := hf hab
    omega
  simpa [ferrersConj] using (fin_downward_closed_iff_lt_card hdown k).symm

open scoped Classical in
private theorem ferrersConj_involutive {n : ℕ} {f : Fin n → ℕ}
    (hf : Antitone f) (hle : ∀ i : Fin n, f i ≤ n) (k : Fin n) :
    ferrersConj (ferrersConj f) k = f k := by
  have heq : (univ.filter fun j : Fin n => k.val < ferrersConj f j) =
      (univ.filter fun j : Fin n => j.val < f k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ferrersConj_lt_iff hf j k
  change (univ.filter fun j : Fin n => k.val < ferrersConj f j).card = f k
  rw [heq, card_fin_filter_lt (hle k)]

open scoped Classical in
private theorem exists_antitone_equiv {α : Type} :
    ∀ {n : ℕ} (S : Finset α) (_ : S.card = n) (f : α → ℕ),
      ∃ φ : Fin n ≃ { x // x ∈ S }, Antitone (fun i => f (φ i).val)
  | 0, S, hcard, _ => by
    have hS : S = ∅ := card_eq_zero.mp hcard
    have hempty : IsEmpty { x // x ∈ S } :=
        ⟨fun x => by rw [hS] at x; exact notMem_empty x.val x.property⟩
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) { x // x ∈ S }, fun i => i.elim0⟩
  | n + 1, S, hcard, f => by
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨m, hmS, hmax⟩ := exists_max_image S f hne
    have hcard' : (S.erase m).card = n := by rw [card_erase_of_mem hmS]; omega
    obtain ⟨φ', hanti'⟩ := exists_antitone_equiv (S.erase m) hcard' f
    let toFun : Fin (n + 1) → { x // x ∈ S } :=
      Fin.cases ⟨m, hmS⟩ (fun i => ⟨(φ' i).val, mem_of_mem_erase (φ' i).property⟩)
    let invFun : { x // x ∈ S } → Fin (n + 1) := fun x =>
      if hx : x.val = m then 0 else (φ'.symm ⟨x.val, mem_erase.mpr ⟨hx, x.property⟩⟩).succ
    have hleft : Function.LeftInverse invFun toFun := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [toFun, invFun]
      · intro j
        have hne' : (φ' j).val ≠ m := (mem_erase.mp (φ' j).property).1
        simp [toFun, invFun, hne']
    have hright : Function.RightInverse invFun toFun := by
      intro x
      dsimp [invFun]
      split_ifs with hx
      · exact Subtype.ext hx.symm
      · simp [toFun]
    refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact le_rfl
    · exact hmax (φ' j').val (mem_of_mem_erase (φ' j').property)
    · exfalso; exact Fin.not_le.mpr (Fin.succ_pos i') hij
    · exact hanti' (Fin.succ_le_succ_iff.mp hij)

open scoped Classical in
private theorem balanced_mul3_out_regular {n : ℕ}
    (G : Fin (3 * n) → Fin (3 * n) → Prop) (p : Fin (3 * n) → Fin 3)
    (ho : oriented G) (hc : clean G) (hp : Balanced p) (ht : Tripartite G p)
    (he : 2 * (FDF (3 * n) G).card = fdfExactBound2 (3 * n)) :
    ∀ v : Fin (3 * n), deg G univ v = n := by
  have hh : high (3 * n) = n := by unfold high; omega
  obtain ⟨_, hdeg_range⟩ := (balanced_structure_iff ho hp ht).mp ⟨hc, he⟩
  rw [hh] at hdeg_range
  -- Exact `n`-out-regularity from the handshaking identity `2 ∑ o_v = 6 n^2`
  have hl := links_diag ho (univ : Finset (Fin (3 * n)))
  change arcs (adj G) univ = 2 * arcs G univ at hl
  have hsum_adj : arcs (adj G) univ = 6 * (n : ℤ) ^ 2 := by
    unfold arcs
    simp_rw [tripartite_shadow_degree hp ht]
    rw [part_sum hp (fun i => ((3 * n : ℕ) : ℤ) - partSize (3 * n) i)]
    have h0 : partSize (3 * n) 0 = n := by unfold partSize; omega
    have h1 : partSize (3 * n) 1 = n := by unfold partSize; omega
    have h2 : partSize (3 * n) 2 = n := by unfold partSize; omega
    rw [h0, h1, h2]; push_cast; ring
  have hsum_deg : ∑ v : Fin (3 * n), deg G univ v = 3 * (n : ℤ) ^ 2 := by
    change arcs G univ = _
    linarith only [hl, hsum_adj]
  have hzero : ∑ v : Fin (3 * n), ((n : ℤ) - deg G univ v) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_deg]
    push_cast; ring
  have hnn : ∀ v ∈ (univ : Finset (Fin (3 * n))), 0 ≤ (n : ℤ) - deg G univ v := by
    intro v _
    rcases hdeg_range v with h | h <;> omega
  intro v
  have hv := (sum_eq_zero_iff_of_nonneg hnn).mp hzero v (mem_univ v)
  omega

-- Sorted Ferrers columns: on any ordered pair of distinct parts `(X, Y)` (with `X` sorted
-- in weakly decreasing out-degree into `Y`), `G (φX i) y ↔ i.val < #{x ∈ X | G x y}`.
open scoped Classical in
private theorem sorted_board {n : ℕ} {G : Fin (3 * n) → Fin (3 * n) → Prop}
    {p : Fin (3 * n) → Fin 3} (hnest : Nested G p) : ∀ (ix iy : Fin 3) (_ : ix ≠ iy)
      (X Y : Finset (Fin (3 * n)))
      (_ : X = univ.filter fun v => p v = ix)
      (_ : Y = univ.filter fun v => p v = iy)
      (φX : Fin n ≃ { x // x ∈ X })
      (_ : Antitone fun i => (Y.filter fun y => G (φX i).val y).card)
      (i : Fin n) (y : Fin (3 * n)) (_ : y ∈ Y),
      G (φX i).val y ↔ i.val < (X.filter fun x => G x y).card := by
  intro ix iy _ X Y hX hY φX hantiX i y _
  have hdown : ∀ a b : Fin n, a ≤ b →
      b ∈ (univ.filter fun k : Fin n => G (φX k).val y) →
      a ∈ (univ.filter fun k : Fin n => G (φX k).val y) := by
    intro a b hab hb
    have hgb : G (φX b).val y := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    have hpa : p (φX a).val = ix := by
      have hmem : (φX a).val ∈ univ.filter fun v => p v = ix := by rw [← hX]; exact (φX a).property
      exact (mem_filter.mp hmem).2
    have hpb : p (φX b).val = ix := by
      have hmem : (φX b).val ∈ univ.filter fun v => p v = ix := by rw [← hX]; exact (φX b).property
      exact (mem_filter.mp hmem).2
    have hpy : p y = iy := by
      have hmem := ‹y ∈ Y›; rw [hY] at hmem; exact (mem_filter.mp hmem).2
    rcases hnest (φX a).val (φX b).val (hpa.trans hpb.symm) iy with hsub | hsub
    · have hfilt : (Y.filter fun z => G (φX a).val z) ⊆ (Y.filter fun z => G (φX b).val z) := by
        intro z hz
        obtain ⟨hzY, hza⟩ := mem_filter.mp hz
        have hpz : p z = iy := by
          have hmem := hzY; rw [hY] at hmem; exact (mem_filter.mp hmem).2
        exact mem_filter.mpr ⟨hzY, hsub z hpz hza⟩
      have heq := eq_of_subset_of_card_le hfilt (hantiX hab)
      have : y ∈ Y.filter fun z => G (φX a).val z := by
        rw [heq]; exact mem_filter.mpr ⟨‹y ∈ Y›, hgb⟩
      exact (mem_filter.mp this).2
    · exact hsub y hpy hgb
  have hcard_eq : (univ.filter fun k : Fin n => G (φX k).val y).card =
      (X.filter fun x => G x y).card := by
    refine Finset.card_bij (fun k _ => (φX k).val) ?_ ?_ ?_
    · intro k hk
      exact mem_filter.mpr ⟨(φX k).property, (mem_filter.mp hk).2⟩
    · intro k₁ _ k₂ _ h
      exact φX.injective (Subtype.ext h)
    · intro x hx
      obtain ⟨hxX, hxy⟩ := mem_filter.mp hx
      refine ⟨φX.symm ⟨x, hxX⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa using hxy
      · simp
  simpa [hcard_eq] using fin_downward_closed_iff_lt_card hdown i

open scoped Classical in
private theorem oriented_adjacent_counts {V : Type} {G : V → V → Prop} (ho : oriented G) :
    ∀ (S : Finset V) (v : V),
      (∀ w ∈ S, adj G v w) →
      (S.filter fun w => G v w).card + (S.filter fun w => G w v).card = S.card := by
  intro S v hadj
  have hdisj : Disjoint (S.filter fun w => G v w) (S.filter fun w => G w v) := by
    rw [disjoint_left]
    intro w h1 h2
    exact ho.2 v w (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunion : (S.filter fun w => G v w) ∪ (S.filter fun w => G w v) = S := by
    ext w
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw; rcases hadj w hw with h | h <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩]
  rw [← card_union_of_disjoint hdisj, hunion]

open scoped Classical in
/-- Every clean extremizer on a balanced complete tripartite shadow `K_{n,n,n}`
is `n`-out - regular and arc - isomorphic to `ferrersTri lam lam lam` for a single
self - conjugate Ferrers diagram `lam` inside an `n × n` square. -/
theorem balanced_mul3_self_conjugate_ferrers {n : ℕ} (G : Fin (3 * n) → Fin (3 * n) → Prop) (p :
    Fin (3 * n) → Fin 3) (ho : oriented G) (hc : clean G) (hp : Balanced p) (ht : Tripartite G p)
    (he : 2 * (FDF (3 * n) G).card = fdfExactBound2 (3 * n)) : (∀ v : Fin (3 * n), deg G univ v =
    n) ∧ ∃ (lam : Fin n → ℕ) (e : Fin (3 * n) ≃ Fin n ⊕ (Fin n ⊕ Fin n)), IsSelfConjFerrers n lam
    ∧ ∀ u v : Fin (3 * n), G u v ↔ ferrersTri lam lam lam (e u) (e v) := by
  have hreg := balanced_mul3_out_regular G p ho hc hp ht he
  obtain ⟨hnest, _⟩ := (balanced_structure_iff ho hp ht).mp ⟨hc, he⟩
  refine ⟨hreg, ?_⟩
  let A : Finset (Fin (3 * n)) := univ.filter fun v => p v = 0
  let B : Finset (Fin (3 * n)) := univ.filter fun v => p v = 1
  let C : Finset (Fin (3 * n)) := univ.filter fun v => p v = 2
  have hAc : A.card = n := by rw [hp 0]; unfold partSize; omega
  have hBc : B.card = n := by rw [hp 1]; unfold partSize; omega
  have hCc : C.card = n := by rw [hp 2]; unfold partSize; omega
  have htcl : TripartiteClasses G A B C := tripartiteClasses_of_tripartite ht
  let rA : Fin (3 * n) → ℕ := fun a => (C.filter fun c => G a c).card
  let rB : Fin (3 * n) → ℕ := fun b => (A.filter fun a => G b a).card
  let rC : Fin (3 * n) → ℕ := fun c => (B.filter fun b => G c b).card
  obtain ⟨φA, hantiA⟩ := exists_antitone_equiv A hAc rA
  obtain ⟨φB, hantiB⟩ := exists_antitone_equiv B hBc rB
  obtain ⟨φC, hantiC⟩ := exists_antitone_equiv C hCc rC
  let r : Fin n → ℕ := fun i => rA (φA i).val
  let s : Fin n → ℕ := fun j => rB (φB j).val
  let u : Fin n → ℕ := fun l => rC (φC l).val
  -- Out-degree = `n` equates in-degree from previous part with out-degree into next part
  have hdeg_card : ∀ (S : Finset (Fin (3 * n))) (v : Fin (3 * n)),
      deg G S v = ((S.filter fun w => G v w).card : ℤ) := by
    intro S v
    unfold deg bit
    rw [sum_boole]
  have hBA_deg : ∀ a ∈ A, (B.filter fun b => G b a).card = rA a := by
    intro a ha
    have hsp := htcl.deg_split a
    rw [hreg a, deg_eq_zero_of_none (fun x hx hg => htcl.indepA ha hx (.inl hg)),
      hdeg_card B a, hdeg_card C a] at hsp
    have hps := oriented_adjacent_counts ho B a (fun b hb => htcl.adjAB ha hb)
    rw [hBc] at hps
    dsimp [rA]; omega
  have hCB_deg : ∀ b ∈ B, (C.filter fun c => G c b).card = rB b := by
    intro b hb
    have hsp := htcl.deg_split b
    rw [hreg b, deg_eq_zero_of_none (fun x hx hg => htcl.indepB hb hx (.inl hg)),
      hdeg_card A b, hdeg_card C b] at hsp
    have hps := oriented_adjacent_counts ho C b (fun c hc => htcl.adjBC hb hc)
    rw [hCc] at hps
    dsimp [rB]; omega
  have hAC_deg : ∀ c ∈ C, (A.filter fun a => G a c).card = rC c := by
    intro c hc
    have hsp := htcl.deg_split c
    rw [hreg c, deg_eq_zero_of_none (fun x hx hg => htcl.indepC hc hx (.inl hg)),
      hdeg_card A c, hdeg_card B c] at hsp
    have hps := oriented_adjacent_counts ho A c (fun a ha => Or.symm (htcl.adjAC ha hc))
    rw [hAc] at hps
    dsimp [rC]; omega
  -- Exact Ferrers form on all three cross boards
  have hBA : ∀ (i j : Fin n), G (φB j).val (φA i).val ↔ j.val < r i := by
    intro i j
    rw [sorted_board hnest 1 0 (by decide) B A rfl rfl φB hantiB j (φA i).val (φA i).property]
    rw [hBA_deg (φA i).val (φA i).property]
  have hCB : ∀ (j l : Fin n), G (φC l).val (φB j).val ↔ l.val < s j := by
    intro j l
    rw [sorted_board hnest 2 1 (by decide) C B rfl rfl φC hantiC l (φB j).val (φB j).property]
    rw [hCB_deg (φB j).val (φB j).property]
  have hAC : ∀ (l i : Fin n), G (φA i).val (φC l).val ↔ i.val < u l := by
    intro l i
    rw [sorted_board hnest 0 2 (by decide) A C rfl rfl φA hantiA i (φC l).val (φC l).property]
    rw [hAC_deg (φC l).val (φC l).property]
  -- Three-cycle of conjugates forces `r = s = u = ferrersConj r`
  have hs_eq : ∀ j : Fin n, s j = ferrersConj r j := by
    intro j
    dsimp [s, rB, ferrersConj]
    refine Finset.card_bij (fun a ha => φA.symm ⟨a, (mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haA, hba⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hBA]
      simpa using hba
    · intro a₁ ha₁ a₂ ha₂ h
      have := congrArg (fun k => (φA k).val) h
      simpa using this
    · intro i hi
      refine ⟨(φA i).val, mem_filter.mpr ⟨(φA i).property, (hBA i j).mpr (mem_filter.mp hi).2⟩, ?_⟩
      simp
  have hu_eq : ∀ l : Fin n, u l = ferrersConj s l := by
    intro l
    dsimp [u, rC, ferrersConj]
    refine Finset.card_bij (fun b hb => φB.symm ⟨b, (mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbB, hcb⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hCB]
      simpa using hcb
    · intro b₁ hb₁ b₂ hb₂ h
      have := congrArg (fun k => (φB k).val) h
      simpa using this
    · intro j hj
      refine ⟨(φB j).val, mem_filter.mpr ⟨(φB j).property, (hCB j l).mpr (mem_filter.mp hj).2⟩, ?_⟩
      simp
  have hr_eq : ∀ i : Fin n, r i = ferrersConj u i := by
    intro i
    dsimp [r, rA, ferrersConj]
    refine Finset.card_bij (fun c hc => φC.symm ⟨c, (mem_filter.mp hc).1⟩) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcC, hac⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hAC]
      simpa using hac
    · intro c₁ hc₁ c₂ hc₂ h
      have := congrArg (fun k => (φC k).val) h
      simpa using this
    · intro l hl
      refine ⟨(φC l).val, mem_filter.mpr ⟨(φC l).property, (hAC l i).mpr (mem_filter.mp hl).2⟩, ?_⟩
      simp
  have hr_le : ∀ i : Fin n, r i ≤ n := fun i =>
    (card_filter_le C _).trans (le_of_eq hCc)
  have hu_eq_r : u = r := by
    funext l
    rw [hu_eq l]
    have hs_fun : s = ferrersConj r := funext hs_eq
    rw [hs_fun, ferrersConj_involutive hantiA hr_le]
  have hr_self : ∀ i : Fin n, ferrersConj r i = r i := by
    intro i
    have := hr_eq i
    rw [hu_eq_r] at this
    exact this.symm
  have hs_eq_r : s = r := funext fun j => (hs_eq j).trans (hr_self j)
  -- Assemble the vertex equivalence `e : Fin (3 * n) ≃ Fin n ⊕ (Fin n ⊕ Fin n)`
  let toSum : Fin (3 * n) → Fin n ⊕ (Fin n ⊕ Fin n) := fun v =>
    if h0 : v ∈ A then .inl (φA.symm ⟨v, h0⟩)
    else if h1 : v ∈ B then .inr (.inl (φB.symm ⟨v, h1⟩))
    else .inr (.inr (φC.symm ⟨v, by
      have hv : v ∈ A ∪ B ∪ C := by rw [← htcl.1]; exact mem_univ v
      rcases mem_union.mp hv with hAB | hC
      · rcases mem_union.mp hAB with h | h
        · exact False.elim (h0 h)
        · exact False.elim (h1 h)
      · exact hC⟩))
  let ofSum : Fin n ⊕ (Fin n ⊕ Fin n) → Fin (3 * n)
    | .inl i => (φA i).val
    | .inr (.inl j) => (φB j).val
    | .inr (.inr l) => (φC l).val
  have hleft : Function.LeftInverse ofSum toSum := by
    intro v
    dsimp [toSum]
    split_ifs <;> simp [ofSum]
  have hright : Function.RightInverse ofSum toSum := by
    rintro (i | j | l)
    · simp [ofSum, toSum, (φA i).property]
    · have hnotA : (φB j).val ∉ A := disjoint_right.mp htcl.2.1 (φB j).property
      simp [ofSum, toSum, hnotA, (φB j).property]
    · have hnotA : (φC l).val ∉ A := fun h =>
        disjoint_left.mp htcl.2.2.1 (mem_union_left B h) (φC l).property
      have hnotB : (φC l).val ∉ B := fun h =>
        disjoint_left.mp htcl.2.2.1 (mem_union_right A h) (φC l).property
      simp [ofSum, toSum, hnotA, hnotB]
  let e : Fin (3 * n) ≃ Fin n ⊕ (Fin n ⊕ Fin n) := ⟨toSum, ofSum, hleft, hright⟩
  refine ⟨r, e, ⟨hantiA, hr_le, hr_self⟩, ?_⟩
  intro x y
  have hx : x = ofSum (e x) := (hleft x).symm
  have hy : y = ofSum (e y) := (hleft y).symm
  conv_lhs => rw [hx, hy]
  -- Now case-split on `e x` and `e y`
  have hAB_fwd : ∀ i j : Fin n, G (φA i).val (φB j).val ↔ r i ≤ j.val := by
    intro i j
    constructor
    · intro h
      by_contra hlt
      exact ho.2 (φA i).val (φB j).val h ((hBA i j).mpr (by omega))
    · intro hle
      exact (htcl.adjAB (φA i).property (φB j).property).resolve_right (fun h => by
        have := (hBA i j).mp h; omega)
  have hBC_fwd : ∀ j l : Fin n, G (φB j).val (φC l).val ↔ r j ≤ l.val := by
    intro j l
    have hcb' : G (φC l).val (φB j).val ↔ l.val < r j := by rw [← hs_eq_r]; exact hCB j l
    constructor
    · intro h
      by_contra hlt
      exact ho.2 (φB j).val (φC l).val h (hcb'.mpr (by omega))
    · intro hle
      exact (htcl.adjBC (φB j).property (φC l).property).resolve_right (fun h => by
        have := hcb'.mp h; omega)
  have hCA_fwd : ∀ l i : Fin n, G (φC l).val (φA i).val ↔ r l ≤ i.val := by
    intro l i
    have hac' : G (φA i).val (φC l).val ↔ i.val < r l := by rw [← hu_eq_r]; exact hAC l i
    constructor
    · intro h
      by_contra hlt
      exact ho.2 (φC l).val (φA i).val h (hac'.mpr (by omega))
    · intro hle
      exact (Or.symm (htcl.adjAC (φA i).property (φC l).property)).resolve_right (fun h => by
        have := hac'.mp h; omega)
  rcases e x with i | j | l <;> rcases e y with i' | j' | l' <;>
    simp only [ofSum, ferrersTri]
  · exact iff_of_false (fun h => htcl.indepA (φA i).property (φA i').property (.inl h)) id
  · exact hAB_fwd i j'
  · rw [← hu_eq_r]; exact hAC l' i
  · exact hBA i' j
  · exact iff_of_false (fun h => htcl.indepB (φB j).property (φB j').property (.inl h)) id
  · exact hBC_fwd j l'
  · exact hCA_fwd l i'
  · rw [← hs_eq_r]; exact hCB j' l
  · exact iff_of_false (fun h => htcl.indepC (φC l).property (φC l').property (.inl h)) id

open scoped Classical in
/-- Conversely, every self-conjugate Ferrers diagram `lam` inside an `n × n` square
generates a clean, `n`-out - regular balanced `K_{n, n, n}` extremizer attaining
`2 |FDF(G)| = fdfExactBound2 (3 * n)`. -/
theorem selfConjFerrers_is_extremizer {n : ℕ} {lam : Fin n → ℕ}
    (hlam : IsSelfConjFerrers n lam) :
    let G := ferrersOnFin (by omega : n + n + n = 3 * n) lam lam lam
    oriented G ∧ clean G ∧
    (∃ p : Fin (3 * n) → Fin 3, Balanced p ∧ Tripartite G p) ∧
    (∀ v : Fin (3 * n), deg G univ v = n) ∧
    2 * (FDF (3 * n) G).card = fdfExactBound2 (3 * n) := by
  have hsum : n + n + n = 3 * n := by omega
  obtain ⟨ho, hc, htri, hA, hB, hC, hdef⟩ :=
    ferrersOnFin_props hsum hlam.1 hlam.1 hlam.1
  let G := ferrersOnFin hsum lam lam lam
  have hdeg_tri : ∀ z : Fin n ⊕ (Fin n ⊕ Fin n), deg (ferrersTri lam lam lam) univ z = n := by
    have hge_card : ∀ m : ℕ, m ≤ n →
        ((univ : Finset (Fin n)).filter fun k => m ≤ k.val).card = n - m := by
      intro m hm
      have hdisj : Disjoint (univ.filter fun k : Fin n => k.val < m)
          (univ.filter fun k : Fin n => m ≤ k.val) := by
        rw [disjoint_left]; intro k h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hunion : (univ.filter fun k : Fin n => k.val < m) ∪ (univ.filter fun k : Fin n => m
        ≤ k.val) = univ := by
        ext k; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      have htot := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, card_fin_filter_lt hm, card_univ, Fintype.card_fin] at htot
      omega
    have hsplit : ∀ z : Fin n ⊕ (Fin n ⊕ Fin n),
        deg (ferrersTri lam lam lam) univ z =
          ((univ.filter fun i : Fin n => ferrersTri lam lam lam z (.inl i)).card : ℤ) +
          ((univ.filter fun j : Fin n => ferrersTri lam lam lam z (.inr (.inl j))).card : ℤ) +
          ((univ.filter fun l : Fin n => ferrersTri lam lam lam z (.inr (.inr l))).card : ℤ) := by
      intro z
      unfold deg
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      unfold bit
      simp only [sum_boole]
      omega
    rintro (i | j | l)
    · rw [hsplit (.inl i)]
      have h0 : (univ.filter fun i' : Fin n => ferrersTri lam lam lam (.inl i)
        (.inl i')).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro _ _; simp [ferrersTri]
      have h1 : (univ.filter fun j : Fin n => ferrersTri lam lam lam (.inl i) (.inr
        (.inl j))).card = n - lam i :=
        (congrArg Finset.card (by ext k; rw [mem_filter, mem_filter]; simp [ferrersTri])).trans
          (hge_card (lam i) (hlam.2.1 i))
      have h2 : (univ.filter fun l : Fin n => ferrersTri lam lam lam (.inl i) (.inr
        (.inr l))).card = lam i :=
        (congrArg Finset.card (by ext k; rw [mem_filter, mem_filter]; simp [ferrersTri])).trans
          (hlam.2.2 i)
      rw [h0, h1, h2]
      have := hlam.2.1 i; omega
    · rw [hsplit (.inr (.inl j))]
      have h0 : (univ.filter fun j' : Fin n => ferrersTri lam lam lam (.inr (.inl j)) (.inr
        (.inl j'))).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro _ _; simp [ferrersTri]
      have h1 : (univ.filter fun i : Fin n => ferrersTri lam lam lam (.inr (.inl j))
        (.inl i)).card = lam j :=
        (congrArg Finset.card (by ext k; rw [mem_filter, mem_filter]; simp [ferrersTri])).trans
          (hlam.2.2 j)
      have h2 : (univ.filter fun l : Fin n => ferrersTri lam lam lam (.inr (.inl j)) (.inr
        (.inr l))).card = n - lam j :=
        (congrArg Finset.card (by ext k; rw [mem_filter, mem_filter]; simp [ferrersTri])).trans
          (hge_card (lam j) (hlam.2.1 j))
      rw [h0, h1, h2]
      have := hlam.2.1 j; omega
    · rw [hsplit (.inr (.inr l))]
      have h0 : (univ.filter fun l' : Fin n => ferrersTri lam lam lam (.inr (.inr l)) (.inr
        (.inr l'))).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro _ _; simp [ferrersTri]
      have h1 : (univ.filter fun i : Fin n => ferrersTri lam lam lam (.inr (.inr l))
        (.inl i)).card = n - lam l :=
        (congrArg Finset.card (by ext k; rw [mem_filter, mem_filter]; simp [ferrersTri])).trans
          (hge_card (lam l) (hlam.2.1 l))
      have h2 : (univ.filter fun j : Fin n => ferrersTri lam lam lam (.inr (.inr l)) (.inr
        (.inl j))).card = lam l :=
        (congrArg Finset.card (by ext k; rw [mem_filter, mem_filter]; simp [ferrersTri])).trans
          (hlam.2.2 l)
      rw [h0, h1, h2]
      have := hlam.2.1 l; omega
  have hreg : ∀ v : Fin (3 * n), deg G univ v = n := by
    intro v
    have hdeg_eq : deg G univ v = deg (ferrersTri lam lam lam) univ (equivSum3 hsum v) := by
      unfold deg G ferrersOnFin
      exact Fintype.sum_equiv (equivSum3 hsum) _ _ (fun _ => rfl)
    rw [hdeg_eq, hdeg_tri]
  obtain ⟨p, hp, htp⟩ := balanced_of_classes htri (by omega) (by omega) (by omega)
  have hF : 2 * (FDF (3 * n) G).card = fdfExactBound2 (3 * n) := by
    rw [balanced_equality_iff ho hp htp]
    intro v
    left
    have hh : high (3 * n) = n := by unfold high; omega
    rw [hh, hreg v]
  exact ⟨ho, hc, ⟨p, hp, htp⟩, hreg, hF⟩

private abbrev SelfConjFerrersDiagram (n : ℕ) :=
  { lam : Fin n → Fin (n + 1) // IsSelfConjFerrers n (fun i => (lam i).val) }

open scoped Classical in
private def extendFullFerrers {n : ℕ} (y : SelfConjFerrersDiagram n) :
    Fin (n + 1) → Fin (n + 2) :=
  Fin.cases ⟨n + 1, by omega⟩ (fun i => ⟨(y.val i).val + 1, by have := (y.val i).isLt; omega⟩)

open scoped Classical in
private def extendShortFerrers {n : ℕ} (y : SelfConjFerrersDiagram n) :
    Fin (n + 1) → Fin (n + 2) :=
  Fin.lastCases ⟨0, by omega⟩ (fun i => ⟨(y.val i).val, by have := (y.val i).isLt; omega⟩)

private theorem last_or_castSucc {n : ℕ} (i : Fin (n + 1)) :
    i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc :=
  if h : i = Fin.last n then Or.inl h
  else Or.inr (let ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr h; ⟨j, hj.symm⟩)

open scoped Classical in
private def extendFerrers {n : ℕ} : Bool × SelfConjFerrersDiagram n →
    SelfConjFerrersDiagram (n + 1) := fun p =>
  match p with
  | (true, y) =>
    ⟨extendFullFerrers y, by
      refine ⟨?_, fun i => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp [extendFullFerrers]
        · simp only [extendFullFerrers, Fin.cases_succ]; have := (y.val j).isLt; omega, ?_⟩
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact le_rfl
        · simp only [extendFullFerrers, Fin.cases_zero, Fin.cases_succ]
          have := (y.val j').isLt
          omega
        · exfalso; exact Fin.not_le.mpr (Fin.succ_pos i') hij
        · simp only [extendFullFerrers, Fin.cases_succ]
          have hle : (y.val j').val ≤ (y.val i').val := y.property.1 (Fin.succ_le_succ_iff.mp hij)
          omega
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · dsimp only [ferrersConj]
          have hall : (univ.filter fun j : Fin (n + 1) => (0 : ℕ) <
            (extendFullFerrers y j).val) = univ := by
            ext j
            simp only [mem_filter, mem_univ, true_and, iff_true]
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
            · simp [extendFullFerrers]
            · simp [extendFullFerrers]
          rw [Fin.val_zero, hall, card_univ, Fintype.card_fin]
          simp [extendFullFerrers]
        · dsimp only [ferrersConj]
          have h0m : (0 : Fin (n + 1)) ∈
              univ.filter (fun j : Fin (n + 1) => i'.succ.val < (extendFullFerrers y j).val) := by
            refine mem_filter.mpr ⟨mem_univ 0, ?_⟩
            simp only [extendFullFerrers, Fin.cases_zero]; exact i'.succ.isLt
          rw [← card_erase_add_one h0m]
          have hyconj : ferrersConj (fun k => (y.val k).val) i' = (y.val i').val :=
              y.property.2.2 i'
          conv_rhs => simp only [extendFullFerrers, Fin.cases_succ]
          rw [← hyconj]
          unfold ferrersConj
          congr 1
          symm
          refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
          · intro j hj
            refine mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            have hlt := (mem_filter.mp hj).2
            dsimp only at hlt
            simp only [extendFullFerrers, Fin.cases_succ, Fin.val_succ]; omega
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro k hk
            obtain ⟨hk0, hkf⟩ := mem_erase.mp hk
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
            refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            have hlt := (mem_filter.mp hkf).2
            dsimp only
            simp only [extendFullFerrers, Fin.cases_succ, Fin.val_succ] at hlt; omega⟩
  | (false, y) =>
    ⟨extendShortFerrers y, by
      refine ⟨?_, fun i => by
        rcases last_or_castSucc i with rfl | ⟨j, rfl⟩
        · simp [extendShortFerrers]
        · simp only [extendShortFerrers, Fin.lastCases_castSucc]; have := (y.val j).isLt; omega, ?_⟩
      · intro i j hij
        rcases last_or_castSucc i with rfl | ⟨i', rfl⟩ <;>
          rcases last_or_castSucc j with rfl | ⟨j', rfl⟩
        · exact le_rfl
        · exfalso; exact Fin.not_le.mpr (Fin.castSucc_lt_last j') hij
        · simp only [extendShortFerrers, Fin.lastCases_last, Fin.lastCases_castSucc]; omega
        · simp only [extendShortFerrers, Fin.lastCases_castSucc]
          exact y.property.1 (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i
        rcases last_or_castSucc i with rfl | ⟨i', rfl⟩
        · dsimp only [ferrersConj]
          conv_rhs => simp only [extendShortFerrers, Fin.lastCases_last]
          rw [card_eq_zero, filter_eq_empty_iff]
          intro j _
          rcases last_or_castSucc j with rfl | ⟨j', rfl⟩
          · simp [extendShortFerrers]
          · simp only [extendShortFerrers, Fin.lastCases_castSucc, Fin.val_last]
            have := (y.val j').isLt; omega
        · dsimp only [ferrersConj]
          have hyconj : ferrersConj (fun k => (y.val k).val) i' = (y.val i').val :=
              y.property.2.2 i'
          conv_rhs => simp only [extendShortFerrers, Fin.lastCases_castSucc]
          rw [← hyconj]
          unfold ferrersConj
          symm
          refine Finset.card_bij (fun j _ => j.castSucc) ?_ ?_ ?_
          · intro j hj
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simpa only [extendShortFerrers, Fin.lastCases_castSucc, Fin.val_castSucc] using
              (mem_filter.mp hj).2
          · intro _ _ _ _ h; exact Fin.castSucc_injective _ h
          · intro k hk
            have hlt := (mem_filter.mp hk).2
            have hne : k ≠ Fin.last n := by
              intro hlast; rw [hlast] at hlt
              simp only [extendShortFerrers, Fin.lastCases_last] at hlt; omega
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            simpa only [extendShortFerrers, Fin.lastCases_castSucc, Fin.val_castSucc] using hlt⟩

open scoped Classical in
/-- Exact count of self-conjugate Ferrers diagrams inside an `n × n` square:
there are precisely `2 ^ n` such diagrams. -/
theorem card_selfConjFerrers :
    ∀ n : ℕ,
      Fintype.card { lam : Fin n → Fin (n + 1) // IsSelfConjFerrers n (fun i =>
        (lam i).val) } = 2 ^ n
  | 0 => by
    have : Unique { lam : Fin 0 → Fin 1 // IsSelfConjFerrers 0 (fun i => (lam i).val) } :=
      { default := ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    rw [pow_zero]
    exact Fintype.card_unique
  | n + 1 => by
    have hlast_zero : ∀ x : SelfConjFerrersDiagram (n + 1),
        (x.val 0).val ≤ n → (x.val (Fin.last n)).val = 0 := by
      intro x h0
      have hconj : ferrersConj (fun i => (x.val i).val) (Fin.last n) = (x.val (Fin.last n)).val :=
        x.property.2.2 (Fin.last n)
      rw [← hconj]
      unfold ferrersConj
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      have hi : (x.val i).val ≤ (x.val 0).val := x.property.1 (Fin.zero_le i)
      simp only [Fin.val_last]; omega
    have hpos_of_full : ∀ x : SelfConjFerrersDiagram (n + 1),
        (x.val 0).val = n + 1 → ∀ i : Fin (n + 1), 1 ≤ (x.val i).val := by
      intro x h0 i
      have hconj : ferrersConj (fun j => (x.val j).val) i = (x.val i).val := x.property.2.2 i
      rw [← hconj]
      unfold ferrersConj
      have h0mem : (0 : Fin (n + 1)) ∈ univ.filter (fun j : Fin (n + 1) => i.val <
        (x.val j).val) := by
        refine mem_filter.mpr ⟨mem_univ 0, ?_⟩
        rw [h0]; exact i.isLt
      exact card_pos.mpr ⟨0, h0mem⟩
    let toPair : SelfConjFerrersDiagram (n + 1) → Bool × SelfConjFerrersDiagram n := fun x =>
      if hfull : (x.val 0).val = n + 1 then
        (true, ⟨fun i => ⟨(x.val i.succ).val - 1, by have := (x.val i.succ).isLt; omega⟩, by
          refine ⟨?_, fun i => by dsimp only; have := (x.val i.succ).isLt; omega, ?_⟩
          · intro i j hij
            have hle : (x.val j.succ).val ≤ (x.val i.succ).val :=
                x.property.1 (Fin.succ_le_succ_iff.mpr hij)
            dsimp only; omega
          · intro i
            dsimp only
            have hpos := hpos_of_full x hfull i.succ
            have hconj : ferrersConj (fun j => (x.val j).val) i.succ = (x.val i.succ).val :=
              x.property.2.2 i.succ
            unfold ferrersConj at hconj ⊢
            have hcard : (univ.filter fun j : Fin n => i.val < (x.val j.succ).val - 1).card + 1 =
                (univ.filter fun j : Fin (n + 1) => i.succ.val < (x.val j).val).card := by
              have h0m : (0 : Fin (n + 1)) ∈
                  univ.filter (fun j : Fin (n + 1) => i.succ.val < (x.val j).val) := by
                refine mem_filter.mpr ⟨mem_univ 0, ?_⟩
                rw [hfull]; exact i.succ.isLt
              rw [← card_erase_add_one h0m]
              congr 1
              refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
              · intro j hj
                have hlt := (mem_filter.mp hj).2
                refine mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
                simp only [Fin.val_succ]; omega
              · intro _ _ _ _ h; exact Fin.succ_injective _ h
              · intro k hk
                obtain ⟨hk0, hkf⟩ := mem_erase.mp hk
                obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
                refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
                have hlt := (mem_filter.mp hkf).2
                simp only [Fin.val_succ] at hlt; omega
            dsimp only at hconj ⊢
            omega⟩)
      else
        (false, ⟨fun i => ⟨(x.val i.castSucc).val, by
            have hi : (x.val i.castSucc).val ≤ (x.val 0).val := x.property.1 (Fin.zero_le _)
            have hlt := (x.val 0).isLt; omega⟩, by
          refine ⟨?_, fun i => by
            dsimp only
            have hi : (x.val i.castSucc).val ≤ (x.val 0).val := x.property.1 (Fin.zero_le _)
            have hlt := (x.val 0).isLt; omega, ?_⟩
          · intro i j hij
            exact x.property.1 (Fin.castSucc_le_castSucc_iff.mpr hij)
          · intro i
            dsimp only
            have hconj : ferrersConj (fun j => (x.val j).val) i.castSucc = (x.val i.castSucc).val :=
              x.property.2.2 i.castSucc
            have h0le : (x.val 0).val ≤ n := by have := (x.val 0).isLt; omega
            have hl0 := hlast_zero x h0le
            rw [← hconj]
            unfold ferrersConj
            refine Finset.card_bij (fun j _ => j.castSucc) ?_ ?_ ?_
            · intro j hj
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
            · intro _ _ _ _ h; exact Fin.castSucc_injective _ h
            · intro k hk
              have hlt := (mem_filter.mp hk).2
              have hkne : k ≠ Fin.last n := by
                intro heq; subst heq; dsimp only at hlt; rw [hl0] at hlt; omega
              obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hkne
              exact ⟨j, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩⟩)
    have hleft : Function.LeftInverse extendFerrers toPair := by
      intro x
      dsimp only [toPair]
      split_ifs with hfull
      · apply Subtype.ext; funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact Fin.ext (by simp [extendFerrers, extendFullFerrers, hfull])
        · have hpos := hpos_of_full x hfull i'.succ
          exact Fin.ext (by simp only [extendFerrers, extendFullFerrers, Fin.cases_succ]; omega)
      · apply Subtype.ext; funext i
        rcases last_or_castSucc i with rfl | ⟨i', rfl⟩
        · have h0le : (x.val 0).val ≤ n := by have := (x.val 0).isLt; omega
          exact Fin.ext (by simp only [extendFerrers, extendShortFerrers, Fin.lastCases_last]; exact
            (hlast_zero x h0le).symm)
        · exact Fin.ext (by simp only [extendFerrers, extendShortFerrers, Fin.lastCases_castSucc])
    have hright : Function.RightInverse extendFerrers toPair := by
      rintro ⟨b, y⟩
      cases b
      · have hnotfull : ¬((extendFerrers (false, y)).val 0).val = n + 1 := by
          dsimp only [extendFerrers, extendShortFerrers]
          cases n with
          | zero =>
            have h0 : (0 : Fin 1) = Fin.last 0 := rfl
            rw [h0, Fin.lastCases_last]; decide
          | succ m =>
            have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
            rw [h0]; simp only [Fin.lastCases_castSucc]
            have := (y.val 0).isLt; omega
        simp only [toPair, hnotfull, dite_false, Prod.mk.injEq, true_and]
        apply Subtype.ext; funext i
        exact Fin.ext (by simp only [extendFerrers, extendShortFerrers, Fin.lastCases_castSucc])
      · have hfull : ((extendFerrers (true, y)).val 0).val = n + 1 := by
          simp [extendFerrers, extendFullFerrers]
        simp only [toPair, hfull, dite_true, Prod.mk.injEq, true_and]
        apply Subtype.ext; funext i
        exact Fin.ext (by simp only [extendFerrers, extendFullFerrers, Fin.cases_succ]; omega)
    have heq : Fintype.card (SelfConjFerrersDiagram (n + 1)) =
        Fintype.card (Bool × SelfConjFerrersDiagram n) :=
      Fintype.card_congr ⟨toPair, extendFerrers, hleft, hright⟩
    rw [heq, Fintype.card_prod, Fintype.card_bool, card_selfConjFerrers n]
    ring

end FonDerFlaassV2
