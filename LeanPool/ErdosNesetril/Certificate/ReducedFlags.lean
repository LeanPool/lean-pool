/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.TreeGluing
public import LeanPool.ErdosNesetril.Certificate.ActiveGluing

/-! The general flags of Definition 3.3 and their reduced gluing densities.
The common type is on R and the additional positions of each flag are on X.
The sizes of these types are irrelevant to the Gram argument. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The subtype of positions marked active. -/
abbrev ActivePositions {U : Type*} (active : U → Bool) := {u // active u = true}

/-- A flag with prescribed rooted graph and statuses. Its mark lies on the
active graph. The size bounds are used when encoding the reduction as a Pattern. -/
structure RootedFlag {R : Type*} (σ : SimpleGraph R) (r : R → Bool) (X : Type*) where
  /-- The graph on the root and extension vertices. -/
  graph : SimpleGraph (R ⊕ X)
  /-- The decidable adjacency used when computing with the flag. -/
  decidableAdj : DecidableRel graph.Adj
  /-- The active status of each extension vertex. -/
  active : X → Bool
  rootMatches : graph.comap (rootIn X) = σ
  /-- The distinguished edge expressed in the active-vertex subtype. -/
  mark : (ActivePositions r ⊕ ActivePositions active) × (ActivePositions r ⊕ ActivePositions active)
  markAdjacent : graph.Adj (Sum.map Subtype.val Subtype.val mark.1) (Sum.map Subtype.val
    Subtype.val mark.2)
  admissible : flagAdmissible graph (Sum.elim r active)

namespace RootedFlag

variable {R X Y V : Type*} {σ : SimpleGraph R} {r : R → Bool}

instance (F : RootedFlag σ r X) : DecidableRel F.graph.Adj := F.decidableAdj

/-- The original position indexed by a vertex of the reduced active graph. -/
def position (F : RootedFlag σ r X) :
    ActivePositions r ⊕ ActivePositions F.active → R ⊕ X :=
  Sum.map Subtype.val Subtype.val

/-- Active adjacencies and flag-specific leaf counts. The counts at newly
active positions include neighbours among the old inactive positions. -/
def activeFlag [Fintype R] [Fintype X] (F : RootedFlag σ r X) :
    ActiveFlag (ActivePositions r) (ActivePositions F.active) where
  adj u v := decide (F.graph.Adj (F.position u) (F.position v))
  mark := F.mark
  leaves v :=
    (∑ x : X, if F.active x = false ∧ F.graph.Adj (F.position v) (.inr x) then 1 else 0) +
      match v with
      | .inl _ => 0
      | .inr _ =>
        ∑ a : R, if r a = false ∧ F.graph.Adj (F.position v) (.inl a) then 1 else 0

/-- Inactive leaves whose attachment edges both belong to the type. -/
def sharedLeaves [Fintype R] [DecidableRel σ.Adj] (r : R → Bool) (a : ActivePositions r) : Nat :=
  ∑ b : R, if r b = false ∧ σ.Adj a.val b then 1 else 0

/-- Extend an active cross signature by zero on pairs with an inactive endpoint. -/
def extendCross (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool) (x : X) (y : Y) : Bool :=
  if hx : F.active x = true then
    if hy : G.active y = true then cross ⟨x, hx⟩ ⟨y, hy⟩ else false
  else false

theorem extendCross_only_active (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool) (x : X) (y : Y)
    (h : extendCross F G cross x y = true) :
    F.active x = true ∧ G.active y = true := by
  unfold extendCross at h
  split at h
  · split at h
    · exact ⟨by assumption, by assumption⟩
    · contradiction
  · contradiction

private theorem restrict_extendCross (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool)
    (x : ActivePositions F.active) (y : ActivePositions G.active) :
    extendCross F G cross x.val y.val = cross x y := by
  simp [extendCross, x.property, y.property]

variable [Fintype R] [Fintype X] [Fintype Y] [DecidableRel σ.Adj]

omit [DecidableRel σ.Adj] in
/-- Two flags of the same type have the same adjacency on shared active positions. -/
theorem agree_active (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (a b : ActivePositions r) :
    F.activeFlag.adj (.inl a) (.inl b) = G.activeFlag.adj (.inl a) (.inl b) := by
  have hh : (F.graph.comap (rootIn X)).Adj a.val b.val ↔
      (G.graph.comap (rootIn Y)).Adj a.val b.val := by rw [F.rootMatches, G.rootMatches]
  change decide (F.graph.Adj (.inl a.val) (.inl b.val)) =
    decide (G.graph.Adj (.inl a.val) (.inl b.val))
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => decide_eq_true (hh.mp (of_decide_eq_true h)),
    fun h => decide_eq_true (hh.mpr (of_decide_eq_true h))⟩

omit [DecidableRel σ.Adj] in
/-- The marks require at least two active positions. -/
theorem two_active (F : RootedFlag σ r X) :
    2 ≤ Fintype.card (ActivePositions r) + Fintype.card (ActivePositions F.active) := by
  have ne : F.mark.1 ≠ F.mark.2 := by
    intro h
    have hx := F.markAdjacent
    rw [h] at hx
    exact F.graph.irrefl hx
  let : Nontrivial (ActivePositions r ⊕ ActivePositions F.active) := ⟨⟨F.mark.1, F.mark.2, ne⟩⟩
  have h := Fintype.one_lt_card (α := ActivePositions r ⊕ ActivePositions F.active)
  rw [Fintype.card_sum] at h
  omega

variable [Nonempty R]

omit [DecidableRel σ.Adj] in
omit [Fintype R] [Fintype X] [Fintype Y] in
/-- The type's auxiliary graph decides whether any gluing is admissible. -/
theorem admissible_iff_active_cross [Finite R] [Finite Y] [Finite X] (F : RootedFlag σ r X) (G :
  RootedFlag σ r Y)
    (cross : X → Y → Bool) :
    flagAdmissible (combineGraphs F.graph G.graph (fun a b => cross a b = true))
      (Sum.elim r (Sum.elim F.active G.active)) ↔
      (statusForest σ r).IsTree ∧
        (∀ a b, cross a b = true → F.active a = true ∧ G.active b = true) := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have h := admissible_gluing_iff F.graph G.graph (fun a b => cross a b = true) r
    F.active G.active (F.rootMatches.trans G.rootMatches.symm) F.admissible G.admissible
  rwa [F.rootMatches] at h

/-- The weighted density of the pattern formed by gluing the rooted flags. -/
noncomputable def gluedDensity {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : Nat) (F : RootedFlag σ r X) (G : RootedFlag σ r Y) : ℝ := by
  classical
  exact if (statusForest σ r).IsTree then
    gluingDensity H w D (sharedLeaves (σ := σ) r) F.activeFlag G.activeFlag else 0

/-- A cross signature of the full unshared position sets that produces
an admissible gluing. -/
abbrev AdmissibleCross (F : RootedFlag σ r X) (G : RootedFlag σ r Y) :=
  {cross : X → Y → Bool //
    flagAdmissible (combineGraphs F.graph G.graph (fun a b => cross a b = true))
      (Sum.elim r (Sum.elim F.active G.active))}

/-- Reindex permitted cross-edge assignments by the equivalent finite vertex types. -/
def admissibleCrossEquiv (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (hroot : (statusForest σ r).IsTree) :
    (ActivePositions F.active → ActivePositions G.active → Bool) ≃ AdmissibleCross F G where
  toFun cross := ⟨extendCross F G cross,
    (admissible_iff_active_cross F G _).mpr ⟨hroot, extendCross_only_active F G cross⟩⟩
  invFun cross x y := cross.val x.val y.val
  left_inv cross := by
    funext x y
    exact restrict_extendCross F G cross x y
  right_inv cross := by
    apply Subtype.ext
    funext x y
    have h := ((admissible_iff_active_cross F G cross.val).mp cross.property).2 x y
    by_cases hx : F.active x = true <;> by_cases hy : G.active y = true
    · simp [extendCross, hx, hy]
    · simp [extendCross, hx, hy, Bool.eq_false_iff.mpr (fun hxy => hy (h hxy).2)]
    · simp [extendCross, hx, Bool.eq_false_iff.mpr (fun hxy => hx (h hxy).1)]
    · simp [extendCross, hx, Bool.eq_false_iff.mpr (fun hxy => hx (h hxy).1)]

/-- The original glued graph position corresponding to a reduced active vertex. -/
def gluedPosition (F : RootedFlag σ r X) (G : RootedFlag σ r Y) :
    ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active) → R ⊕ (X ⊕ Y) :=
  Sum.map Subtype.val (Sum.map Subtype.val Subtype.val)

/-- Read adjacency at the reduced active positions of a flag. -/
noncomputable def reducedAdj (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : X → Y → Bool)
    (u v : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active)) : Bool := by
  classical
  exact decide ((combineGraphs F.graph G.graph (fun a b => cross a b = true)).Adj
    (gluedPosition F G u) (gluedPosition F G v))

/-- Reduction keeps an inactive position once for each attachment to an
active position. In an admissible gluing there is exactly one attachment
per inactive component. -/
noncomputable def reducedLeaves (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : X → Y → Bool)
    (u : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active)) : Nat := by
  classical
  let active := Sum.elim r (Sum.elim F.active G.active)
  let graph := combineGraphs F.graph G.graph (fun a b => cross a b = true)
  exact ∑ v, if active v = false ∧ graph.Adj (gluedPosition F G u) v then 1 else 0

omit [DecidableRel σ.Adj] [Nonempty R] in
private theorem reducedAdj_extendCross (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool) :
    reducedAdj F G (extendCross F G cross) = glueAdj F.activeFlag G.activeFlag cross := by
  let c (a : X) (b : Y) := extendCross F G cross a b = true
  have agree := F.rootMatches.trans G.rootMatches.symm
  have hleft (u v : ActivePositions r ⊕ ActivePositions F.active) :
      reducedAdj F G (extendCross F G cross) (leftIn u) (leftIn v) = F.activeFlag.adj u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [reducedAdj, activeFlag, decide_eq_true_eq]
    have hpos (u : ActivePositions r ⊕ ActivePositions F.active) :
        gluedPosition F G (leftIn u) = combineLeft (F.position u) := by cases u <;> rfl
    rw [hpos, hpos]
    exact combine_adj_left F.graph G.graph c agree (F.position u) (F.position v)
  have hright (u v : ActivePositions r ⊕ ActivePositions G.active) :
      reducedAdj F G (extendCross F G cross) (rightIn u) (rightIn v) = G.activeFlag.adj u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [reducedAdj, activeFlag, decide_eq_true_eq]
    have hpos (u : ActivePositions r ⊕ ActivePositions G.active) :
        gluedPosition F G (rightIn u) = combineRight (G.position u) := by cases u <;> rfl
    rw [hpos, hpos]
    exact combine_adj_right F.graph G.graph c agree (G.position u) (G.position v)
  have hcross (x : ActivePositions F.active) (y : ActivePositions G.active) :
      reducedAdj F G (extendCross F G cross) (.inr (.inl x)) (.inr (.inr y)) = cross x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [reducedAdj, decide_eq_true_eq]
    change (combineGraphs F.graph G.graph c).Adj (.inr (.inl x.val)) (.inr (.inr y.val)) ↔ _
    rw [combine_adj_cross]
    change extendCross F G cross x.val y.val = true ↔ _
    rw [restrict_extendCross]
  funext u v
  rcases u with a | (b | c') <;> rcases v with a' | (b' | c'')
  · exact hleft (.inl a) (.inl a')
  · exact hleft (.inl a) (.inr b')
  · exact hright (.inl a) (.inr c'')
  · exact hleft (.inr b) (.inl a')
  · exact hleft (.inr b) (.inr b')
  · exact hcross b c''
  · exact hright (.inr c') (.inl a')
  · apply Bool.eq_iff_iff.mpr
    have h := Bool.eq_iff_iff.mp (hcross b' c')
    simp only [reducedAdj, glueAdj, decide_eq_true_eq] at h ⊢
    rw [SimpleGraph.adj_comm _ (u := gluedPosition F G (.inr (.inr c')))]
    exact h
  · exact hright (.inr c') (.inr c'')

private theorem sum_indicator_congr {U : Type*} [Fintype U] (p q : U → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ u, p u ↔ q u) :
    (∑ u, if p u then 1 else 0 : Nat) = ∑ u, if q u then 1 else 0 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hp : p u
  · simp [hp, (h u).mp hp]
  · have hq : ¬q u := fun hq => hp ((h u).mpr hq)
    simp [hp, hq]

omit [Nonempty R] in
private theorem reducedLeaves_extendCross (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool) :
    reducedLeaves F G (extendCross F G cross) =
      glueLeaves (sharedLeaves (σ := σ) r) F.activeFlag G.activeFlag := by
  classical
  let c (a : X) (b : Y) := extendCross F G cross a b = true
  have agree := F.rootMatches.trans G.rootMatches.symm
  have hl (u v : R ⊕ X) : (combineGraphs F.graph G.graph c).Adj (combineLeft u) (combineLeft v)
    ↔ F.graph.Adj u v :=
    combine_adj_left F.graph G.graph c agree u v
  have hr (u v : R ⊕ Y) : (combineGraphs F.graph G.graph c).Adj (combineRight u) (combineRight
    v) ↔ G.graph.Adj u v :=
    combine_adj_right F.graph G.graph c agree u v
  have hc (x : X) (y : Y) : (combineGraphs F.graph G.graph c).Adj (.inr (.inl x)) (.inr (.inr
    y)) ↔ c x y :=
    combine_adj_cross F.graph G.graph c x y
  have hzR (x : X) (y : Y) : ¬ (G.active y = false ∧ c x y) := by
    rintro ⟨hy, he⟩
    have := (extendCross_only_active F G cross x y he).2
    simp_all
  have hzL (x : X) (y : Y) : ¬ (F.active x = false ∧ c x y) := by
    rintro ⟨hx, he⟩
    have := (extendCross_only_active F G cross x y he).1
    simp_all
  funext u
  simp only [reducedLeaves, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rcases u with a | (x | y)
  · have hroot (b : R) : F.graph.Adj (.inl a.val) (.inl b) ↔ σ.Adj a.val b :=
      Iff.of_eq (congrArg (fun L : SimpleGraph R => L.Adj a.val b) F.rootMatches)
    change ((∑ b : R, if _ ∧ (combineGraphs F.graph G.graph c).Adj (combineLeft (.inl a.val))
      (combineLeft (.inl b)) then _ else _) +
      ((∑ u : X, if _ ∧ (combineGraphs F.graph G.graph c).Adj (combineLeft (.inl a.val))
        (combineLeft (.inr u)) then _ else _) +
        ∑ v : Y, if _ ∧ (combineGraphs F.graph G.graph c).Adj (combineRight (.inl a.val))
          (combineRight (.inr v)) then _ else _)) = _
    simp only [hl, hr, hroot, glueLeaves, sharedLeaves, activeFlag, position, Sum.map_inl,
      add_zero, add_assoc]
    exact congrArg₂ (· + ·) (sum_indicator_congr _ _ fun _ => Iff.rfl)
      (congrArg₂ (· + ·) (sum_indicator_congr _ _ fun _ => Iff.rfl)
        (sum_indicator_congr _ _ fun _ => Iff.rfl))
  · change ((∑ b : R, if _ ∧ (combineGraphs F.graph G.graph c).Adj (combineLeft (.inr x.val))
      (combineLeft (.inl b)) then _ else _) +
      ((∑ u : X, if _ ∧ (combineGraphs F.graph G.graph c).Adj (combineLeft (.inr x.val))
        (combineLeft (.inr u)) then _ else _) +
        ∑ v : Y, if _ ∧ (combineGraphs F.graph G.graph c).Adj (.inr (.inl x.val))
          (.inr (.inr v)) then _ else _)) = _
    simp only [hl, hc, hzR, ite_false, Finset.sum_const_zero, zero_add,
      glueLeaves, activeFlag, position, Sum.map_inr, add_comm]
    exact congrArg₂ (· + ·) (sum_indicator_congr _ _ fun _ => Iff.rfl)
      (sum_indicator_congr _ _ fun _ => Iff.rfl)
  · change ((∑ b : R, if _ ∧ (combineGraphs F.graph G.graph c).Adj (combineRight (.inr y.val))
      (combineRight (.inl b)) then _ else _) +
      ((∑ u : X, if _ ∧ (combineGraphs F.graph G.graph c).Adj (.inr (.inr y.val))
        (.inr (.inl u)) then _ else _) +
        ∑ v : Y, if _ ∧ (combineGraphs F.graph G.graph c).Adj (combineRight (.inr y.val))
          (combineRight (.inr v)) then _ else _)) = _
    have hc' (x : X) : (combineGraphs F.graph G.graph c).Adj (.inr (.inr y.val)) (.inr (.inl x)) ↔
        c x y.val := ((combineGraphs F.graph G.graph c).adj_comm
          (u := .inr (.inr y.val)) (v := .inr (.inl x))).trans (hc x y.val)
    simp only [hr, hc', hzL, ite_false, Finset.sum_const_zero, zero_add,
      glueLeaves, activeFlag, position, Sum.map_inr, add_comm]
    exact congrArg₂ (· + ·) (sum_indicator_congr _ _ fun _ => Iff.rfl)
      (sum_indicator_congr _ _ fun _ => Iff.rfl)

/-- The matrix entry as a sum of the densities of all admissible labelled
gluings, using the active positions and attachment counts of each reduction. -/
noncomputable def labelledGluingDensity {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : Nat)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y) : ℝ := by
  classical
  exact ∑ cross : AdmissibleCross F G,
    density H w D (reducedAdj F G cross.val) (Prod.map leftIn leftIn F.mark)
      (Prod.map rightIn rightIn G.mark) (reducedLeaves F G cross.val)

theorem labelledGluingDensity_eq {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (w : Edge H → ℝ) (D : Nat)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y) :
    labelledGluingDensity H w D F G = gluedDensity H w D F G := by
  classical
  by_cases hroot : (statusForest σ r).IsTree
  · simp only [gluedDensity, hroot, ite_true, labelledGluingDensity, gluingDensity]
    symm
    apply Fintype.sum_equiv (admissibleCrossEquiv F G hroot)
    intro cross
    change _ = density H w D (reducedAdj F G (extendCross F G cross)) _
      _ (reducedLeaves F G (extendCross F G cross))
    rw [reducedAdj_extendCross, reducedLeaves_extendCross]
    rfl
  · have : IsEmpty (AdmissibleCross F G) :=
      ⟨fun cross => hroot ((admissible_iff_active_cross F G _).mp cross.property).1⟩
    simp [gluedDensity, hroot, labelledGluingDensity]

omit [DecidableRel σ.Adj] in
/-- The Gram matrix after reducing admissible gluings of flags of the same type. -/
theorem densityMatrix_posSemidef {I : Type*} [Finite I] (X : I → Type*)
    [∀ i, Fintype (X i)] {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : Nat) (flags : ∀ i, RootedFlag σ r (X i))
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    (Matrix.of fun i j => labelledGluingDensity H w D (flags i) (flags j)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite I
  simp only [labelledGluingDensity_eq]
  classical
  by_cases hroot : (statusForest σ r).IsTree
  · simp only [gluedDensity, hroot, ite_true]
    refine gluingDensity_posSemidef H (fun i => ActivePositions (flags i).active)
      w D (sharedLeaves (σ := σ) r) (fun i => (flags i).activeFlag)
      (fun i j => agree_active (flags i) (flags j)) ?_ hD hmax hw
    intro i j
    have hi := (flags i).two_active
    omega
  · have hz : (Matrix.of fun i j => gluedDensity H w D (flags i) (flags j)) = 0 := by
      ext i j
      simp [gluedDensity, hroot]
    rw [hz]
    exact Matrix.PosSemidef.zero

end RootedFlag

end EN.Certificate
