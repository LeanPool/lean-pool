/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.FiniteReduction
public import LeanPool.ErdosNesetril.Certificate.LinearTables

/-! Produce canonical gluing coefficients with the labels used by the
general flag identity. All cross completions are computed in Lean. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

namespace RootedFlag

variable {R X Y : Type} [Fintype R] [Fintype X] [Fintype Y]
  [LinearOrder R] [LinearOrder X] [LinearOrder Y]
  {σ : SimpleGraph R} [DecidableRel σ.Adj] {r : R → Bool}

omit [DecidableRel σ.Adj] [LinearOrder R] [LinearOrder X] in
private theorem activeFlag_symm (F : RootedFlag σ r X)
    (i j : ActivePositions r ⊕ ActivePositions F.active) :
    F.activeFlag.adj i j = F.activeFlag.adj j i :=
  Bool.eq_iff_iff.mpr (by simp [activeFlag, F.graph.adj_comm (u := F.position i)])

omit [DecidableRel σ.Adj] [LinearOrder R] [LinearOrder X] in
private theorem activeFlag_loopless (F : RootedFlag σ r X)
    (i : ActivePositions r ⊕ ActivePositions F.active) : F.activeFlag.adj i i = false := by
  classical
  simp [activeFlag]

omit [DecidableRel σ.Adj] [LinearOrder R] [LinearOrder X] [LinearOrder Y] in
theorem glueAdj_symm (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool) :
    ∀ i j, glueAdj F.activeFlag G.activeFlag cross i j = glueAdj F.activeFlag G.activeFlag cross
      j i := by
  classical
  rintro (a | (b | c)) (a' | (b' | c')) <;> simp [glueAdj, activeFlag_symm]

omit [DecidableRel σ.Adj] [LinearOrder R] [LinearOrder X] [LinearOrder Y] in
theorem glueAdj_loopless (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool) :
    ∀ i, glueAdj F.activeFlag G.activeFlag cross i i = false := by
  classical
  rintro (a | (b | c)) <;> simp [glueAdj, activeFlag_loopless]

/-- Number the positions of a disjoint union by placing the left positions first. -/
def numberSum {A B : Type} [Fintype A] [Fintype B]
    (ea : A ≃ Fin (Fintype.card A)) (eb : B ≃ Fin (Fintype.card B)) :
    (A ⊕ B) ≃ Fin (Fintype.card (A ⊕ B)) :=
  ((Equiv.sumCongr ea eb).trans finSumFinEquiv).trans (finCongr Fintype.card_sum.symm)

/-- Enumerate the possible bipartite adjacency signatures between the two extension sets. -/
def allCross (A B : Type) [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B] :
    List (A → B → Bool) :=
  let e := (Equiv.prodCongr (numbering A) (numbering B)).trans finProdFinEquiv
  (signatureList (Fintype.card A * Fintype.card B)).map (fun s a b => s (e (a, b)))

private theorem allCross_nodup (A B : Type) [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder
    B] :
    (allCross A B).Nodup := by
  unfold allCross
  apply (signatureList_nodup _).map
  intro f g h
  funext i
  obtain ⟨⟨a, b⟩, rfl⟩ :=
    ((Equiv.prodCongr (numbering A) (numbering B)).trans finProdFinEquiv).surjective i
  exact congrFun (congrFun h a) b

private theorem mem_allCross (A B : Type) [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    (f : A → B → Bool) : f ∈ allCross A B := by
  let e := (Equiv.prodCongr (numbering A) (numbering B)).trans finProdFinEquiv
  let g (k : Fin (Fintype.card A * Fintype.card B)) := f (e.symm k).1 (e.symm k).2
  refine List.mem_map.mpr ⟨g, mem_signatureList g, ?_⟩
  funext a b
  change g (e (a, b)) = f a b
  simp [g]

/-- Encode the glued pattern resulting from the given cross-edge signature. -/
def glueLabel (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool) :
    Option (Σ n : Fin 6, CertifiedLabel n) :=
  finiteLabel (numberSum (numbering _) (numberSum (numbering _) (numbering _)))
    (glueAdj F.activeFlag G.activeFlag cross)
    (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
    (glueLeaves (sharedLeaves (σ := σ) r) F.activeFlag G.activeFlag)
    (glueAdj_symm F G cross) (glueAdj_loopless F G cross)

private theorem glueLabel_density {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (cross : ActivePositions F.active → ActivePositions G.active → Bool)
    (p : Σ n : Fin 6, CertifiedLabel n) (h : glueLabel F G cross = some p)
    (d : DecidableEq (ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active))) :
    tK p.2.pattern H w D =
      @density _ V inferInstance d _ H _ w D (glueAdj F.activeFlag G.activeFlag cross)
        (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
        (glueLeaves (sharedLeaves (σ := σ) r) F.activeFlag G.activeFlag) := by
  rw [Subsingleton.elim d inferInstance]
  exact finiteLabel_density H w D _ _ _ _ _ _ _ p h

/-- Enumerate the labelled gluings of flags with a tree-shaped contracted root. -/
def gluingRecipeTree (F : RootedFlag σ r X) (G : RootedFlag σ r Y) :
    Option (List (Σ n : Fin 6, CertifiedLabel n)) :=
  (allCross (ActivePositions F.active) (ActivePositions G.active)).mapM (glueLabel F G)

/-- A generic sum of canonical keys for one flag product. -/
def gluingRecipe (F : RootedFlag σ r X) (G : RootedFlag σ r Y) :
    Option (List (Σ n : Fin 6, CertifiedLabel n)) :=
  if (statusForest σ r).IsTree then gluingRecipeTree F G else some []

/-- Replay the original recipe with an explicitly executable enumeration of
each active position set. Equal enumerations give the same gluing keys. -/
def gluingRecipeWithNumbering (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (er : ActivePositions r ≃ Fin (Fintype.card (ActivePositions r)))
    (ex : ActivePositions F.active ≃ Fin (Fintype.card (ActivePositions F.active)))
    (ey : ActivePositions G.active ≃ Fin (Fintype.card (ActivePositions G.active))) :
    Option (List (Σ n : Fin 6, CertifiedLabel n)) :=
  if (statusForest σ r).IsTree then
    let e := (Equiv.prodCongr ex ey).trans finProdFinEquiv
    let crosses := (signatureList (Fintype.card (ActivePositions F.active) *
      Fintype.card (ActivePositions G.active))).map (fun s a b => s (e (a, b)))
    crosses.mapM fun cross =>
      finiteLabel (numberSum er (numberSum ex ey))
        (glueAdj F.activeFlag G.activeFlag cross)
        (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
        (glueLeaves (sharedLeaves (σ := σ) r) F.activeFlag G.activeFlag)
        (glueAdj_symm F G cross) (glueAdj_loopless F G cross)
  else some []

theorem gluingRecipeWithNumbering_eq (F : RootedFlag σ r X) (G : RootedFlag σ r Y) :
    gluingRecipeWithNumbering F G (numbering _) (numbering _) (numbering _) =
      gluingRecipe F G := rfl

theorem mapM_witness {A B : Type*} (l : List A) (f : A → Option B) (s : List B)
    (hs : l.mapM f = some s) :
    List.Forall₂ (fun a b => f a = some b) l s := by
  induction l generalizing s with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hs
    subst s
    exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at hs
    cases ha : f a with
    | none => simp [ha] at hs
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at hs
      | some l' =>
        rw [ha, hl] at hs
        have he : b :: l' = s := Option.some.inj hs
        subst s
        exact .cons ha (ih _ hl)

theorem sum_forall₂ {A B : Type*} (a : A → ℝ) (b : B → ℝ) (l : List A) (s : List B)
    (h : List.Forall₂ (fun x y => a x = b y) l s) :
    (l.map a).sum = (s.map b).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

/-- Evaluating the gluing recipe gives the corresponding matrix entry of
Lemma 3.4(iii). -/
theorem gluingRecipe_density [Nonempty R] {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (s : List (Σ n : Fin 6, CertifiedLabel n)) (hs : gluingRecipe F G = some s) :
    (s.map fun p => tK p.2.pattern H w D).sum = labelledGluingDensity H w D F G := by
  rw [labelledGluingDensity_eq]
  by_cases ht : (statusForest σ r).IsTree
  · simp only [gluedDensity, ht, ite_true]
    simp only [gluingRecipe, ht, ite_true, gluingRecipeTree] at hs
    have hh := mapM_witness _ _ _ hs
    let _ : DecidableEq R := Classical.decEq R
    let _ : DecidableEq X := Classical.decEq X
    let _ : DecidableEq Y := Classical.decEq Y
    rw [gluingDensity_eq_list H w D _ _ _
      (allCross (ActivePositions F.active) (ActivePositions G.active))
      (allCross_nodup _ _) (mem_allCross _ _)]
    symm
    apply sum_forall₂
    exact hh.imp (fun a b hab => (glueLabel_density H w D F G a b hab _).symm)
  · simp only [gluingRecipe, ht, ite_false, Option.some.injEq] at hs
    subst s
    simp [gluedDensity, ht]

/-- Accumulate the canonical keys of a finite list of labelled glued patterns. -/
def collectGluings (caches : ∀ n : Fin 6, MaskCache n)
    (source : Option (List (Σ n : Fin 6, CertifiedLabel n))) : Option CoefficientTable := do
  let recipe ← source
  let terms ← recipe.mapM (fun p => (p.2.key caches).map (fun k => (k, 1)))
  return terms.foldl addSparseTerm ∅

/-- Store the exact multiplicity of each reduced pattern in one flag product. -/
def checkedGluing (caches : ∀ n : Fin 6, MaskCache n)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y) : Option CoefficientTable :=
  collectGluings caches (gluingRecipe F G)

/-- Compute a gluing entry using a tree test already performed for the block. -/
def checkedGluingTree (caches : ∀ n : Fin 6, MaskCache n)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y) : Option CoefficientTable :=
  collectGluings caches (gluingRecipeTree F G)

theorem checkedGluingTree_eq (caches : ∀ n : Fin 6, MaskCache n)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y) (ht : (statusForest σ r).IsTree) :
    checkedGluingTree caches F G = checkedGluing caches F G := by
  simp [checkedGluingTree, checkedGluing, gluingRecipe, ht]

theorem checkedGluing_density [Nonempty R] {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (table : Std.HashMap PatternKey ℚ) (h : checkedGluing allMaskCaches F G = some table) :
    (∑ K : Pattern, (table.getD (serialize K) 0 : ℝ) * tK K H w D) =
      labelledGluingDensity H w D F G := by
  unfold checkedGluing collectGluings at h
  cases hs : gluingRecipe F G with
  | none => simp [hs] at h
  | some s =>
    rw [hs] at h
    change (do
      let terms ← s.mapM (fun p => (p.snd.key allMaskCaches).map (fun k => (k, (1 : ℚ))))
      return terms.foldl addSparseTerm ∅) = some table at h
    rw [mapM_some_eq _ _ (fun p => (serialize p.snd.pattern, 1))
      (fun p _ => by rw [CertifiedLabel.key_eq]; rfl)] at h
    have hh : table = accumulatePatterns (s.map (fun p => (p.snd.pattern, 1))) := by
      have he := Option.some.inj h
      rw [← he]
      simp [accumulatePatterns, List.map_map, Function.comp_def]
    rw [hh, dot_accumulatePatterns]
    simpa [List.map_map, Function.comp_def] using gluingRecipe_density H w D F G s hs

end RootedFlag

end EN.Certificate
