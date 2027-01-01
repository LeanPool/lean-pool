/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFiniteRelabel

/-! A common relabelling of the type preserves every gluing completion,
with the same cross signatures in the same order. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

private theorem option_mapM_congr {A B C : Type*} (xs : List A)
    (f g : A → Option B) (key : B → C)
    (h : ∀ a, (f a).map key = (g a).map key) :
    (xs.mapM f).map (List.map key) = (xs.mapM g).map (List.map key) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a
    simp only [List.mapM_cons]
    cases hf : f a <;> cases hg : g a <;> cases hfs : xs.mapM f <;> cases hgs : xs.mapM g <;>
      simp_all [Option.bind_eq_bind]

/-- A relabelling of the active common type which fixes the new positions. -/
structure ActiveRootMove {A B : Type*} (s : Equiv.Perm A) (F G : ActiveFlag A B) : Prop where
  adj : ∀ i j, F.adj i j = G.adj (Equiv.sumCongr s (Equiv.refl _) i)
    (Equiv.sumCongr s (Equiv.refl _) j)
  leaves : ∀ i, F.leaves i = G.leaves (Equiv.sumCongr s (Equiv.refl _) i)
  mark : MarkRel (Equiv.sumCongr s (Equiv.refl _)) F.mark G.mark

namespace ActiveRootMove

variable {A B C : Type*} {s : Equiv.Perm A}
  {F F' : ActiveFlag A B} {G G' : ActiveFlag A C}

private theorem glueAdj_eq (hF : ActiveRootMove s F F') (hG : ActiveRootMove s G G')
    (cross : B → C → Bool) (i j : A ⊕ (B ⊕ C)) :
    glueAdj F G cross i j = glueAdj F' G' cross
      (Equiv.sumCongr s (Equiv.refl _) i) (Equiv.sumCongr s (Equiv.refl _) j) := by
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp only [glueAdj, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  all_goals first | apply hF.adj | apply hG.adj

private theorem glueLeaves_eq (hF : ActiveRootMove s F F') (hG : ActiveRootMove s G G')
    (shared : A → ℕ) (hs : ∀ a, shared a = shared (s a)) (i : A ⊕ (B ⊕ C)) :
    glueLeaves shared F G i = glueLeaves shared F' G' (Equiv.sumCongr s (Equiv.refl _) i) := by
  rcases i with i | (i | i) <;>
    simp only [glueLeaves, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  · rw [hF.leaves (.inl i), hG.leaves (.inl i), ← hs i]
    rfl
  · exact hF.leaves (.inr i)
  · exact hG.leaves (.inr i)

/-- Mapping all gluing completions to their canonical keys commutes with a
common root relabelling. -/
theorem gluingKeys_eq [Fintype A] [Fintype B] [Fintype C]
    (hF : ActiveRootMove s F F') (hG : ActiveRootMove s G G')
    (shared : A → ℕ) (hs : ∀ a, shared a = shared (s a))
    (e : (A ⊕ (B ⊕ C)) ≃ Fin (Fintype.card (A ⊕ (B ⊕ C))))
    (crosses : List (B → C → Bool))
    (hs₁ : ∀ c i j, glueAdj F G c i j = glueAdj F G c j i)
    (hl₁ : ∀ c i, glueAdj F G c i i = false)
    (hs₂ : ∀ c i j, glueAdj F' G' c i j = glueAdj F' G' c j i)
    (hl₂ : ∀ c i, glueAdj F' G' c i i = false) :
    (crosses.mapM fun cross => listFiniteLabel e (glueAdj F G cross)
      (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
      (glueLeaves shared F G)).map (List.map replayCompletionKey) =
    (crosses.mapM fun cross => listFiniteLabel e (glueAdj F' G' cross)
      (Prod.map leftIn leftIn F'.mark) (Prod.map rightIn rightIn G'.mark)
      (glueLeaves shared F' G')).map (List.map replayCompletionKey) := by
  apply option_mapM_congr
  intro c
  exact listFiniteLabel_key_of_relabelling e (Equiv.sumCongr s (Equiv.refl _))
    _ _ _ _ _ _ _ _ (hs₁ c) (hl₁ c) (hs₂ c) (hl₂ c) (hF.glueAdj_eq hG c)
    (hF.glueLeaves_eq hG shared hs)
    (hF.mark.map_equiv leftIn leftIn (by rintro (i | i) <;> rfl))
    (hG.mark.map_equiv rightIn rightIn (by rintro (i | i) <;> rfl))

end ActiveRootMove

/-- Restrict a status-preserving permutation to the active type positions. -/
def activePerm {R : Type*} {status : R → Bool} (s : Equiv.Perm R)
    (hs : ∀ a, status a = status (s a)) : Equiv.Perm (ActivePositions status) :=
  s.subtypeEquiv (fun a => by rw [← hs a])

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} [DecidableRel σ.Adj]
  {status : Fin r → Bool}

/-- Relabel just the type positions of a flag, preserving the mark as
an undirected edge and the statuses of all extension positions. -/
structure RootMove (s : Equiv.Perm (Fin r))
    (F G : RootedFlag σ status (Fin x)) : Prop where
  active : F.active = G.active
  adj : ∀ i j, F.graph.Adj i j ↔ G.graph.Adj (Equiv.sumCongr s (Equiv.refl _) i)
    (Equiv.sumCongr s (Equiv.refl _) j)
  mark : MarkRel (Equiv.sumCongr s (Equiv.refl _))
    (Prod.map F.position F.position F.mark) (Prod.map G.position G.position G.mark)

private theorem activeRootMove {R X : Type*} [Fintype R] [Fintype X]
    {τ : SimpleGraph R} {z : R → Bool} {a : X → Bool}
    (s : Equiv.Perm R) (hs : ∀ i, z i = z (s i))
    (graph graph' : SimpleGraph (R ⊕ X)) (d : DecidableRel graph.Adj)
    (d' : DecidableRel graph'.Adj)
    (root root' mark mark' adj adj' adm adm')
    (hAdj : ∀ i j, graph.Adj i j ↔ graph'.Adj (Equiv.sumCongr s (Equiv.refl _) i)
      (Equiv.sumCongr s (Equiv.refl _) j))
    (hMark : MarkRel (Equiv.sumCongr s (Equiv.refl _))
      (Prod.map (Sum.map Subtype.val Subtype.val) (Sum.map Subtype.val Subtype.val) mark)
      (Prod.map (Sum.map Subtype.val Subtype.val) (Sum.map Subtype.val Subtype.val) mark')) :
    ActiveRootMove (activePerm s hs)
      (RootedFlag.activeFlag (σ := τ) (r := z) (X := X) ⟨graph, d, a, root, mark, adj, adm⟩)
      (RootedFlag.activeFlag (σ := τ) (r := z) (X := X) ⟨graph', d', a, root', mark', adj', adm'
        ⟩) := by
  let t := Equiv.sumCongr (activePerm s hs) (Equiv.refl (ActivePositions a))
  let u := Equiv.sumCongr s (Equiv.refl X)
  let pos : ActivePositions z ⊕ ActivePositions a → R ⊕ X := Sum.map Subtype.val Subtype.val
  have push (i) : u (pos i) = pos (t i) := by cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change decide (graph.Adj (pos i) (pos j)) = decide (graph'.Adj (pos (t i)) (pos (t j)))
    exact Bool.eq_iff_iff.mpr (by
      have h := hAdj (pos i) (pos j)
      change graph.Adj (pos i) (pos j) ↔ graph'.Adj (u (pos i)) (u (pos j)) at h
      simpa only [decide_eq_true_eq, push] using h)
  · intro i
    simp only [activeFlag, position]
    have he (j : X) : graph.Adj (pos i) (.inr j) ↔ graph'.Adj (pos (t i)) (.inr j) := by
      have h := hAdj (pos i) (.inr j)
      change graph.Adj (pos i) (.inr j) ↔ graph'.Adj (u (pos i)) (.inr j) at h
      rwa [push] at h
    simp only [show ∀ j : X, graph.Adj (Sum.map Subtype.val Subtype.val i) (.inr j) ↔
      graph'.Adj (Sum.map Subtype.val Subtype.val (t i)) (.inr j) from he]
    congr 1
    rcases i with i | i
    · rfl
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
      refine Eq.trans ?_ (Equiv.sum_comp s (fun j => if z j = false ∧
        graph'.Adj (.inr i.val) (.inl j) then (1 : ℕ) else 0))
      apply Finset.sum_congr rfl
      intro j _
      have hj : graph.Adj (.inr i.val) (.inl j) ↔ graph'.Adj (.inr i.val) (.inl (s j)) :=
        hAdj _ _
      simp only [hj, hs j]
  · change MarkRel t mark mark'
    have hpos : Function.Injective pos := Sum.map_injective.mpr ⟨Subtype.val_injective,
      Subtype.val_injective⟩
    let : Nonempty (ActivePositions z ⊕ ActivePositions a) := ⟨mark.1⟩
    have hinj : Function.Injective (Prod.map pos pos) := Prod.map_injective.mpr ⟨hpos, hpos⟩
    rcases hMark with h | h
    · apply Or.inl
      apply hinj
      change (u (pos mark.1), u (pos mark.2)) = Prod.map pos pos mark' at h
      simpa only [Prod.map, push] using h
    · apply Or.inr
      apply hinj
      change (u (pos mark.2), u (pos mark.1)) = Prod.map pos pos mark' at h
      simpa only [Prod.map, push] using h

/-- A verified relabelling of the type may be shared by both factors of a
flag product, with exact equality of the canonical gluing key lists. -/
theorem replayGluing_eq_of_rootMove (s : Equiv.Perm (Fin r))
    (hs : ∀ i, status i = status (s i)) (hσ : ∀ i j, σ.Adj i j ↔ σ.Adj (s i) (s j))
    (F F' : RootedFlag σ status (Fin x)) (G G' : RootedFlag σ status (Fin y))
    (hf : RootMove s F F') (hg : RootMove s G G') : F.replayGluing G = F'.replayGluing G' := by
  obtain ⟨_, _, fa, _, _, _, _⟩ := F
  obtain ⟨_, _, fa', _, _, _, _⟩ := F'
  obtain ⟨_, _, ga, _, _, _, _⟩ := G
  obtain ⟨_, _, ga', _, _, _, _⟩ := G'
  obtain ⟨haa, hadj, hmark⟩ := hf
  obtain ⟨hbb, hbadj, hbmark⟩ := hg
  change fa = fa' at haa
  change ga = ga' at hbb
  subst fa'
  subst ga'
  simp only [replayGluing_eq, ← listGluingInputs_eq, listGluingInputs,
    listActiveFlag_eq]
  split
  · have hshared : listSharedLeaves (σ := σ) (status := status) = sharedLeaves (σ := σ) status :=
      funext listSharedLeaves_eq
    simp only [hshared]
    apply ActiveRootMove.gluingKeys_eq (s := activePerm s hs)
    · exact activeRootMove s hs _ _ _ _ _ _ _ _ _ _ _ _ hadj hmark
    · exact activeRootMove s hs _ _ _ _ _ _ _ _ _ _ _ _ hbadj hbmark
    · intro a
      unfold sharedLeaves
      rw [← Equiv.sum_comp s (fun j => if status j = false ∧ σ.Adj (activePerm s hs a).val j
        then (1 : ℕ) else 0)]
      apply Finset.sum_congr rfl
      intro j _
      have h : σ.Adj a.val j ↔ σ.Adj (activePerm s hs a).val (s j) := hσ _ _
      simp only [h, hs j]
    · intro c i j
      apply glueAdj_symm
    · intro c i
      apply glueAdj_loopless
    · intro c i j
      apply glueAdj_symm
    · intro c i
      apply glueAdj_loopless
  · rfl

end RootedFlag
end EN.Certificate
