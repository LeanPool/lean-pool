/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayRootMove

/-! Check simultaneous actions on the flags of a type. Only the actions
used to reach a representative of a pair need to be supplied. -/

@[expose] public section

namespace EN.Certificate

/-- Use a numeric array as a function on a finite index set. -/
def replayFinImage {n : ℕ} (values : Array ℕ) (i : Fin n) : Fin n :=
  ⟨values[i.val]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A supplied action on the roots is an actual permutation. -/
def replayRootPerm (n : ℕ) (p : ReplayPermutation)
    (hp : (∀ i : Fin n, replayFinImage p.inverseImages (replayFinImage p.images i) = i) ∧
      (∀ i : Fin n, replayFinImage p.images (replayFinImage p.inverseImages i) = i)) :
    Equiv.Perm (Fin n) :=
  ⟨replayFinImage p.images, replayFinImage p.inverseImages, hp.1, hp.2⟩

private theorem markRel_iff {A B : Type*} (s : A ≃ B) (p : A × A) (q : B × B) :
    MarkRel s p q ↔ (s p.1, s p.2) = q ∨ (s p.2, s p.1) = q := Iff.rfl

/-- Root incidences are already checked by the action on the type. It
suffices to examine edges with at least one endpoint outside the root. -/
private theorem recoverRootEdges {r x : ℕ} {σ : SimpleGraph (Fin r)} {status : Fin r → Bool}
    (s : Equiv.Perm (Fin r)) (F G : RootedFlag σ status (Fin x))
    (hs : ∀ i j, σ.Adj i j ↔ σ.Adj (s i) (s j))
    (h : ∀ (i : Fin x) j, F.graph.Adj (.inr i) j ↔
      G.graph.Adj (.inr i) (Equiv.sumCongr s (Equiv.refl _) j)) :
    ∀ i j, F.graph.Adj i j ↔
      G.graph.Adj (Equiv.sumCongr s (Equiv.refl _) i) (Equiv.sumCongr s (Equiv.refl _) j) := by
  have root (A : RootedFlag σ status (Fin x)) (i j) :
      A.graph.Adj (.inl i) (.inl j) ↔ σ.Adj i j := by
    change (A.graph.comap (rootIn (Fin x))).Adj i j ↔ _
    rw [A.rootMatches]
  intro i j
  cases i with
  | inr i => exact h i j
  | inl i =>
    cases j with
    | inl j => exact (root F i j).trans ((hs i j).trans (root G (s i) (s j)).symm)
    | inr j =>
      exact ⟨fun he => ((h j (.inl i)).mp he.symm).symm, fun he => ((h j (.inl i)).mpr
        he.symm).symm⟩

/-- Check the action outside the root, together with the active statuses
and the distinguished edge. VerifiedFlagAction.adj supplies the root check. -/
def flagRootMoveOK (root : TypeKey) (s : Equiv.Perm (Fin root.size)) (f g : FlagKey)
    (hf : (decodeFlag root f).isSome) (hg : (decodeFlag root g).isSome) : Bool :=
  if h : g.extensionSize = f.extensionSize then
    let F := preparedFlag root f hf
    let G := h ▸ preparedFlag root g hg
    let u := Equiv.sumCongr s (Equiv.refl (Fin f.extensionSize))
    decide (∀ i, F.active i = G.active i) &&
    decide (∀ (i : Fin f.extensionSize) j, F.graph.Adj (.inr i) j ↔ G.graph.Adj (.inr i) (u j)) &&
    decide ((u (F.position F.mark.1), u (F.position F.mark.2)) =
        (G.position G.mark.1, G.position G.mark.2) ∨
      (u (F.position F.mark.2), u (F.position F.mark.1)) =
        (G.position G.mark.1, G.position G.mark.2))
  else false

private theorem flagRootMoveOK_sound (root : TypeKey) (s : Equiv.Perm (Fin root.size))
    (f g : FlagKey) (hf : (decodeFlag root f).isSome) (hg : (decodeFlag root g).isSome)
    (hs : ∀ i j, root.graph.Adj i j ↔ root.graph.Adj (s i) (s j))
    (h : flagRootMoveOK root s f g hf hg = true) :
    ∃ he : g.extensionSize = f.extensionSize,
      RootedFlag.RootMove s (preparedFlag root f hf) (he ▸ preparedFlag root g hg) := by
  unfold flagRootMoveOK at h
  split at h
  next he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨he, ⟨funext h.1.1, recoverRootEdges s _ _ hs h.1.2, h.2⟩⟩
  next => contradiction

/-- A certificate for simultaneous movement under one root automorphism. -/
structure VerifiedFlagAction (block : CertificateBlock) (root : TypeKey)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome) where
  /-- The permutation induced on the shared root positions. -/
  perm : Equiv.Perm (Fin root.size)
  status : ∀ i, root.status i = root.status (perm i)
  adj : ∀ i j, root.graph.Adj i j ↔ root.graph.Adj (perm i) (perm j)
  /-- The positions of the flags after the root permutation. -/
  images : Array ℕ
  valid : ∀ i : Fin block.flags.size, flagRootMoveOK root perm block.flags[i.val]
    block.flags[(replayFinImage images i).val] (present i) (present (replayFinImage images i)) =
      true

namespace VerifiedFlagAction

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome}

/-- Apply the action to both flag indices. -/
def move (a : VerifiedFlagAction block root present) (p : Fin block.flags.size × Fin
    block.flags.size) :
    Fin block.flags.size × Fin block.flags.size :=
  Prod.map (replayFinImage a.images) (replayFinImage a.images) p

/-- Read the reference gluing recipe at a pair of indices. -/
def gluing (p : Fin block.flags.size × Fin block.flags.size) : Option (List PatternKey) :=
  (preparedFlag root block.flags[p.1.val] (present p.1)).replayGluing
    (preparedFlag root block.flags[p.2.val] (present p.2))

private theorem cast_replayGluing {r x x' y y' : ℕ} {σ : SimpleGraph (Fin r)}
    [DecidableRel σ.Adj] {status : Fin r → Bool}
    (hx : x' = x) (hy : y' = y) (F : RootedFlag σ status (Fin x'))
    (G : RootedFlag σ status (Fin y')) :
    (hx ▸ F : RootedFlag σ status (Fin x)).replayGluing (hy ▸ G : RootedFlag σ status (Fin y)) =
      F.replayGluing G := by subst x'; subst y'; rfl

theorem gluing_move (a : VerifiedFlagAction block root present)
    (p : Fin block.flags.size × Fin block.flags.size) :
    gluing (present := present) p = gluing (present := present) (a.move p) := by
  let i' := replayFinImage a.images p.1
  let j' := replayFinImage a.images p.2
  obtain ⟨hi, hF⟩ := flagRootMoveOK_sound root a.perm _ _ _ _ a.adj (a.valid p.1)
  obtain ⟨hj, hG⟩ := flagRootMoveOK_sound root a.perm _ _ _ _ a.adj (a.valid p.2)
  exact (RootedFlag.replayGluing_eq_of_rootMove a.perm a.status a.adj _ _ _ _ hF hG).trans
    (cast_replayGluing hi hj _ _)

/-- Follow a list of verified automorphisms. -/
def run {n : ℕ} (action : Fin n → VerifiedFlagAction block root present) :
    List (Fin n) → (Fin block.flags.size × Fin block.flags.size) →
      (Fin block.flags.size × Fin block.flags.size)
  | [], p => p
  | i :: is, p => run action is ((action i).move p)

theorem gluing_run {n : ℕ} (action : Fin n → VerifiedFlagAction block root present)
    (is : List (Fin n)) (p : Fin block.flags.size × Fin block.flags.size) :
    gluing (present := present) p = gluing (present := present) (run action is p) := by
  induction is generalizing p with
  | nil => rfl
  | cons i is ih => exact (gluing_move (action i) p).trans (ih _)

/-- One directly checked representative and its exact gluing keys. -/
structure Representative (block : CertificateBlock) (root : TypeKey)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome) where
  /-- The two flag positions making up the representative cell. -/
  pair : Fin block.flags.size × Fin block.flags.size
  /-- The canonical pattern keys obtained by gluing the representative flags. -/
  keys : List PatternKey
  checked : gluing (present := present) pair = some keys

/-- A route from a cell to a representative. The generator only has to
supply moves, since each move is checked on individual flags once. -/
structure Route (n : ℕ) where
  /-- The index of the starting orbit representative. -/
  representative : ℕ
  /-- The ordered sequence of generating actions from the representative to the cell. -/
  moves : List (Fin n)
  deriving Inhabited

/-- Choose a representative by its index. For out-of-range hints, the
caller supplies an actual checked representative. -/
def routeRepresentative {n : ℕ} (table : Array (Representative block root present))
    (fallback : Representative block root present) (route : Route n) :
    Representative block root present := (table[route.representative]?).getD fallback

/-- Check that the listed moves really lead to the cited pair. -/
def routeOK {n : ℕ} (action : Fin n → VerifiedFlagAction block root present)
    (rep : Representative block root present) (moves : List (Fin n))
    (p : Fin block.flags.size × Fin block.flags.size) : Bool :=
  decide (run action moves p = rep.pair)

theorem route_sound {n : ℕ} (action : Fin n → VerifiedFlagAction block root present)
    (rep : Representative block root present) (moves : List (Fin n))
    (p : Fin block.flags.size × Fin block.flags.size) (h : routeOK action rep moves p = true) :
    gluing (present := present) p = some rep.keys := by
  have e := of_decide_eq_true h
  exact (gluing_run action moves p).trans (e.symm ▸ rep.checked)

end VerifiedFlagAction
end EN.Certificate
