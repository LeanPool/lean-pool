/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.RootedForests
public import Mathlib.Data.Finset.Sort

/-! # Double-rooted forests and root correspondence -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- A forest rooted simultaneously in two prescribed boundaries. -/
def Network.IsDoubleRootedForest (G : Network V E) (P Q : Finset V) : Prop :=
  G.IsRootedForest P ∧ G.IsRootedForest Q

theorem Network.isDoubleRootedForest_iff [Fintype V] [DecidableEq V] (G : Network V E) (P Q :
    Finset V) :
    G.IsDoubleRootedForest P Q ↔
      G.ReachesBoundary P ∧ G.ReachesBoundary Q ∧
      Fintype.card E = Fintype.card {v : V // v ∉ P} ∧
      Fintype.card E = Fintype.card {v : V // v ∉ Q} := by
  unfold Network.IsDoubleRootedForest
  rw [G.isRootedForest_iff_reachesBoundary_card P,
    G.isRootedForest_iff_reachesBoundary_card Q]
  tauto

/-- Each vertex reaches a unique root of a rooted forest. -/
theorem Network.existsUnique_reachedRoot (G : Network V E) (P : Finset V)
    (h : G.IsRootedForest P) (v : V) :
    ∃! p : ↥P, G.Reaches v p.val := by
  obtain ⟨p, hp, hvp⟩ := h.1 v
  refine ⟨⟨p, hp⟩, hvp, ?_⟩
  intro q hvq
  apply Subtype.ext
  exact h.2.1 q.val q.property p hp ((G.reaches_reverse_path hvq).trans hvp)

/-- The unique root reached from a given vertex. -/
noncomputable def Network.reachedRoot (G : Network V E) (P : Finset V)
    (h : G.IsRootedForest P) (v : V) : ↥P :=
  Classical.choose (G.existsUnique_reachedRoot P h v)

theorem Network.reaches_reachedRoot (G : Network V E) (P : Finset V)
    (h : G.IsRootedForest P) (v : V) :
    G.Reaches v (G.reachedRoot P h v).val :=
  (Classical.choose_spec (G.existsUnique_reachedRoot P h v)).1

theorem Network.reachedRoot_eq_of_reaches (G : Network V E) (P : Finset V)
    (h : G.IsRootedForest P) (v : V) (p : ↥P) (hp : G.Reaches v p.val) :
    G.reachedRoot P h v = p := by
  apply Subtype.ext
  exact h.2.1 _ (G.reachedRoot P h v).property _ p.property
    ((G.reaches_reverse_path (G.reaches_reachedRoot P h v)).trans hp)

/-- The component correspondence is an equivalence of root sets. -/
noncomputable def Network.rootCorrespondence (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) : ↥P ≃ ↥Q where
  toFun p := G.reachedRoot Q h.2 p.val
  invFun q := G.reachedRoot P h.1 q.val
  left_inv p := G.reachedRoot_eq_of_reaches P h.1 _ p
    (G.reaches_reverse_path (G.reaches_reachedRoot Q h.2 p.val))
  right_inv q := G.reachedRoot_eq_of_reaches Q h.2 _ q
    (G.reaches_reverse_path (G.reaches_reachedRoot P h.1 q.val))

theorem Network.reaches_rootCorrespondence (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) (p : ↥P) :
    G.Reaches p.val (G.rootCorrespondence P Q h p).val :=
  G.reaches_reachedRoot Q h.2 p.val

theorem Network.rootCorrespondence_unique (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) (p : ↥P) (q : ↥Q)
    (hpq : G.Reaches p.val q.val) : G.rootCorrespondence P Q h p = q :=
  G.reachedRoot_eq_of_reaches Q h.2 p.val q hpq

theorem Network.rootCorrespondence_symm (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) :
    (G.rootCorrespondence P Q h).symm = G.rootCorrespondence Q P ⟨h.2, h.1⟩ := by
  ext q
  rfl

theorem Network.rootCorrespondence_common (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) (p : ↥P) (hp : p.val ∈ Q) :
    G.rootCorrespondence P Q h p = ⟨p.val, hp⟩ :=
  G.rootCorrespondence_unique P Q h p ⟨p.val, hp⟩ Relation.ReflTransGen.refl

/-- The root correspondence expressed in the common vertex order. -/
noncomputable def Network.rootCorrespondencePerm [LinearOrder V]
    (G : Network V E) (P Q : Finset V) (h : G.IsDoubleRootedForest P Q)
    (hc : Q.card = P.card) : Equiv.Perm (Fin P.card) :=
  ((P.orderIsoOfFin rfl).toEquiv.trans (G.rootCorrespondence P Q h)).trans
    (Q.orderIsoOfFin hc).toEquiv.symm

theorem Network.rootCorrespondencePerm_spec [LinearOrder V]
    (G : Network V E) (P Q : Finset V) (h : G.IsDoubleRootedForest P Q)
    (hc : Q.card = P.card) (i : Fin P.card) :
    (Q.orderIsoOfFin hc) (G.rootCorrespondencePerm P Q h hc i) =
      G.rootCorrespondence P Q h ((P.orderIsoOfFin rfl) i) := by
  simp [Network.rootCorrespondencePerm]

/-- Component matching is natural under a reachability-preserving relabelling. -/
theorem Network.rootCorrespondence_transport
    {W F : Type*} [Fintype F] [DecidableEq F]
    (G : Network V E) (K : Network W F)
    (P Q : Finset V) (P2 Q2 : Finset W)
    (hG : G.IsDoubleRootedForest P Q)
    (hK : K.IsDoubleRootedForest P2 Q2)
    (e : V ≃ W) (ep : ↥P ≃ ↥P2) (eq : ↥Q ≃ ↥Q2)
    (hp : ∀ p : ↥P, (ep p).val = e p.val)
    (hq : ∀ q : ↥Q, (eq q).val = e q.val)
    (hr : ∀ a b : V, G.Reaches a b → K.Reaches (e a) (e b)) :
    (G.rootCorrespondence P Q hG).trans eq =
      ep.trans (K.rootCorrespondence P2 Q2 hK) := by
  apply Equiv.ext
  intro p
  change eq (G.rootCorrespondence P Q hG p) =
    K.rootCorrespondence P2 Q2 hK (ep p)
  symm
  apply K.rootCorrespondence_unique P2 Q2 hK
  rw [hp, hq]
  exact hr _ _ (G.reaches_rootCorrespondence P Q hG p)

end Theorie.Reseaux
