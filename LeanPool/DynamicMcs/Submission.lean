/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DynamicMcs.Correctness
public import LeanPool.DynamicMcs.ExecUpdate
public import LeanPool.DynamicMcs.Stability
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_common_order_extends_prefix :
    ∀ {n : ℕ} (G G' : DynamicMcs.UGraph n),
      (∀ (P : List (DynamicMcs.Vert n)),
          G.IsCommonPrefix G' P →
            P.length < n → ∀ x ∉ P, G.neigh P.toFinset x ≤ G'.neigh P.toFinset x) →
        (∀ (P : List (DynamicMcs.Vert n)),
            G.IsCommonPrefix G' P →
              P.length < n → ∀ x ∉ P, G'.neigh P.toFinset x ≤ G.neigh P.toFinset x + 1) →
          ∀ (P : List (DynamicMcs.Vert n)),
            P.Nodup →
              (∀ (i : ℕ) (hi : i < P.length),
                  G.IsMCSNextAny (List.take i P).toFinset (P.get (⟨i, hi⟩ : Fin P.length)) ∧
                    G'.IsMCSNextAny (List.take i P).toFinset (P.get (⟨i, hi⟩ : Fin P.length))) →
                ∃ ord, G.IsMCSOrderingAny ord ∧ G'.IsMCSOrderingAny ord ∧ P <+: ord :=
  _root_.DynamicMcs.Proofs.common_order_extends_prefix

public theorem problem_insert_break_iff_old :
    ∀ {n : ℕ} {G G' : DynamicMcs.UGraph n} (u v : DynamicMcs.Vert n)
      (order : List (DynamicMcs.Vert n)),
      G.FlipOf G' u v →
        ¬G.adj u v →
          G'.adj u v →
            G.IsMCSOrdering order →
              ∀ (k : ℕ) (hk : k < order.length),
                DynamicMcs.UGraph.earlierPos order u v < k →
                  k < DynamicMcs.UGraph.laterPos order u v →
                    (¬G'.IsMCSNext (List.take k order).toFinset
                          (order.get (⟨k, hk⟩ : Fin order.length)) ↔
                      G.neigh (List.take k order).toFinset
                            (DynamicMcs.UGraph.laterVert order u v) =
                          G.neigh (List.take k order).toFinset
                            (order.get (⟨k, hk⟩ : Fin order.length)) ∨
                        G.neigh (List.take k order).toFinset
                              (DynamicMcs.UGraph.laterVert order u v) =
                            G.neigh (List.take k order).toFinset
                                (order.get (⟨k, hk⟩ : Fin order.length)) -
                              1 ∧
                          DynamicMcs.UGraph.laterVert order u v <
                            order.get (⟨k, hk⟩ : Fin order.length)) :=
  _root_.DynamicMcs.Proofs.insert_break_iff_old

public theorem problem_exec_insert_update_eq_mcsOrder :
    ∀ {n : ℕ} (a a' : DynamicMcs.Adj)
      (hsymm : ∀ (u v : ℕ), DynamicMcs.getAdj a u v = DynamicMcs.getAdj a v u)
      (hloop : ∀ (u : ℕ), DynamicMcs.getAdj a u u = Bool.false)
      (hsymm' : ∀ (u v : ℕ), DynamicMcs.getAdj a' u v = DynamicMcs.getAdj a' v u)
      (hloop' : ∀ (u : ℕ), DynamicMcs.getAdj a' u u = Bool.false),
      List.length a' = n →
        ∀ (u v : Fin n) (ord : List (Fin n)),
          DynamicMcs.UGraph.FlipOf (DynamicMcs.toUGraph a hsymm hloop)
              (DynamicMcs.toUGraph a' hsymm' hloop') u v →
            DynamicMcs.UGraph.IsMCSOrdering (DynamicMcs.toUGraph a hsymm hloop) ord →
              DynamicMcs.execInsertUpdate a' (List.map Fin.val ord) (↑u : ℕ) (↑v : ℕ) =
                DynamicMcs.mcsOrder a' :=
  _root_.DynamicMcs.Proofs.exec_insert_update_eq_mcsOrder

public theorem problem_exec_delete_update_eq_mcsOrder :
    ∀ {n : ℕ} (a a' : DynamicMcs.Adj)
      (hsymm : ∀ (u v : ℕ), DynamicMcs.getAdj a u v = DynamicMcs.getAdj a v u)
      (hloop : ∀ (u : ℕ), DynamicMcs.getAdj a u u = Bool.false)
      (hsymm' : ∀ (u v : ℕ), DynamicMcs.getAdj a' u v = DynamicMcs.getAdj a' v u)
      (hloop' : ∀ (u : ℕ), DynamicMcs.getAdj a' u u = Bool.false),
      List.length a' = n →
        ∀ (u v : Fin n) (ord : List (Fin n)),
          DynamicMcs.UGraph.FlipOf (DynamicMcs.toUGraph a hsymm hloop)
              (DynamicMcs.toUGraph a' hsymm' hloop') u v →
            DynamicMcs.getAdj a (↑u : ℕ) (↑v : ℕ) = Bool.true →
              DynamicMcs.getAdj a' (↑u : ℕ) (↑v : ℕ) = Bool.false →
                DynamicMcs.UGraph.IsMCSOrdering (DynamicMcs.toUGraph a hsymm hloop) ord →
                  DynamicMcs.execDeleteUpdate a' (List.map Fin.val ord) (↑u : ℕ) (↑v : ℕ) =
                    DynamicMcs.mcsOrder a' :=
  _root_.DynamicMcs.Proofs.exec_delete_update_eq_mcsOrder

public theorem problem_exec_insert_cost_le :
    ∀ (a : DynamicMcs.Adj) (o : List ℕ) (u v : ℕ),
      o.length = List.length a → (DynamicMcs.execInsertUpdateC a o u v).2 ≤ List.length a :=
  _root_.DynamicMcs.Proofs.exec_insert_cost_le

public theorem problem_exec_delete_cost_of_no_break :
    ∀ (a : DynamicMcs.Adj) (o : List ℕ) (u v : ℕ),
      DynamicMcs.pickAt a (List.take (DynamicMcs.execLaterPos o u v) o) =
          DynamicMcs.execLaterVert o u v →
        (DynamicMcs.execDeleteUpdateC a o u v).2 = 1 :=
  _root_.DynamicMcs.Proofs.exec_delete_cost_of_no_break
