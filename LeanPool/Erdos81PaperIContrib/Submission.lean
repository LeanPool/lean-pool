/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos81PaperIContrib.FgConeClosed
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fg_cone_isClosed.{u_1, u_3} :
    ∀ {κ : Type u_1} {E : Type u_3} [NormedAddCommGroup E] [NormedSpace Real E]
      [Fintype κ] (v : κ → E),
      IsClosed.{u_3} (X := E)
        (Set.ofPred fun y ↦
          Exists fun (c : κ → Real) ↦
            And (∀ (k : κ), LE.le 0 (c k))
              (Eq (Finset.sum Finset.univ fun (k : κ) ↦ HSMul.hSMul (c k) (v k)) y)) :=
  _root_.LeanPool.Erdos81PaperIContrib.fg_cone_isClosed
