/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRun
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Plan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphDrop

/-!
# Passing the joins of a lifted word through a graph collapse
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

variable {V E L J R K : Type}
namespace Plan
variable {W : Plan V E L J R K}

theorem drop_joins {V' E' R' : Type} {v : E' × Bool → V'}
    (W : Plan V E L J R K) (D : GraphDrop W.vertex v)
    (keep : R → Bool) (inc : R' → R) {w : J → List R'}
    (cycle : WordCycle w (fun p => W.owner (inc p)))
    (ends : R' → ℕ → E' × Bool)
    (filter : ∀ j, (W.w j).filter keep = (w j).map inc)
    (erased : ∀ p t, t < W.k (W.owner p) → keep p = false → (W.ends p t).1 ∈ D.R)
    (retained : ∀ p t, t < W.k (W.owner (inc p)) →
      v (ends p t) = D.point (W.vertex (W.ends (inc p) t)) ∧
      v (reverseEnd (ends p t)) = D.point (W.vertex (reverseEnd (W.ends (inc p) t))))
    (p : R') (t : ℕ) (ht : t < W.k (W.owner (inc p))) :
    v (reverseEnd (ends p t)) = v (ends (cycle.next p) t) := by
  let j := W.owner (inc p)
  let a := fun q => D.point (W.vertex (W.ends q t))
  let b := fun q => D.point (W.vertex (reverseEnd (W.ends q t)))
  have live (q : R) (h : q ∈ W.w j) : t < W.k (W.owner q) := by
    rw [(W.cycle.mem j q).mp h]
    exact ht
  obtain ⟨x, hx⟩ := Runs.close (a := a) (b := b) W.cycle j
    (fun q h => congrArg D.point (W.joins q t (live q h)))
  have gone (q : R) (h : q ∈ W.w j) (eq : keep q = false) : b q = a q := by
    let e : D.R := ⟨_, erased q t (live q h) eq⟩
    exact (D.erased_ends e (!(W.ends q t).2)).symm.trans (D.erased_ends e (W.ends q t).2)
  have he := Runs.filtered keep _ _ _ hx gone
  rw [filter] at he
  apply Runs.joined (a := fun q => v (ends q t)) (b := fun q => v (reverseEnd (ends q t)))
    cycle p (x := x)
  apply Runs.rename inc _ _ _ he
  intro q hq
  apply retained
  rw [(cycle.mem j q).mp hq]
  exact ht

end Plan
end WhiteheadDirect
