/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCriterion
public import LeanPool.DegreeFibreSwitches.IsoAssemble
public import LeanPool.DegreeFibreSwitches.IsoSingle
public import LeanPool.DegreeFibreSwitches.IsoPathPartsJoin

/-!
# Shortest paths in every finite box passing the two tests

Both upper bounds and the cancellation lower bound use the same residual
partition. Only the path realizing the formula uses the width restrictions.
-/

@[expose] public section
namespace DegreeBox
open Parts

variable {n : Nat} {L X Y : Graph n} {m p : Nat} {c : Caps n}
  {P Q : Graph n → Prop}

theorem Path.leaves (h : Path P X Y m) : Reach P X Y := by
  induction h with
  | perm hx hy e => exact .perm hx hy e
  | step hx hy e => exact .step hx hy e
  | trans _ _ a b => exact a.trans b

theorem Path.weaken (h : Path P X Y m) (sub : ∀ G, P G → Q G) : Path Q X Y m := by
  induction h with
  | perm hx hy e => exact .perm (sub _ hx) (sub _ hy) e
  | step hx hy e => exact .step (sub _ hx) (sub _ hy) e
  | trans _ _ a b => exact a.trans b

/-- Dropping the length assertion leaves universal reachability. -/
theorem Isometric.connected (hi : Isometric P) : Connected P := by
  intro X Y x y same
  obtain ⟨_, _, h, _⟩ := hi X Y x y same
  exact h.1.leaves

/-- Obstructions limited to two copies still violate the original tests. -/
theorem Criteria.free (h : Criteria c) : ¬ ∃ k, Obstruction c k := by
  rintro ⟨_, ⟨a, w, bad, _⟩ | ⟨a, u, v, bad, _⟩⟩
  · exact h.1 a w bad
  · obtain ⟨pu, pv, fit, sep⟩ := bad
    exact h.2 a u v ⟨pu, pv, ⟨fit.1, fun e =>
      Nat.le_trans (fit.2 e) (Nat.min_le_left _ _)⟩, sep⟩

/-- The lower bound applies also to paths through arbitrary multiplicities. -/
theorem exact_cost (hp : IsP X Y p) (h : Path P X Y (full X Y / 2 - p)) :
    Dist P X Y (full X Y / 2 - p) :=
  ⟨h, fun _ t => Nat.sub_le_iff_le_add.mpr (Lower.path_lower t hp)⟩

theorem from_free (l : Clean L) (none : ¬ ∃ k, Obstruction c k) :
    Isometric (InBox L c) := by
  intro X Y x y same
  obtain ⟨p, hp⟩ := exists_isP x.1 y.1 same
  obtain ⟨m, h, bound⟩ := Upper.box_upper (fun a b d t => Upper.one_path none a b d t) l x y hp
  have eq : full X Y / 2 - p = m := by
    have low := Lower.path_lower h hp
    omega
  have path : Path (InBox L c) X Y (full X Y / 2 - p) := eq.symm ▸ h
  exact ⟨p, hp, exact_cost hp path, exact_cost hp (path.weaken (fun _ hx => hx.1))⟩

end DegreeBox
