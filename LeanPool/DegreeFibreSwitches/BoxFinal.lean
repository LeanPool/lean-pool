/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxClassify
public import LeanPool.DegreeFibreSwitches.BoxHole
public import LeanPool.DegreeFibreSwitches.BoxSeparated
public import LeanPool.DegreeFibreSwitches.BoxDistance
public import LeanPool.DegreeFibreSwitches.BoxLift
public import LeanPool.DegreeFibreSwitches.BoxWidths

/-!
# The first disconnected layer

An arbitrary lower multiset L and residual widths c specify the original
box. The first theorem compares the sublevel sets at *every* natural
budget, including when either minimum is infinite. The second states the
connectivity, parity, truncation and fixed-support consequences.
-/

@[expose] public section
namespace DegreeBox

/-- Across all labelled degree vectors, a disconnected pair with full
    discrepancy at most k exists exactly when a cycle or a pair of
    separated trails of total length at most k exists. -/
theorem first_disconnection {n : Nat} (L : Graph n) (c : Caps n) (hL : Clean L) (k : Nat) :
    Disconnected L c k ↔ Obstruction c k := by
  have original : Disconnected L c k ↔ Broken (InBox L c) k := by
    simp only [Disconnected, Broken, within_iff]
  rw [original, broken_lift hL]
  refine ⟨obstruction_of_broken, ?_⟩
  rintro (⟨a,w,h,b⟩ | ⟨a,u,v,h,b⟩)
  · exact broken_of_hole h b
  · exact broken_of_separated h b

/-- Empty families, the first finite discrepancy, truncation at two, and
    monotonicity under widening with unchanged positive support. -/
theorem layer_consequences {n : Nat} (L : Graph n) (c : Caps n) (hL : Clean L) :
    ((∀ X Y, InBox L c X → InBox L c Y → Same X Y → Reach (InBox L c) X Y) ↔
      ¬ ∃ k, Obstruction c k) ∧
    (∀ k, Disconnected L c k → (∀ m, m < k → ¬ Disconnected L c m) →
      6 ≤ k ∧ k % 2 = 0) ∧
    (∀ k, Disconnected L (fun e => min (c e) 2) k ↔ Disconnected L c k) ∧
    (∀ d : Caps n, (∀ e : Edge n, e.1.val < e.2.val →
      c e ≤ d e ∧ (0 < c e ↔ 0 < d e)) →
      ∀ k, Disconnected L c k → Disconnected L d k) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rintro conn ⟨k, obs⟩
    obtain ⟨X,Y,hx,hy,s,bad,_⟩ := (first_disconnection L c hL k).mpr obs
    exact bad (conn X Y hx hy s)
  · intro empty X Y hx hy s
    apply Classical.byContradiction
    intro bad
    exact empty ⟨full X Y,(first_disconnection L c hL _).mp
      ⟨X,Y,hx,hy,s,bad,Nat.le_refl _⟩⟩
  · intro k hd least
    obtain ⟨m,lo,even,le,obs⟩ :=
      obstruction_spec ((first_disconnection L c hL k).mp hd)
    have eq : m = k := Nat.le_antisymm le (Nat.le_of_not_lt (fun lt =>
      least m lt ((first_disconnection L c hL m).mpr obs)))
    exact eq ▸ And.intro lo even
  · intro k
    rw [first_disconnection L _ hL, first_disconnection L c hL]
    constructor <;> apply obstruction_mono <;> intro e he <;> omega
  · intro d widen k
    rw [first_disconnection L c hL, first_disconnection L d hL]
    exact obstruction_mono (fun e he => (widen e he).2)
      (fun e he => by have := (widen e he).1; omega)

end DegreeBox
