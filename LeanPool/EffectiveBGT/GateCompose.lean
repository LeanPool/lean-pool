/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GateMove

/-! Composition and uniqueness of labels in the original 200-local
window. No long word is evaluated in the local group. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Local Local.Paths
open scoped Pointwise

variable {G H : Type} [Group H] {L : Local G} {K K' : Local.Budget} {D A : Finset G}
  {R : Regular L D K} {ρ : ℝ} {P : Patch R ρ H}
  {x y z : G} {a b : P.W} {M N r n m i j : ℕ}

open Classical in
/-- The containment of the required local power of the smaller alphabet in the original fourth
power. -/
structure Within (P : Patch R ρ H) (h : L.Covered K' A) : Prop where
  inside : L.power D 200 ⊆ L.power A 4

namespace Within
variable {h : L.Covered K' A} (V : P.Within h)
include V

open Classical in
theorem loc {c : ℝ} (hx : x ∈ R.inner c) : x ∈ L.power A 4 :=
  V.inside (pad P.h hx.1.1 (by decide) le_rfl)

open Classical in
theorem compose (hx : x ∈ L.power A i) (hy : y ∈ L.power A j) (le : i + j ≤ 100)
    (l : P.Move M N m x a) (r : P.Move M N n y b) (bb : b ∈ P.S ^ n) :
    P.Move M N (m + n) (L.total x y) (a * b) := by
  intro k len v hv t ht z hz eq
  obtain ⟨w, hw, ew, qw⟩ := r k (by omega) v hv t ht z hz eq
  have v' : b * v ∈ P.S ^ (n + k) := by rw [pow_add]; exact mul_mem_mul bb hv
  obtain ⟨u, hu, eu, qu⟩ := l (n + k) (by omega) _ v' t ht w hw
    (by rw [qw, eq, mul_inv_rev]; simp only [mul_assoc])
  refine ⟨_, hu, Window.swap h hx hy (V.loc hz) (V.loc hw) (V.loc hu) (by omega) eu ew,?_⟩
  rw [qu, qw, mul_inv_rev]
  simp only [mul_assoc]

open Classical in
theorem combine (hx : x ∈ L.power A i) (hy : y ∈ L.power A j) (le : i + j ≤ 100)
    (l : P.Match M N m x a) (r : P.Match M N n y b) :
    P.Match M N (m + n) (L.total x y) (a * b) := by
  refine ⟨by rw [pow_add]; exact mul_mem_mul l.1 r.1,
    V.compose hx hy le l.2.1 r.2.1 r.1,?_⟩
  rw [Window.flip h hx hy le, mul_inv_rev, Nat.add_comm]
  exact V.compose (inverse_power h hy (by omega)) (inverse_power h hx (by omega))
    (by omega) r.2.2 l.2.2 l.invert.1

open Classical in
theorem same (hx : x ∈ L.power A i) (le : i ≤ 80) (pm : m ≤ M) (pn : n ≤ M)
    (l : P.Match M N m x a) (r : P.Match M N n x b) : P.label N a = P.label N b := by
  apply P.label_eq
  intro t ht
  obtain ⟨z, hz, rfl⟩ := P.mem_ball.mp ht
  have z1 := P.within hz one_le
  have v : (1 : P.W) ∈ P.S ^ 0 := by simp
  obtain ⟨u, hu, eu, qu⟩ := l.2.1 0 (by omega) _ v _ ht z z1 (by simp)
  obtain ⟨w, hw, ew, qw⟩ := r.2.1 0 (by omega) _ v _ ht z z1 (by simp)
  rw [← qu, ← qw, Window.cancelR h (V.loc hu) (V.loc hw) hx (by omega) (eu.symm.trans ew)]

end Within

open Classical in
/-- The chart elements represented by bounded words and matching some original element at the given
scale. -/
def gate (P : Patch R ρ H) (A : Finset G) (M N m i : ℕ) : Finset P.W :=
  (P.S ^ m).filter fun a => ∃ x ∈ L.power A i, P.Match M N m x a

open Classical in
theorem mem_gate :
    a ∈ P.gate A M N m i ↔ ∃ x ∈ L.power A i, P.Match M N m x a :=
  ⟨fun h => (mem_filter.mp h).2, fun ⟨x, hx, f⟩ => mem_filter.mpr ⟨f.1, x, hx, f⟩⟩

open Classical in
theorem gate_cost : P.gate A M N m i ⊆ P.S ^ m := filter_subset _ _

open Classical in
/-- The quotient labels attained by the finite gate. -/
def labels (P : Patch R ρ H) (A : Finset G) (M N m i : ℕ) :=
  (P.gate A M N m i).image (P.label N)

open Classical in
theorem mem_labels {g : P.Action N} :
    g ∈ P.labels A M N m i ↔
      ∃ (x : G), x ∈ L.power A i ∧ ∃ a : P.W, P.Match M N m x a ∧ P.label N a = g := by
  rw [labels, mem_image]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨x, hx, l⟩ := mem_gate.mp ha
    exact ⟨x, hx, a, l, e⟩
  rintro ⟨x, hx, a, l, e⟩
  exact ⟨a, mem_gate.mpr ⟨x, hx, l⟩, e⟩

namespace Within
variable {h : L.Covered K' A} (V : P.Within h)
include V

open Classical in
theorem start (q : P.Ready r M N) : P.S ⊆ P.gate A M N 1 4 := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := P.mem_ball.mp hu
  exact mem_gate.mpr ⟨x, V.loc hx, q.start hx⟩

open Classical in
theorem multiply (le : i + j ≤ 100) : P.gate A M N m i * P.gate A M N n j ⊆
    P.gate A M N (m + n) (i + j) := by
  intro a ha
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp ha
  obtain ⟨x, hx, l⟩ := mem_gate.mp hu
  obtain ⟨y, hy, t⟩ := mem_gate.mp hv
  exact mem_gate.mpr ⟨_, Window.pair_mem h hx hy (by omega), V.combine hx hy le l t⟩

open Classical in
omit V in
theorem mono (h : L.Covered K' A) (len : m ≤ n) (le : i ≤ j) (sm : j ≤ 200) :
    P.gate A M N m i ⊆ P.gate A M N n j := by
  intro a ha
  obtain ⟨x, hx, f⟩ := mem_gate.mp ha
  exact mem_gate.mpr ⟨x, pad h hx le sm, f.extend len⟩

end Within

end BGT.Layers.Patch
