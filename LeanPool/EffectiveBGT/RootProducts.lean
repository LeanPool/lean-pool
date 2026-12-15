/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootExpansion

/-! Recovering the actual partial products of the local group. A
uniform bound on right folds gives all interval products by the
original controlled-product lemma. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise

variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A X : Finset G}
  {h : L.Covered K A} {σ : G → Perm (Window L A)} {S : Finset (Perm (Window L A))}
  {p : Perm (Window L A)} {r n k : ℕ}

variable [Fintype (Window L A)]
omit [Fintype (Window L A)] in
theorem symmetric_points (s : Alphabet S) (acts : ∀ p ∈ S, Acts h p 4 4) :
    L.Symmetric (points h S) := by
  refine ⟨points_one h s.unit,?_⟩
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_points.mp hx
  exact mem_points.mpr ⟨_, s.inv _ hp,
    (acts _ hp).inv_point (by decide) le_rfl (by decide)⟩

/-- A finite alphabet for which the local products are represented correctly through length `n`. -/
structure Valid (h : L.Covered K A) (S : Finset (Perm (Window L A))) (n : ℕ) : Prop where
  alpha : Alphabet S
  pos : 1 ≤ n
  endpts : ∀ p ∈ S ^ n, Acts h p 4 4

namespace Valid
variable (V : Valid h S n)
include V

theorem act (hk : k ≤ n) (hp : p ∈ S ^ k) : Acts h p 4 4 :=
  V.endpts p (V.alpha.pad hp hk)

theorem step (hp : p ∈ S) : Acts h p 4 4 := V.endpts p (in_power V.alpha.unit hp V.pos)

theorem symm : L.Symmetric (points h S) := symmetric_points V.alpha (fun _ hp => V.step hp)

theorem fold {w : List G} (len : w.length ≤ n) (mem : ∀ x ∈ w, x ∈ points h S) :
    ∃ p ∈ S ^ w.length, atId h p = L.val w := by
  induction w with
  | nil => exact ⟨1, by simp, rfl⟩
  | cons x w ih =>
    rw [List.length_cons] at len ⊢
    obtain ⟨p, hp, rfl⟩ := mem_points.mp (mem x (by simp))
    obtain ⟨q, hq, e⟩ := ih (by omega) (fun y hy => mem y (by simp [hy]))
    rw [pow_succ']
    refine ⟨p * q, mul_mem_mul hp hq,?_⟩
    rw [(V.step hp).total (V.act (by omega) hq).loc le_rfl (by decide), e]
    rfl

theorem small (w : List G) (len : w.length ≤ n) (mem : ∀ x ∈ w, x ∈ points h S) :
    L.val w ∈ L.power A 4 := by
  obtain ⟨p, hp, e⟩ := V.fold len mem
  rw [← e]
  exact (V.act len hp).loc

theorem product {w : List G} (len : w.length ≤ n) (mem : ∀ x ∈ w, x ∈ points h S) :
    L.Product w (L.val w) := Paths.controlled_product h V.small len mem

theorem domain (hk : k ≤ n) : L.Domain (points h S) k := by
  rintro w ⟨l, m⟩
  exact ⟨_, V.product (l.le.trans hk) m⟩

theorem power_le (hk : k ≤ n) : L.power (points h S) k ⊆ L.power A 4 := by
  rintro x ⟨w, ⟨l, m⟩, p⟩
  rw [← Paths.product_val p]
  exact V.small _ (l.le.trans hk) m

theorem lift_word (hk : k ≤ n) (hp : p ∈ S ^ k) :
    ∃ w, Words (points h S) k w ∧ L.val w = atId h p := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, mem_one] at hp
    exact ⟨[], ⟨rfl, by simp⟩, by rw [hp]; rfl⟩
  | succ k ih =>
    rw [pow_succ'] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hp
    obtain ⟨w, ⟨l, m⟩, e⟩ := ih (by omega) hy
    refine ⟨atId h x :: w, ⟨by simp [l],?_⟩,?_⟩
    · exact List.forall_mem_cons.mpr ⟨mem_points.mpr ⟨x, hx, rfl⟩, m⟩
    rw [(V.step hx).total (V.act (by omega) hy).loc le_rfl (by decide), ← e]
    rfl

theorem power (hk : k ≤ n) : L.power (points h S) k = ↑(points h (S ^ k)) := by
  ext x
  constructor
  · rintro ⟨w, ⟨l, m⟩, p⟩
    obtain ⟨g, hg, e⟩ := V.fold (l.le.trans hk) m
    rw [l] at hg
    exact mem_points.mpr ⟨g, hg, e.trans (Paths.product_val p)⟩
  intro hx
  obtain ⟨g, hg, rfl⟩ := mem_points.mp hx
  obtain ⟨w, ⟨l, m⟩, e⟩ := V.lift_word hk hg
  exact ⟨w, ⟨l, m⟩, e ▸ V.product (l.le.trans hk) m⟩

end Valid

theorem Lift.difference (l : Lift h σ) (sub : X ⊆ A) (z : G) :
    z ∈ points h (ratios σ X) ↔ ∃ x ∈ X, ∃ y ∈ X, L.mul (L.inv x) y z := by
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_points.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_ratios.mp hp
    exact ⟨x, hx, y, hy, l.ratio_value (sub hx) (sub hy)⟩
  rintro ⟨x, hx, y, hy, m⟩
  exact mem_points.mpr ⟨_, mem_ratios.mpr ⟨x, hx, y, hy, rfl⟩,
    L.unique (l.ratio_value (sub hx) (sub hy)) m⟩

end BGT.Root
