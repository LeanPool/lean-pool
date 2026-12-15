/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ProjectedWindow
public import LeanPool.EffectiveBGT.Halving
public import LeanPool.EffectiveBGT.Volume
public import LeanPool.EffectiveBGT.Radii

/-! Packing the quotient chart by disjoint translates of the test
set. The same test set supplies the initial volume in the halving
argument. Both counts are relative to the original window. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Finset Spectral Local Local.Paths

variable {G : Type} [DecidableEq G] {L : Local G} {K K' : Local.Budget} {A D F : Finset G}
  [Fintype (Window L A)] {E u U B J : ℕ}

/-- A restricted alphabet with controlled cover and a large regular chart. -/
structure Rich (h : L.Covered K A) (E : ℕ) where
  /-- The covering budget of the restricted alphabet. -/
  budget : Local.Budget
  /-- The restricted approximate group used to build the chart. -/
  set : Finset G
  profile : L.Covered budget set
  inside : L.power set 200 ⊆ L.power A 4
  /-- The regular model carried by the restricted alphabet. -/
  reg : Regular L set budget
  /-- The finite test set contained in the small chart ball. -/
  test : Finset G
  ball : (test : Set G) ⊆ reg.inner (1 / 1000 / 10)
  density : Fintype.card (Window L A) ≤ 2 ^ E * test.card

omit [DecidableEq G]

theorem Scales.rich (C : Scales u B J U) (h : L.Covered K A) (lim : param K ≤ 2 ^ u) :
    Nonempty (Rich h (B + U ^ 1650)) := by
  obtain ⟨K', D, F, R, H, inc, sub, c⟩ := C.chart h lim
  exact ⟨K', D, H, inc, R, F, sub, c⟩

namespace Rich
variable {h : L.Covered K A} (Z : Rich h E)

theorem pack : (Z.reg.chart Z.profile).HalfPacking (2 ^ E) := by
  let R := Z.reg
  have H := Z.profile
  intro a pos le α inst f hf
  obtain ⟨g, bound, sep⟩ := (R.chart H).amplify_family pos le hf
  have mem (x : ↥Z.test) : x.val ∈ R.inner (1 / 1000 / 10) := Z.ball x.property
  have into (x : α × ↥Z.test) : L.total (R.rep (g x.1)) x.2.val ∈ L.power A 72 := by
    have p := (R.rep_mem (g x.1)).1.1
    have q := (mem x.2).1.1
    exact pad h (Z.inside (pad H (joined H p q (by decide) (total_mul H p q (by decide)))
      (by decide) le_rfl)) (by decide) (by decide)
  let f' : α × ↥Z.test → Window L A := fun x => ⟨_, into x⟩
  have inj : Function.Injective f' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ eq
    have e : L.total (R.rep (g i)) u.val = L.total (R.rep (g j)) v.val := congrArg Subtype.val eq
    have ij := sep i j (R.packing_shift H (bound i) (bound j) (mem u) (mem v) e)
    subst j
    have p := (R.rep_mem (g i)).1.1
    have m := total_mul H p (mem u).1.1 (by decide)
    have n := total_mul H p (mem v).1.1 (by decide)
    rw [e] at m
    have r := pad H (joined H p (mem v).1.1 (by decide) n) (n := 72) (by decide) (by decide)
    have s := pad H p (n := 12) (by decide) (by decide)
    exact Prod.ext rfl (Subtype.ext (L.unique (cancel_shift H s r m) (cancel_shift H s r n)))
  have count := Fintype.card_le_of_injective f' inj
  rw [Fintype.card_prod, Fintype.card_coe] at count
  have p := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (Fintype.card_pos_iff.mpr ⟨origin h⟩) Z.density)
  exact Nat.le_of_mul_le_mul_right (count.trans Z.density) p

theorem volume {a : ℝ} {j : ℕ}
    (scale : (1 / 1000 : ℝ) / 2 ^ j ≤ a) {P : Finset G} (sub : Z.reg.inner (a / 10) ⊆ P) :
    Fintype.card (Window L A) ≤ 2 ^ (E * (j + 1)) * P.card := by
  let R := Z.reg
  have H := Z.profile
  have first : Z.test ⊆ R.ballFin H (1 / 1000) := fun _ hx => (R.mem_ballFin H).mpr (Z.ball hx)
  have size := R.iterate_halves H Z.pack j (a := 1 / 1000) (by norm_num) (by norm_num)
  rw [pow_mul, pow_succ', mul_assoc]
  apply Z.density.trans
  apply Nat.mul_le_mul_left
  apply ((card_le_card first).trans size).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  exact sub (R.mono (by linarith : (1 / 1000 : ℝ) / 2 ^ j / 10 ≤ a / 10) ((R.mem_ballFin H).mp hx))

end Rich

theorem window_lower {W : Finset G} (sub : (W : Set G) ⊆ L.power A 72) :
    W.card ≤ Fintype.card (Window L A) := by
  let f : ↥W → Window L A := fun x => ⟨_, sub x.property⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (congrArg (fun z : Window L A => z.val) e)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

end BGT.Root
