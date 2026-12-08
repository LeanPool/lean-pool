/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.ScheduleCorners

/-! # Row counts from disjoint cylinders

For a marked column the digits of the sum vanish past its selected field.
The residual digits vanish throughout this field. Adding the two words joins
their disjoint supports. Recover the label from its cylinder and split at
the same place to invert this operation.
-/

@[expose] public section
namespace Carbery.Schedule

/-- The sum and residual determine the column in a fixed row. -/
def columnCoordinates {F : Type*} [Field F] (p : F × F) : F × F ≃ F × F where
  toFun q := (p.1 + q.1, p.2 + q.2 - p.1 * q.1)
  invFun z := (z.1 - p.1, z.2 + p.1 * (z.1 - p.1) - p.2)
  left_inv q := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring

/-- The sum lies in a selected field and the residual vanishes on its prefix. -/
def validCoords {R s} (hs : 0 < s) (p : Word s R × Word s R) : Prop :=
  ∃ l : Label R, X s hs l p.1 ∧ ∀ j, j.val < 2 ^ level s l → p.2 j = 0

private theorem low_add {R s} (p : Word s R × Word s R) (l : Label R)
    (h : ∀ j, j.val < 2 ^ level s l → p.2 j = 0) :
    ∀ j, j.val < 2 ^ level s l → (p.1 + p.2) j = p.1 j := by
  intro j hj
  simp [Pi.add_apply, h j hj]

/-- Join the sum prefix and residual suffix into one word in the selected cylinder. -/
def combined {R s} (hs : 0 < s) (p : {p // @validCoords R s hs p}) :
    {x : Word s R // ∃ l, Cyl s hs l x} :=
  ⟨p.val.1 + p.val.2, by
    obtain ⟨l, hx, hy⟩ := p.property
    exact ⟨l, cyl_congr (low_add p.val l hy) hx.1⟩⟩

theorem combined_bijective {R s} (hs : 0 < s) : Function.Bijective (@combined R s hs) := by
  constructor
  · rintro ⟨⟨x, y⟩, l, hx, hy⟩ ⟨⟨a, b⟩, k, ha, hb⟩ h
    have he : x + y = a + b := congrArg Subtype.val h
    have hcy : Cyl s hs l (x + y) := cyl_congr (low_add (x, y) l hy) hx.1
    have hcb : Cyl s hs k (a + b) := cyl_congr (low_add (a, b) k hb) ha.1
    rw [he] at hcy
    have hel := cyl_disjoint hcy hcb
    subst k
    change X s hs l x at hx
    change X s hs l a at ha
    change ∀ j, j.val < 2 ^ level s l → y j = 0 at hy
    change ∀ j, j.val < 2 ^ level s l → b j = 0 at hb
    have ex : x = a := by
      funext j
      by_cases hj : j.val < 2 ^ level s l
      · simpa [Pi.add_apply, hy j hj, hb j hj] using congrFun he j
      · rw [hx.2 j (by omega), ha.2 j (by omega)]
    have ey : y = b := add_left_cancel (ex ▸ he)
    apply Subtype.ext
    exact Prod.ext ex ey
  · rintro ⟨x, l, hx⟩
    let a : Word s R := fun j ↦ if j.val < 2 ^ level s l then x j else 0
    let b : Word s R := fun j ↦ if j.val < 2 ^ level s l then 0 else x j
    have ha : X s hs l a := ⟨cyl_congr (fun j hj ↦ by simp [a, hj]) hx,
      fun j hj ↦ by simp [a, Nat.not_lt_of_ge hj]⟩
    have hb : ∀ j, j.val < 2 ^ level s l → b j = 0 := fun j hj ↦ by simp [b, hj]
    refine ⟨⟨(a, b), l, ha, hb⟩, Subtype.ext ?_⟩
    change a + b = x
    funext j
    by_cases hj : j.val < 2 ^ level s l <;> simp [a, b, Pi.add_apply, hj]

/-- Exactly one cylinder word is obtained from each marked column in a fixed row. -/
noncomputable def markedCylinderEquiv {R s} (hs : 0 < s) (T : DigitTower (before s R))
    (p : T.F × T.F) :
    {q // (selection s R hs).Marked T p q} ≃ {x : Word s R // ∃ l, Cyl s hs l x} := by
  let e := (columnCoordinates p).trans (T.digits.toEquiv.prodCongr T.digits.toEquiv)
  have h (q) : (selection s R hs).Marked T p q ↔ validCoords hs (e q) := Iff.rfl
  exact (e.subtypeEquiv h).trans (Equiv.ofBijective _ (combined_bijective hs))

theorem card_marked_eq {R s} (hs : 0 < s) (T : DigitTower (before s R)) (p : T.F × T.F) :
    Nat.card {q // (selection s R hs).Marked T p q} =
      Nat.card {x : Word s R // ∃ l, Cyl s hs l x} :=
  Nat.card_congr (markedCylinderEquiv hs T p)

end Carbery.Schedule
