/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.GroupTheory.SemidirectProduct
public import LeanPool.EffectiveBGT.PatchLocalAction

/-! From the constant-power project, ExtendAction.lean. -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular.Layer
variable {G : Type} {L : Local G} {A : Finset G} {K : Local.Budget} {R : Regular L A K}
  {a b c t δ B s : ℝ} {x y : G} {P T : Set G} {i j : ℤ}
  (D : R.Layer P T δ c B)
  {H J : Type} [Group H] [Group J] {f : G → H}
include D

open Classical in
theorem act_unit (hi : 4 * D.cost i ≤ c) : D.act i L.e = L.e := by
  rw [act, L.total_eq (L.right _), D.plus (by rw [cost_neg]; linarith), add_neg_cancel, p_zero]

open Classical in
/-- Extend the two local conjugations separately, then test both compositions
on the determining set of the tail group. -/
theorem automorphism (M : R.Develops T δ a b f) (bc : 1 ≤ b) (ac : a ≤ c)
    (room : 16 * δ ≤ a / 16 / b) :
    ∃ σ : MulAut H, ∀ i : ℤ, (i = 1 ∨ i = -1) →
      ∀ x ∈ R.part T (a / 16 / b), (σ ^ i) (f x) = f (D.act i x) := by
  have bp : 0 < b := by linarith
  have dp := D.positive
  have w := (le_div_iff₀ bp).mp room
  have sm : 16 * δ ≤ a / 16 := room.trans (div_le_self (by nlinarith) bc)
  have size {i} (e : i = 1 ∨ i = -1) : D.cost i ≤ a / 16 :=
    (D.signed e).2.2.le.trans (by linarith [D.le])
  have lift (i : ℤ) (e : i = 1 ∨ i = -1) :
      ∃ v : H →* H, ∀ x ∈ R.part T (a / 16 / b), v (f x) = f (D.act i x) := by
    apply M.extend (by nlinarith) (by linarith) (fun x => f (D.act i x))
    have mem {x} (hx : x ∈ R.part T (a / 16)) : D.act i x ∈ R.part T a :=
      widen (by linarith : 16 * (a / 16) ≤ a) (D.act_mem (size e) hx (by linarith))
    refine ⟨by dsimp only; rw [D.act_unit (by linarith [size e]), M.hom.1],?_⟩
    intro x y hx hy hz
    have eq := D.act_mul (size e) hx hy (by linarith)
    have z := mem hz
    dsimp only
    rw [eq] at z ⊢
    exact M.hom.2 (mem hx) (mem hy) z
  obtain ⟨v, hv⟩ := lift 1 (.inl rfl)
  obtain ⟨w, hw⟩ := lift (-1) (.inr rfl)
  have undo (i j : ℤ) (ei : i = 1 ∨ i = -1) (ej : j = 1 ∨ j = -1)
      (e : i + j = 0) (v w : H →* H)
      (hv : ∀ x ∈ R.part T (a / 16 / b), v (f x) = f (D.act i x))
      (hw : ∀ x ∈ R.part T (a / 16 / b), w (f x) = f (D.act j x)) :
      Function.LeftInverse v w := by
    suffices v.comp w = MonoidHom.id H from fun x => DFunLike.congr_fun this x
    apply M.unique
    intro x hx
    have ci := (D.signed ei).2.2.le.trans D.le
    have cj := (D.signed ej).2.2.le.trans D.le
    have hc : 16 * δ ≤ c := by linarith [D.room]
    rw [MonoidHom.comp_apply, hw x (widen (by linarith) hx),
      hv _ (widen room (D.act_mem cj hx hc)), ← D.act_plus ci cj hx.1 hc, e, act_zero]
    rfl
  let σ : MulAut H :=
    { toFun := v
      invFun := w
      left_inv := undo _ _ (.inr rfl) (.inl rfl) (by decide) w v hw hv
      right_inv := undo _ _ (.inl rfl) (.inr rfl) (by decide) v w hv hw
      map_mul' := map_mul v }
  refine ⟨σ,?_⟩
  rintro i (rfl|rfl)
  · rw [zpow_one]; exact hv
  rw [zpow_neg, zpow_one]; exact hw

open Classical in
theorem iterate {σ : MulAut H}
    (lift : ∀ i : ℤ, (i = 1 ∨ i = -1) →
      ∀ x ∈ R.part T t, (σ ^ i) (f x) = f (D.act i x))
    (ht : 16 * a ≤ t) (hc : 16 * a ≤ c) (hi : D.cost i ≤ a)
    (hx : x ∈ R.part T a) : (σ ^ i) (f x) = f (D.act i x) := by
  induction i using D.induction with
  | z => rw [act_zero, zpow_zero, MulAut.one_apply]
  | step s n sign eq _ ih =>
    have hn : D.cost n ≤ a := by linarith [D.pos]
    have hs : D.cost s ≤ a := (D.signed sign).2.2.le.trans (by linarith [D.nn n])
    rw [zpow_add, MulAut.mul_apply, ih hn, lift _ sign _ (widen ht (D.act_mem hn hx hc)),
      D.act_plus hs hn hx.1 hc]

open Classical in
theorem map_power {v : G → J} (V : Respects L (R.part P t) v)
    (mt : D.m ≤ t) (tc : t ≤ c) (hi : 2 * D.cost i ≤ t) :
    v (D.p i) = v D.u ^ i := by
  have mem {n} (hn : 2 * D.cost n ≤ t) : D.p n ∈ R.part P t :=
    ⟨R.mono hn (D.power_small (hn.trans tc)), (D.power_data (hn.trans tc)).1.2⟩
  have sign {s : ℤ} (e : s = 1 ∨ s = -1) : v (D.p s) = v D.u ^ s := by
    rcases e with rfl|rfl
    · rw [p_one, zpow_one]
    rw [p_neg_one, zpow_neg, zpow_one]
    have eq := L.total_eq (L.leftInv D.u)
    apply mul_eq_one_iff_eq_inv.mp
    rw [← V.2 (widen mt ⟨R.inverse D.h D.gen.1, D.neg⟩) (widen mt D.gen)
      (by rw [eq]; exact ⟨R.unit D.h (D.pos.le.trans mt), D.unit⟩), eq, V.1]
  induction i using D.induction with
  | z => rw [p_zero, V.1, zpow_zero]
  | step s n e eq l ih =>
    have hn : 2 * D.cost n ≤ t := by linarith [D.pos]
    rw [l, V.2 (widen mt (D.signed e).1) (mem hn) (l ▸ mem hi), sign e, ih hn, zpow_add]

open Classical in
theorem rest_mem (hx : x ∈ R.part P s) (hs : 8 * (B * s) ≤ c) :
    D.rest x ∈ R.part T (8 * (B * s)) := by
  have ns := (R.nn (R.near D.h hx.1)).trans hx.1.2
  have w := le_mul_of_one_le_left ns D.big
  have l : D.cost (-D.χ x) ≤ B * s := by rw [cost_neg]; exact D.bound (by linarith) hx
  have hc : 2 * D.cost (-D.χ x) ≤ c := by linarith
  obtain ⟨m, e⟩ := D.power_data hc
  have z : D.rest x ∈ R.inner (8 * (B * s)) :=
    twice D.h hx.1 (D.power_small hc) (by linarith) (by linarith [D.cap])
  obtain ⟨p, q⟩ := D.add (widen (by linarith) hx) m (R.mono hs z)
  exact ⟨z, (D.ker (R.mono hs z)).mpr ⟨p, by rw [rest, q, e, add_neg_cancel]⟩⟩

open Classical in
theorem recover (hx : x ∈ R.part P s) (hs : 8 * (B * s) ≤ c) :
    L.total (D.rest x) (D.p (D.χ x)) = x := by
  have ns := (R.nn (R.near D.h hx.1)).trans hx.1.2
  have w := le_mul_of_one_le_left ns D.big
  have l : D.cost (D.χ x) ≤ B * s := D.bound (by linarith) hx
  rw [rest, near_assoc D.h hx.1.1.1 (D.member (by rw [cost_neg]; linarith))
    (D.member (by linarith)), D.back (by linarith), L.total_eq (L.right _)]

open Classical in
theorem rest_mul (hx : x ∈ R.part P s) (hy : y ∈ R.part P s)
    (hz : L.total x y ∈ R.part P s) (hs : 16 * (B * s) ≤ c) :
    D.rest (L.total x y) = L.total (D.rest x) (D.act (D.χ x) (D.rest y)) := by
  have ns := (R.nn (R.near D.h hx.1)).trans hx.1.2
  have w := le_mul_of_one_le_left ns D.big
  have sc : s ≤ c := by linarith
  have i : D.cost (D.χ x) ≤ B * s := D.bound sc hx
  have j : D.cost (D.χ y) ≤ B * s := D.bound sc hy
  have u := (D.power_data (i := D.χ x) (by linarith)).1.1
  have v := D.member (i := -D.χ x) (by rw [cost_neg]; linarith)
  have z := D.member (i := -D.χ y) (by rw [cost_neg]; linarith)
  have l := (D.rest_mem hx (by linarith)).1.1.1
  have r := R.mono (by linarith : 8 * (B * s) ≤ c) (D.rest_mem hy (by linarith)).1
  have add := (D.add (widen sc hx) (widen sc hy) (R.mono sc hz.1)).2
  rw [act, ← near_assoc D.h l (D.join4 u r) v, ← near_assoc D.h l u.1.1 r.1.1,
    D.recover hx (by linarith), rest, add, neg_add_rev,
    ← D.plus (by rw [cost_neg, cost_neg]; linarith), ← near_assoc D.h hz.1.1.1 z v,
    near_assoc D.h hx.1.1.1 hy.1.1.1 z]
  rfl

end BGT.Local.Paths.Regular.Layer
