/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.NonTT
public import LeanPool.SevenCosines.Classify

/-! # Assembly of the seven-point rigidity theorem -/

@[expose] public section

namespace Sept
noncomputable section
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : ι → K} {u v : ι → E} {a b : K} {e d : Bool}
variable [Fintype ι]

theorem Input.noSine (h : Input f σ m x y a b u v true d) (hc : Fintype.card ι = 7) : False := by
  obtain ⟨A, B, H⟩ := h.prepare (by omega)
  by_cases ha : A = 0
  · subst A
    cases d
    · have h3 := H.nonunitHT; omega
    · have h2 := H.nonunitHH; omega
  · obtain ⟨k, l, p, q, H⟩ := H.unit ha
    cases d
    · have h6 := H.HT; omega
    · have h6 := H.HH; omega

theorem Input.traces (h : Input f σ m x y a b u v false false) (hc : Fintype.card ι = 7)
    (hor : (∃ i, x i = 0) → (∃ i, y i = 0)) : OrderedGold a b := by
  obtain ⟨A, B, H⟩ := h.prepare (by omega)
  by_cases ha : A = 0
  · subst A; have h6 := H.nonunitTT; omega
  · obtain ⟨k, l, p, q, H⟩ := H.unit ha
    exact H.TT hc hor

theorem Input.seven (h : Input f σ m x y a b u v e d) (hc : Fintype.card ι = 7) :
    e = false ∧ d = false ∧ OrderedGold a b := by
  cases e
  · cases d
    · refine ⟨rfl, rfl, ?_⟩
      by_cases hor : (∃ i, x i = 0) → (∃ i, y i = 0)
      · exact h.traces hc hor
      · have hh := h.swap.traces hc (by intro hy; exact (hor (fun _ ↦ hy)).elim)
        unfold OrderedGold at *
        rw [show -(-a / b) / (1 / b) = a by have := h.slope; field_simp] at hh
        exact hh.symm
    · exact (h.swap.noSine hc).elim
  · exact (h.noSine hc).elim

omit [CharZero K] [Fintype ι] in
theorem Line.change (h : Line x y a b) {j i : K} (hj : j ≠ 0) (hi : i ≠ 0) :
    Line (fun k ↦ x k / j) (fun k ↦ y k / i) (a / i) (b * j / i) := by
  refine ⟨fun _ _ H ↦ h.inj ((div_left_inj₀ hj).mp H), div_ne_zero h.nz hi,
    div_ne_zero (mul_ne_zero h.slope hj) hi, fun k ↦ ?_⟩
  rw [h.eq]
  field_simp

theorem generalSeven [IsAlgClosed K] [Normal ℚ K] (L : Line x y a b)
    (hc : Fintype.card ι = 7)
    (w z : ι → K) (n : ℕ) (hn : 0 < n)
    (hw : ∀ i, w i ^ (4 * n) = 1) (hz : ∀ i, z i ^ (4 * n) = 1)
    (hx : ∀ i, x i = tr (w i)) (hy : ∀ i, y i = tr (z i)) :
    OrderedGold a b := by
  obtain ⟨m, hm, h1, h2⟩ := descent L (by omega) w z n hn hw hz hx hy
  obtain ⟨e, d, he, hd⟩ := get_signs L (by omega) w z m hm.pos h1 h2 hx hy
  obtain ⟨σ, hσ⟩ := powerAuto (K := K) hm.pos.ne' (Nat.coprime_two_left.mpr hm)
  obtain ⟨E, iE, icE, ⟨f⟩⟩ := residue_exists K
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show (0 : ℕ) < 2 by decide)
  let j (b : Bool) : K := if b then t else 1
  have hj (b) : (j b) ^ 2 = sign b := by cases b <;> simp [j, sign, ht]
  have hne (b) : j b ≠ 0 := by
    intro he
    have H := hj b
    rw [he, _root_.zero_pow (by decide : 2 ≠ 0)] at H
    exact sign_ne b H.symm
  choose u hu using fun k ↦ transform f hm e (j e) (hj e) (w k) (hx k) (he k)
  choose v hv using fun k ↦ transform f hm d (j d) (hj d) (z k) (hy k) (hd k)
  have H : Input f σ m (fun k ↦ x k / j e) (fun k ↦ y k / j d) (a / j d) (b * j e / j d) u v e d :=
    ⟨L.change (hne e) (hne d), hm, hσ, hu, hv⟩
  obtain ⟨rfl, rfl, Hgold⟩ := H.seven hc
  simpa [j] using Hgold
end
end Sept
