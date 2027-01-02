/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Sweep.Step
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.Deletion
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Schur

/-! # Peeling and step identities for sweeps -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

namespace Sweep
open C09 Filter
open scoped Quaternion Topology

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.MatrixLaw]

variable {c r ε : ℝ} {n : ℕ} {J L : Type} [Fintype J] [Fintype L]

open scoped Classical in
/-- The matrix on `Unit ⊕ Empty` with the single scalar entry `c`. -/
def singleton (c : ℝ) : HMat (Unit ⊕ Empty) := (HMat.scalar c).block 0 0

open scoped Classical in
lemma singleton_peel (hc : 0 < c) : Peel (singleton c) () 1 c 0 0 := by
  refine ⟨hc, Empty, inferInstance, Function.Embedding.ofIsEmpty, ?_, 1, 0,
    HMat.aug 0 0 c, ?_, HMat.posDef_one, HMat.det_one.symm, HMat.schur_zero ..⟩
  · rintro ⟨⟩; simp [Set.mem_range]
  · ext x y : 2
    rcases x with x|(x|x) <;> cases x
    rcases y with y|(y|y) <;> cases y
    rw [HMat.select_apply]; rfl

open scoped Classical in
lemma eventually_singleton (hc : 0 < c) (hr : c ≤ r) (hε : 0 < ε) :
    ∀ᶠ n in atTop, StepLE (center S) a n (singleton c) () r ε := by
  have h := eventually_step S (hc.trans_le hr) (singleton_peel hc)
    (N := fun n => n) tendsto_id tendsto_const_nhds hε
  simpa only [bill_zero S hc hr, mul_zero, zero_add] using h

omit [Fintype J] in
open scoped Classical in
lemma diagonal_repDiag [Finite J] (D : HMat J) (x : J × Fin n) :
    (repDiag a n D).diagonal x = (a : ℝ)⁻¹ + (D.diagonal x.1 - 1) / n := by
  cases nonempty_fintype J
  rw [repDiag_eq, HMat.diagonal, sprBlock_apply, amplitude_fst, Nat.card_fin, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]
  simp [QMat.one_apply, HMat.diagonal]
  ring

omit [Fintype J] in
open scoped Classical in
lemma step_entry [Finite J] (D : HMat J) (q : J) (i j : Fin n) :
    repDiag a n D (q, i) (q, j) =
      expand a n (singleton (D.diagonal q)) (.inl ((), i)) (.inl ((), j)) := by
  cases nonempty_fintype J
  rw [repDiag_eq, sprBlock_apply, expand, expandMat_inl_inl]
  simp [singleton, QMat.one_apply, ← Quaternion.coe_mul_eq_smul, HMat.coe_diagonal]

omit [Fintype L] in
open scoped Classical in
private lemma width_bound [Finite L] (ha : 0 < a) (hn : 0 < n) {D : HMat J} (hr : 0 < r)
    (hd : ∀ q, D.diagonal q ≤ r)
    (e : L ↪ J × Fin n) {M : HMat L} (h : M ≤ (repDiag a n D).select e)
    (s : Finset L) :
    ∏ x ∈ s, max (widths a M x) 0 ≤ Real.exp (Fintype.card J * (a * r)) := by
  cases nonempty_fintype L
  have hw (x : L) : widths a M x ≤ Real.exp (a * r / n) := by
    unfold widths
    have hx : M.diagonal x ≤ (repDiag a n D).diagonal (e x) := by
      simpa only [HMat.diagonal, HMat.select_apply] using HMat.diagonal_mono h x
    apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
    rw [diagonal_repDiag, mul_add, mul_inv_cancel₀ (by positivity),
      ← mul_div_assoc, add_comm]
    apply le_trans _ (Real.add_one_le_exp _)
    gcongr; linarith [hd (e x).1]
  calc
    _ ≤ ∏ _x ∈ s, Real.exp (a * r / n) :=
      Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _)
        (fun x _ => max_le (hw x) (by positivity))
    _ ≤ _ := by
      rw [Finset.prod_const, ← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_div_assoc,
        div_le_iff₀ (by positivity), mul_right_comm _ (_ * r) (n : ℝ)]
      have hs := (Finset.card_le_univ s).trans (Fintype.card_le_of_embedding e)
      simp only [Fintype.card_prod, Fintype.card_fin] at hs
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

omit [Fintype J] in
open scoped Classical in
lemma eventually_rep [Finite J] {D : HMat J} (h : D.PosDef)
    (hr : 0 < r) (hd : ∀ q, D.diagonal q ≤ r) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ (q : J) (i : Fin n) {L : Type} [Fintype L]
      (e : L ↪ J × Fin n) (l : L),
      e l = (q,i) →
      (∀ j, (q,j) ∈ Set.range e ↔ j ≤ i) →
      S.center 0 ((repDiag a n D).select e - (length a r i / a) • HMat.diagId {l}) ≤ ε / n := by
  cases nonempty_fintype J
  let R := Real.exp (Fintype.card J * (a * r))
  have hR : 0 < R := Real.exp_pos _
  apply eventually_all.mpr
  intro q
  filter_upwards [eventually_singleton S (h.diagonal_pos q) (hd q) (div_pos hε hR)] with n hn
  intro i L _ e l hl he
  let M := (repDiag a n D).select e - (length a r i / a) • HMat.diagId {l}
  let K := {x : L // (e x).1 = q}
  have hk (x : K) : e x.val = (q, (e x.val).2) := Prod.ext x.property rfl
  let k : K := ⟨l, by simp [hl]⟩
  let e' : K ↪ (Unit × Fin n) ⊕ Empty :=
    ⟨fun x => .inl ((), (e x.val).2), by
      intro x y; simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      intro hxy
      apply Subtype.ext; apply e.injective; rw [hk x, hk y, hxy]⟩
  have hsmall : S.center 0 (M.select (Subtype.val : K → L)) ≤ ε / R / n := by
    have hc : ((repDiag a n D).select e).select (Subtype.val : K → L) =
        (expand a n (singleton (D.diagonal q))).select e' := by
      ext x y : 2
      simp only [HMat.select_apply]
      rw [hk x, hk y]
      exact step_entry ..
    change S.center 0 (((repDiag a n D).select e - (length a r i / a) •
      HMat.diagId {k.val}).select Subtype.val) ≤ _
    rw [select_trim _ _ Subtype.val_injective, hc]
    apply hn i e' k
      (show (Sum.inl ((), (e l).2) : (Unit × Fin n) ⊕ Empty) = Sum.inl ((), i) by rw [hl])
    rintro (⟨u, j⟩|z)
    · cases u
      simp only [Set.mem_range, e', Sum.inl.injEq, Prod.mk.injEq, true_and, forall_eq']
      rw [← he]
      constructor
      · rintro ⟨x, h⟩
        have h' : (e x.val).2 = j := congrArg Prod.snd (Sum.inl.inj h)
        exact ⟨x.val, (hk x).trans (by rw [h'])⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨x, by simp [hx]⟩, congrArg (fun p => Sum.inl ((), p.2)) hx⟩
    · cases z
  apply (S.center_le_select 0 M (f := (Subtype.val : K → L)) Subtype.val_injective).trans
  rw [div_right_comm] at hsmall
  apply le_trans _ ((div_mul_cancel₀ _ hR.ne').le)
  apply mul_le_mul hsmall _ (Finset.prod_nonneg fun _ _ => le_max_right _ _) (by positivity)
  exact width_bound (Sky.Basic.pos' S) i.pos hr hd e
    (sub_le_self _ (smul_nonneg (div_nonneg (length_pos ..).le (by positivity))
      (HMat.diagId_nonneg _))) _

open scoped Classical in
instance service : Service where
  of_sky S := {
    eventually_step := eventually_step S
    bill_zero := bill_zero S
    bill_rep := fun h _ _ => bill_rep S h
    volume_rep := volume_rep S
    eventually_rep := fun h _ hr hd _ hε => eventually_rep S h hr hd hε
  }

end Sweep
end OAI.NumberTheory.BSD.RADCOM.C10
