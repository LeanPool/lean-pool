/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrB

/-! # The end of Part B, XI: one step of the construction

`Stp`: a homeomorphism `Ψ` that is `w ↦ w` in the disks `‖χ a‖ ≤ 1`, and in each disk a map `H a`
between the pieces. `Stp.glue`: `Ψ` with `H a` in the pieces and `w ↦ w` in the disks `‖ψ m‖ ≤ 1`
of the next depth is a homeomorphism.
`Loc`: metrically quasiconformal near each point of a set; `Stp.loc`: the constant does not grow. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Re
open MLC.Gehr

variable {A M : Type*} {π : M → A} {r Λ : ℝ} {χ χ' : A → ℂ ≃ₜ ℂ} {ψ ψ' : M → ℂ ≃ₜ ℂ}
  {H : A → ℂ → ℂ} {Ψ : ℂ ≃ₜ ℂ}

/-- the piece of `a` -/
def Op (π : M → A) (r Λ : ℝ) (χ : A → ℂ ≃ₜ ℂ) (ψ : M → ℂ ≃ₜ ℂ) (a : A) : Set ℂ :=
  {z | Λ * ‖χ a z‖ < r ∧ ∀ m, π m = a → 1 / r < ‖ψ m z‖}

/-- the disks of one map -/
structure Nst (π : M → A) (r Λ : ℝ) (χ : A → ℂ ≃ₜ ℂ) (ψ : M → ℂ ≃ₜ ℂ) : Prop where
  one : 1 < r
  le : r ≤ Λ
  dis : ∀ a b, a ≠ b → ∀ z, ‖χ a z‖ < r → r ≤ ‖χ b z‖
  dis' : ∀ a b, a ≠ b → ∀ z, ‖ψ a z‖ < r → r ≤ ‖ψ b z‖
  nst : ∀ m z, ‖ψ m z‖ < r → Λ * ‖χ (π m) z‖ ≤ 1 / r

/-- the hypotheses of one step -/
structure Stp (π : M → A) (r Λ : ℝ) (χ χ' : A → ℂ ≃ₜ ℂ) (ψ ψ' : M → ℂ ≃ₜ ℂ) (H : A → ℂ → ℂ)
    (Ψ : ℂ ≃ₜ ℂ) : Prop where
  n : Nst π r Λ χ ψ
  n' : Nst π r Λ χ' ψ'
  id : ∀ a z, ‖χ a z‖ ≤ 1 → Ψ z = (χ' a).symm (χ a z)
  inj : ∀ a, InjOn (H a) (Op π r Λ χ ψ a)
  img : ∀ a, H a '' Op π r Λ χ ψ a = Op π r Λ χ' ψ' a
  out : ∀ a z, 1 ≤ Λ * ‖χ a z‖ → Λ * ‖χ a z‖ < r → H a z = (χ' a).symm (χ a z)
  inn : ∀ m z, 1 / r < ‖ψ m z‖ → ‖ψ m z‖ ≤ 1 → H (π m) z = (ψ' m).symm (ψ m z)

open Classical in
/-- the new map -/
def gf (Λ : ℝ) (χ : A → ℂ ≃ₜ ℂ) (ψ ψ' : M → ℂ ≃ₜ ℂ) (H : A → ℂ → ℂ) (Ψ : ℂ → ℂ) (z : ℂ) :
    ℂ :=
  if h : ∃ m, ‖ψ m z‖ ≤ 1 then (ψ' h.choose).symm (ψ h.choose z)
  else if h : ∃ a, Λ * ‖χ a z‖ < 1 then H h.choose z else Ψ z

namespace Nst
variable (n : Nst π r Λ χ ψ)
include n

lemma r0 : 0 < r := by linarith [n.one]
lemma L1 : 1 < Λ := n.one.trans_le n.le
lemma ir : 0 < 1 / r ∧ 1 / r < 1 := ⟨one_div_pos.2 n.r0, by rw [div_lt_one n.r0]; exact n.one⟩

lemma eqA {a b : A} {z : ℂ} (h : ‖χ a z‖ < r) (h' : ‖χ b z‖ < r) : a = b :=
  by_contra fun e => absurd h' (not_lt.2 (n.dis a b e z h))
lemma eqM {a b : M} {z : ℂ} (h : ‖ψ a z‖ < r) (h' : ‖ψ b z‖ < r) : a = b :=
  by_contra fun e => absurd h' (not_lt.2 (n.dis' a b e z h))

lemma small {a : A} {z : ℂ} (h : Λ * ‖χ a z‖ < r) : ‖χ a z‖ < 1 := by
  have := n.L1; have := n.le
  by_contra h1
  nlinarith [not_lt.1 h1]

lemma cover (z : ℂ) :
    (∃ m, ‖ψ m z‖ < 1) ∨ (∃ a, z ∈ Op π r Λ χ ψ a) ∨ ∀ a, 1 < Λ * ‖χ a z‖ :=
  by
  by_cases h1 : ∃ m, ‖ψ m z‖ < 1
  · exact .inl h1
  by_cases h2 : ∀ a, 1 < Λ * ‖χ a z‖
  · exact .inr (.inr h2)
  push Not at h1 h2
  obtain ⟨a, ha⟩ := h2
  exact .inr (.inl ⟨a, ha.trans_lt n.one, fun m _ => n.ir.2.trans_le (h1 m)⟩)

omit n in
lemma op [Finite M] (a : A) : IsOpen (Op π r Λ χ ψ a) :=
  by
  have : Op π r Λ χ ψ a = {z | Λ * ‖χ a z‖ < r} ∩ ⋂ m, {z | π m = a → 1 / r < ‖ψ m z‖} := by
    ext; simp [Op]
  rw [this]
  refine
    (isOpen_lt (continuous_const.mul (χ a).continuous.norm) continuous_const).inter
      (isOpen_iInter_of_finite fun m => ?_)
  by_cases h : π m = a
  · simp only [h, forall_const]; exact isOpen_lt continuous_const (ψ m).continuous.norm
  · simp [h]

end Nst

namespace Stp
variable (S : Stp π r Λ χ χ' ψ ψ' H Ψ)
include S

lemma gf1 {m : M} {z : ℂ} (h : ‖ψ m z‖ ≤ 1) : gf Λ χ ψ ψ' H Ψ z = (ψ' m).symm (ψ m z) := by
  have h1 : ∃ m, ‖ψ m z‖ ≤ 1 := ⟨m, h⟩
  have h2 : h1.choose = m := S.n.eqM (h1.choose_spec.trans_lt S.n.one) (h.trans_lt S.n.one)
  rw [gf, dite_eq_left h1, h2]

lemma gf3 {z : ℂ} (h : ∀ a, 1 ≤ Λ * ‖χ a z‖) : gf Λ χ ψ ψ' H Ψ z = Ψ z := by
  have h1 : ¬ ∃ m, ‖ψ m z‖ ≤ 1 := by
    rintro ⟨m, hm⟩
    have := S.n.nst m z (hm.trans_lt S.n.one)
    linarith [h (π m), S.n.ir.2]
  have h2 : ¬ ∃ a, Λ * ‖χ a z‖ < 1 := by rintro ⟨a, ha⟩; linarith [h a]
  rw [gf, dite_eq_right h1, dite_eq_right h2]

lemma gf2 {a : A} {z : ℂ} (h : z ∈ Op π r Λ χ ψ a) : gf Λ χ ψ ψ' H Ψ z = H a z :=
  by
  have L := S.n.L1
  have h0 := S.n.small h.1
  by_cases h1 : ∃ m, ‖ψ m z‖ ≤ 1
  · obtain ⟨m, hm⟩ := h1
    have h2 := S.n.nst m z (hm.trans_lt S.n.one)
    have h3 : π m = a :=
      S.n.eqA ((S.n.small (h2.trans_lt (S.n.ir.2.trans S.n.one))).trans S.n.one)
        (h0.trans S.n.one)
    rw [S.gf1 hm, ← h3, S.inn m z (h.2 m h3) hm]
  by_cases h2 : ∃ a, Λ * ‖χ a z‖ < 1
  · have h3 : h2.choose = a :=
      S.n.eqA ((S.n.small (h2.choose_spec.trans S.n.one)).trans S.n.one) (h0.trans S.n.one)
    rw [gf, dite_eq_right h1, dite_eq_left h2, h3]
  · push Not at h2
    rw [S.gf3 h2, S.id a z h0.le, S.out a z (h2 a) h.1]

/-- the same for the inverse maps -/
lemma symm :
    Stp π r Λ χ' χ ψ' ψ (fun a => Function.invFunOn (H a) (Op π r Λ χ ψ a)) Ψ.symm :=
  by
  have key :
    ∀ a, ∀ z ∈ Op π r Λ χ ψ a, Function.invFunOn (H a) (Op π r Λ χ ψ a) (H a z) = z :=
    fun a z hz => (S.inj a).leftInvOn_invFunOn hz
  have L := S.n.L1
  refine
    ⟨S.n', S.n, fun a w hw => ?_, fun a => ?_, fun a => ?_, fun a w h1 h2 => ?_,
      fun m w h1 h2 => ?_⟩
  · rw [Homeomorph.symm_apply_eq, S.id a _ (by rw [Homeomorph.apply_symm_apply]; exact hw),
      Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · rw [← S.img a]; rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    simp only [key a z hz, key a w hw] at e; rw [e]
  · rw [← S.img a, image_image]
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; simp only [key a w hw]; exact hw
    · intro hz; exact ⟨z, hz, key a z hz⟩
  · set z := (χ a).symm (χ' a w) with hz
    have e : χ a z = χ' a w := by rw [hz, Homeomorph.apply_symm_apply]
    have hzO : z ∈ Op π r Λ χ ψ a :=
      by
      refine ⟨by rw [e]; exact h2, fun m hm => ?_⟩
      by_contra h3
      have := S.n.nst m z ((not_lt.1 h3).trans_lt (S.n.ir.2.trans S.n.one))
      rw [hm, e] at this; linarith [S.n.ir.2]
    have h3 : H a z = w := by
      rw [S.out a z (by rw [e]; exact h1) (by rw [e]; exact h2), e,
        Homeomorph.symm_apply_apply]
    rw [← h3, key a z hzO]
  · set z := (ψ m).symm (ψ' m w) with hz
    have e : ψ m z = ψ' m w := by rw [hz, Homeomorph.apply_symm_apply]
    have hr := S.n.one
    have hzO : z ∈ Op π r Λ χ ψ (π m) :=
      by
      refine
        ⟨(S.n.nst m z (by rw [e]; linarith)).trans_lt (S.n.ir.2.trans hr), fun m' _ => ?_⟩
      by_cases h3 : m = m'
      · rw [← h3, e]; exact h1
      · linarith [S.n.dis' m m' h3 z (by rw [e]; linarith), S.n.ir.2]
    have h3 : H (π m) z = w := by
      rw [S.inn m z (by rw [e]; exact h1) (by rw [e]; exact h2), e,
        Homeomorph.symm_apply_apply]
    rw [← h3, key _ z hzO]

lemma inv (z : ℂ) :
    gf Λ χ' ψ' ψ (fun a => Function.invFunOn (H a) (Op π r Λ χ ψ a)) Ψ.symm
        (gf Λ χ ψ ψ' H Ψ z) =
      z :=
  by
  rcases S.n.cover z with ⟨m, hm⟩ | ⟨a, ha⟩ | h
  · rw [S.gf1 hm.le, S.symm.gf1 (m := m) (by rw [Homeomorph.apply_symm_apply]; exact hm.le),
      Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · rw [S.gf2 ha, S.symm.gf2 (a := a) (by rw [← S.img a]; exact mem_image_of_mem _ ha)]
    exact (S.inj a).leftInvOn_invFunOn ha
  · rw [S.gf3 fun a => (h a).le, S.symm.gf3 fun a => ?_, Homeomorph.symm_apply_apply]
    by_contra h1
    have h2 : ‖χ' a (Ψ z)‖ ≤ 1 := (S.n'.small ((not_le.1 h1).trans S.n.one)).le
    have h3 := S.symm.id a _ h2
    rw [Homeomorph.symm_apply_apply] at h3
    have h4 := h a
    rw [h3, Homeomorph.apply_symm_apply] at h4
    linarith

/-- **the new map is a homeomorphism** -/
theorem glue [Finite A] [Finite M] (hH : ∀ a, ContinuousOn (H a) (Op π r Λ χ ψ a)) :
    ∃ Φ : ℂ ≃ₜ ℂ,
      (∀ m z, ‖ψ m z‖ ≤ 1 → Φ z = (ψ' m).symm (ψ m z)) ∧
        (∀ a, ∀ z ∈ Op π r Λ χ ψ a, Φ z = H a z) ∧
          ∀ z, (∀ a, 1 ≤ Λ * ‖χ a z‖) → Φ z = Ψ z :=
  by
  have c : Continuous (gf Λ χ ψ ψ' H Ψ) :=
    continuous_iff_continuousAt.2 fun z =>
      by
      rcases S.n.cover z with ⟨m, hm⟩ | ⟨a, ha⟩ | h
      · refine ((ψ' m).symm.continuous.comp (ψ m).continuous).continuousAt.congr ?_
        filter_upwards [(isOpen_lt (ψ m).continuous.norm continuous_const).mem_nhds hm] with
          w hw using (S.gf1 (le_of_lt hw)).symm
      · refine
          ((hH a).continuousAt
                ((Nst.op (π := π) (r := r) (Λ := Λ) (χ := χ) (ψ := ψ) a).mem_nhds ha)).congr
            ?_
        filter_upwards [(Nst.op (π := π) (r := r) (Λ := Λ) (χ := χ) (ψ := ψ) a).mem_nhds
            ha] with
          w hw using (S.gf2 hw).symm
      · refine Ψ.continuous.continuousAt.congr ?_
        have o : ∀ a, IsOpen {w | 1 < Λ * ‖χ a w‖} := fun a =>
          isOpen_lt continuous_const (continuous_const.mul (χ a).continuous.norm)
        filter_upwards [eventually_all.2 fun a => (o a).mem_nhds (h a)] with w hw using
          (S.gf3 fun a => (hw a).le).symm
  have i2 :
    ∀ w,
      gf Λ χ ψ ψ' H Ψ
          (gf Λ χ' ψ' ψ (fun a => Function.invFunOn (H a) (Op π r Λ χ ψ a)) Ψ.symm w) =
        w :=
    fun w =>
    by
    obtain ⟨z, rfl⟩ : ∃ z, gf Λ χ ψ ψ' H Ψ z = w :=
      by
      rcases S.n'.cover w with ⟨m, hm⟩ | ⟨a, ha⟩ | h
      · exact
          ⟨(ψ m).symm (ψ' m w), by
            rw [S.gf1 (m := m) (by rw [Homeomorph.apply_symm_apply]; exact hm.le),
              Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]⟩
      · rw [← S.img a] at ha
        obtain ⟨z, hz, rfl⟩ := ha
        exact ⟨z, S.gf2 hz⟩
      · refine ⟨Ψ.symm w, (S.gf3 fun a => ?_).trans (Ψ.apply_symm_apply w)⟩
        by_contra h1
        have h2 := S.id a _ (S.n.small ((not_le.1 h1).trans S.n.one)).le
        rw [Homeomorph.apply_symm_apply] at h2
        have h4 := h a
        rw [h2, Homeomorph.apply_symm_apply] at h4
        linarith
    rw [S.inv]
  let e : ℂ ≃ ℂ := ⟨gf Λ χ ψ ψ' H Ψ, _, S.inv, i2⟩
  have ho : IsOpenMap e := fun U hU =>
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hU c.continuousOn
      e.injective.injOn rfl
  exact
    ⟨e.toHomeomorphOfContinuousOpen c ho, fun m z h => S.gf1 h, fun a z h => S.gf2 h,
      fun z h => S.gf3 h⟩

end Stp

/-- metrically quasiconformal with the constant `K` near each point of `S` -/
def Loc (S : Set ℂ) (f : ℂ → ℂ) (K : ℝ) : Prop := ∀ z ∈ S, ∃ V, z ∈ V ∧ MQc V f K

/-- **the constant does not grow** -/
theorem Stp.loc [Finite A] (S : Stp π r Λ χ χ' ψ ψ' H Ψ) {K : ℝ} {Z : Set ℂ}
    (hH : ∀ a, MQc (Op π r Λ χ ψ a) (H a) K) (hΨ : Loc {z | ∀ a, 1 ≤ Λ * ‖χ a z‖} Ψ K)
    (hψ : ∀ m, ∀ z ∈ Z, ‖ψ m z‖ < 1 → ∃ V, z ∈ V ∧ MQc V (fun z => (ψ' m).symm (ψ m z)) K)
    {Φ : ℂ ≃ₜ ℂ} (h1 : ∀ m z, ‖ψ m z‖ ≤ 1 → Φ z = (ψ' m).symm (ψ m z))
    (h2 : ∀ a, ∀ z ∈ Op π r Λ χ ψ a, Φ z = H a z)
    (h3 : ∀ z, (∀ a, 1 ≤ Λ * ‖χ a z‖) → Φ z = Ψ z) : Loc Z Φ K := fun z hz =>
  by
  rcases S.n.cover z with ⟨m, hm⟩ | ⟨a, ha⟩ | h
  · obtain ⟨V, v1, v2⟩ := hψ m z hz hm
    have o : IsOpen {w | ‖ψ m w‖ < 1} := isOpen_lt (ψ m).continuous.norm continuous_const
    exact
      ⟨V ∩ {w | ‖ψ m w‖ < 1}, ⟨v1, hm⟩,
        Str.congr (Str.mono v2 (v2.isOpen.inter o) inter_subset_left) fun w hw =>
          h1 m w (le_of_lt hw.2)⟩
  · exact ⟨_, ha, Str.congr (hH a) (h2 a)⟩
  · obtain ⟨V, v1, v2⟩ := hΨ z fun a => (h a).le
    have o : IsOpen (⋂ a, {w | 1 < Λ * ‖χ a w‖}) :=
      isOpen_iInter_of_finite fun a =>
        isOpen_lt continuous_const (continuous_const.mul (χ a).continuous.norm)
    exact
      ⟨V ∩ ⋂ a, {w | 1 < Λ * ‖χ a w‖}, ⟨v1, mem_iInter.2 h⟩,
        Str.congr (Str.mono v2 (v2.isOpen.inter o) inter_subset_left) fun w hw =>
          h3 w fun a => le_of_lt (mem_iInter.1 hw.2 a)⟩

end MLC.Re
