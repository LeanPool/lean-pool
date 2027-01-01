/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-! # Package N, I: half circles on which a function has a zero

Paper proof: `notes-review/SepFact-proof.md`, N1, Step 1.
`exists_circ`: `u` is continuous on the right half-plane, negative near `ia` and positive near
`ib` on the horizontal lines. Then some `x ∈ [a, b]` has a zero of `u` on every small half circle
with center `ix`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.TnN

/-- the half circle -/
def SC (x ρ : ℝ) : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re ^ 2 + (ζ.im - x) ^ 2 = ρ ^ 2}

lemma sc_conn {x ρ : ℝ} (hρ : 0 < ρ) : IsConnected (SC x ρ) :=
  by
  have h :
    SC x ρ =
      (fun t : ℝ => (⟨ρ * Real.cos t, x + ρ * Real.sin t⟩ : ℂ)) ''
        Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    by
    ext ζ; constructor
    · rintro ⟨h1, h2⟩
      have h3 : -1 < (ζ.im - x) / ρ ∧ (ζ.im - x) / ρ < 1 :=
        by
        rw [lt_div_iff₀ hρ, div_lt_iff₀ hρ]
        have := abs_lt_of_sq_lt_sq (a := ζ.im - x) (b := ρ) (by nlinarith) hρ.le
        rw [abs_lt] at this; constructor <;> linarith
      refine
        ⟨Real.arcsin ((ζ.im - x) / ρ),
          ⟨Real.neg_pi_div_two_lt_arcsin.2 h3.1, Real.arcsin_lt_pi_div_two.2 h3.2⟩, ?_⟩
      apply Complex.ext
      · change ρ * Real.cos _ = ζ.re
        rw [Real.cos_arcsin, ← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hρ.le, Real.sqrt_eq_iff_mul_self_eq_of_pos h1]
        field_simp; linarith
      · change x + ρ * Real.sin _ = ζ.im
        rw [Real.sin_arcsin h3.1.le h3.2.le]; field_simp; ring
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mul_pos hρ (Real.cos_pos_of_mem_Ioo ht), ?_⟩
      change (ρ * Real.cos t) ^ 2 + (x + ρ * Real.sin t - x) ^ 2 = ρ ^ 2
      nlinarith [Real.sin_sq_add_cos_sq t]
  rw [h]
  refine (isConnected_Ioo (by linarith [Real.pi_pos])).image _ (Continuous.continuousOn ?_)
  have :
    (fun t : ℝ => (⟨ρ * Real.cos t, x + ρ * Real.sin t⟩ : ℂ)) = fun t : ℝ =>
      ((ρ * Real.cos t : ℝ) : ℂ) + ((x + ρ * Real.sin t : ℝ) : ℂ) * I :=
    by funext t; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]; fun_prop

/-- the point of the half circle at the height `y` -/
lemma sc_at {x ρ y : ℝ} (h : |y - x| < ρ) : ∃ s, 0 < s ∧ s ≤ ρ ∧ (⟨s, y⟩ : ℂ) ∈ SC x ρ :=
  by
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt h
  have h1 : 0 < ρ ^ 2 - (y - x) ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
    linarith
  have h2 := Real.sq_sqrt h1.le
  exact
    ⟨_, Real.sqrt_pos.2 h1, Real.sqrt_le_iff.2 ⟨hρ.le, by nlinarith [sq_nonneg (y - x)]⟩,
      Real.sqrt_pos.2 h1, by change Real.sqrt _ ^ 2 + (y - x) ^ 2 = _; linarith⟩

/-- two half circles meet if the intervals overlap and are not nested -/
lemma sc_meet {x y ρ τ : ℝ} (hρ : 0 < ρ) (h1 : |x - y| < ρ + τ) (h2 : ρ - τ < |x - y|)
    (h3 : τ - ρ < |x - y|) : (SC x ρ ∩ SC y τ).Nonempty :=
  by
  have hd : 0 < |x - y| := by rcases le_total ρ τ with h | h <;> linarith
  have hne : y - x ≠ 0 := fun h => by
    rw [abs_sub_comm, h, abs_zero] at hd
    exact lt_irrefl _ hd
  set d := y - x with hd'
  have hdd : d ^ 2 = |x - y| ^ 2 := by rw [sq_abs, hd']; ring
  set z := (ρ ^ 2 - τ ^ 2 + d ^ 2) / (2 * d) with hz
  have hz1 : 2 * d * z = ρ ^ 2 - τ ^ 2 + d ^ 2 := by rw [hz]; field_simp
  have key : z ^ 2 < ρ ^ 2 :=
    by
    have h4 : (ρ ^ 2 - τ ^ 2 + d ^ 2) ^ 2 < (2 * ρ) ^ 2 * d ^ 2 :=
      by
      have e :
        (2 * ρ) ^ 2 * d ^ 2 - (ρ ^ 2 - τ ^ 2 + d ^ 2) ^ 2 =
          ((ρ + τ + |x - y|) * (ρ + |x - y| - τ)) *
            ((τ + |x - y| - ρ) * (ρ + τ - |x - y|)) :=
        by rw [hdd]; ring
      have :
        0 <
          ((ρ + τ + |x - y|) * (ρ + |x - y| - τ)) *
            ((τ + |x - y| - ρ) * (ρ + τ - |x - y|)) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
      linarith
    have h5 : 0 < d ^ 2 := by positivity
    rw [← hz1] at h4
    nlinarith
  obtain ⟨s, h5, -, h6⟩ :=
    sc_at (x := x) (ρ := ρ) (y := x + z)
      (by rw [add_sub_cancel_left]; exact abs_lt_of_sq_lt_sq key hρ.le)
  refine ⟨_, h6, h5, ?_⟩
  have h7 : s ^ 2 + (x + z - x) ^ 2 = ρ ^ 2 := h6.2
  change s ^ 2 + (x + z - y) ^ 2 = τ ^ 2
  have h8 : x + z - y = z - d := by rw [hd']; ring
  rw [h8]; nlinarith

/-- **a point all of whose small half circles contain zeros** -/
theorem exists_circ {u : ℂ → ℝ} (hu : ContinuousOn u {ζ | 0 < ζ.re}) {a b ρ₀ : ℝ}
    (hab : a < b) (hρ₀ : 0 < ρ₀) (ha : ∀ s, 0 < s → s < ρ₀ → u ⟨s, a⟩ < 0)
    (hb : ∀ s, 0 < s → s < ρ₀ → 0 < u ⟨s, b⟩) :
    ∃ x ∈ Icc a b, ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ < ρ₁ → ∃ ζ ∈ SC x ρ, u ζ = 0 :=
  by
  by_contra! hcon
  have h1 :
    ∀ x : ℝ,
      ∃ ρ,
        x ∈ Icc a b → 0 < ρ ∧ ρ < ρ₀ ∧ ((∀ ζ ∈ SC x ρ, u ζ < 0) ∨ ∀ ζ ∈ SC x ρ, 0 < u ζ) :=
    fun x => by
    by_cases hx : x ∈ Icc a b
    · obtain ⟨ρ, h2, h3, h4⟩ := hcon x hx ρ₀ hρ₀
      refine ⟨ρ, fun _ => ⟨h2, h3, ?_⟩⟩
      by_contra! h5
      obtain ⟨⟨z, hz, hz'⟩, w, hw, hw'⟩ := h5
      obtain ⟨y, hy, hy'⟩ :=
        (sc_conn h2).isPreconnected.intermediate_value hw hz (hu.mono fun ζ h => h.1)
          ⟨hw', hz'⟩
      exact h4 y hy hy'
    · exact ⟨0, fun h => absurd h hx⟩
  choose ρ hρ using h1
  let J : ℝ → Set ℝ := fun x =>
    Ioo (x - ρ x)
      (x + ρ x)
        -- a finite cover with the least number of intervals
  have hex :
    ∃ n, ∃ t : Finset ℝ, t.card = n ∧ (∀ x ∈ t, x ∈ Icc a b) ∧ Icc a b ⊆ ⋃ x ∈ t, J x :=
    by
    obtain ⟨t, h2⟩ :=
      isCompact_Icc.elim_nhds_subcover' (s := Icc a b) (fun x _ => J x) fun x hx =>
        Ioo_mem_nhds (by have := (hρ x hx).1; linarith) (by have := (hρ x hx).1; linarith)
    classical
    refine ⟨_, t.image Subtype.val, rfl, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact y.property
    · obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (h2 hx)
      exact mem_iUnion₂.2 ⟨y, Finset.mem_image_of_mem _ hy, hy'⟩
  classical
  obtain ⟨t, h2, h3, h4⟩ := Nat.find_spec hex
  have hnest : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬J x ⊆ J y := fun x hx y hy hxy h =>
    by
    refine
      Nat.find_min hex (m := (t.erase x).card)
        (by rw [← h2]; exact Finset.card_erase_lt_of_mem hx)
        ⟨t.erase x, rfl, fun z hz => h3 z (Finset.mem_of_mem_erase hz), fun z hz => ?_⟩
    obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.1 (h4 hz)
    by_cases e : w = x
    · subst e; exact mem_iUnion₂.2 ⟨y, Finset.mem_erase.2 ⟨hxy.symm, hy⟩, h hw'⟩
    · exact mem_iUnion₂.2 ⟨w, Finset.mem_erase.2 ⟨e, hw⟩, hw'⟩
  have habs : ∀ {x y : ℝ}, y ∈ J x → |y - x| < ρ x := fun h =>
    abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  let N : Set ℝ := ⋃ x ∈ {x | x ∈ t ∧ ∀ ζ ∈ SC x (ρ x), u ζ < 0}, J x
  let P : Set ℝ := ⋃ x ∈ {x | x ∈ t ∧ ∀ ζ ∈ SC x (ρ x), 0 < u ζ}, J x
  have hNo : IsOpen N := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hPo : IsOpen P := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hcov : Icc a b ⊆ N ∪ P := fun z hz =>
    by
    obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 (h4 hz)
    rcases (hρ x (h3 x hx)).2.2 with h | h
    · exact Or.inl (mem_iUnion₂.2 ⟨x, ⟨hx, h⟩, hx'⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨x, ⟨hx, h⟩, hx'⟩)
  have hsign : ∀ x ∈ t, ∀ y, y ∈ J x → ∃ s, 0 < s ∧ s < ρ₀ ∧ (⟨s, y⟩ : ℂ) ∈ SC x (ρ x) :=
    fun x hx y hy => by
    obtain ⟨s, k1, k2, k3⟩ := sc_at (habs hy)
    exact ⟨s, k1, k2.trans_lt (hρ x (h3 x hx)).2.1, k3⟩
  have haN : a ∈ N :=
    (hcov (left_mem_Icc.2 hab.le)).resolve_right fun h =>
      by
      obtain ⟨x, ⟨hx, h5⟩, hx'⟩ := mem_iUnion₂.1 h
      obtain ⟨s, k1, k2, k3⟩ := hsign x hx a hx'
      exact lt_asymm (ha s k1 k2) (h5 _ k3)
  have hbP : b ∈ P :=
    (hcov (right_mem_Icc.2 hab.le)).resolve_left fun h =>
      by
      obtain ⟨x, ⟨hx, h5⟩, hx'⟩ := mem_iUnion₂.1 h
      obtain ⟨s, k1, k2, k3⟩ := hsign x hx b hx'
      exact lt_asymm (hb s k1 k2) (h5 _ k3)
  obtain ⟨z, -, hzN, hzP⟩ :=
    isPreconnected_Icc N P hNo hPo hcov ⟨a, left_mem_Icc.2 hab.le, haN⟩
      ⟨b, right_mem_Icc.2 hab.le, hbP⟩
  obtain ⟨x, ⟨hx, k1⟩, hzx⟩ := mem_iUnion₂.1 hzN
  obtain ⟨y, ⟨hy, k2⟩, hzy⟩ := mem_iUnion₂.1 hzP
  have hxy : x ≠ y := fun e => by
    subst e
    obtain ⟨s, -, -, k3⟩ := hsign x hx z hzx
    exact lt_asymm (k1 _ k3) (k2 _ k3)
  obtain ⟨ζ, m1, m2⟩ := sc_meet (x := x) (y := y) (hρ x (h3 x hx)).1 (by
      have := abs_sub_le x z y; have := habs hzx; have := habs hzy;
        rw [abs_sub_comm x z] at *; linarith)
      (by
        by_contra! h
        refine hnest y hy x hx hxy.symm (Ioo_subset_Ioo ?_ ?_)
        · linarith [(abs_le.1 h).2]
        · linarith [(abs_le.1 h).1])
      (by
        by_contra! h
        refine hnest x hx y hy hxy (Ioo_subset_Ioo ?_ ?_)
        · linarith [(abs_le.1 h).1]
        · linarith [(abs_le.1 h).2])
  exact lt_asymm (k1 ζ m1) (k2 ζ m2)

end MLC.TnN
