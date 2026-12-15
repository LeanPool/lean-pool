/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Setup

/-!
# Balogh's construction: the lists of requests and of control triples

For `κ ≥ ℵ₁` this file proves the specifications of the two lists fixed in `Balogh.Setup`:

* `req_inl_existsUnique`, `req_inr_frequently`: every set of columns is requested at exactly one
  stage, and every pair of sets of points at arbitrarily late stages.
* `mk_valid_le`: there are at most `2 ^ κ` control triples, as the listing of control triples
  along the columns requires, and
  `ctrl_recurrent`: every control triple is listed at arbitrarily late columns.

The count is ours: a control triple is determined by `A0` (a set of at
most `κ` columns), by `D` (a set of at most `κ` pairs of sets of at most `κ` points) and by the
graph of `u` (a set of at most `κ` pairs of a point and a small item); each of these ranges over
at most `(2 ^ κ) ^ κ = 2 ^ κ` values.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, §1 (the list of requests and the control triples).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Cardinal

namespace TopologyByExample.Morita.Balogh

variable {κ : Cardinal.{0}}

/-- `ℵ₀ ≤ κ` from `ℵ₁ ≤ κ`. -/
theorem aleph0_le_of_aleph_one_le (hκ : ℵ₁ ≤ κ) : ℵ₀ ≤ κ :=
  Cardinal.aleph0_lt_aleph_one.le.trans hκ

/-! ## The list of requests -/

theorem req_spec (hκ : ℵ₁ ≤ κ) :
    (∀ Y : Set (Col κ), ∃! ξ, req κ ξ = .inl Y) ∧
      ∀ (c : Cover κ) (a : Stage κ), ∃ ξ, a < ξ ∧ req κ ξ = .inr c :=
  Classical.epsilon_spec (exists_request_list (aleph0_le_of_aleph_one_le hκ) (Cover κ)
    (mk_set_pair_col_prod_omega1 (aleph0_le_of_aleph_one_le hκ)).le)

/-- Every set of columns is requested at exactly one stage. -/
theorem req_inl_existsUnique (hκ : ℵ₁ ≤ κ) (Y : Set (Col κ)) : ∃! ξ, req κ ξ = .inl Y :=
  (req_spec hκ).1 Y

/-- Every pair of sets of points is requested at arbitrarily late stages. -/
theorem req_inr_frequently (hκ : ℵ₁ ≤ κ) (c : Cover κ) (a : Stage κ) :
    ∃ ξ, a < ξ ∧ req κ ξ = .inr c :=
  (req_spec hκ).2 c a

/-! ## Counting control triples -/

/-- `A0 × ω₁` has at most `κ` points when `A0` has at most `κ` columns. -/
theorem mk_cyl_le (hκ : ℵ₁ ≤ κ) {A0 : Set (Col κ)} (h : #A0 ≤ κ) : #(cyl A0) ≤ κ := by
  unfold cyl
  rw [mk_setProd, mk_univ, mk_omega1]
  calc #A0 * ℵ₁ ≤ κ * κ := mul_le_mul' h hκ
    _ = κ := mul_eq_self (aleph0_le_of_aleph_one_le hκ)

theorem pow_kappa_le (hκ : ℵ₁ ≤ κ) {c : Cardinal.{0}} (h : c ≤ 2 ^ κ) :
    max c ℵ₀ ^ κ ≤ 2 ^ κ := by
  have h0 := aleph0_le_of_aleph_one_le hκ
  calc max c ℵ₀ ^ κ ≤ (2 ^ κ) ^ κ :=
        power_le_power_right (max_le h (aleph0_lt_two_power h0).le)
    _ = 2 ^ κ := by rw [← power_mul, mul_eq_self h0]

/-- There are at most `2 ^ κ` control triples. -/
theorem mk_valid_le (hκ : ℵ₁ ≤ κ) : #{t : CtrlData κ // t.Valid} ≤ 2 ^ κ := by
  classical
  have h0 := aleph0_le_of_aleph_one_le hκ
  have h2 : ℵ₀ ≤ (2 : Cardinal.{0}) ^ κ := (aleph0_lt_two_power h0).le
  let SC : Set (Set (Col κ)) := {E | #E ≤ κ}
  let SX : Set (Set (Pt κ)) := {s | #s ≤ κ}
  let P : Set (Cover κ) := {c | c.1 ∈ SX ∧ c.2 ∈ SX}
  let Q : Set (Set (Col κ) × ℕ) := {p | p.1 ∈ SC}
  let I0 : Set (Item κ) := Sum.inl '' P ∪ Sum.inr '' Q
  have hSC : #SC ≤ 2 ^ κ := mk_small_set_col_le h0
  have hSX : #SX ≤ 2 ^ κ :=
    (mk_bounded_set_le (Pt κ) κ).trans (pow_kappa_le hκ (mk_col_prod_omega1 h0).le)
  have hP : #P ≤ 2 ^ κ := by
    have : #P ≤ #(SX × SX) := mk_le_of_injective (f := fun c : P ↦
      ((⟨c.val.1, c.property.1⟩ : SX), (⟨c.val.2, c.property.2⟩ : SX))) fun a b h ↦ by
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.1 h.2)
    rw [mk_prod, lift_id] at this
    exact this.trans ((mul_le_mul' hSX hSX).trans (mul_eq_self h2).le)
  have hQ : #Q ≤ 2 ^ κ := by
    have : #Q ≤ #(SC × ℕ) := mk_le_of_injective (f := fun p : Q ↦
      ((⟨p.val.1, p.property⟩ : SC), p.val.2)) fun a b h ↦ by
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.1 h.2)
    rw [mk_prod, lift_id, lift_id, mk_nat] at this
    exact this.trans ((mul_le_mul' hSC h2).trans (mul_eq_self h2).le)
  have hI0 : #I0 ≤ 2 ^ κ :=
    (mk_union_le _ _).trans ((add_le_add (mk_image_le.trans hP) (mk_image_le.trans hQ)).trans
      (add_eq_self h2).le)
  have hUI : #(Set.univ ×ˢ I0 : Set (Pt κ × Item κ)) ≤ 2 ^ κ := by
    rw [mk_setProd, mk_univ, mk_col_prod_omega1 h0]
    exact (mul_le_mul' le_rfl hI0).trans (mul_eq_self h2).le
  let S2 := {D : Set (Cover κ) // D ⊆ P ∧ #D ≤ κ}
  let S3 := {G : Set (Pt κ × Item κ) // G ⊆ Set.univ ×ˢ I0 ∧ #G ≤ κ}
  have hS2 : #S2 ≤ 2 ^ κ := (mk_bounded_subset_le P κ).trans (pow_kappa_le hκ hP)
  have hS3 : #S3 ≤ 2 ^ κ := (mk_bounded_subset_le _ κ).trans (pow_kappa_le hκ hUI)
  let graph : CtrlData κ → Set (Pt κ × Item κ) := fun t ↦ {p | p.2 ∈ t.u p.1}
  have hA (t : CtrlData κ) (ht : t.Valid) : #t.A ≤ κ := mk_cyl_le hκ ht.card_A0.le
  have hsub (t : CtrlData κ) (ht : t.Valid) {s : Set (Pt κ)} (hs : s ⊆ t.A) : s ∈ SX :=
    (mk_le_mk_of_subset hs).trans (hA t ht)
  have hmemA (t : CtrlData κ) (ht : t.Valid) {p : Pt κ × Item κ} (hp : p ∈ graph t) :
      p.1 ∈ t.A := by
    by_contra h
    have := ht.u_supp p.1 h
    exact (this ▸ hp : p.2 ∈ (∅ : Set (Item κ)))
  have hgraph (t : CtrlData κ) (ht : t.Valid) : graph t ∈ {G | G ⊆ Set.univ ×ˢ I0 ∧ #G ≤ κ} := by
    refine ⟨fun p hp ↦ ⟨Set.mem_univ _, ?_⟩, ?_⟩
    · rcases p with ⟨x, (c | ⟨E, n⟩)⟩
      · have hc := ht.item_cover x c hp
        exact Or.inl ⟨c, ⟨hsub t ht hc.1, hsub t ht hc.2.1⟩, rfl⟩
      · exact Or.inr ⟨(E, n), (mk_le_mk_of_subset (ht.item_cols x E n hp)).trans
          ht.card_A0.le, rfl⟩
    · have hinj : #(graph t) ≤ #(Σ x : t.A, t.u x) :=
        mk_le_of_injective (f := fun p : graph t ↦
          (⟨⟨p.val.1, hmemA t ht p.property⟩, ⟨p.val.2, p.property⟩⟩ : Σ x : t.A, t.u x))
          fun a b h ↦ by
            simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            apply Subtype.ext
            refine Prod.ext h1 ?_
            have := (Subtype.heq_iff_coe_eq (by intro i; rw [h1])).1 h2
            exact this
      refine hinj.trans ?_
      rw [mk_sigma]
      calc (sum fun x : t.A ↦ #(t.u x)) ≤ sum fun _ : t.A ↦ ℵ₀ :=
            sum_le_sum _ _ fun x ↦ le_aleph0_iff_set_countable.2 (ht.u_finite x).countable
        _ = #t.A * ℵ₀ := sum_const' _ _
        _ ≤ κ * κ := mul_le_mul' (hA t ht) h0
        _ = κ := mul_eq_self h0
  let Φ : {t : CtrlData κ // t.Valid} → SC × S2 × S3 := fun t ↦
    (⟨t.val.A0, t.property.card_A0.le⟩,
      ⟨t.val.D, fun c hc ↦ ⟨hsub t.val t.property (t.property.D_cover c hc).1,
        hsub t.val t.property (t.property.D_cover c hc).2.1⟩, t.property.card_D⟩,
      ⟨graph t.val, hgraph t.val t.property⟩)
  have hΦ : Function.Injective Φ := by
    rintro ⟨⟨A0, D, u⟩, ht⟩ ⟨⟨A0', D', u'⟩, ht'⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 : A0 = A0' := congrArg Subtype.val h1
    have e2 : D = D' := congrArg Subtype.val h2
    have hg : graph ⟨A0, D, u⟩ = graph ⟨A0', D', u'⟩ := congrArg Subtype.val h3
    subst e1 e2
    have hu : u = u' := by
      funext x
      ext i
      exact Set.ext_iff.1 hg (x, i)
    subst hu
    rfl
  have := mk_le_of_injective hΦ
  simp only [mk_prod, lift_id] at this
  exact this.trans ((mul_le_mul' hSC (mul_le_mul' hS2 hS3)).trans
    (by rw [mul_eq_self h2, mul_eq_self h2]))

/-- A valid control triple exists. -/
theorem exists_valid : ∃ t : CtrlData κ, t.Valid := by
  have hle : κ ≤ #(univ : Set (Col κ)) := by
    rw [mk_univ, mk_col]
    exact (cantor κ).le
  obtain ⟨A0, -, hA0⟩ := le_mk_iff_exists_subset.1 hle
  refine ⟨⟨A0, ∅, fun _ ↦ ∅⟩, ⟨hA0, by simp, by simp, fun _ _ ↦ rfl, fun _ ↦ finite_empty,
    by simp, by simp, fun _ _ _ ↦ by simp [CtrlData.u0], fun _ ↦ by simp [CtrlData.u0]⟩⟩

/-- **The list of control triples**: every control triple is listed at arbitrarily late
columns. -/
theorem ctrl_recurrent (hκ : ℵ₁ ≤ κ) (a : Col κ) (t : CtrlData κ) (ht : t.Valid) :
    ∃ i, a < i ∧ ctrl κ i = t := by
  have : Nonempty {t : CtrlData κ // t.Valid} :=
    let ⟨t, ht⟩ := exists_valid
    ⟨⟨t, ht⟩⟩
  obtain ⟨r, hr⟩ := exists_recurrent_col (aleph0_le_of_aleph_one_le hκ) _ (mk_valid_le hκ)
  have hex : ∃ r : Col κ → CtrlData κ,
      ∀ (a : Col κ) (t : CtrlData κ), t.Valid → ∃ i, a < i ∧ r i = t :=
    ⟨fun i ↦ (r i).val, fun a t ht ↦
      let ⟨i, hi, he⟩ := hr a ⟨t, ht⟩
      ⟨i, hi, congrArg Subtype.val he⟩⟩
  exact Classical.epsilon_spec hex a t ht

end TopologyByExample.Morita.Balogh
