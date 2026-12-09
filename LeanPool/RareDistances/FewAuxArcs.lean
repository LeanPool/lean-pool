/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.FewAuxBasic

/-!
Lemma 5.1 (Few layers), auxiliary file 7: cutting the layers into arcs.

There is no cyclic ordering here. For a frame `t` (a unit vector), `arcPts S t` is the set
of points `p ∈ S` with a supporting line of slope at most `1/10` in the coordinates
`(U t, V t)` such that the rest of `S` lies strictly above it. Every vertex of the convex
hull of `S` has a strict supporting line (Hahn–Banach), and finitely many frames suffice for
all directions of the normal (compactness of the circle). Cutting `arcPts S t` further by
the value of `U t` into windows of width `Δ / 40` gives the arcs (`exists_arcs`): boundedly
many per layer, each an arc in the sense of `IsArc`.
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

open scoped Real

/-! ### Frames -/

open scoped Classical in
/-- Finitely many frames such that every non-zero vector `ν` is, in one of them, within
slope `1/10` of the downward direction. -/
theorem exists_frames : ∃ T : Finset ℂ, (∀ t ∈ T, ‖t‖ = 1) ∧
    ∀ ν : ℂ, ν ≠ 0 → ∃ t ∈ T, V t ν < 0 ∧ |U t ν| ≤ 1 / 10 * (-V t ν) := by
  obtain ⟨T₀, hT₀sub, hT₀fin, hcov⟩ :=
    (isCompact_sphere (0 : ℂ) 1).finite_cover_balls (e := 1 / 11) (by norm_num)
  refine ⟨hT₀fin.toFinset, fun t ht => ?_, fun ν hν => ?_⟩
  · exact mem_sphere_zero_iff_norm.1 (hT₀sub (hT₀fin.mem_toFinset.1 ht))
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖ν‖ := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ norm_pos_iff.2 hν
    have hr2 : r ^ 2 = ν.re ^ 2 + ν.im ^ 2 := by
      rw [hr, Complex.sq_norm, Complex.normSq_apply]
      ring
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ξ = ⟨-ν.im / r, ν.re / r⟩ := ⟨_, rfl⟩
    have hξre : ξ.re = -ν.im / r := by rw [hξ]
    have hξim : ξ.im = ν.re / r := by rw [hξ]
    have hξ1 : ξ ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have h1 : ‖ξ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hξre, hξim]
        field_simp
        linarith
      have h2 : (‖ξ‖ - 1) * (‖ξ‖ + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith [norm_nonneg ξ]
    obtain ⟨t, htT, hξt⟩ := Set.mem_iUnion₂.1 (hcov hξ1)
    have ht1 : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 (hT₀sub htT)
    have ht2 := norm_one ht1
    rw [Metric.mem_ball] at hξt
    have hd : dist ξ t ^ 2 < (1 / 11) ^ 2 := pow_lt_pow_left₀ hξt dist_nonneg two_ne_zero
    rw [dist_sq_eq, hξre, hξim] at hd
    have e1 : (-ν.im / r - t.re) ^ 2 + (ν.re / r - t.im) ^ 2 =
        ((ν.im + t.re * r) ^ 2 + (ν.re - t.im * r) ^ 2) / r ^ 2 := by
      field_simp
      ring
    rw [e1, div_lt_iff₀ (by positivity)] at hd
    have e2 : (ν.im + t.re * r) ^ 2 + (ν.re - t.im * r) ^ 2 = 2 * r ^ 2 + 2 * r * V t ν := by
      unfold V
      linear_combination r ^ 2 * ht2 - hr2
    rw [e2] at hd
    have hV : V t ν < -(241 / 242 * r) := by
      by_contra hcon
      have hprod := mul_nonneg hr0.le (by linarith only [hcon] : (0 : ℝ) ≤ V t ν + 241 / 242 * r)
      nlinarith only [hd, hprod]
    have hUV : U t ν ^ 2 + V t ν ^ 2 = r ^ 2 := by
      unfold U V
      linear_combination (ν.re ^ 2 + ν.im ^ 2) * ht2 - hr2
    have hV0 : V t ν < 0 := by linarith only [hV, hr0]
    refine ⟨t, hT₀fin.mem_toFinset.2 htT, hV0, ?_⟩
    have hV2 : (241 / 242 * r) ^ 2 < (-V t ν) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    nlinarith only [hUV, hV2]

/-! ### Supporting lines -/

open scoped Classical in
/-- A vertex of the convex hull of `S` is the strict maximum over `S` of some non-zero
linear functional. -/
theorem exists_normal {S : Finset ℂ} {p : ℂ} (hp : p ∈ hullVertices S) :
    ∃ ν : ℂ, ν ≠ 0 ∧ ∀ q ∈ S, q ≠ p → q.re * ν.re + q.im * ν.im < p.re * ν.re + p.im * ν.im := by
  obtain ⟨-, hpc⟩ := mem_filter.1 hp
  by_cases hne : ∃ q ∈ S, q ≠ p
  · obtain ⟨q₀, hq₀, hq₀p⟩ := hne
    have hconv : Convex ℝ (convexHull ℝ (↑(S.erase p) : Set ℂ)) := convex_convexHull ℝ _
    have hclosed : IsClosed (convexHull ℝ (↑(S.erase p) : Set ℂ)) :=
      ((S.erase p).finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hconv hclosed hpc
    have hlt : ∀ q ∈ S, q ≠ p → f q < f p := fun q hq hqp =>
      (hf q (subset_convexHull ℝ _ (mem_coe.2 (mem_erase.2 ⟨hqp, hq⟩)))).trans hu
    have hfz : ∀ z : ℂ, f z = z.re * f 1 + z.im * f Complex.I := by
      intro z
      have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
    refine ⟨⟨f 1, f Complex.I⟩, ?_, ?_⟩
    · intro h0
      have h1 : f 1 = 0 := congrArg Complex.re h0
      have h2 : f Complex.I = 0 := congrArg Complex.im h0
      have := hlt q₀ hq₀ hq₀p
      rw [hfz q₀, hfz p, h1, h2] at this
      simp at this
    · intro q hq hqp
      have := hlt q hq hqp
      rw [hfz q, hfz p] at this
      exact this
  · exact ⟨1, one_ne_zero, fun q hq hqp => absurd ⟨q, hq, hqp⟩ hne⟩

open scoped Classical in
theorem inner_frame {t : ℂ} (ht : ‖t‖ = 1) (ν z : ℂ) :
    z.re * ν.re + z.im * ν.im = U t ν * U t z + V t ν * V t z := by
  have h := norm_one ht
  unfold U V
  linear_combination (-(z.re * ν.re + z.im * ν.im)) * h

/-! ### Arc points -/

open scoped Classical in
/-- The points of `S` with a supporting line of slope at most `1/10` in the frame `t`, the
rest of `S` lying strictly above the line. -/
noncomputable def arcPts (S : Finset ℂ) (t : ℂ) : Finset ℂ :=
  S.filter fun p => ∃ β : ℝ, |β| ≤ 1 / 10 ∧
    ∀ q ∈ S, q ≠ p → β * (U t q - U t p) < V t q - V t p

open scoped Classical in
theorem exists_arcPts {T : Finset ℂ} (hT1 : ∀ t ∈ T, ‖t‖ = 1)
    (hT : ∀ ν : ℂ, ν ≠ 0 → ∃ t ∈ T, V t ν < 0 ∧ |U t ν| ≤ 1 / 10 * (-V t ν)) {S : Finset ℂ}
    {p : ℂ} (hp : p ∈ hullVertices S) : ∃ t ∈ T, p ∈ arcPts S t := by
  obtain ⟨ν, hν, hsup⟩ := exists_normal hp
  obtain ⟨t, ht, hV, hU⟩ := hT ν hν
  refine ⟨t, ht, mem_filter.2 ⟨hullVertices_subset S hp, U t ν / (-V t ν), ?_, ?_⟩⟩
  · rw [abs_div, abs_of_pos (neg_pos.2 hV), div_le_iff₀ (neg_pos.2 hV)]
    exact hU
  · intro q hq hqp
    have h1 := hsup q hq hqp
    rw [inner_frame (hT1 t ht) ν q, inner_frame (hT1 t ht) ν p] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ (neg_pos.2 hV)]
    linarith

open scoped Classical in
theorem real_lip {a b β β' : ℝ} (hβ : |β| ≤ 1 / 10) (hβ' : |β'| ≤ 1 / 10) (h1 : β * a < b)
    (h2 : b < β' * a) : |b| ≤ 1 / 10 * |a| := by
  have h3 : |β' * a| ≤ 1 / 10 * |a| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hβ' (abs_nonneg a)
  have h4 : |β * a| ≤ 1 / 10 * |a| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hβ (abs_nonneg a)
  have h5 := le_abs_self (β' * a)
  have h6 := neg_abs_le (β * a)
  exact abs_le.2 ⟨by linarith, by linarith⟩

open scoped Classical in
/-- Any set of arc points of `S` in the frame `t` is an arc. -/
theorem isArc_of_subset_arcPts {t : ℂ} {S X : Finset ℂ} (hX : X ⊆ arcPts S t) : IsArc t X := by
  have hmem : ∀ z ∈ X, z ∈ S ∧ ∃ β : ℝ, |β| ≤ 1 / 10 ∧
      ∀ q ∈ S, q ≠ z → β * (U t q - U t z) < V t q - V t z := fun z hz => mem_filter.1 (hX hz)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz z' hz'
    by_cases heq : z' = z
    · rw [heq]
      simp
    · obtain ⟨hzS, β, hβ, h1⟩ := hmem z hz
      obtain ⟨hzS', β', hβ', h2⟩ := hmem z' hz'
      have e1 := h1 z' hzS' heq
      have e2 := h2 z hzS (Ne.symm heq)
      exact real_lip hβ hβ' e1 (by linarith)
  · intro z₁ h₁ z₂ h₂ z₃ h₃ h12 h23
    obtain ⟨-, β, -, hb⟩ := hmem z₂ h₂
    have e1 := hb z₁ (hmem z₁ h₁).1 (by
      intro h
      rw [h] at h12
      exact lt_irrefl _ h12)
    have e3 := hb z₃ (hmem z₃ h₃).1 (by
      intro h
      rw [h] at h23
      exact lt_irrefl _ h23)
    have p1 := mul_pos (sub_pos.2 h12) (sub_pos.2 e3)
    have p2 := mul_pos (sub_pos.2 h23) (sub_pos.2 e1)
    linarith
  · intro p hp hhull
    obtain ⟨-, β, -, hb⟩ := hmem p hp
    have hlin : IsLinearMap ℝ (fun z : ℂ => V t z - β * U t z) := by
      constructor
      · intro x y
        simp only [U_add, V_add]
        ring
      · intro c x
        simp only [U, V, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
    have hconv := convex_halfSpace_gt hlin (V t p - β * U t p)
    have hsub : ((X : Set ℂ) \ {p}) ⊆ {w | V t p - β * U t p < V t w - β * U t w} := by
      rintro q ⟨hq, hqp⟩
      have := hb q (hmem q (mem_coe.1 hq)).1 hqp
      change V t p - β * U t p < V t q - β * U t q
      linarith
    have h0 : V t p - β * U t p < V t p - β * U t p := convexHull_min hsub hconv hhull
    exact lt_irrefl _ h0

/-! ### Layers -/

open scoped Classical in
theorem mem_outer_exists {A : Finset ℂ} : ∀ (I : ℕ) {p : ℂ}, p ∈ outer A I →
    ∃ i < I, p ∈ hullVertices (rest A i)
  | 0, p, hp => by
    have := (mem_outer.1 hp).2 (mem_outer.1 hp).1
    exact this.elim
  | I + 1, p, hp => by
    obtain ⟨hpA, hpr⟩ := mem_outer.1 hp
    by_cases h : p ∈ rest A I
    · refine ⟨I, Nat.lt_succ_self I, ?_⟩
      by_contra hcon
      exact hpr (by rw [rest_succ]; exact mem_sdiff.2 ⟨h, hcon⟩)
    · obtain ⟨i, hi, hpi⟩ := mem_outer_exists I (mem_outer.2 ⟨hpA, h⟩)
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

open scoped Classical in
/-- **Arcs.** The `I` outermost layers of a set of diameter at most `Δ` are covered by at
most `I · M₀` arcs of width at most `Δ / 40`, where `M₀` is an absolute constant. -/
theorem exists_arcs : ∃ M₀ : ℕ, ∀ (A : Finset ℂ) (I : ℕ) (Δ : ℝ), 0 < Δ →
    (∀ z ∈ A, ∀ z' ∈ A, dist z z' ≤ Δ) →
    ∃ 𝒳 : Finset (ℂ × Finset ℂ), #𝒳 ≤ I * M₀ ∧
      (∀ a ∈ 𝒳, ‖a.1‖ = 1 ∧ a.2 ⊆ A ∧ IsArc a.1 a.2 ∧
        ∀ z ∈ a.2, ∀ z' ∈ a.2, |U a.1 z' - U a.1 z| ≤ Δ / 40) ∧
      ∀ p ∈ outer A I, ∃ a ∈ 𝒳, p ∈ a.2 := by
  obtain ⟨T, hT1, hT⟩ := exists_frames
  refine ⟨#T * 81, fun A I Δ hΔ hdiam => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
    have := outer_subset _ _ hp
    simp at this
  obtain ⟨arcOf, harc⟩ : ∃ arcOf : ℕ × ℂ × ℤ → ℂ × Finset ℂ, ∀ x, arcOf x =
      (x.2.1, (arcPts (rest A x.1) x.2.1).filter fun p =>
        ⌊(U x.2.1 p - U x.2.1 a₀) / (Δ / 40)⌋ = x.2.2) := ⟨_, fun _ => rfl⟩
  have hΔ40 : 0 < Δ / 40 := by positivity
  refine ⟨((range I) ×ˢ T ×ˢ (Finset.Icc (-40 : ℤ) 40)).image arcOf, ?_, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_product, card_product, card_range, Int.card_Icc]
    norm_num
  · intro a ha
    obtain ⟨⟨i, t, k⟩, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨hi, hx2⟩ := mem_product.1 hx
    obtain ⟨ht, hk⟩ := mem_product.1 hx2
    have ht1 := hT1 t ht
    rw [harc]
    refine ⟨ht1, ?_, isArc_of_subset_arcPts (filter_subset _ _), ?_⟩
    · exact (filter_subset _ _).trans ((filter_subset _ _).trans (rest_subset A i))
    · intro z hz z' hz'
      have e1 := (mem_filter.1 hz).2
      have e2 := (mem_filter.1 hz').2
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (e2.trans e1.symm)
      have e : (U t z' - U t a₀) / (Δ / 40) - (U t z - U t a₀) / (Δ / 40) =
          (U t z' - U t z) / (Δ / 40) := by ring
      rw [e, abs_div, abs_of_pos hΔ40, div_lt_one hΔ40] at h1
      exact h1.le
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_outer_exists I hp
    obtain ⟨t, ht, hpt⟩ := exists_arcPts hT1 hT hpi
    have ht1 := hT1 t ht
    have hpA := outer_subset A I hp
    have hb := (abs_le.1 ((abs_U_sub_le ht1 p a₀).trans (hdiam p hpA a₀ ha₀)))
    have hlo : (-40 : ℤ) ≤ ⌊(U t p - U t a₀) / (Δ / 40)⌋ := by
      rw [Int.le_floor, le_div_iff₀ hΔ40]
      push_cast
      linarith [hb.1]
    have hhi : ⌊(U t p - U t a₀) / (Δ / 40)⌋ ≤ (40 : ℤ) := by
      have h1 := Int.floor_le ((U t p - U t a₀) / (Δ / 40))
      have h2 : (U t p - U t a₀) / (Δ / 40) ≤ 40 := by
        rw [div_le_iff₀ hΔ40]
        linarith [hb.2]
      exact_mod_cast h1.trans h2
    refine ⟨arcOf (i, t, ⌊(U t p - U t a₀) / (Δ / 40)⌋), mem_image_of_mem _
      (mem_product.2 ⟨mem_range.2 hi, mem_product.2 ⟨ht, Finset.mem_Icc.2 ⟨hlo, hhi⟩⟩⟩), ?_⟩
    rw [harc]
    exact mem_filter.2 ⟨hpt, rfl⟩

end RareDistances.FewAux
