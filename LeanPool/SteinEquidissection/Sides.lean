/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.Germ

/-!
# Signed indicators of oriented segments

Fix a direction `u ≠ 0`. For an oriented segment starting at `p` with vector `w`, the signed
indicator `sgnInd u p w x` is `+1` if `w` is a positive multiple of `u` and `x` lies in the
relative interior of the segment, `-1` if `w` is a negative multiple of `u` and `x` lies in the
relative interior of the segment, and `0` otherwise.

At a generic point `x`, the difference of the left and right germ indicators of a positively
oriented triangle is the sum of the signed indicators of its sides
(`triangle_germ_identity`), and the same difference for a set with an oriented boundary is the
sum of the signed indicators of its boundary segments (`boundary_germ_identity`).
-/

@[expose] public section

namespace SteinEquidissection

open Filter Topology

theorem areaForm_leftNormal (w u : ℝ × ℝ) :
    areaForm w (leftNormal u) = w.1 * u.1 + w.2 * u.2 := by
  simp only [areaForm, leftNormal]
  ring

theorem leftNormal_smul (c : ℝ) (u : ℝ × ℝ) : leftNormal (c • u) = c • leftNormal u := by
  ext <;> simp [leftNormal]

theorem normSq_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < u.1 * u.1 + u.2 * u.2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : u.1 = 0 := by nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2]
  have h2 : u.2 = 0 := by nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2]
  exact hu (Prod.ext h1 h2)

/-- A vector parallel to `u ≠ 0` is the multiple of `u` given by the inner products. -/
theorem eq_smul_of_parallel {u w : ℝ × ℝ} (hu : u ≠ 0) (hpar : areaForm w u = 0) :
    w = (areaForm w (leftNormal u) / (u.1 * u.1 + u.2 * u.2)) • u := by
  have hq := (normSq_pos hu).ne'
  rw [areaForm_leftNormal]
  simp only [areaForm] at hpar
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hq]
    linear_combination u.2 * hpar
  · simp only [Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hq]
    linear_combination (-u.1) * hpar

theorem areaForm_leftNormal_ne_zero {u w : ℝ × ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hpar : areaForm w u = 0) : areaForm w (leftNormal u) ≠ 0 := by
  intro h0
  apply hw
  rw [eq_smul_of_parallel hu hpar, h0, zero_div, zero_smul]

/-- Two vectors parallel to `u ≠ 0` are parallel. -/
theorem areaForm_eq_zero_of_parallel {u a b : ℝ × ℝ} (hu : u ≠ 0) (ha : areaForm a u = 0)
    (hb : areaForm b u = 0) : areaForm a b = 0 := by
  rw [eq_smul_of_parallel hu ha, eq_smul_of_parallel hu hb, areaForm_smul_left,
    areaForm_smul_right, areaForm_self, mul_zero, mul_zero]

/-- The oriented segment from `p` with vector `w` points in the direction of `u`, and `x` lies in
its relative interior. -/
def PosAt (u p w x : ℝ × ℝ) : Prop :=
  areaForm w u = 0 ∧ 0 < areaForm w (leftNormal u) ∧ x ∈ openSegment ℝ p (p + w)

/-- The oriented segment from `p` with vector `w` points in the direction opposite to `u`, and
`x` lies in its relative interior. -/
def NegAt (u p w x : ℝ × ℝ) : Prop :=
  areaForm w u = 0 ∧ areaForm w (leftNormal u) < 0 ∧ x ∈ openSegment ℝ p (p + w)

open scoped Classical in
/-- The signed indicator of the oriented segment from `p` with vector `w`, relative to the
direction `u`. -/
noncomputable def sgnInd (u p w x : ℝ × ℝ) : ℝ :=
  (if PosAt u p w x then 1 else 0) - (if NegAt u p w x then 1 else 0)

theorem sgnInd_eq_zero_of_notMem {u p w x : ℝ × ℝ} (h : x ∉ openSegment ℝ p (p + w)) :
    sgnInd u p w x = 0 := by
  have h1 : ¬ PosAt u p w x := fun hP => h hP.2.2
  have h2 : ¬ NegAt u p w x := fun hN => h hN.2.2
  simp [sgnInd, h1, h2]

open scoped Classical in
theorem sgnInd_eq_of_mem {u p w x : ℝ × ℝ} (hpar : areaForm w u = 0)
    (h : x ∈ openSegment ℝ p (p + w)) :
    sgnInd u p w x = (if 0 < areaForm w (leftNormal u) then 1 else 0) -
      (if areaForm w (leftNormal u) < 0 then 1 else 0) := by
  have h1 : PosAt u p w x ↔ 0 < areaForm w (leftNormal u) :=
    ⟨fun hP => hP.2.1, fun hβ => ⟨hpar, hβ, h⟩⟩
  have h2 : NegAt u p w x ↔ areaForm w (leftNormal u) < 0 :=
    ⟨fun hN => hN.2.1, fun hβ => ⟨hpar, hβ, h⟩⟩
  simp only [sgnInd, h1, h2]

open scoped Classical in
/-- **The triangle identity.** At a point `x` which lies on the line of a side of a positively
oriented triangle only if that side is parallel to `u`, the difference of the indicators of the
left and right germs of the triangle is the sum of the signed indicators of its sides. -/
theorem triangle_germ_identity {t : Fin 3 → ℝ × ℝ} (hD : 0 < det3 t) {u : ℝ × ℝ} (hu : u ≠ 0)
    {x : ℝ × ℝ} (hgen : ∀ k, sideFn t k x = 0 → areaForm (side t k) u = 0) :
    (if RayGerm (triangle t) x (leftNormal u) then (1 : ℝ) else 0) -
        (if RayGerm (triangle t) x (-leftNormal u) then (1 : ℝ) else 0) =
      ∑ k, sgnInd u (t (k + 1)) (side t k) x := by
  have hseg : ∀ k, x ∈ openSegment ℝ (t (k + 1)) (t (k + 1) + side t k) → sideFn t k x = 0 := by
    intro k hk
    rw [side_add] at hk
    exact sideFn_eq_zero_of_mem_segment t k (openSegment_subset_segment ℝ _ _ hk)
  by_cases hneg : ∃ k, sideFn t k x < 0
  · -- `x` lies outside the triangle
    obtain ⟨k₁, hk₁⟩ := hneg
    have hx : x ∉ triangle t := fun hmem =>
      absurd ((mem_triangle_iff hD x).1 hmem k₁) (not_le.2 hk₁)
    have hno : ∀ ν, ¬ RayGerm (triangle t) x ν := by
      intro ν hg
      rcases (rayGerm_triangle_iff hD x ν).1 hg k₁ with h | ⟨h, -⟩
      · exact absurd h (not_lt.2 hk₁.le)
      · exact hk₁.ne h
    rw [ite_eq_right (hno _), ite_eq_right (hno _), sub_zero]
    symm
    refine Finset.sum_eq_zero fun k _ => sgnInd_eq_zero_of_notMem fun hk => hx ?_
    rw [side_add] at hk
    exact segment_subset_triangle t _ _ (openSegment_subset_segment ℝ _ _ hk)
  · rw [not_exists] at hneg
    have hnn : ∀ k, 0 ≤ sideFn t k x := fun k => not_lt.1 (hneg k)
    by_cases hall : ∀ k, 0 < sideFn t k x
    · -- `x` lies in the interior
      have hyes : ∀ ν, RayGerm (triangle t) x ν := fun ν =>
        (rayGerm_triangle_iff hD x ν).2 fun k => Or.inl (hall k)
      rw [ite_eq_left (hyes _), ite_eq_left (hyes _), sub_self]
      symm
      exact Finset.sum_eq_zero fun k _ => sgnInd_eq_zero_of_notMem fun hk =>
        (hall k).ne' (hseg k hk)
    · -- `x` lies on the line of a side `k₀`, which is then parallel to `u`
      rw [not_forall] at hall
      obtain ⟨k₀, hk₀⟩ := hall
      have heq : sideFn t k₀ x = 0 := le_antisymm (not_lt.1 hk₀) (hnn k₀)
      have hpar := hgen k₀ heq
      have hother : ∀ k, k ≠ k₀ → 0 < sideFn t k x := by
        intro k hk
        refine lt_of_le_of_ne (hnn k) fun h0 => ?_
        exact areaForm_side_ne hD.ne' hk (areaForm_eq_zero_of_parallel hu (hgen k h0.symm) hpar)
      have hβ : areaForm (side t k₀) (leftNormal u) ≠ 0 :=
        areaForm_leftNormal_ne_zero hu (side_ne_zero hD.ne' k₀) hpar
      have hopen : x ∈ openSegment ℝ (t (k₀ + 1)) (t (k₀ + 1) + side t k₀) := by
        rw [side_add]
        exact mem_openSegment_of_sideFn hD heq hother
      have hL : RayGerm (triangle t) x (leftNormal u) ↔
          0 < areaForm (side t k₀) (leftNormal u) := by
        rw [rayGerm_triangle_iff hD]
        constructor
        · intro h
          rcases h k₀ with h | ⟨-, h⟩
          · exact absurd heq h.ne'
          · exact lt_of_le_of_ne h hβ.symm
        · intro h k
          by_cases hk : k = k₀
          · rw [hk]; exact Or.inr ⟨heq, h.le⟩
          · exact Or.inl (hother k hk)
      have hR : RayGerm (triangle t) x (-leftNormal u) ↔
          areaForm (side t k₀) (leftNormal u) < 0 := by
        rw [rayGerm_triangle_iff hD]
        constructor
        · intro h
          rcases h k₀ with h | ⟨-, h⟩
          · exact absurd heq h.ne'
          · rw [areaForm_neg_right] at h
            exact lt_of_le_of_ne (neg_nonneg.1 h) hβ
        · intro h k
          by_cases hk : k = k₀
          · rw [hk]
            exact Or.inr ⟨heq, by rw [areaForm_neg_right]; exact neg_nonneg.2 h.le⟩
          · exact Or.inl (hother k hk)
      rw [Finset.sum_eq_single k₀]
      · rw [sgnInd_eq_of_mem hpar hopen]
        simp only [hL, hR]
      · intro k _ hk
        exact sgnInd_eq_zero_of_notMem fun hmem => (hother k hk).ne' (hseg k hmem)
      · intro h
        exact absurd (Finset.mem_univ k₀) h

open scoped Classical in
/-- **The boundary identity.** Let `P` have the oriented boundary segments `a j → b j`. At a
point `x` which is not an endpoint of a boundary segment, lies on at most one boundary segment,
and lies only on boundary segments parallel to `u`, the difference of the indicators of the left
and right germs of `P` is the sum of the signed indicators of the boundary segments. -/
theorem boundary_germ_identity {P : Set (ℝ × ℝ)} {m : ℕ} {a b : Fin m → ℝ × ℝ}
    (hB : IsOrientedBoundary P a b) {u : ℝ × ℝ} (hu : u ≠ 0) {x : ℝ × ℝ}
    (hg2 : ∀ j, x ∈ segment ℝ (a j) (b j) → areaForm (b j - a j) u = 0)
    (hg3 : ∀ j j', j ≠ j' → x ∈ segment ℝ (a j) (b j) → x ∉ segment ℝ (a j') (b j'))
    (hg4 : ∀ j, x ≠ a j ∧ x ≠ b j) :
    (if RayGerm P x (leftNormal u) then (1 : ℝ) else 0) -
        (if RayGerm P x (-leftNormal u) then (1 : ℝ) else 0) =
      ∑ j, sgnInd u (a j) (b j - a j) x := by
  obtain ⟨hne, hfr, -, hlr⟩ := hB
  have hab : ∀ j, a j + (b j - a j) = b j := fun j => by abel
  by_cases hex : ∃ j, x ∈ segment ℝ (a j) (b j)
  · obtain ⟨j₀, hj₀⟩ := hex
    have hopen : x ∈ openSegment ℝ (a j₀) (b j₀) :=
      mem_openSegment_of_ne_left_right (hg4 j₀).1.symm (hg4 j₀).2.symm hj₀
    have hpar := hg2 j₀ hj₀
    have hw0 : b j₀ - a j₀ ≠ 0 := sub_ne_zero.2 (hne j₀).symm
    have hβ0 : areaForm (b j₀ - a j₀) (leftNormal u) ≠ 0 :=
      areaForm_leftNormal_ne_zero hu hw0 hpar
    have hq0 : 0 < u.1 * u.1 + u.2 * u.2 := normSq_pos hu
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = areaForm (b j₀ - a j₀) (leftNormal u) /
        (u.1 * u.1 + u.2 * u.2) := ⟨_, rfl⟩
    have hN : leftNormal (b j₀ - a j₀) = c • leftNormal u := by
      rw [hc, ← leftNormal_smul, ← eq_smul_of_parallel hu hpar]
    obtain ⟨ε, hε, hlr'⟩ := hlr j₀ x hopen
    rw [hN] at hlr'
    rw [Finset.sum_eq_single j₀]
    · rw [sgnInd_eq_of_mem hpar (by rw [hab]; exact hopen)]
      rcases lt_or_gt_of_ne hβ0 with hβ | hβ
      · -- the segment points against `u`: `P` lies on the right
        have hc0 : c < 0 := by rw [hc]; exact div_neg_of_neg_of_pos hβ hq0
        have hR : RayGerm P x (-leftNormal u) := by
          have hmem : Set.Ioo 0 (ε * (-c)) ∈ 𝓝[>] (0 : ℝ) :=
            Ioo_mem_nhdsGT (mul_pos hε (neg_pos.2 hc0))
          filter_upwards [hmem] with τ hτ
          have h1 := (hlr' (τ / (-c)) (div_pos hτ.1 (neg_pos.2 hc0))
            ((div_lt_iff₀ (neg_pos.2 hc0)).2 hτ.2)).1
          have hs : τ / (-c) * c = -τ := by rw [div_neg, neg_mul, div_mul_cancel₀ _ hc0.ne]
          have e : x + (τ / (-c)) • c • leftNormal u = x + τ • -leftNormal u := by
            rw [smul_smul, hs, neg_smul, smul_neg]
          rwa [e] at h1
        have hL : ¬ RayGerm P x (leftNormal u) := by
          apply not_rayGerm_of_rayGerm_compl
          have hmem : Set.Ioo 0 (ε * (-c)) ∈ 𝓝[>] (0 : ℝ) :=
            Ioo_mem_nhdsGT (mul_pos hε (neg_pos.2 hc0))
          filter_upwards [hmem] with τ hτ
          have h1 := (hlr' (τ / (-c)) (div_pos hτ.1 (neg_pos.2 hc0))
            ((div_lt_iff₀ (neg_pos.2 hc0)).2 hτ.2)).2
          have hs : τ / (-c) * c = -τ := by rw [div_neg, neg_mul, div_mul_cancel₀ _ hc0.ne]
          have e : x - (τ / (-c)) • c • leftNormal u = x + τ • leftNormal u := by
            rw [smul_smul, hs, neg_smul, sub_neg_eq_add]
          rwa [e] at h1
        rw [ite_eq_right hL, ite_eq_left hR, ite_eq_right (not_lt.2 hβ.le), ite_eq_left hβ]
      · -- the segment points along `u`: `P` lies on the left
        have hc0 : 0 < c := by rw [hc]; exact div_pos hβ hq0
        have hL : RayGerm P x (leftNormal u) := by
          have hmem : Set.Ioo 0 (ε * c) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (mul_pos hε hc0)
          filter_upwards [hmem] with τ hτ
          have h1 := (hlr' (τ / c) (div_pos hτ.1 hc0) ((div_lt_iff₀ hc0).2 hτ.2)).1
          have e : x + (τ / c) • c • leftNormal u = x + τ • leftNormal u := by
            rw [smul_smul, div_mul_cancel₀ _ hc0.ne']
          rwa [e] at h1
        have hR : ¬ RayGerm P x (-leftNormal u) := by
          apply not_rayGerm_of_rayGerm_compl
          have hmem : Set.Ioo 0 (ε * c) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (mul_pos hε hc0)
          filter_upwards [hmem] with τ hτ
          have h1 := (hlr' (τ / c) (div_pos hτ.1 hc0) ((div_lt_iff₀ hc0).2 hτ.2)).2
          have e : x - (τ / c) • c • leftNormal u = x + τ • -leftNormal u := by
            rw [smul_smul, div_mul_cancel₀ _ hc0.ne', smul_neg, sub_eq_add_neg]
          rwa [e] at h1
        rw [ite_eq_left hL, ite_eq_right hR, ite_eq_left hβ, ite_eq_right (not_lt.2 hβ.le)]
    · intro j _ hj
      refine sgnInd_eq_zero_of_notMem fun hmem => ?_
      rw [hab] at hmem
      exact hg3 j₀ j (Ne.symm hj) hj₀ (openSegment_subset_segment ℝ _ _ hmem)
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · -- `x` does not lie on the boundary
    rw [not_exists] at hex
    have hxfr : x ∉ frontier P := by
      rw [hfr]
      simpa using hex
    have hsum : ∑ j, sgnInd u (a j) (b j - a j) x = 0 :=
      Finset.sum_eq_zero fun j _ => sgnInd_eq_zero_of_notMem fun hmem => by
        rw [hab] at hmem
        exact hex j (openSegment_subset_segment ℝ _ _ hmem)
    rw [hsum]
    by_cases hxi : x ∈ interior P
    · rw [ite_eq_left (rayGerm_of_mem_interior hxi _),
        ite_eq_left (rayGerm_of_mem_interior hxi _), sub_self]
    · have hxc : x ∉ closure P := fun hc => hxfr ⟨hc, hxi⟩
      rw [ite_eq_right (not_rayGerm_of_notMem_closure hxc _),
        ite_eq_right (not_rayGerm_of_notMem_closure hxc _), sub_self]

end SteinEquidissection
