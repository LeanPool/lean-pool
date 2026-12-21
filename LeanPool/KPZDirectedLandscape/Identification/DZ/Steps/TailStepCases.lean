/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepCompare

/-!
# The four time configurations in DZ Lemma 3.10

`tailStep_interp_compare`: on the good events, for `0 ≤ s < t ≤ 1`,
`|interpValue R L M s y - interpValue R L M t y| ≤ 3 ρ · tailStepErr (t - s) (b + b₂ + |y|)`.
The cases are `0 < s, t < 1`; `s = 0, t < 1`; `0 < s, t = 1`; `s = 0, t = 1`.
-/

public section

open Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport

/-- The good event of `M` for the times `s < t`: column bounds, and for `t < 1` the comparison of
the two columns. -/
@[expose] def TailStepMGood (ρ s t y b : ℝ) (M : Field) : Prop :=
  (∀ hs1 : s < 1, TailStepColGood ρ s y (fieldColumn s 1 hs1 y M)) ∧
  ∀ (hst : s < t) (ht1 : t < 1), TailStepPairGood ρ s t y b (tailStepRadius₂ ρ y b)
    (fieldColumn s 1 (hst.trans ht1) y M, fieldColumn t 1 ht1 y M)

/-- The comparison error. -/
@[expose] noncomputable def tailStepBound (ρ y b d : ℝ) : ℝ :=
  3 * (ρ * tailStepErr d (b + tailStepRadius₂ ρ y b + |y|))

variable {α Λ ρ y : ℝ} {R : C(ℝ, ℝ)} {L : Field}

theorem tailStepRadius₂_ge {b : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b) : b ≤ tailStepRadius₂ ρ y b := by
  unfold tailStepRadius₂
  have : 0 ≤ ρ * (441 + 64 * (b + |y|)) := by positivity
  linarith [abs_nonneg y]

theorem TailStepData.err_le (h : TailStepData α Λ ρ y R L) {d u v : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hu : 0 ≤ u) (huv : u ≤ v) : ρ * tailStepErr d u ≤ ρ * tailStepErr d v :=
  mul_le_mul_of_nonneg_left (tailStepErr_mono hd hd1 hu huv) h.hρ.le

/-- Boundedness of the family at an interior time. -/
theorem TailStepData.bdd_mid (h : TailStepData α Λ ρ y R L) {u : ℝ} {C : C(ℝ, ℝ)}
    (hC : TailStepColGood ρ u y C) (hu : 0 < u) (hu1 : u < 1) :
    BddAbove (range fun p : ℝ × ℝ => R p.1 + fieldAt L 0 u hu p.1 p.2 + C p.2) := by
  refine ⟨tailStepTop α Λ ρ y, ?_⟩
  rintro _ ⟨⟨x, z⟩, rfl⟩
  have h1 := h.chain (h.upper hu le_rfl hu1.le x z) (h.stay z)
    (tailStepColGood_upper h.hρ.le hC hu.le hu1 z)
  have h2 := tailStep_chain3_le_top (Λ := Λ) (y := y) (x := x) (z := z) (w := z) h.hα h.hρ.le
  dsimp only
  linarith

/-- Boundedness of the one-step family at an endpoint. -/
theorem TailStepData.bdd_end (h : TailStepData α Λ ρ y R L) {v : ℝ → ℝ}
    (hv : ∀ x, v x ≤ -(x - y) ^ 2 + ρ * tailStepKappa (|x| + |y|)) :
    BddAbove (range fun x : ℝ => R x + v x) := by
  refine ⟨tailStepTop α Λ ρ y, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := h.chain (h.stay x) (h.stay x) (hv x)
  have h2 := tailStep_chain3_le_top (Λ := Λ) (y := y) (x := x) (z := x) (w := x) h.hα h.hρ.le
  dsimp only
  linarith

section cases

variable {s t : ℝ}

/-- `0 < s < t < 1`. -/
theorem TailStepData.compare_mid (h : TailStepData α Λ ρ y R L) (hs : 0 < s) (hst : s < t)
    (ht1 : t < 1) {A g : C(ℝ, ℝ)}
    (hp : TailStepPairGood ρ s t y (tailStepRadius α Λ ρ y)
      (tailStepRadius₂ ρ y (tailStepRadius α Λ ρ y)) (A, g)) :
    |(⨆ p : ℝ × ℝ, R p.1 + fieldAt L 0 s hs p.1 p.2 + A p.2) -
      ⨆ p : ℝ × ℝ, R p.1 + fieldAt L 0 t (hs.trans hst) p.1 p.2 + g p.2| ≤
      tailStepBound ρ y (tailStepRadius α Λ ρ y) (t - s) := by
  obtain ⟨hA, hg, hP1, hP2⟩ := hp
  have ht := hs.trans hst
  have hs1 := hst.trans ht1
  have hd : 0 < t - s := sub_pos.mpr hst
  have hd1 : t - s ≤ 1 := by linarith
  have hb1 := tailStepRadius_nonneg (y := y) h.hα h.hΛ h.hρ.le
  have hb₂ := tailStepRadius₂_ge (y := y) h.hρ.le (by linarith : 0 ≤ tailStepRadius α Λ ρ y)
  dsimp only at hP1 hP2
  unfold tailStepBound
  set b := tailStepRadius α Λ ρ y
  set b₂ := tailStepRadius₂ ρ y b
  have hy := abs_nonneg y
  have hE0 := mul_nonneg h.hρ.le (tailStepErr_nonneg (t - s) (b + b₂ + |y|) hd)
  refine tailStep_abs_iSup_sub_le (h.bdd_mid hA hs hs1) (h.bdd_mid hg ht ht1) ?_ ?_
  · rintro ⟨x, z⟩ ε hε
    dsimp only
    have hx := abs_nonneg x
    by_cases hz : |z| ≤ b
    · obtain ⟨w, hw, hAw⟩ := hP2 z hz
      have hw' := abs_le.mpr (mem_Icc.mp hw)
      refine ⟨(x, w), ?_⟩
      have h1 := (h.good.2 0 s t x w hs hst).1 ⟨z, rfl⟩
      have h2 := (abs_le.mp (h.good.1 s t hst hs.le ht1.le z w)).1
      have h3 := h.err_le hd hd1 (by positivity : 0 ≤ |z| + |w|)
        (by linarith : |z| + |w| ≤ b + b₂ + |y|)
      dsimp only at h1 ⊢
      linarith
    · refine ⟨(0, t * y), ?_⟩
      have h1 := h.chain (h.upper hs le_rfl hs1.le x z) (h.stay z)
        (tailStepColGood_upper h.hρ.le hA hs.le hs1 z)
      have h2 := tailStep_chain3_le (x := x) (z := z) (w := z) h.hα h.hΛ h.hρ.le
        (by linarith [abs_nonneg z] : b < _)
      have h3 := h.ref_mid hg ht ht1
      dsimp only
      linarith
  · rintro ⟨x, w⟩ ε hε
    dsimp only
    obtain ⟨_, ⟨z, rfl⟩, hz, -⟩ :=
      (h.good.2 0 s t x w hs hst).exists_between (sub_lt_self _ hε)
    dsimp only at hz
    have hx := abs_nonneg x
    have hz0 := abs_nonneg z
    have hw0 := abs_nonneg w
    by_cases hV : |x| + |z| + |w| ≤ b
    · refine ⟨(x, z), ?_⟩
      have h1 := hP1 z w
      have h2 := (abs_le.mp (h.good.1 s t hst hs.le ht1.le z w)).2
      have h3 := h.err_le hd hd1 (by positivity : 0 ≤ |z| + |w|)
        (by linarith : |z| + |w| ≤ b + b₂ + |y|)
      dsimp only
      linarith
    · refine ⟨(0, s * y), ?_⟩
      have h1 := h.chain (h.upper hs le_rfl hs1.le x z) (h.upper hst hs.le ht1.le z w)
        (tailStepColGood_upper h.hρ.le hg ht.le ht1 w)
      have h2 := tailStep_chain3_le (x := x) (z := z) (w := w) h.hα h.hΛ h.hρ.le (not_le.mp hV)
      have h3 := h.ref_mid hA hs hs1
      dsimp only
      linarith

/-- `s = 0 < t < 1`. -/
theorem TailStepData.compare_zero (h : TailStepData α Λ ρ y R L) (ht : 0 < t) (ht1 : t < 1)
    {A g : C(ℝ, ℝ)}
    (hp : TailStepPairGood ρ 0 t y (tailStepRadius α Λ ρ y)
      (tailStepRadius₂ ρ y (tailStepRadius α Λ ρ y)) (A, g)) :
    |(⨆ x : ℝ, R x + A x) - ⨆ p : ℝ × ℝ, R p.1 + fieldAt L 0 t ht p.1 p.2 + g p.2| ≤
      tailStepBound ρ y (tailStepRadius α Λ ρ y) (t - 0) := by
  obtain ⟨hA, hg, hP1, hP2⟩ := hp
  have hd : 0 < t - 0 := by linarith
  have hd1 : t - 0 ≤ 1 := by linarith
  have hb1 := tailStepRadius_nonneg (y := y) h.hα h.hΛ h.hρ.le
  have hb₂ := tailStepRadius₂_ge (y := y) h.hρ.le (by linarith : 0 ≤ tailStepRadius α Λ ρ y)
  dsimp only at hP1 hP2
  unfold tailStepBound
  set b := tailStepRadius α Λ ρ y
  set b₂ := tailStepRadius₂ ρ y b
  have hy := abs_nonneg y
  have hE0 := mul_nonneg h.hρ.le (tailStepErr_nonneg (t - 0) (b + b₂ + |y|) hd)
  have hAu := tailStepColGood_upper h.hρ.le hA le_rfl zero_lt_one
  refine tailStep_abs_iSup_sub_le (h.bdd_end hAu) (h.bdd_mid hg ht ht1) ?_ ?_
  · intro x ε hε
    by_cases hx : |x| ≤ b
    · obtain ⟨w, hw, hAw⟩ := hP2 x hx
      have hw' := abs_le.mpr (mem_Icc.mp hw)
      refine ⟨(x, w), ?_⟩
      have h2 := (abs_le.mp (h.good.1 0 t ht le_rfl ht1.le x w)).1
      have h3 := h.err_le hd hd1 (by positivity : 0 ≤ |x| + |w|)
        (by linarith : |x| + |w| ≤ b + b₂ + |y|)
      dsimp only
      linarith
    · refine ⟨(0, t * y), ?_⟩
      have h1 := h.chain (h.stay x) (h.stay x) (hAu x)
      have h2 := tailStep_chain3_le (x := x) (z := x) (w := x) h.hα h.hΛ h.hρ.le
        (by linarith [abs_nonneg x] : b < _)
      have h3 := h.ref_mid hg ht ht1
      dsimp only
      linarith
  · rintro ⟨x, w⟩ ε hε
    dsimp only
    have hx := abs_nonneg x
    have hw0 := abs_nonneg w
    by_cases hV : |x| + |x| + |w| ≤ b
    · refine ⟨x, ?_⟩
      have h1 := hP1 x w
      have h2 := (abs_le.mp (h.good.1 0 t ht le_rfl ht1.le x w)).2
      have h3 := h.err_le hd hd1 (by positivity : 0 ≤ |x| + |w|)
        (by linarith : |x| + |w| ≤ b + b₂ + |y|)
      linarith
    · refine ⟨0, ?_⟩
      have h1 := h.chain (h.stay x) (h.upper ht le_rfl ht1.le x w)
        (tailStepColGood_upper h.hρ.le hg ht.le ht1 w)
      have h2 := tailStep_chain3_le (x := x) (z := x) (w := w) h.hα h.hΛ h.hρ.le (not_le.mp hV)
      have h3 := tailStep_ref_end h.hρ.le h.zero (hA 0)
      linarith

/-- `0 < s < t = 1`. -/
theorem TailStepData.compare_one (h : TailStepData α Λ ρ y R L) (hs : 0 < s) (hs1 : s < 1)
    {A : C(ℝ, ℝ)} (hA : TailStepColGood ρ s y A) :
    |(⨆ p : ℝ × ℝ, R p.1 + fieldAt L 0 s hs p.1 p.2 + A p.2) -
      ⨆ x : ℝ, R x + fieldAt L 0 1 zero_lt_one x y| ≤
      tailStepBound ρ y (tailStepRadius α Λ ρ y) (1 - s) := by
  have hd : 0 < 1 - s := by linarith
  have hd1 : 1 - s ≤ 1 := by linarith
  have hb1 := tailStepRadius_nonneg (y := y) h.hα h.hΛ h.hρ.le
  have hb₂ := tailStepRadius₂_ge (y := y) h.hρ.le (by linarith : 0 ≤ tailStepRadius α Λ ρ y)
  unfold tailStepBound
  set b := tailStepRadius α Λ ρ y
  set b₂ := tailStepRadius₂ ρ y b
  have hy := abs_nonneg y
  have hE0 := mul_nonneg h.hρ.le (tailStepErr_nonneg (1 - s) (b + b₂ + |y|) hd)
  have hLu := fun x => h.upper zero_lt_one le_rfl le_rfl x y
  refine tailStep_abs_iSup_sub_le (h.bdd_mid hA hs hs1) (h.bdd_end hLu) ?_ ?_
  · rintro ⟨x, z⟩ ε hε
    dsimp only
    have hx := abs_nonneg x
    by_cases hz : |z| ≤ b
    · refine ⟨x, ?_⟩
      have h1 := (h.good.2 0 s 1 x y hs hs1).1 ⟨z, rfl⟩
      have h2 := (abs_le.mp (h.good.1 s 1 hs1 hs.le le_rfl z y)).1
      have h3 := h.err_le hd hd1 (by positivity : 0 ≤ |z| + |y|)
        (by linarith : |z| + |y| ≤ b + b₂ + |y|)
      have h4 := (abs_le.mp (hA z)).2
      dsimp only at h1
      linarith
    · refine ⟨0, ?_⟩
      have h1 := h.chain (h.upper hs le_rfl hs1.le x z) (h.stay z)
        (tailStepColGood_upper h.hρ.le hA hs.le hs1 z)
      have h2 := tailStep_chain3_le (x := x) (z := z) (w := z) h.hα h.hΛ h.hρ.le
        (by linarith [abs_nonneg z] : b < _)
      have h3 := tailStep_ref_end h.hρ.le h.zero (h.good.1 0 1 zero_lt_one le_rfl le_rfl 0 y)
      linarith
  · intro x ε hε
    obtain ⟨_, ⟨z, rfl⟩, hz, -⟩ :=
      (h.good.2 0 s 1 x y hs hs1).exists_between (sub_lt_self _ hε)
    dsimp only at hz
    have hx := abs_nonneg x
    by_cases hV : |z| ≤ b
    · refine ⟨(x, z), ?_⟩
      have h1 := (abs_le.mp (hA z)).1
      have h2 := (abs_le.mp (h.good.1 s 1 hs1 hs.le le_rfl z y)).2
      have h3 := h.err_le hd hd1 (by positivity : 0 ≤ |z| + |y|)
        (by linarith : |z| + |y| ≤ b + b₂ + |y|)
      dsimp only
      linarith
    · refine ⟨(0, s * y), ?_⟩
      have h1 := h.chain (h.upper hs le_rfl hs1.le x z) (h.stay z) (h.upper hs1 hs.le le_rfl z y)
      have h2 := tailStep_chain3_le (x := x) (z := z) (w := z) h.hα h.hΛ h.hρ.le
        (by linarith [abs_nonneg z] : b < _)
      have h3 := h.ref_mid hA hs hs1
      dsimp only
      linarith

/-- `s = 0`, `t = 1`: two one-step families with the same parabola. -/
theorem TailStepData.compare_ends (h : TailStepData α Λ ρ y R L) {v v' : ℝ → ℝ}
    (hv : ∀ z, |v z + (z - y) ^ 2 / (1 - 0)| ≤ ρ * tailStepErr (1 - 0) (|z| + |y|))
    (hv' : ∀ z, |v' z + (z - y) ^ 2 / (1 - 0)| ≤ ρ * tailStepErr (1 - 0) (|z| + |y|)) :
    |(⨆ x : ℝ, R x + v x) - ⨆ x : ℝ, R x + v' x| ≤
      tailStepBound ρ y (tailStepRadius α Λ ρ y) (1 - 0) := by
  have hd : (0 : ℝ) < 1 - 0 := by norm_num
  have hd1 : (1 : ℝ) - 0 ≤ 1 := by norm_num
  have hb1 := tailStepRadius_nonneg (y := y) h.hα h.hΛ h.hρ.le
  have hb₂ := tailStepRadius₂_ge (y := y) h.hρ.le (by linarith : 0 ≤ tailStepRadius α Λ ρ y)
  unfold tailStepBound
  set b := tailStepRadius α Λ ρ y
  set b₂ := tailStepRadius₂ ρ y b
  have hy := abs_nonneg y
  have hE0 := mul_nonneg h.hρ.le (tailStepErr_nonneg (1 - 0) (b + b₂ + |y|) hd)
  have up {v : ℝ → ℝ} (hv : ∀ z, |v z + (z - y) ^ 2 / (1 - 0)| ≤
      ρ * tailStepErr (1 - 0) (|z| + |y|)) (x : ℝ) :=
    tailStep_upper_of_abs_le hd hd1 (by positivity) h.hρ.le (hv x)
  have key {v v' : ℝ → ℝ} (hv : ∀ z, |v z + (z - y) ^ 2 / (1 - 0)| ≤
      ρ * tailStepErr (1 - 0) (|z| + |y|)) (hv' : ∀ z, |v' z + (z - y) ^ 2 / (1 - 0)| ≤
      ρ * tailStepErr (1 - 0) (|z| + |y|)) (x ε : ℝ) (hε : 0 < ε) :
      ∃ j, R x + v x ≤ R j + v' j + 3 * (ρ * tailStepErr (1 - 0) (b + b₂ + |y|)) + ε := by
    by_cases hx : |x| ≤ b
    · refine ⟨x, ?_⟩
      have h1 := (abs_le.mp (hv x)).2
      have h2 := (abs_le.mp (hv' x)).1
      have h3 := h.err_le hd hd1 (by positivity : 0 ≤ |x| + |y|)
        (by linarith : |x| + |y| ≤ b + b₂ + |y|)
      generalize (x - y) ^ 2 / (1 - 0) = q at h1 h2
      linarith
    · refine ⟨0, ?_⟩
      have h1 := h.chain (h.stay x) (h.stay x) (up hv x)
      have h2 := tailStep_chain3_le (x := x) (z := x) (w := x) h.hα h.hΛ h.hρ.le
        (by linarith [abs_nonneg x] : b < _)
      have h3 := tailStep_ref_end h.hρ.le h.zero (hv' 0)
      linarith
  exact tailStep_abs_iSup_sub_le (h.bdd_end (up hv)) (h.bdd_end (up hv')) (key hv hv') (key hv' hv)

end cases

/-- **The deterministic comparison.** -/
theorem tailStep_interp_compare (h : TailStepData α Λ ρ y R L) {M : Field} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ 1) (hM : TailStepMGood ρ s t y (tailStepRadius α Λ ρ y) M) :
    |interpValue R L M s y - interpValue R L M t y| ≤
      tailStepBound ρ y (tailStepRadius α Λ ρ y) (t - s) := by
  have ht0 : 0 < t := hs.trans_lt hst
  have hs1 : s < 1 := hst.trans_le ht
  unfold interpValue
  rcases hs.eq_or_lt with rfl | hs0
  · rcases ht.eq_or_lt with rfl | ht1
    · simp only [lt_irrefl, zero_lt_one, ↓reduceDIte]
      exact h.compare_ends (hM.1 hs1) fun z => h.good.1 0 1 zero_lt_one le_rfl le_rfl z y
    · simp only [lt_irrefl, ht0, ht1, ↓reduceDIte]
      exact h.compare_zero ht0 ht1 (hM.2 hst ht1)
  · rcases ht.eq_or_lt with rfl | ht1
    · simp only [lt_irrefl, zero_lt_one, hs0, hs1, ↓reduceDIte]
      exact h.compare_one hs0 hs1 (hM.1 hs1)
    · simp only [hs0, hs1, ht0, ht1, ↓reduceDIte]
      exact h.compare_mid hs0 hst ht1 (hM.2 hst ht1)

end KPZIdentification.DZ

end
