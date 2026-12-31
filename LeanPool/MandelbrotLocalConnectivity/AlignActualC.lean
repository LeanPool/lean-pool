/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignActualB

/-!
# The prolonged runs are embedded

`run_inj`: the prolonged path `run Z ℓ i j` of a time-`m` run is injective on `(0,1)`, for a leaf
whose lift does not escape. This gives
`Act.InjH` (`Act.injH`). Ingredients: the leaves of the canonical rectangles are embedded
(`Rects.inj`); the annular covers `Q Y` are injective on
vertical segments of height `< t₀` up to the deck group (`Covers.k_min`); the free parts of the
segments avoid all thin disks (`free`), the
passages inside a run meet only disks that are not of time `m` (`pass`, `rend`), and the two ends
lie on the boundary circles of height `τ`.
-/

public section

open Set Filter Topology Complex Metric unitInterval

noncomputable section
namespace MLC.AlignActual
open MLC.Surf

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {n : ℕ}
  {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ}
  {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η τ : ℝ}
variable (Z : SegData R hn E t₀ η τ) (T : Strips R U h P) (H : Fine R hn U h P t₀ η τ)

/-- the leaves are embedded -/
lemma leaf_inj {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {y y' : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hy' : y' ∈ Ioo (0 : ℝ) 1) (e : lp D.qh (ℓ, y) = lp D.qh (ℓ, y')) : y = y' :=
  by
  have h1 := D.rh.inj ℓ.1 (leaf_mem hℓ hy) (leaf_mem hℓ hy') e
  have h2 := congrArg Complex.im h1
  simpa using h2

omit [NeZero p] in
include H in
lemma τ_lt : 0 < τ ∧ τ < t₀ := ⟨H.pos, by linarith [H.le_η, H.η_le, H.pos]⟩

/--
vertical segments of the annular covers are embedded, and points of height `< τ` are not at height
`τ`
-/
lemma Q_im {Y : R.Disk} {z w : ℂ} (hz : z ∈ Funnel.S t₀) (hw : w ∈ Funnel.S t₀)
    (e : Z.Q Y z = Z.Q Y w) : z.im = w.im :=
  by
  obtain ⟨m, hm⟩ := Z.k_min Y z hz w hw e
  rw [hm]; simp

lemma mem_S {s t : ℝ} (hs : 0 < s) (ht : s < t) (x : ℝ) :
    ((x : ℂ) + (s : ℂ) * Complex.I) ∈ Funnel.S t := by simp [Funnel.S, hs, ht]

/-- where a height of a run lies -/
lemma loc {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i j : ℕ} (hij : i ≤ j) (hj : j < Z.N ℓ) {y : ℝ}
    (hy : y ∈ Icc (Z.c ℓ i) (Z.d ℓ j)) :
    y = Z.c ℓ i ∨
      y = Z.d ℓ j ∨
        (∃ k, i ≤ k ∧ k ≤ j ∧ y ∈ Ioo (Z.c ℓ k) (Z.d ℓ k)) ∨
          (∃ k, i ≤ k ∧ k < j ∧ y ∈ Icc (Z.d ℓ k) (Z.c ℓ (k + 1))) :=
  by
  -- the last segment that starts at or before `y`
  have hex : ∃ k, i ≤ k ∧ k ≤ j ∧ Z.c ℓ k ≤ y := ⟨i, le_rfl, hij, hy.1⟩
  let k := Nat.findGreatest (fun k => i ≤ k ∧ Z.c ℓ k ≤ y) j
  obtain ⟨k₀, hk₀, hk₀j, hk₀y⟩ := hex
  have hk : i ≤ k ∧ Z.c ℓ k ≤ y :=
    Nat.findGreatest_spec (P := fun k => i ≤ k ∧ Z.c ℓ k ≤ y) hk₀j ⟨hk₀, hk₀y⟩
  have hkj : k ≤ j := Nat.findGreatest_le j
  have hmax : ∀ k', k < k' → k' ≤ j → ¬(i ≤ k' ∧ Z.c ℓ k' ≤ y) := fun k' h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  rcases hk.2.eq_or_lt with h1 | h1
  · rcases hk.1.eq_or_lt with h2 | h2
    · left; rw [← h1, ← h2]
    · -- `y = c k` with `k > i`: a passage
      right; right; right
      refine ⟨k - 1, by omega, by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, ← h1]
      refine ⟨?_, le_rfl⟩
      have := Z.d_le_c ℓ hℓ (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
  · by_cases h2 : y < Z.d ℓ k
    · right; right; left; exact ⟨k, hk.1, hkj, h1, h2⟩
    · rw [not_lt] at h2
      rcases hkj.eq_or_lt with h3 | h3
      · right; left; rw [h3] at h2; exact le_antisymm hy.2 h2
      · right; right; right
        refine ⟨k, hk.1, h3, h2, ?_⟩
        by_contra h4; rw [not_le] at h4
        exact hmax (k + 1) (by omega) h3 ⟨by omega, h4.le⟩

/-- a disk of the cut set `C` meets a run only at its two ends -/
lemma inDisk_run {C : Set R.Disk} {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {r : ℕ × ℕ}
    (hr : r ∈ runs Z C ℓ) {Y : R.Disk} (hY : Y ∈ C) {y : ℝ}
    (hy : y ∈ Icc (Z.c ℓ r.1) (Z.d ℓ r.2)) (hin : InDisk R P τ Y (lp D.qh (ℓ, y))) :
    y = Z.c ℓ r.1 ∨ y = Z.d ℓ r.2 :=
  by
  obtain ⟨h1, -, h3⟩ := mem_runs Z hr
  obtain ⟨a1, a2, a3⟩ := rend_spec Z C ℓ h1
  rw [← h3] at a1 a2 a3
  rcases loc Z hℓ a1 a2 hy with e | e | ⟨k, k1, k2, k3⟩ | ⟨k, k1, k2, k3⟩
  · exact Or.inl e
  · exact Or.inr e
  · exact (Z.free ℓ hℓ k (by omega) y k3 Y hin).elim
  · have e1 := Z.pass ℓ hℓ k (by omega) y k3 Y hin
    have e2 := a3 k k1 (by omega) (e1 ▸ hY)
    omega

include T H in
/-- a point of height `< τ` in the annular cover of a disk of `C` is not on the run -/
lemma not_low {m : ℕ} {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {r : ℕ × ℕ}
    (hr : r ∈ runs Z (Ct R m) ℓ) (hend : (Z.tgt ℓ r.2).isSome) {Y : R.Disk}
    (hY : Y ∈ Ct R m) {z : ℂ} (hz : z ∈ Funnel.S τ) {y : ℝ}
    (hy : y ∈ Icc (Z.c ℓ r.1) (Z.d ℓ r.2)) (e : lp D.qh (ℓ, y) = Z.Q Y z) : False :=
  by
  obtain ⟨hτ, hτ'⟩ := τ_lt H
  have hz₀ : z ∈ Funnel.S t₀ := ⟨hz.1, hz.2.trans hτ'⟩
  have h1 : Z.Q Y z ∈ (Y.val.2 ∩ F^[n] ⁻¹' Vt K P τ Y.val.1) \ Tn F K n := by
    rw [← Z.low Y τ hτ hτ'.le]; exact mem_image_of_mem _ hz
  have hin : InDisk R P τ Y (lp D.qh (ℓ, y)) := by rw [e]; exact ⟨h1.1.1, Strips.Vt_sub_Vc (K :=
      K) (P := P) _ h1.1.2⟩
  obtain ⟨r1, -, -⟩ := mem_runs Z hr
  obtain ⟨-, r2⟩ := runs_le Z hr
  rcases inDisk_run Z hℓ hr hY hy hin with e1 | e1
  · -- at the start: the lift of the first segment is at height `τ`
    have h2 := Z.src_mem ℓ hℓ _ r1
    rw [← e1] at h2
    have h3 : Y = Z.src ℓ r.1 := disk_unique hin.1 h2.1
    have hJ : Z.c ℓ r.1 ∈ Z.J ℓ r.1 := (Z.J_sub ℓ hℓ _ r1).1 ⟨le_rfl, Z.c_lt_d ℓ hℓ _ r1⟩
    have h4 := (Z.lift_on ℓ hℓ _ r1).eq _ hJ
    have h5 := (Z.lift_on ℓ hℓ _ r1).mem _ hJ
    have h6 := Z.lift_start ℓ hℓ _ r1
    have h7 : (Z.lift ℓ r.1 (Z.c ℓ r.1)) ∈ Funnel.S t₀ := ⟨h5.1, by rw [h6]; exact hτ'⟩
    subst e1
    rw [e, ← h3] at h4
    have := Q_im Z hz₀ h7 h4.symm
    rw [h6] at this; linarith [hz.2]
  · -- at the end: the end point is at height `τ`
    obtain ⟨Y', hY'⟩ := Option.isSome_iff_exists.1 hend
    obtain ⟨f1, f2, f3, f4⟩ := Z.zend_spec T H hℓ r2 hY'
    have h2 := Z.tgt_mem ℓ hℓ _ r2 Y' hY'
    rw [← e1] at h2
    have h3 : Y = Y' := disk_unique hin.1 h2.1
    subst e1
    rw [e, ← h3] at f4
    have h7 : zend Z ℓ r.2 ∈ Funnel.S t₀ := ⟨f2.1, by rw [f3]; exact hτ'⟩
    have := Q_im Z hz₀ h7 f4.symm
    rw [f3] at this; linarith [hz.2]

/-- the three parts of a prolonged run -/
lemma run_cases (ℓ : Fin D.m × ℝ) (i j : ℕ) {u : ℝ}
    (e0 :
      Z.Q (Z.src ℓ i) (((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + (τ : ℂ) * Complex.I) =
        lp D.qh (ℓ, Z.c ℓ i)) :
    (u < 1 / 3 ∧
        run Z ℓ i j u =
          Z.Q (Z.src ℓ i)
            (((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + ((3 * u * τ : ℝ) : ℂ) * Complex.I)) ∨
      (1 / 3 ≤ u ∧
          u ≤ 2 / 3 ∧
            run Z ℓ i j u = lp D.qh (ℓ, Z.c ℓ i + (3 * u - 1) * (Z.d ℓ j - Z.c ℓ i))) ∨
        (2 / 3 < u ∧
          run Z ℓ i j u =
            Z.Q (fin Z ℓ j)
              (((zend Z ℓ j).re : ℂ) + ((3 * (1 - u) * τ : ℝ) : ℂ) * Complex.I)) :=
  by
  rcases lt_trichotomy u (1 / 3) with h1 | h1 | h1
  · left; exact ⟨h1, by simp only [run, h1.le, ↓reduceIte]⟩
  · right; left
    refine ⟨h1.ge, by rw [h1]; norm_num, ?_⟩
    simp only [run, h1.le, ↓reduceIte]
    rw [h1, show (3 : ℝ) * (1 / 3) * τ = τ by ring, e0,
      show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, zero_mul, add_zero]
  · by_cases h2 : u ≤ 2 / 3
    · right; left; exact ⟨h1.le, h2, by simp only [run, not_le.2 h1, h2, ↓reduceIte]⟩
    · right; right; exact ⟨not_le.1 h2, by simp only [run, not_le.2 h1, h2, ↓reduceIte]⟩

include T H in
/-- **The prolonged path of a run is embedded**, for a run whose last disk exists and is of time
`m`. -/
theorem run_inj {m : ℕ} {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {r : ℕ × ℕ} (hr : r ∈ runs Z (Ct R m) ℓ)
    {Y₂ : R.Disk} (hY₂ : Y₂ ∈ Ct R m)
    (hend : Z.tgt ℓ r.2 = some Y₂) : InjOn (run Z ℓ r.1 r.2) (Ioo 0 1) := by
  obtain ⟨hτ, hτ'⟩ := τ_lt H
  obtain ⟨r1, hY₁, -⟩ := mem_runs Z hr
  obtain ⟨r12, r2⟩ := runs_le Z hr
  set i := r.1
  set j := r.2
  set Y₁ := Z.src ℓ i
  have hL := Z.L_sub hℓ
  -- the start of the run
  have hJ : Z.c ℓ i ∈ Z.J ℓ i := (Z.J_sub ℓ hℓ _ r1).1 ⟨le_rfl, Z.c_lt_d ℓ hℓ _ r1⟩
  have l1 := (Z.lift_on ℓ hℓ _ r1).eq _ hJ
  have l2 := (Z.lift_on ℓ hℓ _ r1).mem _ hJ
  have l3 := Z.lift_start ℓ hℓ _ r1
  have hl : Z.lift ℓ i (Z.c ℓ i) = ((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + (τ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [l3]
  have e0 : Z.Q Y₁ (((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + (τ : ℂ) * Complex.I) = lp D.qh (ℓ, Z.c ℓ i)
      := by rw [← hl]; exact l1
  -- the end of the run
  obtain ⟨f1, f2, f3, f4⟩ := Z.zend_spec T H hℓ r2 hend
  have hz : zend Z ℓ j = ((zend Z ℓ j).re : ℂ) + (τ : ℂ) * Complex.I := by apply Complex.ext <;>
      simp [f3]
  have hend' : (Z.tgt ℓ j).isSome := by rw [hend]; rfl
  -- heights
  have hci : 0 < Z.c ℓ i := by linarith [Z.le_c ℓ hℓ _ r1, (Z.trim ℓ hℓ).a_pos]
  have hdj : Z.d ℓ j < 1 := by linarith [Z.d_le ℓ hℓ _ r2, (Z.trim ℓ hℓ).b_lt]
  have hcd : Z.c ℓ i < Z.d ℓ j := by
    rcases r12.eq_or_lt with e | e
    · rw [← e]; exact Z.c_lt_d ℓ hℓ _ r1
    · linarith [Z.c_lt_d ℓ hℓ _ r1, d_le_c Z hℓ e r2, Z.c_lt_d ℓ hℓ _ r2]
  have hy : ∀ u, 1 / 3 ≤ u → u ≤ 2 / 3 → Z.c ℓ i + (3 * u - 1) * (Z.d ℓ j - Z.c ℓ i)
      ∈ Icc (Z.c ℓ i) (Z.d ℓ j) := fun u h1 h2 =>
    ⟨by nlinarith, by nlinarith⟩
  have hy' : ∀ u, 1 / 3 ≤ u → u ≤ 2 / 3 → Z.c ℓ i + (3 * u - 1) * (Z.d ℓ j - Z.c ℓ i)
      ∈ Ioo (0 : ℝ) 1 := fun u h1 h2 =>
    ⟨by linarith [(hy u h1 h2).1], by linarith [(hy u h1 h2).2]⟩
  have lowS : ∀ u, 0 < u → u < 1 / 3 → ((3 * u * τ : ℝ) : ℂ) ∈ univ ∧ 0 < 3 * u * τ ∧ 3 * u * τ <
      τ := fun u h1 h2 =>
    ⟨trivial, by positivity, by nlinarith⟩
  have highS : ∀ u, 2 / 3 < u → u < 1 → 0 < 3 * (1 - u) * τ ∧ 3 * (1 - u) * τ < τ :=
      fun u h1 h2 => by
    have h3 : 0 < 1 - u := by linarith
    have h4 : 3 * (1 - u) < 1 := by linarith
    exact ⟨by positivity, by simpa using mul_lt_mul_of_pos_right h4 hτ⟩
  -- the two tails are in different places
  have tails : ∀ s s', 0 < s → s < τ → 0 < s' → s' < τ →
      Z.Q Y₁ (((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + (s : ℂ) * Complex.I) ≠ Z.Q (fin Z ℓ j)
          (((zend Z ℓ j).re : ℂ) + (s' : ℂ) * Complex.I) := by
    intro s s' hs hs1 hs' hs'1 e
    rw [f1] at e
    set z₁ := ((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + (s : ℂ) * Complex.I
    set z₂ := ((zend Z ℓ j).re : ℂ) + (s' : ℂ) * Complex.I
    have m1 : Z.Q Y₁ z₁ ∈ (Y₁.val.2 ∩ F^[n] ⁻¹' Vt K P τ Y₁.val.1) \ Tn F K n := by
      rw [← Z.low Y₁ τ hτ hτ'.le]; exact mem_image_of_mem _ (mem_S hs hs1 _)
    have m2 : Z.Q Y₂ z₂ ∈ (Y₂.val.2 ∩ F^[n] ⁻¹' Vt K P τ Y₂.val.1) \ Tn F K n := by
      rw [← Z.low Y₂ τ hτ hτ'.le]; exact mem_image_of_mem _ (mem_S hs' hs'1 _)
    have hYY : Y₁ = Y₂ := disk_unique m1.1.1 (e ▸ m2.1.1)
    rw [hYY] at e
    obtain ⟨k, hk⟩ := Z.k_min Y₂ z₁ (mem_S hs (hs1.trans hτ') _) z₂ (mem_S hs' (hs'1.trans hτ') _) e
    have hre : (zend Z ℓ j).re = (Z.lift ℓ i (Z.c ℓ i)).re + Z.k Y₂ * k := by
      have := congrArg Complex.re hk; simpa [z₁, z₂] using this
    have e1 : zend Z ℓ j = Z.lift ℓ i (Z.c ℓ i) + Z.k Y₂ * k := by
      apply Complex.ext <;> simp [hre, f3, l3]
    have e2 : Z.Q Y₂ (zend Z ℓ j) = Z.Q Y₂ (Z.lift ℓ i (Z.c ℓ i)) := by
      rw [e1]; exact Z.period Y₂ k _ (hYY ▸ l2)
    rw [f4, ← hYY, l1] at e2
    have := leaf_inj hL ⟨by linarith, by linarith⟩ ⟨hci, hcd.trans hdj⟩ e2
    linarith
  intro u hu u' hu' e
  rcases run_cases Z ℓ i j (u := u) e0 with ⟨a1, a2⟩ | ⟨a1, a3, a2⟩ | ⟨a1, a2⟩ <;>
    rcases run_cases Z ℓ i j (u := u') e0 with ⟨b1, b2⟩ | ⟨b1, b3, b2⟩ | ⟨b1, b2⟩ <;> rw [a2, b2]
        at e
  · have := Q_im Z (mem_S (lowS u hu.1 a1).2.1 ((lowS u hu.1 a1).2.2.trans hτ') _)
      (mem_S (lowS u' hu'.1 b1).2.1 ((lowS u' hu'.1 b1).2.2.trans hτ') _) e
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at this
    have : 3 * τ * (u - u') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · exact (not_low Z T H hℓ hr hend' hY₁ (mem_S (lowS u hu.1 a1).2.1 (lowS u hu.1 a1).2.2 _)
      (hy u' b1 b3) e.symm).elim
  · exact (tails _ _ (lowS u hu.1 a1).2.1 (lowS u hu.1 a1).2.2 (highS u' b1 hu'.2).1 (highS u' b1
      hu'.2).2 e).elim
  · exact (not_low Z T H hℓ hr hend' hY₁ (mem_S (lowS u' hu'.1 b1).2.1 (lowS u' hu'.1 b1).2.2 _)
      (hy u a1 a3) e).elim
  · have := leaf_inj hL (hy' u a1 a3) (hy' u' b1 b3) e
    have h2 : (3 * (u - u')) * (Z.d ℓ j - Z.c ℓ i) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  · rw [f1] at e
    exact (not_low Z T H hℓ hr hend' hY₂ (mem_S (highS u' b1 hu'.2).1 (highS u' b1 hu'.2).2 _)
        (hy u a1 a3) e).elim
  · exact (tails _ _ (lowS u' hu'.1 b1).2.1 (lowS u' hu'.1 b1).2.2 (highS u a1 hu.2).1 (highS u a1
      hu.2).2 e.symm).elim
  · rw [f1] at e
    exact (not_low Z T H hℓ hr hend' hY₂ (mem_S (highS u a1 hu.2).1 (highS u a1 hu.2).2 _)
        (hy u' b1 b3) e.symm).elim
  · rw [f1] at e
    have := Q_im Z (mem_S (highS u a1 hu.2).1 ((highS u a1 hu.2).2.trans hτ') _) (mem_S (highS u'
        b1 hu'.2).1 ((highS u' b1 hu'.2).2.trans hτ') _) e
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at this
    have : 3 * τ * (u' - u) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith

namespace Act
variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ} {Full : CanonPred Cerr}

/-- **`Act.InjH`**: the prolonged time-`t` runs of a lift that does not escape are embedded. -/
theorem injH (X : Act hS hBJ Cerr Full) : X.InjH := by
  intro t ht ℓ hℓ r hr
  have hN := X.Z.N_pos ℓ.val ℓ.property
  obtain ⟨i, hi⟩ := hℓ
  have h4 : X.Z.tgt ℓ.val (X.Z.N ℓ.val - 1) = some (X.R.prim X.hn i) := by
    have h5 : X.Z.sTgt (X.Z.cls ℓ.val (X.Z.N ℓ.val - 1)) = some (X.R.prim (by simp) i) := hi
    rwa [X.Z.sTgt_cls X.T X.H ℓ.property (by omega)] at h5
  have hr' := (nruns_sub X.Z t ℓ.val).subset hr
  obtain ⟨Y, hY, hY'⟩ := X.Z.run_end ℓ.property ⟨_, prim_Ct X.R X.hn t i, h4⟩ hr'
  exact run_inj X.Z X.T X.H ℓ.property hr' hY hY'

end Act

end MLC.AlignActual
