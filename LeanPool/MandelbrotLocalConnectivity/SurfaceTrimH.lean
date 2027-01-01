/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimG
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimB

/-! ## 18. The choice of the scale `η` -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open SegData (Pre)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/-- At the scale `η` the metrics of `end_strip` and `test_strip` work, for all sets of arcs.
-/
structure Tuned (E : D.Quads h P) (t₀ η : ℝ) : Prop where
  ends :
    ∀ (i : ZMod p) (A : Finset (Fin D.m × Bool)),
      (∀ α ∈ A, D.src α = i) →
        ∃ σ : ℂ → ℝ≥0∞,
          Measurable σ ∧
            (∀ (n : ℤ) z, σ (z + n) = σ z) ∧
              (∃ b : ℝ,
                  ∀ k : ℕ,
                    ∫⁻ z in Ico b (b + k) ×ℂ Ioo 0 (h i), σ z ^ 2 ≤
                      ENNReal.ofReal (k * (lw i - ∑ α ∈ A, D.XH α.1 + 2 * A.card + 2))) ∧
                ∀ (c d : ℝ) (φ φ' : ℝ → ℂ),
                  c ≤ d →
                    (∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y) →
                      ContinuousOn φ' (Icc c d) →
                        φ d ∈ S (h i) →
                          (φ c).im ≤ η →
                            h i - η ≤ (φ d).im →
                              (∀ α ∈ A, ∀ n : ℤ, t₀ ≤ (E.M' α (φ d - n)).im) →
                                1 ≤ ∫⁻ y in Ioc c d, σ (φ y) * ENNReal.ofReal ‖φ' y‖
  test :
    ∀ α : Fin D.m × Bool,
      ∃ σ : ℂ → ℝ≥0∞,
        Measurable σ ∧
          ∫⁻ z in S (h (D.src α)), σ z ^ 2 ≤ ENNReal.ofReal (D.XH α.1 + 3) ∧
            ∀ (c d : ℝ) (φ φ' : ℝ → ℂ),
              c ≤ d →
                (∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y) →
                  ContinuousOn φ' (Icc c d) →
                    (∀ y ∈ Icc c d, φ y ∈ S (h (D.src α))) →
                      (φ c).im ≤ η →
                        (E.M' α (φ d)).im ≤ η →
                          1 ≤ ∫⁻ y in Ioc c d, σ (φ y) * ENNReal.ofReal ‖φ' y‖

lemma exists_min' {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ t > 0, ∀ i, t ≤ f i :=
  by
  rcases isEmpty_or_nonempty ι with h1 | h1
  · exact ⟨1, one_pos, fun i => h1.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f; exact ⟨f i, hf i, hi⟩

theorem exists_tuned (E : D.Quads h P) (hh : ∀ i, 0 < h i) (hlw : ∀ i, lw i = 1 / h i)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ η₀ > 0, ∀ η ≤ η₀, Tuned E t₀ η :=
  by
  have h1 :
    ∀ q : ZMod p × Finset (Fin D.m × Bool),
      ∃ r > 0,
        (∀ α ∈ q.2, D.src α = q.1) →
          ∃ σ : ℂ → ℝ≥0∞,
            Measurable σ ∧
              (∀ (n : ℤ) z, σ (z + n) = σ z) ∧
                (∃ b : ℝ,
                    ∀ k : ℕ,
                      ∫⁻ z in Ico b (b + k) ×ℂ Ioo 0 (h q.1), σ z ^ 2 ≤
                        ENNReal.ofReal
                          (k * (lw q.1 - ∑ α ∈ q.2, D.XH α.1 + 2 * q.2.card + 2))) ∧
                  ∀ (c d : ℝ) (φ φ' : ℝ → ℂ),
                    c ≤ d →
                      (∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y) →
                        ContinuousOn φ' (Icc c d) →
                          φ d ∈ S (h q.1) →
                            (φ c).im ≤ r →
                              h q.1 - r ≤ (φ d).im →
                                (∀ α ∈ q.2, ∀ n : ℤ, t₀ ≤ (E.M' α (φ d - n)).im) →
                                  1 ≤ ∫⁻ y in Ioc c d, σ (φ y) * ENNReal.ofReal ‖φ' y‖ :=
    by
    rintro ⟨i, A⟩
    by_cases hA : ∀ α ∈ A, D.src α = i
    · obtain ⟨σ, h1, h2, h3, r, hr, h4⟩ := E.end_strip hA (hh i) (hlw i) ht₀
      exact ⟨r, hr, fun _ => ⟨σ, h1, h2, h3, h4⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hA⟩
  choose r₁ hr₁ h1 using h1
  have h2 := fun α => E.test_strip α hh
  choose σ hσ hσ' r₂ hr₂ h2 using h2
  obtain ⟨s₁, hs₁, h3⟩ := exists_min' hr₁
  obtain ⟨s₂, hs₂, h4⟩ := exists_min' hr₂
  refine
    ⟨min s₁ s₂, lt_min hs₁ hs₂, fun η hη =>
      ⟨fun i A hA => ?_, fun α => ⟨σ α, hσ α, hσ' α, fun c d φ φ' e1 e2 e3 e4 e5 e6 => ?_⟩⟩⟩
  · obtain ⟨τ, e1, e2, e3, e4⟩ := h1 (i, A) hA
    have h5 := (hη.trans (min_le_left _ _)).trans (h3 (i, A))
    exact
      ⟨τ, e1, e2, e3, fun c d φ φ' f1 f2 f3 f4 f5 f6 f7 =>
        e4 c d φ φ' f1 f2 f3 f4 (f5.trans h5) (by simp only; linarith) f7⟩
  · have h5 := (hη.trans (min_le_right _ _)).trans (h4 α)
    exact h2 α c d φ φ' e1 e2 e3 e4 (e5.trans h5) (e6.trans h5)

/-! ## 19. Speed of the lifts -/

section Speed
variable (T : Strips R U h P)
include T

omit [NeZero p] in
lemma deriv_int (i : ZMod p) {z : ℂ} (hz : z ∈ S (h i)) (m : ℤ) :
    deriv (P i) (z + m) = deriv (P i) z :=
  by
  rw [← deriv_comp_add_const]
  exact
    Filter.EventuallyEq.deriv_eq
      (((isOpen_S _).mem_nhds hz) |> fun h1 =>
        Filter.eventually_of_mem h1 fun w hw => T.P_int i hw m)

/-- the velocity of `g ∘ γ` for the leaf `γ` of `ℓ` -/
def vel (F : ℂ → ℂ) (n : ℕ) {m : ℕ} (q : Fin m → ℂ → ℂ) (ℓ : Fin m × ℝ) (y : ℝ) : ℂ :=
  fderiv ℝ F^[n] (lp q (ℓ, y)) (deriv (q ℓ.1) (ℓ.2 + y * I) * I)

lemma lift_deriv (hF : ContDiff ℝ (⊤ : ℕ∞) F) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH)
    {Q : R.Disk → ℂ → ℂ} (hQ : ∀ Y, ∀ z ∈ S (h Y.val.1), F^[n] (Q Y z) = P Y.val.1 z)
    {Y : R.Disk} {J : Set ℝ} (hJ : IsOpen J) (hJ' : J ⊆ Ioo 0 1) {φ : ℝ → ℂ}
    (hφ : LiftOn h Q Y (fun y => lp D.qh (ℓ, y)) J φ) :
    (∀ y ∈ J, HasDerivAt φ (vel F n D.qh ℓ y / deriv (P Y.val.1) (φ y)) y) ∧
      ContinuousOn (fun y => vel F n D.qh ℓ y / deriv (P Y.val.1) (φ y)) J ∧
        ∀ y ∈ J,
          ENNReal.ofReal ‖deriv (P Y.val.1) (φ y)‖ *
              ENNReal.ofReal ‖vel F n D.qh ℓ y / deriv (P Y.val.1) (φ y)‖ =
            ENNReal.ofReal ‖vel F n D.qh ℓ y‖ :=
  by
  have hs : ContDiff ℝ (⊤ : ℕ∞) F^[n] := contDiff_iter hF n
  have hne : ∀ y ∈ J, deriv (P Y.val.1) (φ y) ≠ 0 := fun y hy => T.P_deriv _ (hφ.mem y hy)
  refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
  · refine
      hasDerivAt_lift (μ := fun y => F^[n] (lp D.qh (ℓ, y)))
        ((T.cov _).holo.analyticAt ((isOpen_S _).mem_nhds (hφ.mem y hy))) (hne y hy)
        (hφ.cont.continuousAt (hJ.mem_nhds hy)) ?_ ?_
    · exact
        ((hs.differentiable (by simp)).differentiableAt.hasFDerivAt (x :=
              lp D.qh (ℓ, y))).comp_hasDerivAt
          y (leaf_diff hℓ (hJ' hy))
    · filter_upwards [hJ.mem_nhds hy] with s hs
      rw [← hQ Y _ (hφ.mem s hs), hφ.eq s hs]
  · refine
      ContinuousOn.div ?_
        ((((T.cov Y.val.1).holo.deriv (isOpen_S _)).continuousOn).comp hφ.cont hφ.mem) hne
    have h1 : ContinuousOn (fun y : ℝ => deriv (D.qh ℓ.1) (ℓ.2 + y * I) * I) J :=
      ((((D.rh.hol ℓ.1).deriv (isOpen_Bx _)).continuousOn).comp (by fun_prop) fun y hy =>
            leaf_mem hℓ (hJ' hy)).mul
        continuousOn_const
    have h2 : ContinuousOn (fun y : ℝ => fderiv ℝ F^[n] (lp D.qh (ℓ, y))) J :=
      (hs.continuous_fderiv (by simp)).comp_continuousOn fun y hy =>
        (leaf_diff hℓ (hJ' hy)).continuousAt.continuousWithinAt
    exact h2.clm_apply h1
  · rw [← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, mul_div_cancel₀ _ (hne y hy)]

end Speed

namespace SegData
variable {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ} (Z : SegData R hn E t₀ η t)
variable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
include T H

/-! ## 20. The metric at an end -/

omit H in
/-- the part of the strip up to the height `r` lies over a compact subset of `U` -/
lemma compact_part (H₀ : ThinAt R U h P t₀) (i : ZMod p) {r : ℝ} (hr : r < h i) :
    ∃ C,
      IsCompact C ∧ C ⊆ U ∧ (∀ z ∈ S (h i), z.im ≤ r → P i z ∈ C) ∧ ∀ j, Vt K P t₀ j ⊆ C :=
  by
  have h1 : IsCompact (P i '' (Icc 0 1 ×ℂ Icc t₀ r)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      ((T.cov i).holo.continuousOn.mono fun z hz =>
        ⟨H₀.pos.trans_le hz.2.1, hz.2.2.trans_lt hr⟩)
  obtain ⟨s, hs⟩ := T.exists_thin
  have hVU : ∀ j, Vc K P t₀ j ⊆ U := fun j =>
    by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact T.KU j hz
    · exact (T.maps j ⟨hw.1, hw.2.trans_lt (by linarith [H₀.lt j, H₀.pos])⟩).1
  refine
    ⟨(⋃ j, Vc K P t₀ j) ∪ P i '' (Icc 0 1 ×ℂ Icc t₀ r),
      (isCompact_iUnion fun j => T.compact_Vc H₀ H₀.pos le_rfl j).union h1,
      union_subset (iUnion_subset hVU) ?_, fun z hz hzr => ?_, fun j =>
      (Strips.Vt_sub_Vc j).trans
        ((subset_iUnion (fun j => Vc K P t₀ j) j).trans subset_union_left)⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (T.maps i ⟨H₀.pos.trans_le hz.2.1, hz.2.2.trans_lt hr⟩).1
  · rcases lt_or_ge z.im t₀ with h2 | h2
    · exact .inl (mem_iUnion.2 ⟨i, Strips.Vt_sub_Vc i (.inr ⟨z, ⟨hz.1, h2⟩, rfl⟩)⟩)
    · refine
        .inr
          ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨⟨?_, ?_⟩, by simpa using h2, by simpa using hzr⟩,
            T.P_int i hz _⟩
      · simp; linarith [Int.floor_le z.re]
      · simp; linarith [Int.lt_floor_add_one z.re]

variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i < Z.N ℓ)
include hℓ hi

/--
A segment contains a piece that ends high, and far from the ends of all arcs to which it does not
project.
-/
lemma good_end :
    ∃ d' ∈ Ioc (Z.c ℓ i) (Z.d ℓ i),
      Icc (Z.c ℓ i) d' ⊆ Z.J ℓ i ∧
        h (Z.src ℓ i).val.1 - η ≤ (Z.lift ℓ i d').im ∧
          ∀ α,
            D.src α = (Z.src ℓ i).val.1 →
              Z.proj (Z.cls ℓ i) ≠ some α → ∀ m : ℤ, t₀ ≤ (E.M' α (Z.lift ℓ i d' - m)).im :=
  by
  have hcd := Z.c_lt_d ℓ hℓ i hi
  have hJ := (Z.J_sub ℓ hℓ i hi).1
  have hlift := Z.lift_on ℓ hℓ i hi
  rcases h1 : Z.tgt ℓ i with _ | Y
  · -- the lift escapes
    obtain ⟨h2, h3, h4⟩ := Z.tgt_none ℓ hℓ i hi h1
    have hη : 0 < η := by linarith [H.pos, H.le_η]
    obtain ⟨C, hC, hCU, hC1, hC2⟩ :=
      compact_part T H.thin (Z.src ℓ i).val.1 (r := h (Z.src ℓ i).val.1 - η) (by linarith)
    have hbI : Z.b ℓ ∈ Ioo (0 : ℝ) 1 :=
      ⟨(Z.trim ℓ hℓ).a_pos.trans (Z.trim ℓ hℓ).lt, (Z.trim ℓ hℓ).b_lt⟩
    have hγ : ContinuousAt (fun y => F^[n] (lp D.qh (ℓ, y))) (Z.b ℓ) :=
      (R.dbl.cont.iterate n).continuousAt.comp (leaf_diff (Z.L_sub hℓ) hbI).continuousAt
    have h5 : ∀ᶠ y in 𝓝[<] (Z.b ℓ), F^[n] (lp D.qh (ℓ, y)) ∉ C :=
      nhdsWithin_le_nhds
        (hγ.eventually_mem (hC.isClosed.isOpen_compl.mem_nhds fun h6 => h4 (hCU h6)))
    rw [h3] at hcd hJ ⊢
    obtain ⟨y, h6, hy⟩ :=
      (h5.and
          (show ∀ᶠ y in 𝓝[<] (Z.b ℓ), y ∈ Ioo (Z.c ℓ i) (Z.b ℓ) from
            Ioo_mem_nhdsLT hcd)).exists
    have hyJ : y ∈ Z.J ℓ i := hJ ⟨hy.1.le, hy.2⟩
    have hφ := hlift.mem y hyJ
    have h7 : P (Z.src ℓ i).val.1 (Z.lift ℓ i y) = F^[n] (lp D.qh (ℓ, y)) := by
      rw [← Z.g_Q _ _ hφ, hlift.eq y hyJ]
    rw [← h7] at h6
    refine
      ⟨y, ⟨hy.1, hy.2.le⟩, fun s hs => hJ ⟨hs.1, hs.2.trans_lt hy.2⟩,
        le_of_not_gt fun h8 => h6 (hC1 _ hφ h8.le), fun α hα _ m =>
        le_of_not_gt fun h8 => h6 ?_⟩
    have hw : Z.lift ℓ i y - m ∈ S (h (D.src α)) :=
      by rw [hα]; simpa [sub_eq_add_neg] using add_S hφ (-m)
    have h9 : P (Z.src ℓ i).val.1 (Z.lift ℓ i y) = P (D.tgt α) (E.M' α (Z.lift ℓ i y - m)) :=
      by
      rw [E.P_M' α hw, hα]
      have h10 := T.P_int (Z.src ℓ i).val.1 hφ (-m)
      rw [Int.cast_neg, ← sub_eq_add_neg] at h10
      exact h10.symm
    rw [h9]
    exact hC2 (D.tgt α) (.inr ⟨_, ⟨(E.M'_mem α hw).1, h8⟩, rfl⟩)
  · have h2 : (Z.tgt ℓ i).isSome := by rw [h1]; rfl
    have hdJ := Z.J_end ℓ hℓ i hi h2
    refine
      ⟨Z.d ℓ i, ⟨hcd, le_rfl⟩, fun s hs => ?_, (Z.lift_end ℓ hℓ i hi h2).le,
        fun α hα h3 m => ?_⟩
    · rcases hs.2.lt_or_eq with h3 | h3
      · exact hJ ⟨hs.1, h3⟩
      · rw [h3]; exact hdJ
    · have h4 := Z.end_Pre H hℓ hi h2
      have h5 : Z.lift ℓ i (Z.d ℓ i) - m ∉ CC E t α := fun h6 =>
        h3
          (by
            have h7 :
              Z.cls ℓ i =
                (Z.src ℓ i,
                  some
                    (orb (Z.k (Z.src ℓ i))
                      (Cmp h K P t (Z.src ℓ i).val.1 (Z.lift ℓ i (Z.d ℓ i))))) :=
              by rw [cls, h1]; rfl
            rw [h7]; exact Z.proj_eq T H hα h6)
      refine high_CC T H E ?_ h5
      rw [hα]; simpa [sub_eq_add_neg] using Pre_add T h4 (-m)

omit H in
/-- Comparison of the length of a segment with the length of its lift. -/
lemma len_le (hF : ContDiff ℝ (⊤ : ℕ∞) F) {d' : ℝ} (hd : d' ∈ Ioc (Z.c ℓ i) (Z.d ℓ i))
    (hJ : Icc (Z.c ℓ i) d' ⊆ Z.J ℓ i) {ρ σ τ : ℂ → ℝ≥0∞} {A : Set ℂ}
    (hρ :
      ∀ z ∈ A, τ z ≤ ρ (Z.Q (Z.src ℓ i) z) * ENNReal.ofReal ‖deriv (P (Z.src ℓ i).val.1) z‖)
    (hσ :
      ∀ z ∈ S (h (Z.src ℓ i).val.1),
        ∃ m : ℤ, z + Z.k (Z.src ℓ i) * m ∈ A ∧ σ z = τ (z + Z.k (Z.src ℓ i) * m)) :
    ∫⁻ y in Ioc (Z.c ℓ i) d',
        σ (Z.lift ℓ i y) *
          ENNReal.ofReal ‖vel F n D.qh ℓ y / deriv (P (Z.src ℓ i).val.1) (Z.lift ℓ i y)‖ ≤
      ∫⁻ y in Ioo (Z.c ℓ i) (Z.d ℓ i),
        ρ (lp D.qh (ℓ, y)) * ENNReal.ofReal ‖vel F n D.qh ℓ y‖ :=
  by
  have hlift := Z.lift_on ℓ hℓ i hi
  obtain ⟨-, -, h1⟩ :=
    lift_deriv T hF (Z.L_sub hℓ) Z.g_Q (Z.J_open ℓ i) (Z.J_sub ℓ hℓ i hi).2 hlift
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  refine
    le_trans (setLIntegral_mono' measurableSet_Ioc fun y hy => ?_)
      (lintegral_mono_set (Ioc_subset_Ioc_right hd.2))
  have hyJ := hJ ⟨hy.1.le, hy.2⟩
  have hφ := hlift.mem y hyJ
  obtain ⟨m, h2, h3⟩ := hσ _ hφ
  rw [← h1 y hyJ, ← mul_assoc, h3]
  refine mul_le_mul_left ((hρ _ h2).trans ?_) _
  have h4 := deriv_int T (Z.src ℓ i).val.1 hφ (Z.k (Z.src ℓ i) * m)
  push_cast at h4
  rw [Z.period _ m _ hφ, hlift.eq y hyJ, h4]

omit H hℓ hi in
/-- a metric on the strip, pushed to `U_N` by the annular cover -/
lemma push_Q (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hdet : ∀ w ∈ F^[n] ⁻¹' U, 0 ≤ (fderiv ℝ F^[n] w).det) (Y : R.Disk) {B : Set ℂ}
    (hB : MeasurableSet B) (hBS : B ⊆ S (h Y.val.1)) {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y, ρ y ^ 2 ∂(AN F^[n] (F^[n] ⁻¹' U)) ≤ ∫⁻ z in B, σ z ^ 2 ∧
          ∀ z ∈ B, σ z ≤ ρ (Z.Q Y z) * ENNReal.ofReal ‖deriv (P Y.val.1) z‖ :=
  push (isOpen_S (h Y.val.1)) (T.cov Y.val.1).holo (fun z hz => T.P_deriv _ hz) (Z.cont Y)
    (Z.g_Q Y) (fun w _ => (contDiff_iter hF n).differentiable (by simp) w) hdet hB hBS
    (T.hU.preimage (R.dbl.cont.iterate n)).measurableSet
    (fun z hz => by rw [mem_preimage, Z.g_Q Y z (hBS hz)]; exact (T.maps _ (hBS hz)).1) hσ

omit T H Z hℓ hi in
lemma vol_shift (r : ℝ) (σ : ℂ → ℝ≥0∞) (m : ℤ) :
    ∫⁻ z in S r, σ (z - m) ^ 2 = ∫⁻ z in S r, σ z ^ 2 :=
  by
  classical
  have h1 :=
    lintegral_sub_right_eq_self (μ := volume) ((S r).indicator fun z => σ z ^ 2) (m : ℂ)
  rw [← lintegral_indicator (isOpen_S _).measurableSet, ←
    lintegral_indicator (isOpen_S _).measurableSet, ← h1]
  refine lintegral_congr fun z => ?_
  have : z - m ∈ S r ↔ z ∈ S r := by simp [S]
  by_cases hz : z ∈ S r
  · rw [indicator_of_mem hz, indicator_of_mem (this.2 hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt this.1 hz)]

omit T in
/-- the lift of a segment with projection `α` ends near the end of `α`, after a translation
-/
lemma lift_CC {α : Fin D.m × Bool} {Y : R.Disk} {m : ℤ}
    (hcls : Z.cls ℓ i = (Y, some (orb (Z.k Y) ((fun z : ℂ => z + m) '' CC E t α)))) :
    Z.src ℓ i = Y ∧
      (Z.tgt ℓ i).isSome ∧ ∃ l : ℤ, Z.lift ℓ i (Z.d ℓ i) + Z.k Y * l - m ∈ CC E t α :=
  by
  have hY : Z.src ℓ i = Y := congrArg Prod.fst hcls
  subst hY
  have h4 :
    (Z.tgt ℓ i).map
        (fun _ =>
          orb (Z.k (Z.src ℓ i)) (Cmp h K P t (Z.src ℓ i).val.1 (Z.lift ℓ i (Z.d ℓ i)))) =
      some (orb (Z.k (Z.src ℓ i)) ((fun z : ℂ => z + m) '' CC E t α)) :=
    congrArg Prod.snd hcls
  have h5 : (Z.tgt ℓ i).isSome := by
    by_contra h6
    rw [Option.not_isSome_iff_eq_none.1 h6] at h4; exact absurd h4 (by simp)
  obtain ⟨Y', hY'⟩ := Option.isSome_iff_exists.1 h5
  rw [hY', Option.map_some] at h4
  have h6 := Z.end_Pre H hℓ hi h5
  have h7 :
    Z.lift ℓ i (Z.d ℓ i) ∈
      orb (Z.k (Z.src ℓ i)) (Cmp h K P t (Z.src ℓ i).val.1 (Z.lift ℓ i (Z.d ℓ i))) :=
    ⟨0, by simpa using mem_connectedComponentIn h6⟩
  rw [Option.some.inj h4] at h7
  obtain ⟨l, u, hu, h8⟩ := h7
  refine ⟨rfl, h5, l, ?_⟩
  have : Z.lift ℓ i (Z.d ℓ i) + Z.k (Z.src ℓ i) * l - m = u := by simp only at h8; rw [← h8]; ring
  rw [this]; exact hu

omit hℓ hi in
/-- **The metric at an end** ([Jas26a, Lemma 3.2 and its proof]). -/
theorem end_metric (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hdet : ∀ w ∈ F^[n] ⁻¹' U, 0 ≤ (fderiv ℝ F^[n] w).det) (Tu : Tuned E t₀ η) (Y : R.Disk)
    (A : Finset (Fin D.m × Bool)) (hA : ∀ α ∈ A, D.src α = Y.val.1) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y, ρ y ^ 2 ∂(AN F^[n] (F^[n] ⁻¹' U)) ≤
            ENNReal.ofReal
              (R.tow.deg n (R.comp Y) * (lw Y.val.1 - ∑ α ∈ A, D.XH α.1 + 2 * A.card + 2)) ∧
          ∀ ℓ ∈ Z.L,
            ∀ i < Z.N ℓ,
              Z.src ℓ i = Y →
                (∀ α ∈ A, Z.proj (Z.cls ℓ i) ≠ some α) →
                  1 ≤
                    ∫⁻ y in Ioo (Z.c ℓ i) (Z.d ℓ i),
                      ρ (lp D.qh (ℓ, y)) * ENNReal.ofReal ‖vel F n D.qh ℓ y‖ :=
  by
  obtain ⟨σ, hσ, hσp, ⟨b, hb⟩, h1⟩ := Tu.ends Y.val.1 A hA
  have hk := Z.k_pos Y
  have hkR : (0 : ℝ) < Z.k Y := by exact_mod_cast hk
  have hs : ContDiff ℝ (⊤ : ℕ∞) F^[n] := contDiff_iter hF n
  set B : Set ℂ := Ico b (b + Z.k Y) ×ℂ Ioo 0 (h Y.val.1)
  have hBS : B ⊆ S (h Y.val.1) := fun z hz => hz.2
  obtain ⟨ρ, hρ, h2, h3⟩ :=
    Z.push_Q T hF hdet Y (B := B)
      ((measurableSet_Ico.preimage measurable_re).inter
        (measurableSet_Ioo.preimage measurable_im))
      hBS hσ
  refine
    ⟨ρ, hρ,
      h2.trans
        ((hb (Z.k Y)).trans
          (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Z.k_le Y) ?_))),
      ?_⟩
  · have h7 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith [Canon.Quads.sum_le_lw hA]
  rintro ℓ hℓ i hi rfl h4
  obtain ⟨d', hd, hJ, h5, h6⟩ := Z.good_end T H hℓ hi
  have hlift := Z.lift_on ℓ hℓ i hi
  obtain ⟨e1, e2, -⟩ :=
    lift_deriv T hF (Z.L_sub hℓ) Z.g_Q (Z.J_open ℓ i) (Z.J_sub ℓ hℓ i hi).2 hlift
  refine
    (h1 (Z.c ℓ i) d' (Z.lift ℓ i) _ hd.1.le (fun y hy => e1 y (hJ hy)) (e2.mono hJ)
          (hlift.mem _ (hJ ⟨hd.1.le, le_rfl⟩))
          (by rw [Z.lift_start ℓ hℓ i hi]; linarith [H.pos, H.le_η]) h5 fun α hα m =>
          h6 α (hA α hα) (h4 α hα) m).trans
      ?_
  refine
    Z.len_le T hℓ hi hF hd hJ (A := B) h3 fun z hz =>
      ?_
        -- translation into the fundamental domain
  have h' : 0 < z.im ∧ z.im < h (Z.src ℓ i).val.1 := hz
  refine ⟨-⌊(z.re - b) / Z.k (Z.src ℓ i)⌋, ⟨⟨?_, ?_⟩, by simpa using h'⟩, ?_⟩
  · have := (le_div_iff₀ hkR).1 (Int.floor_le ((z.re - b) / Z.k (Z.src ℓ i)))
    simp; linarith
  · have := (div_lt_iff₀ hkR).1 (Int.lt_floor_add_one ((z.re - b) / Z.k (Z.src ℓ i)))
    simp; linarith
  · have := hσp (Z.k (Z.src ℓ i) * -⌊(z.re - b) / Z.k (Z.src ℓ i)⌋) z
    rw [← this]; push_cast; rfl

lemma test_len (hF : ContDiff ℝ (⊤ : ℕ∞) F) (h5 : (Z.tgt ℓ i).isSome) {α : Fin D.m × Bool}
    {σ ρ : ℂ → ℝ≥0∞} {m l : ℤ}
    (h1 :
      ∀ (c d : ℝ) (φ φ' : ℝ → ℂ),
        c ≤ d →
          (∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y) →
            ContinuousOn φ' (Icc c d) →
              (∀ y ∈ Icc c d, φ y ∈ S (h (Z.src ℓ i).val.1)) →
                (φ c).im ≤ η →
                  (E.M' α (φ d)).im ≤ η →
                    1 ≤ ∫⁻ y in Ioc c d, σ (φ y) * ENNReal.ofReal ‖φ' y‖)
    (hl : Z.lift ℓ i (Z.d ℓ i) + Z.k (Z.src ℓ i) * l - m ∈ CC E t α)
    (h3 :
      ∀ z ∈ S (h (Z.src ℓ i).val.1),
        σ (z - m) ≤ ρ (Z.Q (Z.src ℓ i) z) * ENNReal.ofReal ‖deriv (P (Z.src ℓ i).val.1) z‖) :
    1 ≤
      ∫⁻ y in Ioo (Z.c ℓ i) (Z.d ℓ i),
        ρ (lp D.qh (ℓ, y)) * ENNReal.ofReal ‖vel F n D.qh ℓ y‖ :=
  by
  have hlift := Z.lift_on ℓ hℓ i hi
  have hcd := Z.c_lt_d ℓ hℓ i hi
  have hJ : Icc (Z.c ℓ i) (Z.d ℓ i) ⊆ Z.J ℓ i := fun s hs =>
    by
    rcases hs.2.lt_or_eq with h3 | h3
    · exact (Z.J_sub ℓ hℓ i hi).1 ⟨hs.1, h3⟩
    · rw [h3]; exact Z.J_end ℓ hℓ i hi h5
  obtain ⟨e1, e2, -⟩ :=
    lift_deriv T hF (Z.L_sub hℓ) Z.g_Q (Z.J_open ℓ i) (Z.J_sub ℓ hℓ i hi).2 hlift
  obtain ⟨v, hv0⟩ : ∃ v : ℤ, v = Z.k (Z.src ℓ i) * l - m := ⟨_, rfl⟩
  have hv : ∀ z : ℂ, z + Z.k (Z.src ℓ i) * l - m = z + v := fun z => by
    rw [hv0]; push_cast
    ring
  rw [hv] at hl
  have h9 :=
    h1 (Z.c ℓ i) (Z.d ℓ i) (fun y => Z.lift ℓ i y + v) _ hcd.le
      (fun y hy => (e1 y (hJ hy)).add_const (v : ℂ)) (e2.mono hJ)
      (fun y hy => add_S (hlift.mem y (hJ hy)) _)
      (by have := Z.lift_start ℓ hℓ i hi; simp only [add_im, intCast_im, add_zero,
          this]; linarith [H.pos, H.le_η])
      (((mem_CC H E (CC_sub_Pre H E hl).1).1 hl).le.trans H.le_η)
  refine
    h9.trans
      (Z.len_le T hℓ hi hF ⟨hcd, le_rfl⟩ hJ (A := S (h (Z.src ℓ i).val.1)) (τ := fun z =>
        σ (z - m)) h3 (σ := fun z => σ (z + v)) fun z hz => ⟨l, ?_, by rw [hv]⟩)
  have := add_S hz (Z.k (Z.src ℓ i) * l); push_cast at this; exact this

omit hℓ hi in
/-- **The test metric of a class** ([Jas26a, 2.3(a), (b)] for the arcs of `Z_N`). -/
theorem test_metric (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hdet : ∀ w ∈ F^[n] ⁻¹' U, 0 ≤ (fderiv ℝ F^[n] w).det) (Tu : Tuned E t₀ η)
    {s : R.Disk × Option (Set ℂ)} {α : Fin D.m × Bool} (hs' : Z.proj s = some α) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y, ρ y ^ 2 ∂(AN F^[n] (F^[n] ⁻¹' U)) ≤ ENNReal.ofReal (D.XH α.1 + 3) ∧
          ∀ ℓ ∈ Z.L,
            ∀ i < Z.N ℓ,
              Z.cls ℓ i = s →
                1 ≤
                  ∫⁻ y in Ioo (Z.c ℓ i) (Z.d ℓ i),
                    ρ (lp D.qh (ℓ, y)) * ENNReal.ofReal ‖vel F n D.qh ℓ y‖ :=
  by
  obtain ⟨σ, hσ, hσ', h1⟩ := Tu.test α
  obtain ⟨hsrc, m, hm⟩ := Z.proj_spec hs'
  obtain ⟨Y, o⟩ := s
  simp only at hsrc hm
  subst hm
  rw [hsrc] at hσ' h1
  have hτ : Measurable fun z : ℂ => σ (z - m) := hσ.comp (measurable_id.sub_const _)
  obtain ⟨ρ, hρ, h2, h3⟩ :=
    Z.push_Q T hF hdet Y (isOpen_S (h Y.val.1)).measurableSet subset_rfl hτ
  refine ⟨ρ, hρ, h2.trans ((vol_shift _ σ m).le.trans hσ'), fun ℓ hℓ i hi hcls => ?_⟩
  obtain ⟨rfl, h5, l, hl⟩ := Z.lift_CC H hℓ hi hcls
  exact Z.test_len T H hℓ hi hF h5 h1 hl h3

end SegData
end MLC.Surf
