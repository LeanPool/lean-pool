/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdE
public import LeanPool.MandelbrotLocalConnectivity.BuA

/-! # The comparison map (package B12), VI: the outer region

`outEx : PBw.OutEx`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.PBw

variable {B B' X X' : Set ℂ} {p p' : ℂ → ℂ} {r : ℝ}

/-! ## 1. Lifts of paths -/

/-- `c` is a lift of `γ` on `J` -/
def Lp (J : Set ℝ) (B : Set ℂ) (p : ℂ → ℂ) (γ c : ℝ → ℂ) : Prop :=
  ContinuousOn c J ∧ ∀ t ∈ J, c t ∈ B ∧ p (c t) = γ t

lemma Lp.map {J : Set ℝ} {γ c : ℝ → ℂ} {F T : ℂ → ℂ} (h : Lp J B p γ c)
    (hT : Lft B B' p p' F T) : Lp J B' p' (F ∘ γ) (T ∘ c) :=
  ⟨hT.cont.comp h.1 fun t ht => (h.2 t ht).1, fun t ht =>
    ⟨hT.maps (h.2 t ht).1, by
      rw [Function.comp_apply, hT.eq _ (h.2 t ht).1, (h.2 t ht).2, Function.comp_apply]⟩⟩

lemma Lp.cat {γ δ f g : ℝ → ℂ} (h : Lp (Icc 0 1) B p γ f) (h' : Lp (Ico 0 1) B p δ g)
    (e : f 1 = g 0) : Lp (Ico 0 1) B p (cat γ δ) (cat f g) :=
  by
  constructor
  · have hs : Ico (0 : ℝ) 1 = (Ico 0 1 ∩ Iic (1 / 2)) ∪ (Ico 0 1 ∩ Ici (1 / 2)) := by
      rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
    have c1 : ContinuousOn (PBw.cat f g) (Ico 0 1 ∩ Iic (1 / 2)) :=
      (h.1.comp (f := fun t : ℝ => 2 * t) (by fun_prop) fun t ht =>
            ⟨by linarith [ht.1.1], by linarith [mem_Iic.1 ht.2]⟩).congr
        fun t ht => ite_eq_left (mem_Iic.1 ht.2)
    have c2 : ContinuousOn (PBw.cat f g) (Ico 0 1 ∩ Ici (1 / 2)) :=
      (h'.1.comp (f := fun t : ℝ => 2 * t - 1) (by fun_prop) fun t ht =>
            ⟨by linarith [mem_Ici.1 ht.2], by linarith [ht.1.2]⟩).congr
        fun t ht => by
        rcases eq_or_lt_of_le (mem_Ici.1 ht.2) with h1 | h1
        · rw [← h1]; simp [PBw.cat, e]
        · exact ite_eq_right (not_le.2 h1)
    intro t ht
    have d1 : ContinuousWithinAt (PBw.cat f g) (Ico 0 1 ∩ Iic (1 / 2)) t :=
      by
      by_cases h1 : t ≤ 1 / 2
      · exact c1 t ⟨ht, h1⟩
      · refine continuousWithinAt_of_notMem_closure fun h2 => h1 ?_
        exact (closure_minimal inter_subset_right isClosed_Iic h2 : t ∈ Iic (1 / 2))
    have d2 : ContinuousWithinAt (PBw.cat f g) (Ico 0 1 ∩ Ici (1 / 2)) t :=
      by
      by_cases h1 : 1 / 2 ≤ t
      · exact c2 t ⟨ht, h1⟩
      · refine continuousWithinAt_of_notMem_closure fun h2 => h1 ?_
        exact (closure_minimal inter_subset_right isClosed_Ici h2 : t ∈ Ici (1 / 2))
    rw [hs]; exact d1.union d2
  · intro t ht
    by_cases h1 : t ≤ 1 / 2
    · simp only [PBw.cat, h1, ite_true]; exact h.2 _ ⟨by linarith [ht.1], by linarith⟩
    · simp only [PBw.cat, h1, ite_false];
      exact h'.2 _ ⟨by linarith [not_le.1 h1], by linarith [ht.2]⟩

/-- the lift of the radius -/
def rl (E : ℂ → ℂ) (t : ℝ) : ℂ := E ((Real.log (1 - t) : ℝ) : ℂ)

lemma exp_rl {t : ℝ} (ht : t < 1) : exp ((Real.log (1 - t) : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) :=
  by rw [← ofReal_exp, Real.exp_log (by linarith)]
lemma rl_zero (E : ℂ → ℂ) : rl E 0 = E 0 := by simp [rl]
lemma rl_mem (hr : 1 < r) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ((Real.log (1 - t) : ℝ) : ℂ) ∈ Lh r :=
  by
  change ‖exp _‖ < r
  rw [exp_rl ht.2, norm_real, Real.norm_of_nonneg (by linarith [ht.2])]; linarith [ht.1]

lemma lp_rad {χ : ℂ ≃ₜ ℂ} {E : ℂ → ℂ} (hr : 1 < r) (hE : Lf B p r χ.symm E) :
    Lp (Ico 0 1) B p (rad χ) (rl E) :=
  by
  refine
    ⟨hE.cont.comp
        (continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp (by fun_prop) fun t ht => ?_))
        fun t ht => rl_mem hr ht,
      fun t ht => ⟨hE.maps _ (rl_mem hr ht), ?_⟩⟩
  · have := ht.2
    simp only [mem_compl_iff, mem_singleton_iff]; linarith
  · rw [rl, hE.eq _ (rl_mem hr ht), exp_rl ht.2, rad]

lemma Cv.lp (h : Cv B X p) (hX : IsOpen X) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) X) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {b : ℂ} (hb : b ∈ B)
    (he : p b = γ t₀) : ∃ c, Lp (Icc 0 1) B p γ c ∧ c t₀ = b :=
  by
  obtain ⟨c, h1, h2, h3⟩ := h.lift_path hX hγ hm ht₀ hb he
  exact ⟨c, ⟨h1, h2⟩, h3⟩

/-- lifts with the same ends give a homotopy (the total space is convex) -/
lemma lnd_of (h : Cv B X p) {γ γ' c c' : ℝ → ℂ} (hc : Lp (Icc 0 1) B p γ c)
    (hc' : Lp (Icc 0 1) B p γ' c') (h0 : c 0 = c' 0) (h1 : c 1 = c' 1) :
    ∃ k : ℝ × ℝ → ℂ,
      ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, k (0, t) = γ t ∧ k (1, t) = γ' t) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, k (s, 0) = γ 0 ∧ k (s, 1) = γ 1) ∧
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k (s, t) ∈ X :=
  by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (1 - s) • c t + s • c' t ∈ B :=
    fun s hs t ht => h.cx (hc.2 t ht).1 (hc'.2 t ht).1 (by linarith [hs.2]) hs.1 (by ring)
  have q1 : ContinuousOn (fun q : ℝ × ℝ => c q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.1.comp continuousOn_snd fun q hq => hq.2
  have q2 : ContinuousOn (fun q : ℝ × ℝ => c' q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc'.1.comp continuousOn_snd fun q hq => hq.2
  refine
    ⟨fun q => p ((1 - q.1) • c q.2 + q.1 • c' q.2),
      h.diff.continuousOn.comp
        (((continuousOn_const.sub continuousOn_fst).smul q1).add (continuousOn_fst.smul q2))
        fun q hq => m _ hq.1 _ hq.2,
      fun t ht => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩, fun s hs t ht => h.maps (m s hs t ht)⟩
  · simp [(hc.2 t ht).2]
  · simp [(hc'.2 t ht).2]
  · simp only; rw [← h0, ← add_smul, sub_add_cancel, one_smul, (hc.2 0 i0).2]
  · simp only; rw [← h1, ← add_smul, sub_add_cancel, one_smul, (hc.2 1 i1).2]

/-- the lift of a map of the plane that takes the first domain to the second -/
lemma exists_lft (h : Cv B X p) (h' : Cv B' X' p') (hX' : IsOpen X') {F : ℂ → ℂ}
    (hF : ContinuousOn F X) (hm : MapsTo F X X') {b b' : ℂ} (hb : b ∈ B) (hb' : b' ∈ B')
    (he : p' b' = F (p b)) : ∃ T, Lft B B' p p' F T ∧ T b = b' :=
  by
  obtain ⟨T, h1, h2, h3, h4⟩ :=
    h'.lift_on hX' h.cx (g := fun z => F (p z)) (hF.comp h.diff.continuousOn h.maps)
      (fun z hz => hm (h.maps hz)) hb hb' he
  exact ⟨T, ⟨h1, h2, h3⟩, h4⟩

/-! ## 2. The hypotheses of `normal` at a finite puncture -/

/-- the homotopy class of a path into the puncture decides that the lifted disks are matched
-/
theorem mt_fin {χ χ' : ℂ ≃ₜ ℂ} {F T E E' : ℂ → ℂ} {a' : ℂ} (h' : Cv B' X' p')
    (hX' : IsOpen X') (hr : 1 < r) (P' : Ed X' r (Dn χ' r) χ' χ'.symm)
    (hXa : ∀ z ∈ X', χ' z ≠ 0) (h0' : χ' a' = 0) (hE : Lf B p r χ.symm E)
    (hE' : Lf B' p' r χ'.symm E') (hT : Lft B B' p p' F T) (hL : Lc r χ.symm χ'.symm F)
    {γ γ' c c' : ℝ → ℂ} (hc : Lp (Ico 0 1) B p γ c) (hc' : Lp (Ico 0 1) B' p' γ' c')
    (h0 : T (c 0) = c' 0) (hl : Lnd X' (F ∘ γ) γ') (h1 : F (γ 1) = a') {m : ℝ} (hm : 1 ≤ m)
    (e1 :
      ∀ t ∈ Ico (0 : ℝ) 1,
        1 - m⁻¹ < t → c t = rl E (1 - m * (1 - t)) ∧ c' t = rl E' (1 - m * (1 - t))) :
    Mt r χ.symm χ'.symm E E' F T :=
  by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have r0 : 0 < r := by linarith
  have m0 : 0 < m := by linarith
  obtain ⟨k, k1, k2, k3, k4⟩ := hl
  have hT' := hc.map hT
  obtain ⟨t₀, ht₀, key⟩ :=
    hom_end h' hX' P' hE' (W := {z | ‖χ' z‖ < r})
      (isOpen_lt χ'.continuous.norm continuous_const) (fun z hz => ⟨hXa z hz.2, hz.1⟩) k1
      (fun s hs => by rw [(k3 s hs).1, (k3 0 i0).1])
      (fun s hs => by
        rw [(k3 s hs).2, Function.comp_apply, h1, mem_ofPred_eq, h0', norm_zero]; exact r0)
      k4 hT'.1 hc'.1
      (fun t ht =>
        ⟨(hT'.2 t ht).1, by rw [(hT'.2 t ht).2, (k2 t (Ico_subset_Icc_self ht)).1]⟩)
      (fun t ht =>
        ⟨(hc'.2 t ht).1, by rw [(hc'.2 t ht).2, (k2 t (Ico_subset_Icc_self ht)).2]⟩)
      h0
  refine Mt.of h' P' hE hE' hT hL fun δ hδ => ?_
  obtain ⟨t, t1, t2⟩ :=
    exists_between
      (show max (max t₀ (1 - m⁻¹)) (max 0 (1 - δ / m)) < 1 from
        max_lt (max_lt ht₀ (by linarith [inv_pos.2 m0]))
          (max_lt one_pos (by linarith [div_pos hδ m0])))
  simp only [max_lt_iff] at t1
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := t1
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨a3.le, t2⟩
  obtain ⟨b1, b2⟩ := e1 t ht a2
  have b3 : m * (1 - t) < 1 :=
    by
    have : 1 - t < m⁻¹ := by linarith
    calc
      _ < m * m⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ m0.ne'
  have b4 : 0 < m * (1 - t) := mul_pos m0 (by linarith)
  have b5 : 1 - m * (1 - t) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨((Real.log (1 - (1 - m * (1 - t))) : ℝ) : ℂ), ?_, ?_⟩
  rotate_left
  · have := key t ht a1 ⟨_, rl_mem hr b5, b2⟩
    rw [Function.comp_apply, b1] at this
    exact this
  · change ‖exp _‖ < δ
    rw [exp_rl b5.2, norm_real, Real.norm_of_nonneg (by linarith)]
    have : 1 - t < δ / m := by linarith
    calc
      _ = m * (1 - t) := by ring
      _ < m * (δ / m) := by gcongr
      _ = δ := by field_simp

/-- if the lift takes `E ζ` to `E' ζ`, the map is `w ↦ w` in the disk -/
lemma disk_id {χ χ' H : ℂ ≃ₜ ℂ} {T E E' : ℂ → ℂ} (hr : 1 < r) (hE : Lf B p r χ.symm E)
    (hE' : Lf B' p' r χ'.symm E') (hT : Lft B B' p p' H T)
    (h : ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T (E ζ) = E' ζ) : ∀ z, ‖χ z‖ ≤ 1 → χ' (H z) = χ z :=
  by
  have h1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → χ' (H (χ.symm w)) = w := fun w h0 hw =>
    by
    have h2 : ‖exp (log w)‖ ≤ 1 := by rw [exp_log h0]; exact hw
    have h3 : log w ∈ Lh r := lt_of_le_of_lt h2 hr
    have h4 := hT.eq _ (hE.maps _ h3)
    rw [h _ h2, hE'.eq _ h3, hE.eq _ h3, exp_log h0] at h4
    rw [← h4, Homeomorph.apply_symm_apply]
  intro z hz
  by_cases h0 : χ z = 0
  · have c1 : Tendsto (fun w => χ' (H (χ.symm w))) (𝓝[≠] 0) (𝓝 (χ' (H (χ.symm 0)))) :=
      ((χ'.continuous.comp (H.continuous.comp χ.symm.continuous)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have c2 : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have c3 : (fun w => χ' (H (χ.symm w))) =ᶠ[𝓝[≠] 0] fun w => w := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with w a1 a2 using
        h1 w a1 (mem_closedBall_zero_iff.1 a2)
    have c4 := tendsto_nhds_unique (c1.congr' c3) c2
    rw [← h0, Homeomorph.symm_apply_apply] at c4
    rw [c4]
  · have := h1 _ h0 hz
    rwa [Homeomorph.symm_apply_apply] at this

/-! ## 3. The outer region -/

end MLC.Rd
