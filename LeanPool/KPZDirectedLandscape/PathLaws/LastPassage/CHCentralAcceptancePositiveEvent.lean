/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripRisingProbability
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripSmallGapsTheta
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHPhysicalCentralHeadroom

/-! # CH central acceptance positive event -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- Corwin–Hammond Lemma 5.16, (48), uniformly over the fixed duration bound.
The fixed-clearance choice is the author ruling of 2026-12-15 in the directed
landscape campaign: use the rise estimate at `K + 1`, and the two-cut gap
estimate and central bridge bound at `K`. -/
theorem ch_central_acceptance_positive_event (n : ℕ) (K : ℝ≥0) (M U : ℝ)
    (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)) (hTU : (T : ℝ) ≤ U)
      (f : ℝ → ℝ) (hf : Measurable (fun t : Icc (0 : ℝ) (T : ℝ) => f t))
      (hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) g ∧
        (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ g t) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) v →
          (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ v t) →
          ∀ t ∈ Icc (0 : ℝ) (T : ℝ), g t ≤ v t) ∧
        LipschitzWith K (fun t : Icc (0 : ℝ) (T : ℝ) => g t))
      (x y : Fin (n+1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
      (hfx : f 0 < x 0) (hfy : f T < y 0)
      (hXYM : -M ≤ min (x 0) (y 0) ∧ min (x 0) (y 0) <
        max (x (Fin.last n)) (y (Fin.last n)) ∧
        max (x (Fin.last n)) (y (Fin.last n)) ≤ M)
      (ε : ℝ) (hε : 0 < ε) (hε₀ : ε < ε₀),
      let hpos : (0 : ℝ) < T := by linarith
      let t₁ : Icc (0 : ℝ) (T : ℝ) := ⟨1, by linarith, by linarith⟩
      let t₂ : Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ)-1, by linarith, by linarith⟩
      let hcuts : (1 : ℝ) < (T : ℝ)-1 := by linarith
      let μ := Measure.pi fun i => (brownianBridgeLaw hpos (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      let A := {P : Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
        (∀ t, (t.val ≤ 1 ∨ (T : ℝ)-1 ≤ t.val) → StrictMono (fun i => P i t)) ∧
        ∀ t : Icc (0 : ℝ) (T : ℝ), (t.val ≤ 1 ∨ (T : ℝ)-1 ≤ t.val) → f t < P 0 t}
      ENNReal.ofReal ε < (cond μ A) {P |
        ENNReal.ofReal ε < (Measure.pi fun i =>
          (brownianBridgeLaw hcuts (P i t₁) (P i t₂) standardWienerPathLaw :
            Measure C(Icc (1 : ℝ) ((T : ℝ)-1), ℝ)))
          {Q | (∀ t, StrictMono (fun i => Q i t)) ∧
            ∀ t : Icc (1 : ℝ) ((T : ℝ)-1), f t < Q 0 t}} := by
  classical
  -- First choose a uniform positive rise mass, with one extra unit of height.
  obtain ⟨p, hp, hrise⟩ := ch_strip_rising_probability U (K + 1) n (by positivity)
  let q : ℝ≥0∞ := min p (1 / 2)
  have hq : 0 < q := lt_min hp (by norm_num)
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  let r : ℝ := q.toReal
  have hr : 0 < r := ENNReal.toReal_pos hq.ne' hqtop
  -- The same fixed gap is valid at both cuts, with loss less than r/4 each.
  obtain ⟨δ, hδ, hgap⟩ := ch_strip_two_cut_small_gaps n K M U (r / 4) hM.le hU (by positivity)
  obtain ⟨c, hc, hcentral⟩ := ch_physical_central_bridge_headroom n K U δ 1 hU hδ (by norm_num)
  refine ⟨min (r / 2) c, lt_min (by positivity) hc, ?_⟩
  intro T hT hTU f hf hCM x y hx hy hfx hfy hXYM ε hε hε₀ hpos t₁ t₂ hcuts μ A
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  have hCM' : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 (T : ℝ)) g ∧
      (∀ t ∈ Icc 0 (T : ℝ), f t ≤ g t) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc 0 (T : ℝ)) v →
        (∀ t ∈ Icc 0 (T : ℝ), f t ≤ v t) → ∀ t ∈ Icc 0 (T : ℝ), g t ≤ v t) ∧
      LipschitzWith (K + 1) (fun t : Icc (0 : ℝ) (T : ℝ) => g t) :=
    ⟨g, hg, hfg, hleast, hLip.weaken (by simp)⟩
  let H := {P : Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    f 0 + (K : ℝ) + 1 < P 0 t₁ ∧ f T + (K : ℝ) + 1 < P 0 t₂}
  have hH : q < (cond μ A) H := by
    have hh := hrise T hT hTU M hM f hf hCM' x y hx hy hfx hfy hXYM
    exact (min_le_left p (1 / 2)).trans_lt (by simpa [μ, A, H, t₁, t₂, add_assoc] using hh)
  have hA : μ A ≠ 0 := by
    intro hz
    rw [cond_eq_zero_of_meas_eq_zero hz] at hH
    simp at hH
  let ν := cond μ A
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hA
  have hxM (i : Fin (n+1)) : |x i| ≤ M := by
    have h₁ := hx.monotone (Fin.zero_le i)
    have h₂ := hx.monotone (Fin.le_last i)
    rw [abs_le]
    constructor <;> linarith [hXYM.1, hXYM.2.2, min_le_left (x 0) (y 0),
      le_max_left (x (Fin.last n)) (y (Fin.last n))]
  have hyM (i : Fin (n+1)) : |y i| ≤ M := by
    have h₁ := hy.monotone (Fin.zero_le i)
    have h₂ := hy.monotone (Fin.le_last i)
    rw [abs_le]
    constructor <;> linarith [hXYM.1, hXYM.2.2, min_le_right (x 0) (y 0),
      le_max_right (x (Fin.last n)) (y (Fin.last n))]
  let G (t : Icc (0 : ℝ) (T : ℝ)) := {P : Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ j : Fin n, δ < P j.castSucc.rev t - P j.succ.rev t}
  have hG (t : Icc (0 : ℝ) (T : ℝ)) : MeasurableSet (G t) := by
    have heq : G t = ⋂ j : Fin n, {P : Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
        δ < P j.castSucc.rev t - P j.succ.rev t} := by ext P; simp [G]
    rw [heq]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      (((ContinuousMap.measurable_eval t).comp (measurable_pi_apply j.castSucc.rev)).sub
       ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply j.succ.rev)))
  have hmass : r ≤ ν.real H := by
    apply ENNReal.toReal_mono (measure_ne_top ν H)
    exact hH.le
  have hgap' (t : Icc (0 : ℝ) (T : ℝ)) (ht : t.val = 1 ∨ t.val = (T : ℝ)-1) :
      1 - r / 4 < ν.real (G t) := by
    have hh := hgap T hT hTU f ⟨g, hg, hfg, hleast, hLip⟩ x y hx hy hxM hyM hfx hfy t ht
    have hh' := ENNReal.toReal_lt_toReal (by simp : ENNReal.ofReal (1-r/4) ≠ ⊤)
      (measure_ne_top ν (G t)) |>.2 (by simpa [ν, μ, A, G, CHResidual.stripTimes] using hh)
    have hnon : 0 ≤ 1 - r/4 := by
      have hqle : q ≤ 1/2 := min_le_right _ _
      have := ENNReal.toReal_mono (by simp : (1/2 : ℝ≥0∞) ≠ ⊤) hqle
      norm_num at this
      linarith
    simpa [Measure.real, ENNReal.toReal_ofReal hnon] using hh'
  have hbad (t : Icc (0 : ℝ) (T : ℝ)) (ht : t.val = 1 ∨ t.val = (T : ℝ)-1) :
      ν.real (G t)ᶜ < r/4 := by
    have htotal := measureReal_add_measureReal_compl (μ := ν) (hG t)
    have huniv : ν.real univ = 1 := by simp [Measure.real]
    rw [huniv] at htotal
    linarith [hgap' t ht]
  let E := (H ∩ G t₁) ∩ G t₂
  have hE : r/2 < ν.real E := by
    have hpartition := measureReal_inter_add_sdiff (μ := ν) (s := H) ((hG t₁).inter (hG t₂))
    have hloss : ν.real (H \ (G t₁ ∩ G t₂)) ≤ ν.real ((G t₁ ∩ G t₂)ᶜ) :=
      measureReal_mono (fun _ h => h.2)
    have hunion := measureReal_union_le (μ := ν) (G t₁)ᶜ (G t₂)ᶜ
    rw [compl_inter] at hloss
    have hL := hbad t₁ (Or.inl rfl)
    have hR := hbad t₂ (Or.inr rfl)
    dsimp [E]
    rw [inter_assoc]
    linarith
  -- Reverse the top-down gap indices to obtain the adjacent bottom-up gaps.
  have hsubset : E ⊆ {P | ENNReal.ofReal ε < (Measure.pi fun i =>
      (brownianBridgeLaw hcuts (P i t₁) (P i t₂) standardWienerPathLaw :
        Measure C(Icc (1 : ℝ) ((T : ℝ)-1), ℝ)))
      {Q | (∀ t, StrictMono (fun i => Q i t)) ∧
        ∀ t : Icc (1 : ℝ) ((T : ℝ)-1), f t < Q 0 t}} := by
    intro P hP
    have hleft (i : Fin n) : δ ≤ P i.succ t₁ - P i.castSucc t₁ := by
      have hh := hP.1.2 i.rev
      simpa only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] using hh.le
    have hright (i : Fin n) : δ ≤ P i.succ t₂ - P i.castSucc t₂ := by
      have hh := hP.2 i.rev
      simpa only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] using hh.le
    have hb := hcentral T hT hTU f g hg hfg hleast hLip (fun i => P i t₁)
      (fun i => P i t₂) hleft hright (by linarith [hP.1.1.1]) (by linarith [hP.1.1.2])
    have hεc : ε < c := hε₀.trans_le (min_le_right _ _)
    have hh : ENNReal.ofReal ε < ENNReal.ofReal c := (ENNReal.ofReal_lt_ofReal_iff hc).2 hεc
    exact hh.trans_le (by simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hb)
  have he : ε < ν.real E := (hε₀.trans_le (min_le_left _ _)).trans hE
  have := (ENNReal.ofReal_lt_ofReal_iff (lt_trans hε he)).2 he
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν E)] at this
  exact this.trans_le (measure_mono hsubset)

end PathLaws.DL
