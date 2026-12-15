/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.AxisNormalization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-!
# Uniform data for a factorized saddle

Source: corrected forward Dulac argument, PROOF_ROUTE.md §2 item 4 and manuscript
§2.4, Lemma 2.3. This prepares the actual coefficient for axis normalization and
chooses fixed physical sections inside a common positive-decay square.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16

/-- The corrected orbit coefficient admits uniform rate bounds, normalized coordinates,
and fixed physical sections whose images lie inside a positive-decay square.

Source: PROOF_ROUTE.md §2 item 4, expanding manuscript §2.4, lines 265–267.
The continuous positive ratio has a positive compact lower bound and a finite upper
bound (including for empty P). The speed bound makes the denominator of the orbit
coefficient nonzero, so it is smooth; its value at the origin is mu/lam. Apply axis
normalization. Choose decay = nuMin/2 and eta = min(1,decay)/2, then use positive_decay.
The uniform Taylor bound gives F(r) ≤ 2r for both forward charts if M*r ≤ 1.
Choose one r below the original radius, the Taylor radius, delta/2 and 1/(M+1).
Strict monotonicity and F(0)=0 give F(r)>0. No nonempty or interior assumption on P
and no nonresonance condition are used. -/
theorem factorized_saddle_preparation {m : ℕ}
    (V P : Set (Fin m → ℝ)) (hV : IsOpen V) (hP : IsCompact P) (hPV : P ⊆ V)
    (radius c : ℝ) (hradius : 0 < radius) (hc : 0 < c)
    (mu lam : (Fin m → ℝ) → ℝ)
    (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (hrates : ∀ p ∈ V, 0 < mu p ∧ 0 < lam p)
    (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun q ↦ f q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hg : ContDiffOn ℝ ∞ (fun q ↦ g q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hzero : ∀ p ∈ V, f p 0 = 0 ∧ g p 0 = 0)
    (hspeed : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      c ≤ mu p - f p z ∧ c ≤ lam p + g p z) :
    let A := fun p z ↦ (mu p - f p z) / (lam p + g p z)
    ∃ nuMin nuMax : ℝ, 0 < nuMin ∧
      (∀ p ∈ P, nuMin ≤ mu p / lam p ∧ mu p / lam p ≤ nuMax) ∧
      ∃ N : AxisNormalization.Data A P
        (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)) nuMin,
        ∃ decay eta delta r : ℝ,
          0 < decay ∧ decay < nuMin ∧ 0 < eta ∧ eta < 1 ∧ eta < decay ∧
          0 < delta ∧ delta ≤ N.boundRadius ∧
          (∀ p ∈ P, ∀ z ∈ Icc 0 delta ×ˢ Icc 0 delta,
            decay ≤ mu p / lam p -
              AxisNormalization.normalizedError A N.uChart.inverse N.vChart.inverse p z) ∧
          0 < r ∧ r < radius ∧ r < N.inputRadius ∧
          (∀ p ∈ P, N.uChart.forward p r ∈ Ioo 0 delta ∧
            N.vChart.forward p r ∈ Ioo 0 delta) := by
  let A := fun p z ↦ (mu p - f p z) / (lam p + g p z)
  let Ω := V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)
  have hnu : ContDiffOn ℝ ∞ (fun p ↦ mu p / lam p) V :=
    hmu.div hlam (fun p hp ↦ (hrates p hp).2.ne')
  obtain ⟨nuMin, hmin, hlower⟩ := hP.exists_forall_le'
    (hnu.continuousOn.mono hPV) (fun p hp ↦ div_pos (hrates p (hPV hp)).1
      (hrates p (hPV hp)).2)
  obtain ⟨nuMax, hupper⟩ := (hP.image_of_continuousOn
    (hnu.continuousOn.mono hPV)).bddAbove
  have hA : ContDiffOn ℝ ∞ (fun q ↦ A q.1 q.2) Ω := by
    apply ((hmu.comp (s := Ω) contDiffOn_fst (fun _ hz ↦ hz.1)).sub hf).div
      ((hlam.comp (s := Ω) contDiffOn_fst (fun _ hz ↦ hz.1)).add hg)
    intro q hq
    exact (hc.trans_le (hspeed q.1 hq.1 q.2 hq.2).2).ne'
  have hA0 (p) (hp : p ∈ V) : A p (0, 0) = mu p / lam p := by
    dsimp [A]
    rw [show f p (0, 0) = 0 from (hzero p hp).1,
      show g p (0, 0) = 0 from (hzero p hp).2, sub_zero, add_zero]
  obtain ⟨N⟩ := AxisNormalization.axis_normalization P hP Ω
    (hV.prod (isOpen_Ioo.prod isOpen_Ioo)) A hA
    (fun p hp ↦ ⟨hPV hp, ⟨neg_neg_of_pos hradius, hradius⟩,
      ⟨neg_neg_of_pos hradius, hradius⟩⟩)
    nuMin hmin (fun p hp ↦ (hA0 p (hPV hp)).symm ▸ hlower p hp)
  have hdecay : 0 < nuMin / 2 := half_pos hmin
  have hdecay_lt : nuMin / 2 < nuMin := half_lt_self hmin
  let eta := min 1 (nuMin / 2) / 2
  have heta : 0 < eta := half_pos (lt_min zero_lt_one hdecay)
  have heta_min : eta < min 1 (nuMin / 2) := half_lt_self (lt_min zero_lt_one hdecay)
  obtain ⟨delta, hdelta, hdeltab, hdec⟩ := N.positive_decay _ hdecay hdecay_lt
  have hM : 0 < N.taylorConstant + 1 := by linarith [N.taylorConstant_nonneg]
  have hb : 0 < min radius (min N.taylorRadius
      (min (delta / 2) (1 / (N.taylorConstant + 1)))) :=
    lt_min hradius (lt_min N.taylorRadius_pos (lt_min (half_pos hdelta) (one_div_pos.mpr hM)))
  obtain ⟨r, hr, hrb⟩ := exists_between hb
  have hrr := hrb.trans_le (min_le_left _ _)
  have hrt := (hrb.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrd := ((hrb.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrM := ((hrb.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_right _ _)
  have hrin : r < N.inputRadius := hrt.trans N.taylorRadius_lt_input
  have hMr : N.taylorConstant * r < 1 := by
    have := (lt_div_iff₀ hM).mp hrM
    nlinarith
  have hchart (F : AxisNormalization.AxisChart N.parameters N.inputRadius N.outputRadius)
      (hchoice : F.forward = N.uChart.forward ∨ F.forward = N.vChart.forward)
      (p) (hp : p ∈ P) : F.forward p r ∈ Ioo 0 delta := by
    have hpN := N.parameters_contains hp
    have hpos : 0 < F.forward p r := by
      rw [← F.forward_zero p hpN]
      exact F.forward_strictMono p hpN
        ⟨neg_neg_of_pos N.inputRadius_pos, N.inputRadius_pos⟩
        ⟨(neg_neg_of_pos N.inputRadius_pos).trans hr, hrin⟩ hr
    have ht := (N.taylor F.forward (hchoice.elim Or.inl (fun h ↦ Or.inr (Or.inl h))) p hp r
      ⟨(neg_neg_of_pos N.taylorRadius_pos).le.trans hr.le, hrt.le⟩).1
    have ht' := (le_abs_self (F.forward p r - r)).trans ht
    have hsq := mul_lt_mul_of_pos_right hMr hr
    refine ⟨hpos, ?_⟩
    nlinarith
  refine ⟨nuMin, nuMax, hmin, ?_, N, nuMin / 2, eta, delta, r,
    hdecay, hdecay_lt, heta, heta_min.trans_le (min_le_left _ _),
    heta_min.trans_le (min_le_right _ _), hdelta, hdeltab, ?_, hr, hrr, hrin, ?_⟩
  · intro p hp
    exact ⟨hlower p hp, hupper (mem_image_of_mem _ hp)⟩
  · intro p hp z hz
    simpa only [hA0 p (hPV hp)] using hdec p hp z hz
  · intro p hp
    exact ⟨hchart N.uChart (Or.inl rfl) p hp, hchart N.vChart (Or.inr rfl) p hp⟩

end Hilbert16
