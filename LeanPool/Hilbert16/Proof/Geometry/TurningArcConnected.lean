/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16 - power - lower - bound - lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TurningArcSections
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Order.Monotone.Union
public import LeanPool.Hilbert16.Proof.Geometry.RSignBands

/-! Connectedness and boundary inclusion of the explicit extreme - band B arcs.
Source: §2.1, lines 179–193; §2.3, lines 217–222.
DAG node: `G04B_TurningArcConnected`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

private theorem boundary_of_positive_height_factor (s : ℕ)
    (heps : 0 < epsilon s)
    (hm : StrictMonoOn (H s) (Ici bottomLevel))
    (p : ℝ × ℝ) (hy : bottomLevel < p.2) (hb : B s p = 0)
    (hr : 0 < (R s).eval p.2) : p ∈ boundary s \ vertices s := by
  have hc0 : (0 : ℝ) < bottomLevel := by norm_num [bottomLevel]
  have ha : A s p < 0 := by
    have hmul := mul_pos heps hr
    dsimp [A, B, H] at hb ⊢
    linarith
  have hC : C p < 0 := sub_neg.mpr hy
  have hseg : (fun y : ℝ ↦ (p.1, y)) '' Ioo bottomLevel p.2 ⊆ domain s := by
    rintro _ ⟨y, hy', rfl⟩
    have hH := hm hy'.1.le hy.le hy'.2
    refine ⟨?_, ?_, sub_neg.mpr hy'.1⟩
    · dsimp [A] at ha ⊢
      nlinarith [hc0, hy'.1, hy'.2]
    · change q s p.1 + H s y - 1 < 0
      change q s p.1 + H s p.2 - 1 = 0 at hb
      linarith
  have hpcl : p ∈ closure (domain s) := by
    apply closure_mono hseg
    apply image_closure_subset_closure_image
      (show Continuous (fun y : ℝ ↦ (p.1, y)) from continuous_const.prodMk continuous_id)
    refine ⟨p.2, ?_, Prod.eta p⟩
    rw [closure_Ioo hy.ne]
    exact ⟨hy.le, le_rfl⟩
  have hpbd : p ∈ boundary s := by
    change p ∈ closure (domain s) \ interior (domain s)
    exact ⟨hpcl, fun hi ↦ (ne_of_lt (interior_subset hi).2.1) hb⟩
  refine ⟨hpbd, ?_⟩
  rintro ⟨_, hab | hac | hbc⟩
  · exact (ne_of_lt ha) hab.1
  · exact (ne_of_lt ha) hac.1
  · exact (ne_of_lt hC) hbc.2

private theorem height_factor_positive_above (s : ℕ) (hs : 2 ≤ s)
    (hlevmono : StrictMono (level s)) (y : ℝ)
    (hy : level s ⟨2 * s - 1, by omega⟩ < y) : 0 < (R s).eval y := by
  simp only [R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  apply Finset.prod_pos
  intro j _
  have hj := hlevmono.monotone (show j ≤ ⟨2 * s - 1, by omega⟩ by
    change j.val ≤ 2 * s - 1; omega)
  exact sub_pos.mpr (hj.trans_lt hy)

private theorem height_factor_positive_below (s : ℕ) (hs : 2 ≤ s)
    (hlevmono : StrictMono (level s)) (y : ℝ)
    (hy : y < level s ⟨0, by omega⟩) : 0 < (R s).eval y := by
  rw [R_eval_pairs]
  apply Finset.prod_pos
  intro j _
  have h0 := hlevmono.monotone (show (⟨0, by omega⟩ : Fin (2 * s)) ≤
    ⟨2 * j.val, by omega⟩ from by change 0 ≤ _; omega)
  have h1 := hlevmono.monotone (show (⟨0, by omega⟩ : Fin (2 * s)) ≤
    ⟨2 * j.val + 1, by omega⟩ from by change 0 ≤ _; omega)
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans_le h0))
    (sub_neg.mpr (hy.trans_le h1))

private theorem inverse_graph_eq_of_B_zero (s : ℕ)
    (hm : StrictMonoOn (H s) (Ici bottomLevel)) (hH1 : 1 ≤ H s 1)
    (inv : ℝ → ℝ) (hinvbound : ∀ u, inv u ∈ Icc bottomLevel 1)
    (hinveq : ∀ u ∈ Icc (H s bottomLevel) (H s 1), H s (inv u) = u)
    (p : ℝ × ℝ) (hy : bottomLevel < p.2) (hb : B s p = 0) :
    (p.1, inv (1 - q s p.1)) = p := by
  have hu : 1 - q s p.1 ∈ Icc (H s bottomLevel) (H s 1) := by
    have ht := hm self_mem_Ici hy.le hy
    have hq : 0 ≤ q s p.1 := sq_nonneg _
    change q s p.1 + H s p.2 - 1 = 0 at hb
    constructor <;> linarith
  apply Prod.ext
  · rfl
  apply hm.injOn (hinvbound _).1 hy.le
  rw [hinveq _ hu]
  change q s p.1 + H s p.2 - 1 = 0 at hb
  linarith

/-- Each explicit extreme - band arc is preconnected and lies on the boundary away
from the vertices. This assertion does not assume or assert maximality.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
lines 179–193, and §2.3, lines 217–222.

Proof: Let c₀ be bottomLevel, c₁ the first switching row and c₂ₛ the last.
HeightControl gives a continuous increasing inverse k of H on [H(c₀),H(1)].
Extend k continuously to the real line by clamping its argument to that interval.
For a B zero above c₀, q≥0 and H(1)>1 imply y<1, and hence
(x,y)=(x,k(1 - q(x))). Conversely this graph is a B zero whenever
H(c₀)<1 - q(x)≤1. Thus every arc is a continuous graph on its projection.

In a top window (t_(2i + 2),t_(2i)), q decreases to zero at its odd middle
point and then increases to 1/4. Its strict sublevel q<1 - c₂ₛ² is the open
interval between its unique two crossings; this level belongs to (0,1/4).
Monotonicity of H identifies that graph exactly with topTurningArc.
In a valley window (t_(2i + 3),t_(2i + 1)), q increases from zero to 1/4
and then decreases to zero. Its strict superlevel q>1 - c₁² is again one
open interval. Since H(c₀)<1/4 and q≤1/4 there, the graph stays above c₀.
It is exactly valleyTurningArc. On the right exterior branch q is strictly
increasing from zero at t₁ to infinity, including across x=1. The inequalities
1 - c₁²<q<1 - H(c₀) describe the interval between the c₁ crossing and the
bottom tip. This gives outerTurningArc 0; evenness gives outerTurningArc 1.
All these intervals are preconnected, and continuous images preserve that property.

For boundary inclusion, all these heights are above c₀ and either below c₁
or above c₂ₛ. The product R(y) is positive: pair its 2s factors, which are
all negative in the lower band and all positive in the upper band. Therefore
B=0 implies A=-epsilon * R<0, and C<0. These points belong to the actual
roof: immediately below each point A and C remain negative by continuity,
while strict increase of H makes B negative. Thus they lie in closure(domain),
and B=0 excludes the open domain, giving membership in its frontier. The
strict inequalities A<0 and C<0 exclude all three kinds of removed vertex.
This also handles the portions of the exterior arcs with |x|≥1; they must
not be discarded. At s=2 the valley index set has one element, and both
crossing levels are still strictly between zero and one quarter. -/
theorem turningArc_preconnected_boundary (s : ℕ) (hs : 2 ≤ s) :
    (∀ i, IsPreconnected (topTurningArc s hs i) ∧
      topTurningArc s hs i ⊆ boundary s \ vertices s) ∧
    (∀ i, IsPreconnected (valleyTurningArc s hs i) ∧
      valleyTurningArc s hs i ⊆ boundary s \ vertices s) ∧
    (∀ i, IsPreconnected (outerTurningArc s hs i) ∧
      outerTurningArc s hs i ⊆ boundary s \ vertices s) := by
  classical
  obtain ⟨_, _, _, heps, _, _, hl, hlevmono, _, _, _, _, _, _, _, _, _, hm,
    _, hH0, _, _, _, hH1, eH, _, _, _, hinv, _⟩ := heightControl s hs
  have h01 : H s bottomLevel ≤ H s 1 := by linarith
  let inv : ℝ → ℝ := fun u ↦ (eH.symm (projIcc _ _ h01 u) : ℝ)
  let g : ℝ → ℝ × ℝ := fun x ↦ (x, inv (1 - q s x))
  have hqcont : Continuous (q s) := by unfold q f; fun_prop
  have hinvcont : Continuous inv :=
    continuous_subtypeVal.comp (eH.symm.continuous.comp continuous_projIcc)
  have hgcont : Continuous g := continuous_id.prodMk
    (hinvcont.comp (continuous_const.sub hqcont))
  have hinvbound (u : ℝ) : inv u ∈ Icc bottomLevel 1 := (eH.symm _).property
  have hinveq (u : ℝ) (hu : u ∈ Icc (H s bottomLevel) (H s 1)) : H s (inv u) = u := by
    have h := hinv (projIcc _ _ h01 u)
    simpa only [inv, coe_projIcc, min_eq_right hu.2, max_eq_right hu.1] using h
  have hBgraph (p : ℝ × ℝ) (hy : bottomLevel < p.2) (hb : B s p = 0) :
      g p.1 = p :=
    inverse_graph_eq_of_B_zero s hm (by linarith) inv hinvbound hinveq p hy hb
  have hHlevel (j : Fin (2 * s)) : H s (level s j) = (level s j)^2 := by
    simp only [H, R_at_level, mul_zero, add_zero]
  have hlevel0 (j : Fin (2 * s)) : bottomLevel < level s j := by
    dsimp [bottomLevel]; linarith [(hl j).1]
  have hboundary := boundary_of_positive_height_factor s heps hm
  have hRtop := height_factor_positive_above s hs hlevmono
  have hRlow := height_factor_positive_below s hs hlevmono
  have topgraph (X : Set ℝ) :
      {p : ℝ × ℝ | p.1 ∈ X ∧ B s p = 0 ∧ level s ⟨2 * s - 1, by omega⟩ < p.2} =
      g '' {x | x ∈ X ∧ q s x < 1 - (level s ⟨2 * s - 1, by omega⟩)^2} := by
    let j : Fin (2 * s) := ⟨2 * s - 1, by omega⟩
    ext p
    constructor
    · rintro ⟨hx, hb, hy⟩
      have hh := hm (hlevel0 j).le ((hlevel0 j).trans hy).le hy
      rw [hHlevel] at hh
      change q s p.1 + H s p.2 - 1 = 0 at hb
      refine ⟨p.1, ⟨hx, by linarith⟩, hBgraph p ((hlevel0 j).trans hy) hb⟩
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      have hu : 1 - q s x ∈ Icc (H s bottomLevel) (H s 1) := by
        have hh := hm self_mem_Ici (hlevel0 j).le (hlevel0 j)
        rw [hHlevel] at hh
        constructor <;> linarith [show 0 ≤ q s x from sq_nonneg _]
      have he := hinveq (1 - q s x) hu
      have hy : level s j < inv (1 - q s x) := by
        by_contra! hn
        have hh := hm.monotoneOn (hinvbound _).1 (hlevel0 j).le hn
        rw [he, hHlevel] at hh
        linarith
      exact ⟨hx, by change q s x + H s (inv (1 - q s x)) - 1 = 0; linarith, hy⟩
  have lowgraph (X : Set ℝ) :
      {p : ℝ × ℝ | p.1 ∈ X ∧ B s p = 0 ∧
        bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩} =
      g '' {x | x ∈ X ∧ 1 - (level s ⟨0, by omega⟩)^2 < q s x ∧
        q s x < 1 - H s bottomLevel} := by
    let j : Fin (2 * s) := ⟨0, by omega⟩
    ext p
    constructor
    · rintro ⟨hx, hb, hy, hy'⟩
      have h0 := hm self_mem_Ici hy.le hy
      have h1 := hm hy.le (hlevel0 j).le hy'
      rw [hHlevel] at h1
      change q s p.1 + H s p.2 - 1 = 0 at hb
      exact ⟨p.1, ⟨hx, by linarith, by linarith⟩, hBgraph p hy hb⟩
    · rintro ⟨x, ⟨hx, hqlo, hqhi⟩, rfl⟩
      have hu : 1 - q s x ∈ Icc (H s bottomLevel) (H s 1) := by
        constructor <;> linarith [show 0 ≤ q s x from sq_nonneg _]
      have he := hinveq (1 - q s x) hu
      have hy : bottomLevel < inv (1 - q s x) := by
        by_contra! hn
        have hh := hm.monotoneOn (hinvbound _).1 self_mem_Ici hn
        rw [he] at hh
        linarith
      have hy' : inv (1 - q s x) < level s j := by
        by_contra! hn
        have hh := hm.monotoneOn (hlevel0 j).le (hinvbound _).1 hn
        rw [he, hHlevel] at hh
        linarith
      exact ⟨hx, by change q s x + H s (inv (1 - q s x)) - 1 = 0; linarith, hy, hy'⟩
  obtain ⟨ht0, htend, horder, hval, hbranch⟩ := chebyshev_branch_core s hs
  change turningPartition s 0 = 1 at ht0
  change turningPartition s (2 * s) = -1 at htend
  change StrictAntiOn (turningPartition s) (Icc 0 (2 * s)) at horder
  have hbranches (k : ℕ) (hk : k < 2 * s) := hbranch k hk
  change ∀ k, k < 2 * s →
    (Even k → StrictMonoOn (q s) (Icc (turningPartition s (k + 1)) (turningPartition s k))) ∧
    (Odd k → StrictAntiOn (q s) (Icc (turningPartition s (k + 1)) (turningPartition s k))) ∧ _
    at hbranches
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun p hp ↦ hboundary p ((hlevel0 _).trans hp.2.2) hp.2.1
      (hRtop _ hp.2.2)⟩
    rw [topTurningArc, topgraph]
    apply IsPreconnected.image _ g hgcont.continuousOn
    apply Set.OrdConnected.isPreconnected
    constructor
    intro x hx y hy z hz
    refine ⟨⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩, ?_⟩
    by_cases hzt : z ≤ turningPartition s (2 * i.val + 1)
    · have hm' := ((hbranches (2 * i.val + 1) (by omega)).2.1 ⟨i.val, rfl⟩).antitoneOn
      have hqx : q s z ≤ q s x := hm'
        ⟨hx.1.1.le, hz.1.trans hzt⟩ ⟨hx.1.1.le.trans hz.1, hzt⟩ hz.1
      exact hqx.trans_lt hx.2
    · have hm' := ((hbranches (2 * i.val) (by omega)).1 ⟨i.val, by omega⟩).monotoneOn
      have hqy : q s z ≤ q s y := hm'
        ⟨(le_of_not_ge hzt), hz.2.trans hy.1.2.le⟩
        ⟨(le_of_not_ge hzt).trans hz.2, hy.1.2.le⟩ hz.2
      exact hqy.trans_lt hy.2
  · intro i
    refine ⟨?_, fun p hp ↦ hboundary p hp.2.2.1 hp.2.1 (hRlow _ hp.2.2.2)⟩
    rw [valleyTurningArc, lowgraph]
    apply IsPreconnected.image _ g hgcont.continuousOn
    apply Set.OrdConnected.isPreconnected
    constructor
    intro x hx y hy z hz
    refine ⟨⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩, ?_, ?_⟩
    · by_cases hzt : z ≤ turningPartition s (2 * i.val + 2)
      · have hm' := ((hbranches (2 * i.val + 2) (by omega)).1 ⟨i.val + 1, by omega⟩).monotoneOn
        have hqx : q s x ≤ q s z := hm'
          ⟨hx.1.1.le, hz.1.trans hzt⟩ ⟨hx.1.1.le.trans hz.1, hzt⟩ hz.1
        exact hx.2.1.trans_le hqx
      · have hm' := ((hbranches (2 * i.val + 1) (by omega)).2.1 ⟨i.val, rfl⟩).antitoneOn
        have hqy : q s y ≤ q s z := hm'
          ⟨(le_of_not_ge hzt), hz.2.trans hy.1.2.le⟩
          ⟨(le_of_not_ge hzt).trans hz.2, hy.1.2.le⟩ hz.2
        exact hy.2.1.trans_le hqy
    · have hq : q s z ≤ 1/4 := by
        by_cases hzt : z ≤ turningPartition s (2 * i.val + 2)
        · have hz' : z ∈ Icc (turningPartition s (2 * i.val + 2 + 1))
              (turningPartition s (2 * i.val + 2)) := ⟨hx.1.1.le.trans hz.1, hzt⟩
          have him := (hbranches (2 * i.val + 2) (by omega)).2.2.1
          exact (him ▸ mem_image_of_mem (q s) hz' : q s z ∈ Icc 0 (1/4)).2
        · have hz' : z ∈ Icc (turningPartition s (2 * i.val + 1 + 1))
              (turningPartition s (2 * i.val + 1)) :=
            ⟨(le_of_not_ge hzt), hz.2.trans hy.1.2.le⟩
          have him := (hbranches (2 * i.val + 1) (by omega)).2.2.1
          exact (him ▸ mem_image_of_mem (q s) hz' : q s z ∈ Icc 0 (1/4)).2
      linarith
  · intro i
    refine ⟨?_, fun p hp ↦ hboundary p hp.2.2.1 hp.2.1 (hRlow _ hp.2.2.2)⟩
    change IsPreconnected {p : ℝ × ℝ |
      p.1 ∈ {x | if i.val = 0 then turningPartition s 1 < x
        else x < turningPartition s (2 * s - 1)} ∧ B s p = 0 ∧
          bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩}
    rw [lowgraph]
    apply IsPreconnected.image _ g hgcont.continuousOn
    apply Set.OrdConnected.isPreconnected
    constructor
    intro x hx y hy z hz
    have hlev := chebyshev_levels s (by omega)
    have hright : MonotoneOn (q s) (Ici (turningPartition s 1)) := by
      have hm' := ((hbranches 0 (by omega)).1 ⟨0, rfl⟩).monotoneOn
      rw [ht0] at hm'
      have hu := hm'.union_right hlev.2.2.2.1.monotoneOn
        (show IsGreatest (Icc (turningPartition s 1) 1) 1 from
          ⟨⟨Real.cos_le_one _, le_rfl⟩, fun _ hh ↦ hh.2⟩) isLeast_Ici
      apply hu.mono
      intro a ha
      rcases le_total a 1 with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr h
    have hleft : AntitoneOn (q s) (Iic (turningPartition s (2 * s - 1))) := by
      have hm' := ((hbranches (2 * s - 1) (by omega)).2.1 ⟨s - 1, by omega⟩).antitoneOn
      rw [show 2 * s - 1 + 1 = 2 * s by omega, htend] at hm'
      have hext : AntitoneOn (q s) (Iic (-1)) := by
        intro a ha b hb hab
        change a ≤ -1 at ha
        change b ≤ -1 at hb
        have heven : Function.Even (q s) := hlev.1
        rw [← heven a, ← heven b]
        exact hlev.2.2.2.1.monotoneOn (by change 1 ≤ -b; linarith)
          (by change 1 ≤ -a; linarith) (neg_le_neg hab)
      have hu := hext.union_right hm' isGreatest_Iic
        (show IsLeast (Icc (-1) (turningPartition s (2 * s - 1))) (-1) from
          ⟨⟨le_rfl, Real.neg_one_le_cos _⟩, fun _ hh ↦ hh.1⟩)
      apply hu.mono
      intro a ha
      rcases le_total a (-1) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, ha⟩
    by_cases hi : i.val = 0
    · simp only [hi, ite_true, mem_ofPred_eq] at hx hy ⊢
      have hzx := hx.1.trans_le hz.1
      exact ⟨hzx, hx.2.1.trans_le (hright hx.1.le hzx.le hz.1),
        (hright hzx.le hy.1.le hz.2).trans_lt hy.2.2⟩
    · simp only [hi, ite_false, mem_ofPred_eq] at hx hy ⊢
      have hzy := hz.2.trans_lt hy.1
      exact ⟨hzy, hy.2.1.trans_le (hleft hzy.le hy.1.le hz.2),
        (hleft hx.1.le hzy.le hz.1).trans_lt hx.2.2⟩

end Hilbert16.SamplingData
