/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Anchor.HeightLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Adding a site beyond a terminal coordinate contributes an independent
Gaussian increment. Its normalized exponential has integral one. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem prefix_iff {a x y : ℝ} :
    (0 < (y - a) * (x - a) ∧ |y - a| ≤ |x - a|) ↔
      (a < y ∧ y ≤ x) ∨ (x ≤ y ∧ y < a) := by
  rw [mul_pos_iff]
  rcases lt_trichotomy y a with hy | hy | hy <;>
    rcases lt_trichotomy x a with hx | hx | hx <;>
    simp [sub_pos, sub_neg, abs_of_nonneg, abs_of_nonpos, le_of_lt, hx, hy] <;> grind

private theorem oldVariance_union_outer (a s : ℝ) (J : Finset ℝ) (x : J)
    (hs : ¬ (0 < (s - a) * ((x : ℝ) - a) ∧ |s - a| ≤ |(x : ℝ) - a|)) :
    Brownian.gridIncrementVariance 2 a (J ∪ {s}) ⟨x, Finset.mem_union_left _ x.property⟩ =
      Brownian.gridIncrementVariance 2 a J x := by
  classical
  have hf : (J ∪ {s}).filter (fun y =>
      0 < (y - a) * ((x : ℝ) - a) ∧ |y - a| < |(x : ℝ) - a|) =
      J.filter (fun y => 0 < (y - a) * ((x : ℝ) - a) ∧ |y - a| < |(x : ℝ) - a|) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨hy, h⟩ => ⟨hy.resolve_right (fun he => hs (he ▸ ⟨h.1, h.2.le⟩)), h⟩,
      fun ⟨hy, h⟩ => ⟨Or.inl hy, h⟩⟩
  apply NNReal.eq
  change _ * (_ - Brownian.gridPredecessorDistance a (J ∪ {s}) _) =
    _ * (_ - Brownian.gridPredecessorDistance a J x)
  congr 2
  unfold Brownian.gridPredecessorDistance
  dsimp only
  apply le_antisymm <;> apply Finset.max'_subset <;> simp only [hf, Finset.Subset.rfl]

private theorem sum_only_outer {A : Type*} [AddCommMonoid A]
    {J : Finset ℝ} {a s : ℝ} {t : J}
    (hout : (s < (t : ℝ) ∧ (t : ℝ) ≤ a ∧ ∀ x : J, (t : ℝ) ≤ x) ∨
      ((t : ℝ) < s ∧ a ≤ (t : ℝ) ∧ ∀ x : J, (x : ℝ) ≤ t))
    (f : ↥(J ∪ {s}) → A) :
    let S : ↥(J ∪ {s}) := ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    ((∑ x : ↥(J ∪ {s}), if min (t : ℝ) s < (x : ℝ) ∧ (x : ℝ) ≤ max (t : ℝ) s ∧
        a < x then f x else 0) =
      (if (t : ℝ) < s then f S else 0)) ∧
    ((∑ x : ↥(J ∪ {s}), if min (t : ℝ) s ≤ (x : ℝ) ∧ (x : ℝ) < max (t : ℝ) s ∧
        (x : ℝ) < a then f x else 0) =
      (if s < (t : ℝ) then f S else 0)) := by
  classical
  dsimp only
  have hpoint (x : ↥(J ∪ {s})) :
      ((min (t : ℝ) s < (x : ℝ) ∧ (x : ℝ) ≤ max (t : ℝ) s ∧ a < x) ↔
        (x : ℝ) = s ∧ (t : ℝ) < s) ∧
      ((min (t : ℝ) s ≤ (x : ℝ) ∧ (x : ℝ) < max (t : ℝ) s ∧ (x : ℝ) < a) ↔
        (x : ℝ) = s ∧ s < (t : ℝ)) := by
    have hx := Finset.mem_union.mp x.property
    rw [Finset.mem_singleton] at hx
    rcases hout with ⟨hst, hta, hJ⟩ | ⟨hts, hat, hJ⟩
    · rw [min_eq_right hst.le, max_eq_left hst.le]
      rcases hx with hx | hx
      · have hb := hJ ⟨x, hx⟩
        change (t : ℝ) ≤ (x : ℝ) at hb
        constructor <;> constructor
        · intro h
          linarith [h.2.1, h.2.2]
        · intro h
          linarith [h.2]
        · intro h
          linarith [h.2.1]
        · intro h
          linarith [h.1]
      · simp [hx, hst, not_lt_of_ge hst.le, hst.trans_le hta]
    · rw [min_eq_left hts.le, max_eq_right hts.le]
      rcases hx with hx | hx
      · have hb := hJ ⟨x, hx⟩
        change (x : ℝ) ≤ (t : ℝ) at hb
        constructor <;> constructor
        · intro h
          linarith [h.1]
        · intro h
          linarith [h.1]
        · intro h
          linarith [h.1, h.2.2]
        · intro h
          linarith [h.2]
      · simp [hx, hts, not_lt_of_ge hts.le, hat.trans_lt hts]
  have hi (x : ↥(J ∪ {s})) :
      (x : ℝ) = s ↔ x = ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ :=
    ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  constructor
  · simp_rw [(hpoint _).1, hi]
    split_ifs with h
    · simp [h]
    · simp [h]
  · simp_rw [(hpoint _).2, hi]
    split_ifs with h
    · simp [h]
    · simp [h]

private theorem terminalNormalizer (c : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    let G := fun u : ℝ => Complex.exp (c * u - d * c ^ 2)
    Integrable G (gaussianReal 0 (2 * d.toNNReal)) ∧
      (∫ u, G u ∂gaussianReal 0 (2 * d.toNNReal)) = 1 := by
  dsimp only
  have h (u : ℝ) : Complex.exp (c * u - d * c ^ 2) =
      Complex.exp (c * u) * Complex.exp (-(d * c ^ 2)) := by rw [sub_eq_add_neg, Complex.exp_add]
  simp_rw [h]
  constructor
  · apply Integrable.mul_const
    exact integrable_cexp_mul_of_re_mem_integrableExpSet (X := id)
      measurable_id.aemeasurable (by rw [integrableExpSet_id_gaussianReal]; exact mem_univ _)
  · rw [integral_mul_const]
    change complexMGF id _ c * Complex.exp (-(d * c ^ 2)) = 1
    rw [complexMGF_id_gaussianReal, ← Complex.exp_add]
    have hcast : ((↑(2 * d.toNNReal : ℝ≥0) : ℝ) : ℂ) = 2 * (d : ℂ) := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hd]
      norm_num
    simp only [Complex.ofReal_zero] at hcast ⊢
    rw [hcast]
    convert Complex.exp_zero using 1
    ring_nf

/-- Extending an outer endpoint preserves a height integral when the added
exponential is normalized by its Gaussian moment. -/
theorem recenter_extendTerminal (a s : ℝ) (J : Finset ℝ) (t : J) (c : ℂ)
    (hout : (s < (t : ℝ) ∧ (t : ℝ) ≤ a ∧ ∀ x : J, (t : ℝ) ≤ x) ∨
      ((t : ℝ) < s ∧ a ≤ (t : ℝ) ∧ ∀ x : J, (x : ℝ) ≤ t))
    (F : (J → ℝ) → ℂ) (hmF : Measurable F) (hF : Integrable F (Brownian.gridLebesgue a J)) :
    let K := J ∪ {s}
    let inc (x : J) : K := ⟨x, Finset.mem_union_left _ x.property⟩
    let S : K := ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    let E (Y : K → ℝ) :=
      F (Y ∘ inc) * Complex.exp (c * ((Y S - Y (inc t) : ℝ) : ℂ) -
        |s - (t : ℝ)| * c ^ 2)
    Integrable E (Brownian.gridLebesgue a K) ∧
      (∫ Y, E Y ∂Brownian.gridLebesgue a K) = ∫ Y, F Y ∂Brownian.gridLebesgue a J := by
  classical
  dsimp only
  let T : Finset ℝ := {s}
  let K := J ∪ T
  let inc (x : J) : K := ⟨x, Finset.mem_union_left _ x.property⟩
  let j : T := ⟨s, Finset.mem_singleton_self _⟩
  let S : K := ⟨s, Finset.mem_union_right _ j.property⟩
  have hs : s ∉ J := by
    intro hs
    rcases hout with ⟨hlt, _, hJ⟩ | ⟨hlt, _, hJ⟩
    · exact (not_le_of_gt hlt) (hJ ⟨s, hs⟩)
    · exact (not_le_of_gt hlt) (hJ ⟨s, hs⟩)
  have hdis : Disjoint J T := Finset.disjoint_singleton_right.mpr hs
  have houtside (x : J) : ¬(0 < (s - a) * ((x : ℝ) - a) ∧ |s - a| ≤ |(x : ℝ) - a|) := by
    rw [prefix_iff]
    rcases hout with ⟨hlt, ha, hJ⟩ | ⟨hlt, ha, hJ⟩
    · rintro (⟨h₁, _⟩ | ⟨h₁, _⟩) <;> linarith [hJ x]
    · rintro (⟨_, h₂⟩ | ⟨_, h₂⟩) <;> linarith [hJ x]
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℝ => ℝ) hdis
  have heJ (w : (J → ℝ) × (T → ℝ)) (x : J) : e w (inc x) = w.1 x :=
    by
      change Equiv.piFinsetUnion (fun _ => ℝ) hdis (w.1, w.2) (inc x) = w.1 x
      exact Equiv.piFinsetUnion_left _ _ x.property _
  have heS (w : (J → ℝ) × (T → ℝ)) : e w S = w.2 j :=
    by
      change Equiv.piFinsetUnion (fun _ => ℝ) hdis (w.1, w.2) S = w.2 j
      exact Equiv.piFinsetUnion_right _ _ j.property _
  let M := Brownian.gridGaussian 2 a J
  let N := Measure.pi (fun x : T => gaussianReal 0
    (Brownian.gridIncrementVariance 2 a K ⟨x, Finset.mem_union_right _ x.property⟩))
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : IsProbabilityMeasure N := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have he : MeasurePreserving e (M.prod N) (Brownian.gridGaussian 2 a K) := by
    have hp := measurePreserving_piFinsetUnion hdis (fun x =>
      gaussianReal 0 (if hx : x ∈ K then Brownian.gridIncrementVariance 2 a K ⟨x, hx⟩ else 0))
    have hj : (Measure.pi fun x : J => gaussianReal 0
        (if hx : (x : ℝ) ∈ K then Brownian.gridIncrementVariance 2 a K ⟨x, hx⟩ else 0)) = M := by
      unfold M Brownian.gridGaussian
      congr 1
      funext x
      rw [dite_eq_left (inc x).property, oldVariance_union_outer a s J x (houtside x)]
    have hn : (Measure.pi fun x : T => gaussianReal 0
        (if hx : (x : ℝ) ∈ K then Brownian.gridIncrementVariance 2 a K ⟨x, hx⟩ else 0)) = N := by
      unfold N
      congr 1
      funext x
      rw [dite_eq_left (Finset.mem_union_right J x.property)]
    have hk : (Measure.pi fun x : K => gaussianReal 0
        (if hx : (x : ℝ) ∈ K then Brownian.gridIncrementVariance 2 a K ⟨x, hx⟩ else 0)) =
        Brownian.gridGaussian 2 a K := by
      unfold Brownian.gridGaussian
      congr 1
      funext x
      rw [dite_eq_left x.property]
    rwa [hj, hn, hk] at hp
  have hheight (z : ℝ) (w : (J → ℝ) × (T → ℝ)) (x : J) :
      Brownian.gridHeights a 0 z K (e w) (inc x) = Brownian.gridHeights a 0 z J w.1 x := by
    simp only [Brownian.gridHeights, zero_mul, add_zero, Brownian.gridBrownian]
    congr 1
    rw [← (Equiv.Finset.union J T hdis).sum_comp, Fintype.sum_sum_type]
    have hzero (y : T) : (y : ℝ) = s := Finset.mem_singleton.mp y.property
    simp only [Equiv.Finset.union_inl, Equiv.Finset.union_inr, inc, hzero]
    have hw (y : J) : e w ⟨y, Finset.mem_union_left _ y.property⟩ = w.1 y := heJ w y
    simp only [hw, ite_eq_right (houtside x), Finset.sum_const_zero, add_zero]
  have hvar : Brownian.gridIncrementVariance 2 a K S = 2 * Real.toNNReal |s - (t : ℝ)| := by
    have h := sum_only_outer hout (Brownian.gridIncrementVariance 2 a K)
    dsimp only at h
    rcases hout with ⟨hst, _, _⟩ | ⟨hts, _, _⟩
    · have hst' : (S : ℝ) ≤ inc t := hst.le
      have hv := Brownian.sum_gridIncrementVariance_cells 2 a K S (inc t) hst'
      rw [min_eq_right hst.le, max_eq_left hst.le, ite_eq_right (not_lt_of_ge hst.le),
        ite_eq_left hst] at h
      dsimp only [S, inc] at hv
      rw [h.1, h.2, zero_add] at hv
      simpa only [abs_of_neg (sub_neg.mpr hst), neg_sub] using hv
    · have hts' : (inc t : ℝ) ≤ S := hts.le
      have hv := Brownian.sum_gridIncrementVariance_cells 2 a K (inc t) S hts'
      rw [min_eq_left hts.le, max_eq_right hts.le, ite_eq_right (not_lt_of_ge hts.le),
        ite_eq_left hts] at h
      dsimp only [S, inc] at hv
      rw [h.1, h.2, add_zero] at hv
      simpa only [abs_of_pos (sub_pos.mpr hts)] using hv
  have hgap (z : ℝ) (w : (J → ℝ) × (T → ℝ)) :
      Brownian.gridHeights a 0 z K (e w) S -
        Brownian.gridHeights a 0 z K (e w) (inc t) = w.2 j := by
    simp only [Brownian.gridHeights, zero_mul, add_zero, add_sub_add_left_eq_sub]
    have h := sum_only_outer hout (e w)
    dsimp only at h
    rcases hout with ⟨hst, _, _⟩ | ⟨hts, _, _⟩
    · have hv := Brownian.gridBrownian_sub_eq_sum_gridCells a K (e w) S (inc t) hst.le
      rw [min_eq_right hst.le, max_eq_left hst.le, ite_eq_right (not_lt_of_ge hst.le),
        ite_eq_left hst] at h
      dsimp only [S, inc] at hv
      rw [h.1, h.2, zero_sub, heS] at hv
      linarith
    · have hv := Brownian.gridBrownian_sub_eq_sum_gridCells a K (e w) (inc t) S hts.le
      rw [min_eq_left hts.le, max_eq_right hts.le, ite_eq_right (not_lt_of_ge hts.le),
        ite_eq_left hts] at h
      dsimp only [S, inc] at hv
      rw [h.1, h.2, sub_zero, heS] at hv
      exact hv
  let HJ (p : ℝ × (J → ℝ)) := Brownian.gridHeights a 0 p.1 J p.2
  let HK (p : ℝ × (K → ℝ)) := Brownian.gridHeights a 0 p.1 K p.2
  let E (Y : K → ℝ) :=
    F (Y ∘ inc) * Complex.exp (c * ((Y S - Y (inc t) : ℝ) : ℂ) - |s - (t : ℝ)| * c ^ 2)
  let G (u : ℝ) := Complex.exp (c * u - |s - (t : ℝ)| * c ^ 2)
  have hmE : Measurable E := by
    have hm : Measurable (fun Y : K → ℝ => Y ∘ inc) :=
      .of_eval fun x => measurable_pi_apply (inc x)
    exact (hmF.comp hm).mul
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply S).sub (measurable_pi_apply (inc t))))).sub
        measurable_const).cexp
  let P := (MeasurableEquiv.prodAssoc : (ℝ × (J → ℝ)) × (T → ℝ) ≃ᵐ _).trans
    ((MeasurableEquiv.refl ℝ).prodCongr e)
  have hmp : MeasurePreserving P (((volume : Measure ℝ).prod M).prod N)
      ((volume : Measure ℝ).prod (Brownian.gridGaussian 2 a K)) :=
    ((MeasurePreserving.id volume).prod he).comp (measurePreserving_prodAssoc volume M N)
  have hcomp (p : (ℝ × (J → ℝ)) × (T → ℝ)) :
      (E ∘ HK ∘ P) p = (F ∘ HJ) p.1 * (G ∘ fun w : T → ℝ => w j) p.2 := by
    change E (Brownian.gridHeights a 0 p.1.1 K (e (p.1.2, p.2))) = _
    dsimp only [E]
    have hh := funext (hheight p.1.1 (p.1.2, p.2))
    change (Brownian.gridHeights a 0 p.1.1 K (e (p.1.2, p.2)) ∘ inc) = HJ p.1 at hh
    simp only [hh, hgap, Function.comp_apply, G]
  have hEval := measurePreserving_eval (fun x : T => gaussianReal 0
    (Brownian.gridIncrementVariance 2 a K ⟨x, Finset.mem_union_right _ x.property⟩)) j
  have hmap : N.map (fun w : T → ℝ => w j) =
      gaussianReal 0 (2 * Real.toNNReal |s - (t : ℝ)|) := hEval.map_eq.trans (congrArg _ hvar)
  obtain ⟨hg, hg1⟩ := terminalNormalizer c |s - (t : ℝ)| (abs_nonneg _)
  have hgj : Integrable (G ∘ fun w : T → ℝ => w j) N :=
    Integrable.comp_aemeasurable (hmap ▸ hg) hEval.measurable.aemeasurable
  have hf : Integrable (F ∘ HJ) ((volume : Measure ℝ).prod M) :=
    hF.comp_aemeasurable (Brownian.measurable_gridHeights_joint _ _).aemeasurable
  have hprod := hf.mul_prod hgj
  have hmHJ : Measurable HJ := Brownian.measurable_gridHeights_joint _ _
  have hmHK : Measurable HK := Brownian.measurable_gridHeights_joint _ _
  change Integrable E (((volume : Measure ℝ).prod (Brownian.gridGaussian 2 a K)).map HK) ∧
    (∫ Y, E Y ∂(((volume : Measure ℝ).prod (Brownian.gridGaussian 2 a K)).map HK)) =
      ∫ Y, F Y ∂(((volume : Measure ℝ).prod M).map HJ)
  constructor
  · rw [integrable_map_measure hmE.aestronglyMeasurable hmHK.aemeasurable,
      ← hmp.integrable_comp (hmE.comp hmHK).aestronglyMeasurable]
    exact hprod.congr (Eventually.of_forall fun p => (hcomp p).symm)
  · rw [integral_map hmHK.aemeasurable hmE.aestronglyMeasurable,
      integral_map hmHJ.aemeasurable hmF.aestronglyMeasurable]
    change (∫ p, (E ∘ HK) p ∂_) = ∫ p, (F ∘ HJ) p ∂_
    rw [← hmp.integral_comp' (E ∘ HK)]
    have hfun : (fun p => (E ∘ HK) (P p)) =
        fun p : (ℝ × (J → ℝ)) × (T → ℝ) =>
          (F ∘ HJ) p.1 * (G ∘ fun w : T → ℝ => w j) p.2 := funext hcomp
    rw [hfun, integral_prod_mul]
    have hg' : (∫ w, (G ∘ fun w : T → ℝ => w j) w ∂N) = 1 := by
      have hmG : Measurable G := by fun_prop
      calc
        _ = ∫ u, G u ∂N.map (fun w : T → ℝ => w j) :=
          (integral_map (μ := N) (φ := fun w : T → ℝ => w j)
            hEval.measurable.aemeasurable hmG.aestronglyMeasurable).symm
        _ = 1 := hmap ▸ hg1
    rw [hg', mul_one]

end KPZDirectedLandscape.KPZFixedPoint
