/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzwRootShift

/-! Sliding an origin along the roof adds one finite right strip and
removes a left strip of the same width. After averaging the added strip
is precisely the other crossing phase's removed strip. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Lebesgue mass of offsets in the indicated strip that paint a movie belonging to `E`. -/
def strip (b : Bool) (E : Set Film) (v : Lengths) (a l : ℝ) :=
  volume (Ioc a (a+l) ∩ {u : ℝ | paintAt true b (v,u)∈E})
theorem strip_meas (b : Bool) {E : Set Film} (mE : MeasurableSet E)
    (a l : Lengths → ℝ) (ma : Measurable a) (ml : Measurable l) :
    Measurable (fun v => strip b E v (a v) (l v)) := by
  let U := {p : OriginSpace | (a p.1<p.2 ∧ p.2≤a p.1+l p.1) ∧ paintAt true b p ∈ E}
  have mU : MeasurableSet U := ((measurableSet_lt (ma.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd
      ((ma.add ml).comp measurable_fst))).inter (paint_meas true b mE)
  exact measurable_measure_prodMk_left mU
theorem strip_chain (b : Bool) (E : Set Film) (v : Lengths) (d l : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) :
    strip b E v d l+strip b E v 0 d=strip b E v 0 l+strip b E v l d := by
  let μ : Measure ℝ := volume.restrict {u | paintAt true b (v,u)∈E}
  have eq (a z : ℝ) : strip b E v a z=μ (Ioc a
    (a+z)) := (Measure.restrict_apply measurableSet_Ioc).symm
  simp only [eq,zero_add]
  rw [←measure_union (Ioc_disjoint_Ioc_of_le (le_refl d)).symm measurableSet_Ioc,union_comm,
    Ioc_union_Ioc_eq_Ioc hd (by linarith : d≤d+l),
    ←measure_union (Ioc_disjoint_Ioc_of_le (le_refl l)) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hl (by linarith : l≤l+d),add_comm d l]
theorem strip_shift (b : Bool) {E : Set Film} (mE : MeasurableSet E) (v : Lengths) (a l d : ℝ) :
    strip b (slide d ⁻¹' E) v a l=strip b E v (a+d) l := by
  let F := Ioc (a+d) (a+d+l) ∩ {u : ℝ | paintAt true b (v,u)∈E}
  have eq : Ioc a (a+l) ∩ {u : ℝ | paintAt true b (v,u)∈slide d ⁻¹' E}=(fun u :
    ℝ => u+d) ⁻¹' F := by
    ext u;change (a<u ∧ u≤a+l) ∧ slide d (paintAt true b (v,u))∈E ↔ ((a+d<u+d ∧ u+d≤a+d+l) ∧ _)
    rw [slide_age];constructor <;> rintro ⟨⟨h1,h2⟩,h⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h⟩
  change volume _=volume F
  rw [eq];apply (measurePreserving_add_right volume d).measure_preimage
  exact (measurableSet_Ioc.inter (((paint_meas true b).comp measurable_prodMk_left)
    mE)).nullMeasurableSet
theorem strip_next (b : Bool) {E : Set Film} (mE : MeasurableSet E) (v : Lengths) (d : ℝ) :
    strip b E v (v 0) d=strip (!b) E (next v) 0 d := by
  let F := Ioc (v 0:ℝ) ((v 0:ℝ)+d) ∩ {u : ℝ | paintAt true b (v,u)∈E}
  have eq : Ioc 0 (0+d) ∩ {u : ℝ | paintAt true (!b) (next v,u)∈E}=(fun u :
    ℝ => u+(v 0:ℝ)) ⁻¹' F := by
    ext u;change ((0<u ∧ u≤0+d) ∧ _) ↔ (((v 0:ℝ)<u+v 0 ∧ u+v 0≤(v 0:ℝ)+d) ∧ _)
    simp only [mem_ofPred_eq];
    rw [←next_film];
    constructor <;> rintro ⟨⟨h1,h2⟩,h⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h⟩
  change volume F=volume _;
  rw [eq];
  symm;
  apply (measurePreserving_add_right volume (v 0:ℝ)).measure_preimage
  exact (measurableSet_Ioc.inter (((paint_meas true b).comp measurable_prodMk_left)
    mE)).nullMeasurableSet
theorem ordinary_strip (k c hc b) {E : Set Film} (mE : MeasurableSet E) :
    phaseFilm k c hc b E=∫⁻ v,strip b E v 0 (v 0) ∂atCross k c hc b := by
  rw [phaseFilm,Measure.map_apply (paint_meas ..) mE,ordinary,Measure.restrict_apply (paint_meas
    true b mE),
    Measure.prod_apply ((paint_meas true b mE).inter inside_meas)]
  apply lintegral_congr;intro v
  let F := {u : ℝ | paintAt true b (v,u)∈E}
  have mF : MeasurableSet F := ((paint_meas true b).comp measurable_prodMk_left) mE
  change volume (F ∩ Ioo 0 (v 0:ℝ))=volume (Ioc 0 (0+(v 0:ℝ)) ∩ F)
  rw [zero_add,inter_comm F,←Measure.restrict_apply measurableSet_Ioo,←Measure.restrict_apply
    measurableSet_Ioc]
  exact measure_congr (Ioo_ae_eq_Ioc (μ:=volume.restrict F))
end A62U12.Ideal
