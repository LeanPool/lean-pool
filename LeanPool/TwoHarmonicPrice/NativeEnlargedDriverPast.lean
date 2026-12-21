/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Freshness in the initially enlarged physical driver filtration
Using the same initial variable and paths on the original probability space,
combine scalar Brownian past–future freshness across the finite driver
coordinates. This module does not generate another process or change time. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace C201.AppendixB.Path

private theorem coordinate_joint_fresh {Ω H D ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace D] [Finite ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (x : ι → Ω → H) (y : ι → Ω → D) (xm : ∀ i, Measurable (x i))
    (ym : ∀ i, Measurable (y i)) (blocks : iIndepFun (fun i ω => (x i ω, y i ω)) P)
    (split : ∀ i, IndepFun (x i) (y i) P) :
    IndepFun (fun ω i => x i ω) (fun ω i => y i ω) P := by
  let := Fintype.ofFinite ι
  let L := fun ω i => (x i ω, y i ω)
  let e := MeasurableEquiv.arrowProdEquivProdArrow H D ι
  have mL : Measurable L := Measurable.of_eval (fun i => (xm i).prodMk (ym i))
  have hx : iIndepFun x P := blocks.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hy : iIndepFun y P := blocks.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hl := blocks.map_fun_eq_pi_map (fun i => ((xm i).prodMk (ym i)).aemeasurable)
  have hprod :
    (fun i => P.map (fun ω => (x i ω, y i ω))) = fun i => (P.map (x i)).prod (P.map (y i)) := by
    funext i
    exact (split i).map_prod_eq_prod_map_map (xm i).aemeasurable (ym i).aemeasurable
  apply
    (indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval xm).aemeasurable
        (Measurable.of_eval ym).aemeasurable).2
  rw [hx.map_fun_eq_pi_map (fun i => (xm i).aemeasurable),
    hy.map_fun_eq_pi_map (fun i => (ym i).aemeasurable)]
  calc
    _ = (P.map L).map e := by rw [Measure.map_map e.measurable mL]; rfl
    _ = _ := by
      rw [show P.map L = Measure.pi (fun i => (P.map (x i)).prod (P.map (y i))) by
          rw [hl, hprod]]
      exact
        (measurePreserving_arrowProdEquivProdArrow H D ι (fun i => P.map (x i))
            (fun i => P.map (y i))).map_eq

private theorem indep_initial_past_increment {Ω E H D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace D] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → E) (X : Ω → H) (Z : Ω → D) (Ym : Measurable Y)
    (Xm : Measurable X) (Zm : Measurable Z) (i0 : IndepFun Y (fun ω => (X ω, Z ω)) P)
    (hx : IndepFun X Z P) : IndepFun (fun ω => (Y ω, X ω)) Z P := by
  let e : E × H × D ≃ᵐ (E × H) × D := (MeasurableEquiv.prodAssoc).symm
  have a := i0.map_prod_eq_prod_map_map Ym.aemeasurable (Xm.prodMk Zm).aemeasurable
  have b := hx.map_prod_eq_prod_map_map Xm.aemeasurable Zm.aemeasurable
  have c :=
    (i0.comp measurable_id measurable_fst).map_prod_eq_prod_map_map Ym.aemeasurable
      Xm.aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map (Ym.prodMk Xm).aemeasurable Zm.aemeasurable).2
  calc
    _ = (P.map (fun ω => (Y ω, (X ω, Z ω)))).map e := by
      rw [Measure.map_map e.measurable (Ym.prodMk (Xm.prodMk Zm))]
      rfl
    _ = ((P.map Y).prod ((P.map X).prod (P.map Z))).map e := by rw [a, b]
    _ = ((P.map Y).prod (P.map X)).prod (P.map Z) :=
      (measurePreserving_prodAssoc (P.map Y) (P.map X) (P.map Z)).symm.map_eq
    _ = _ := by rw [← c]

/-- The actual left-date history includes exactly the initial draw and the
original coordinates at times up through that date, including the endpoint. -/
def nativeDriverPastRead {Ω E ι I : Type*} [Preorder I] (Y : Ω → E) (W : ι → I → Ω → ℝ)
    (s : I) (ω : Ω) : E × (ι → Iic s → ℝ) :=
  (Y ω, fun i r => W i r.val ω)

/-- Sigma-field of the original initial variable and stopped coordinate
history, without augmentation by any future values. -/
@[instance_reducible]
def nativeDriverPastSigma {Ω E ι I : Type*} [MeasurableSpace E] [Preorder I] (Y : Ω → E)
    (W : ι → I → Ω → ℝ) (s : I) : MeasurableSpace Ω :=
  (inferInstance : MeasurableSpace (E × (ι → Iic s → ℝ))).comap (nativeDriverPastRead Y W s)

/-- The original initial variable is measurable in every physical past. -/
theorem native_driver_past_initial_measurable {Ω E ι I : Type*} [MeasurableSpace E]
    [Preorder I] (Y : Ω → E) (W : ι → I → Ω → ℝ) (s : I) :
    @Measurable Ω E (nativeDriverPastSigma Y W s) _ Y :=
  measurable_fst.comp (Measurable.of_comap_le le_rfl)

/-- Every true past evaluation, including at s, is measurable in the
original initially enlarged history. -/
theorem native_driver_past_eval_measurable {Ω E ι I : Type*} [MeasurableSpace E] [Preorder I]
    (Y : Ω → E) (W : ι → I → Ω → ℝ) (i : ι) {r s : I} (hrs : r ≤ s) :
    @Measurable Ω ℝ (nativeDriverPastSigma Y W s) _ (W i r) := by
  let : MeasurableSpace Ω := nativeDriverPastSigma Y W s
  have f : Measurable (nativeDriverPastRead Y W s) := Measurable.of_comap_le le_rfl
  have g : Measurable (fun p : E × (ι → Iic s → ℝ) => p.2 i ⟨r, hrs⟩) :=
    (measurable_pi_apply (⟨r, hrs⟩ : Iic s)).comp
      ((measurable_pi_apply i).comp measurable_snd)
  exact g.comp f

/-- The original past is increasing, as all its initial and earlier
coordinate reads are retained at the later time. -/
theorem native_driver_past_mono {Ω E ι I : Type*} [MeasurableSpace E] [Preorder I] (Y : Ω → E)
    (W : ι → I → Ω → ℝ) : Monotone (nativeDriverPastSigma Y W) := by
  intro s t st
  let : MeasurableSpace Ω := nativeDriverPastSigma Y W t
  have p : Measurable (nativeDriverPastRead Y W s) :=
    (native_driver_past_initial_measurable Y W t).prodMk
      (Measurable.of_eval fun i =>
        Measurable.of_eval fun r => native_driver_past_eval_measurable Y W i (r.property.trans st))
  exact p.comap_le

/-- The true original initial and full stopped-coordinate history are fresh
from the same complete driver increment. Scalar freshness on each coordinate
and independence of the actual whole coordinate paths suffice; arbitrary
other past sigma-fields must be witnessed as subfields of this one. -/
theorem native_driver_enlarged_fresh {Ω E ι I : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Finite ι] [Preorder I] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E)
    (W : ι → I → Ω → ℝ) (s t : I) (Ym : Measurable Y) (Wm : ∀ i r, Measurable (W i r))
    (initial : IndepFun Y (fun ω i r => W i r ω) P)
    (paths : iIndepFun (fun i ω r => W i r ω) P)
    (scalar : ∀ i, IndepFun (fun ω (r : Iic s) => W i r ω) (fun ω => W i t ω - W i s ω) P) :
    Indep (nativeDriverPastSigma Y W s)
        ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω i => W i t ω - W i s ω)) P ∧
      iIndepFun (fun i ω => W i t ω - W i s ω) P := by
  let := Fintype.ofFinite ι
  let X (ω : Ω) (i : ι) (r : Iic s) := W i r.val ω
  let Z (ω : Ω) (i : ι) := W i t ω - W i s ω
  let z (w : I → ℝ) := w t - w s
  let x (w : I → ℝ) (r : Iic s) := w r.val
  have zm : Measurable z := (measurable_pi_apply t).sub (measurable_pi_apply s)
  have xm : Measurable x := Measurable.of_eval (fun r => measurable_pi_apply r.val)
  have XM : Measurable X := Measurable.of_eval fun i => Measurable.of_eval fun r => Wm i r.val
  have ZM : Measurable Z := Measurable.of_eval fun i => (Wm i t).sub (Wm i s)
  have iXZ : IndepFun X Z P :=
    coordinate_joint_fresh P (fun i ω => X ω i) (fun i ω => Z ω i)
      (fun i => Measurable.of_eval fun r => Wm i r.val) (fun i => (Wm i t).sub (Wm i s))
      (paths.comp (fun _ w => (x w, z w)) (fun _ => xm.prodMk zm)) scalar
  have seat : Measurable (fun w : ι → I → ℝ => ((fun i => x (w i)), fun i => z (w i))) :=
    (Measurable.of_eval fun i => xm.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => zm.comp (measurable_pi_apply i))
  have i0 : IndepFun Y (fun ω => (X ω, Z ω)) P := initial.comp measurable_id seat
  exact
    ⟨(IndepFun_iff_Indep _ _ _).1 (indep_initial_past_increment P Y X Z Ym XM ZM i0 iXZ),
      paths.comp (fun _ => z) (fun _ => zm)⟩

end C201.AppendixB.Path
