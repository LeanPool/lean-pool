/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeEnlargedDriverPast
public import LeanPool.TwoHarmonicPrice.NativeBoundedStoppingFreshness
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Fresh original Brownian drivers at a bounded physical stopping time

The filtration is the same initial draw plus the actual Brownian coordinates
through each date.  The finite-dimensional future law is derived from native
Brownian laws, the original whole-path coordinate independence, and independence
of the initial draw from those whole paths.  Brownian continuity is essential
for the passage from rational ceiling times to the actual stopping time.

No inverse-clock stopping theorem, time-changed Markov statement, or SDE weak
representation is asserted here.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace C201.AppendixB.Path

/-- The literal initially enlarged Brownian driver past as a native filtration. -/
def nativeOriginalDriverFiltration {Ω E I : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] (Y : Ω → E) (W : I → ℝ≥0 → Ω → ℝ) (hY : Measurable Y)
    (hW : ∀ i t, Measurable (W i t)) : Filtration ℝ≥0 mΩ
    where
  seq := nativeDriverPastSigma Y W
  mono' := native_driver_past_mono Y W
  le'
    t :=
    (hY.prodMk
        (Measurable.of_eval fun i => Measurable.of_eval fun r : Iic t => hW i r.val)).comap_le

private theorem native_stopping_coordinate_joint_fresh {Ω H D I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace D] [Finite I] (P : Measure Ω)
    [IsProbabilityMeasure P] (x : I → Ω → H) (y : I → Ω → D) (xm : ∀ i, Measurable (x i))
    (ym : ∀ i, Measurable (y i)) (blocks : iIndepFun (fun i ω => (x i ω, y i ω)) P)
    (split : ∀ i, IndepFun (x i) (y i) P) :
    IndepFun (fun ω i => x i ω) (fun ω i => y i ω) P := by
  let := Fintype.ofFinite I
  let L := fun ω i => (x i ω, y i ω)
  let e := MeasurableEquiv.arrowProdEquivProdArrow H D I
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
        (measurePreserving_arrowProdEquivProdArrow H D I (fun i => P.map (x i))
            (fun i => P.map (y i))).map_eq

private theorem native_stopping_indep_initial_past_future {Ω E H D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E) (X : Ω → H) (Z : Ω → D)
    (Ym : Measurable Y) (Xm : Measurable X) (Zm : Measurable Z)
    (i0 : IndepFun Y (fun ω => (X ω, Z ω)) P) (hx : IndepFun X Z P) :
    IndepFun (fun ω => (Y ω, X ω)) Z P := by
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

/-- Deterministic-time joint freshness of every selected finite tuple of the
original future increments.  Within each coordinate the exact correlated
Brownian projective-family law is retained. -/
theorem native_originalBrownian_fresh_shiftSample {Ω E I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E)
    (W : I → ℝ≥0 → Ω → ℝ) (hY : Measurable Y) (hW : ∀ i t, Measurable (W i t))
    (hInitial : IndepFun Y (fun ω i t => W i t ω) P)
    (hPaths : iIndepFun (fun i ω t => W i t ω) P) (hBrown : ∀ i, IsPreBrownianReal (W i) P)
    (s : ℝ≥0) (S : Finset ℝ≥0) :
    Indep (nativeDriverPastSigma Y W s)
        ((inferInstance : MeasurableSpace (I → S → ℝ)).comap
          (fun ω i r => W i (s + r.val) ω - W i s ω))
        P ∧
      HasLaw (fun ω i (r : S) => W i (s + r.val) ω - W i s ω)
        (Measure.pi fun _ : I => BrownianReal.projectiveFamily S) P := by
  let x (w : ℝ≥0 → ℝ) (r : Iic s) := w r.val
  let z (w : ℝ≥0 → ℝ) (r : S) := w (s + r.val) - w s
  let X (ω : Ω) (i : I) (r : Iic s) := W i r.val ω
  let Z (ω : Ω) (i : I) (r : S) := W i (s + r.val) ω - W i s ω
  have xm : Measurable x := Measurable.of_eval fun r => measurable_pi_apply r.val
  have zm : Measurable z :=
    Measurable.of_eval fun r => (measurable_pi_apply (s + r.val)).sub (measurable_pi_apply s)
  have XM : Measurable X := Measurable.of_eval fun i => Measurable.of_eval fun r => hW i r.val
  have ZM : Measurable Z :=
    Measurable.of_eval fun i => Measurable.of_eval fun r => (hW i (s + r.val)).sub (hW i s)
  have hSc (i : I) :
    IndepFun (fun ω (r : Iic s) => W i r.val ω) (fun ω (r : S) => W i (s + r.val) ω - W i s ω)
      P := by
    have h :=
      ((hBrown i).indepFun_shift s).symm.comp measurable_id
        (Measurable.of_eval fun r : S => measurable_pi_apply r.val)
    simpa only [Function.comp_def, id_eq] using h
  have hXZ : IndepFun X Z P :=
    native_stopping_coordinate_joint_fresh P (fun i ω => X ω i) (fun i ω => Z ω i)
      (fun i => Measurable.of_eval fun r => hW i r.val)
      (fun i => Measurable.of_eval fun r => (hW i (s + r.val)).sub (hW i s))
      (hPaths.comp (fun _ w => (x w, z w)) (fun _ => xm.prodMk zm)) hSc
  have hm : Measurable (fun w : I → ℝ≥0 → ℝ => ((fun i => x (w i)), fun i => z (w i))) :=
    (Measurable.of_eval fun i => xm.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => zm.comp (measurable_pi_apply i))
  have h0 : IndepFun Y (fun ω => (X ω, Z ω)) P := hInitial.comp measurable_id hm
  have hLaw (i : I) :
    HasLaw (fun ω (r : S) => W i (s + r.val) ω - W i s ω) (BrownianReal.projectiveFamily S) P :=
    ((hBrown i).shift s).hasLaw S
  exact
    ⟨(IndepFun_iff_Indep _ _ _).1
        (native_stopping_indep_initial_past_future P Y X Z hY XM ZM h0 hXZ),
      (hPaths.comp (fun _ => z) (fun _ => zm)).hasLaw_pi hLaw⟩

/-- Native bounded-stopping-time Brownian freshness for all finite selected
future dates at once, relative to the actual initially enlarged stopped past.
The future is built on the same sample by literal shifts `T(ω)+r`, and its
law is the original product of the Brownian projective families. -/
theorem native_originalBrownian_boundedStopping_shiftSample {Ω E I : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [Fintype I] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → E) (W : I → ℝ≥0 → Ω → ℝ) (hY : Measurable Y)
    (hW : ∀ i t, Measurable (W i t)) (hInitial : IndepFun Y (fun ω i t => W i t ω) P)
    (hPaths : iIndepFun (fun i ω t => W i t ω) P) (hBrown : ∀ i, IsBrownianReal (W i) P)
    (T : Ω → ℝ≥0)
    (hT :
      IsStoppingTime (nativeOriginalDriverFiltration Y W hY hW)
        (fun ω => (T ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (hBound : ∀ ω, T ω ≤ H) (S : Finset ℝ≥0) :
    Indep hT.measurableSpace
        ((inferInstance : MeasurableSpace (I → S → ℝ)).comap
          (fun ω i r => W i (T ω + r.val) ω - W i (T ω) ω))
        P ∧
      HasLaw (fun ω i (r : S) => W i (T ω + r.val) ω - W i (T ω) ω)
        (Measure.pi fun _ : I => BrownianReal.projectiveFamily S) P := by
  classical
  let X (s : ℝ≥0) (ω : Ω) (i : I) (r : S) := W i (s + r.val) ω - W i s ω
  have hXm (s : ℝ≥0) : Measurable (X s) :=
    Measurable.of_eval fun i => Measurable.of_eval fun r => (hW i (s + r.val)).sub (hW i s)
  have hAll : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => W i t ω) :=
    ae_all_iff.2 fun i => (hBrown i).cont
  have hXc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω) := by
    filter_upwards [hAll] with ω hω
    exact
      continuous_pi fun i =>
        continuous_pi fun r => ((hω i).comp (continuous_id.add continuous_const)).sub (hω i)
  have hD (s : ℝ≥0) :=
    native_originalBrownian_fresh_shiftSample P Y W hY hW hInitial hPaths
      (fun i => (hBrown i).toIsPreBrownianReal) s S
  exact
    native_boundedStopping_fresh_hasLaw P (nativeOriginalDriverFiltration Y W hY hW) X
      (Measure.pi fun _ : I => BrownianReal.projectiveFamily S) hXm hXc (fun s => (hD s).2)
      (fun s => (hD s).1) T hT H hBound

end C201.AppendixB.Path
