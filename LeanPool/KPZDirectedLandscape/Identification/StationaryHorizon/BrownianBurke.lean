/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.BrownianLaws
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPositiveRootOutput
import Mathlib.Probability.Independence.Basic

/-! # The two-line Brownian Burke theorem in queueing form (node SH2)

O'Connell–Yor (Stoch. Proc. Appl. 96 (2001), Theorem 4) = Seppäläinen–Sorensen (Prob. Math.
Phys. 4 (2023), arXiv:2112.10729v5, Theorem C.2): if `Z` and `B` are independent two-sided
Brownian motions with diffusion coefficient `v` and drifts `b > a`, then `D(Z, B)` and `R(Z, B)`
are independent two-sided Brownian motions with drifts `b` and `a`.

The package proves this in Biane–Bougerol–O'Connell's future-Pitman form for `v = 1`
(`PathLaws.DL.positive_root_output_brownian_pair`). We identify the outputs with `queueD`,
`queueR` almost surely and extend to every `v > 0` by Brownian scaling. The statement is a
pushforward identity of product laws. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

theorem fsup_eq_neg_futureMin {g : C(ℝ, ℝ)} (hg : FutureDecay g) (t : ℝ) :
    fsup g t = -PathLaws.DL.futureMin ⟨-g, (futureDecay_iff g).1 hg⟩ t := by
  rw [fsup, dite_eq_left hg]
  rfl

private theorem futureMin_eq_neg_fsup {f g : C(ℝ, ℝ)} (hf : PathLaws.DL.FutureAdmissible f)
    (hfg : f = -g) (hg : FutureDecay g) (t : ℝ) :
    PathLaws.DL.futureMin ⟨f, hf⟩ t = -fsup g t := by
  subst hfg
  rw [fsup_eq_neg_futureMin hg, neg_neg]

/-- On pinned paths with `B - Z → -∞`, the package's departure output is `queueD Z B`. -/
private theorem half_add_futurePitman_eq_queueD {Z B : C(ℝ, ℝ)} (hZ : Z 0 = 0) (hB : B 0 = 0)
    (hd : FutureDecay (B - Z)) :
    (1 / 2 : ℝ) • (B + Z + PathLaws.DL.extendedFuturePitman (Z - B)) = queueD Z B := by
  have hf : PathLaws.DL.FutureAdmissible (Z - B) := by
    rw [← neg_sub]; exact (futureDecay_iff _).1 hd
  have hneg : Z - B = -(B - Z) := (neg_sub B Z).symm
  ext t
  simp only [PathLaws.DL.extendedFuturePitman, dite_eq_left hf, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul, queueD_apply]
  change 1 / 2 * (B t + Z t + (2 * PathLaws.DL.futureMin ⟨Z - B, hf⟩ t - (Z - B) t -
    2 * PathLaws.DL.futureMin ⟨Z - B, hf⟩ 0 + (Z - B) 0)) = _
  rw [futureMin_eq_neg_fsup hf hneg hd, futureMin_eq_neg_fsup hf hneg hd]
  simp only [ContinuousMap.sub_apply, hZ, hB]
  ring

/-- On pinned paths with `B - Z → -∞`, the package's dual output is `queueR Z B`. -/
private theorem half_sub_futurePitman_eq_queueR {Z B : C(ℝ, ℝ)} (hZ : Z 0 = 0) (hB : B 0 = 0)
    (hd : FutureDecay (B - Z)) :
    (1 / 2 : ℝ) • (B + Z - PathLaws.DL.extendedFuturePitman (Z - B)) = queueR Z B := by
  have h := half_add_futurePitman_eq_queueD hZ hB hd
  have hs := queueD_add_queueR Z B
  ext t
  have h1 := congrArg (fun f : C(ℝ, ℝ) => f t) h
  have h2 := congrArg (fun f : C(ℝ, ℝ) => f t) hs
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    smul_eq_mul] at h1 h2 ⊢
  linarith

/-- The queueing pair map `(B, Z) ↦ (D(Z, B), R(Z, B))` (service first). -/
@[expose] noncomputable def queuePair (p : C(ℝ, ℝ) × C(ℝ, ℝ)) : C(ℝ, ℝ) × C(ℝ, ℝ) :=
  (queueD p.2 p.1, queueR p.2 p.1)

theorem measurable_queuePair : Measurable queuePair :=
  (measurable_queueD.comp measurable_swap).prodMk (measurable_queueR.comp measurable_swap)

private theorem burke_pair_unit {a b : ℝ} (hab : a < b) :
    ((bmLaw 1 a).prod (bmLaw 1 b)).map queuePair = (bmLaw 1 b).prod (bmLaw 1 a) := by
  set P := (bmLaw 1 a).prod (bmLaw 1 b)
  have hA : PathLaws.is_two_sided_brownian_with_drift Prod.fst P 1 a :=
    (isBM_iff_map_eq one_pos).2 ⟨measurable_fst.aemeasurable, by
      rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hB : PathLaws.is_two_sided_brownian_with_drift Prod.snd P 1 b :=
    (isBM_iff_map_eq one_pos).2 ⟨measurable_snd.aemeasurable, by
      rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hi : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, (isBM_iff_map_eq one_pos).1 hA |>.2,
      (isBM_iff_map_eq one_pos).1 hB |>.2]
    exact Measure.map_id
  obtain ⟨h1, h2, h12⟩ := PathLaws.DL.positive_root_output_brownian_pair P Prod.fst Prod.snd
    a b hab hA hB hi
  obtain ⟨hm1, hmap1⟩ := (isBM_iff_map_eq one_pos).1 h1
  obtain ⟨hm2, hmap2⟩ := (isBM_iff_map_eq one_pos).1 h2
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hm2 hm1).1 h12.symm
  rw [hmap1, hmap2] at hjoint
  rw [← hjoint]
  refine Measure.map_congr ?_
  have hfst : ∀ᵐ p ∂P, p.1 0 = 0 ∧ HasSlope p.1 a :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_bmLaw_zero one_pos).and (ae_bmLaw_hasSlope one_pos))
  have hsnd : ∀ᵐ p ∂P, p.2 0 = 0 ∧ HasSlope p.2 b :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_bmLaw_zero one_pos).and (ae_bmLaw_hasSlope one_pos))
  filter_upwards [hfst, hsnd] with p hp1 hp2
  have hd : FutureDecay (p.1 - p.2) := hp2.2.futureDecay_sub hp1.2 hab
  simp only [queuePair, ← half_add_futurePitman_eq_queueD hp2.1 hp1.1 hd,
    ← half_sub_futurePitman_eq_queueR hp2.1 hp1.1 hd]

/-- **Two-line Brownian Burke theorem** (SS23b Theorem C.2 = [OY01, Theorem 4]), node SH2:
for independent Brownian service `B` (drift `a`) and arrivals `Z` (drift `b > a`), diffusion
coefficient `v > 0`, the pair `(D(Z, B), R(Z, B))` is a pair of independent Brownian motions with
drifts `(b, a)`. -/
theorem burke_pair {v : ℝ≥0} (hv : 0 < v) {a b : ℝ} (hab : a < b) :
    ((bmLaw v a).prod (bmLaw v b)).map queuePair = (bmLaw v b).prod (bmLaw v a) := by
  set c := Real.sqrt v
  have hc : 0 < c := Real.sqrt_pos.2 (by exact_mod_cast hv)
  set S : C(ℝ, ℝ) → C(ℝ, ℝ) := fun f => c • f
  have hS : Measurable S := (continuous_const_smul c).measurable
  have hab' : a / c < b / c := div_lt_div_of_pos_right hab hc
  rw [← map_smul_bmLaw hv (m := a), ← map_smul_bmLaw hv (m := b),
    Measure.map_prod_map _ _ hS hS, Measure.map_map measurable_queuePair (hS.prodMap hS),
    Measure.map_prod_map _ _ hS hS, ← burke_pair_unit hab',
    Measure.map_map (hS.prodMap hS) measurable_queuePair]
  refine Measure.map_congr ?_
  have hfst : ∀ᵐ p ∂((bmLaw 1 (a / c)).prod (bmLaw 1 (b / c))), HasSlope p.1 (a / c) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_bmLaw_hasSlope one_pos)
  have hsnd : ∀ᵐ p ∂((bmLaw 1 (a / c)).prod (bmLaw 1 (b / c))), HasSlope p.2 (b / c) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_bmLaw_hasSlope one_pos)
  filter_upwards [hfst, hsnd] with p hp1 hp2
  have hd : FutureDecay (p.1 - p.2) := hp2.futureDecay_sub hp1 hab'
  simp only [Function.comp_apply, Prod.map, queuePair, S, queueD_smul _ _ hc hd,
    queueR_smul _ _ hc hd]

end KPZIdentification.StationaryHorizon
