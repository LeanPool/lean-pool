/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Anchor.Reanchor
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.GridBrownian
import LeanPool.KPZDirectedLandscape.Brownian.Grid.Restriction

/-! The frozen grid is the diffusion-two grid at zero. Translating a finite grid
and its anchor preserves its cell lengths and the sampled heights. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem rootVariance_eq (J : Finset ℝ) (x : J) :
    gridIncrementVariance J x = Brownian.gridIncrementVariance 2 0 J x := by
  classical
  have hp : (J.filter fun y => 0 < (x : ℝ) * y ∧ |y| < |(x : ℝ)|) =
      J.filter (fun y => (y - 0) * ((x : ℝ) - 0) > 0 ∧ |y - 0| < |(x : ℝ) - 0|) := by
    simp only [sub_zero, mul_comm]
  have hm : (insert (0 : ℝ) ((J.filter fun y => 0 < (x : ℝ) * y ∧
      |y| < |(x : ℝ)|).image abs)).max' (Finset.insert_nonempty _ _) =
      Brownian.gridPredecessorDistance 0 J x := by
    unfold Brownian.gridPredecessorDistance
    dsimp only
    apply le_antisymm <;> apply Finset.max'_subset <;>
      simp only [hp, sub_zero, Finset.Subset.rfl]
  apply NNReal.eq
  change (Real.toNNReal (2 * (|(x : ℝ)| - _)) : ℝ) = _
  rw [hm]
  change ((Real.toNNReal (2 * (|(x : ℝ)| - Brownian.gridPredecessorDistance 0 J x))) : ℝ) =
    (2 : ℝ) * (|(x : ℝ) - 0| - Brownian.gridPredecessorDistance 0 J x)
  rw [sub_zero]
  exact Real.coe_toNNReal _ (by
    have h := (Brownian.gridIncrementVariance 2 0 J x).val_nonneg
    change 0 ≤ ((2 : ℝ≥0) : ℝ) * (|(x : ℝ) - 0| - _) at h
    simpa using h)

theorem recenter_rootGridGaussian_eq (J : Finset ℝ) :
    gridGaussian J = Brownian.gridGaussian 2 0 J := by
  simp only [gridGaussian, Brownian.gridGaussian, rootVariance_eq]

theorem recenter_rootGridBrownian_eq (J : Finset ℝ) (w : J → ℝ) (x : J) :
    gridBrownian J w x = Brownian.gridBrownian 0 J w x := by
  simp only [gridBrownian, Brownian.gridBrownian, sub_zero, mul_comm]

/-- Site bijection associated to translating a grid by `-a`. -/
noncomputable def recenterGridEquiv (a : ℝ) (J : Finset ℝ) :
    J ≃ ↥(J.image fun y => y - a) where
  toFun y := ⟨y.val - a, Finset.mem_image_of_mem _ y.property⟩
  invFun y := ⟨y.val + a, by
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp y.property
    rw [← he, sub_add_cancel]
    exact ht⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_right _ _)

private theorem translatedVariance_eq (a : ℝ) (J : Finset ℝ) (x : J) :
    Brownian.gridIncrementVariance 2 0 _ (recenterGridEquiv a J x) =
      Brownian.gridIncrementVariance 2 a J x := by
  classical
  let e := recenterGridEquiv a J
  have hsets :
      ((J.image fun y => y - a).filter (fun y =>
        (y - 0) * (((e x : ℝ)) - 0) > 0 ∧ |y - 0| < |((e x : ℝ)) - 0|)).image
          (fun y => |y - 0|) =
      (J.filter fun y => (y - a) * ((x : ℝ) - a) > 0 ∧ |y - a| < |(x : ℝ) - a|).image
          (fun y => |y - a|) := by
    ext z
    simp only [e, recenterGridEquiv, Equiv.coe_fn_mk, sub_zero, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, h⟩, he⟩
      exact ⟨y, ⟨hy, h⟩, he⟩
    · rintro ⟨y, ⟨hy, h⟩, he⟩
      exact ⟨y - a, ⟨⟨y, hy, rfl⟩, h⟩, he⟩
  apply NNReal.eq
  change 2 * (|((e x : ℝ)) - 0| - Brownian.gridPredecessorDistance 0 _ (e x)) =
    2 * (|(x : ℝ) - a| - Brownian.gridPredecessorDistance a J x)
  have he : (e x : ℝ) - 0 = (x : ℝ) - a := sub_zero _
  rw [he]
  congr 2
  unfold Brownian.gridPredecessorDistance
  dsimp only
  apply le_antisymm <;> apply Finset.max'_subset <;> simp only [hsets, Finset.Subset.rfl]

private theorem translatedHeights_eq (a z : ℝ) (J : Finset ℝ) (w : J → ℝ) (x : J) :
    Brownian.gridHeights 0 0 z _
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (recenterGridEquiv a J) w)
        (recenterGridEquiv a J x) = Brownian.gridHeights a 0 z J w x := by
  classical
  simp only [Brownian.gridHeights, zero_mul, add_zero, Brownian.gridBrownian]
  congr 1
  symm
  apply Fintype.sum_equiv (recenterGridEquiv a J)
  intro y
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp only [recenterGridEquiv, Equiv.coe_fn_mk, sub_zero]

/-- Transport the Lebesgue height law under a simultaneous translation of sites and anchor. -/
theorem recenter_gridLebesgue_translate (a : ℝ) (J : Finset ℝ) :
    (Brownian.gridLebesgue a J).map
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (recenterGridEquiv a J)) =
      Brownian.gridLebesgue 0 (J.image fun y => y - a) := by
  classical
  let K := J.image fun y => y - a
  let e := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (recenterGridEquiv a J)
  have hG : (Brownian.gridGaussian 2 a J).map e = Brownian.gridGaussian 2 0 K := by
    simp only [Brownian.gridGaussian]
    simp_rw [← translatedVariance_eq a J]
    exact Measure.pi_map_piCongrLeft (recenterGridEquiv a J)
      (fun x : K => gaussianReal 0 (Brownian.gridIncrementVariance 2 0 K x))
  let : IsProbabilityMeasure (Brownian.gridGaussian 2 a J) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : J =>
      gaussianReal 0 (Brownian.gridIncrementVariance 2 a J j)))
  have hp : (volume : Measure ℝ).prod (Brownian.gridGaussian 2 0 K) =
      ((volume : Measure ℝ).prod (Brownian.gridGaussian 2 a J)).map (Prod.map id e) := by
    rw [← hG]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (volume : Measure ℝ) (Brownian.gridGaussian 2 a J)
        measurable_id e.measurable)
  change (((volume : Measure ℝ).prod (Brownian.gridGaussian 2 a J)).map
    (fun p => Brownian.gridHeights a 0 p.1 J p.2)).map e =
    ((volume : Measure ℝ).prod (Brownian.gridGaussian 2 0 K)).map
      (fun p => Brownian.gridHeights 0 0 p.1 K p.2)
  rw [Measure.map_map e.measurable (Brownian.measurable_gridHeights_joint _ _)]
  rw [hp]
  rw [Measure.map_map (Brownian.measurable_gridHeights_joint 0 K)
    (show Measurable (Prod.map id e) from measurable_id.prodMap e.measurable)]
  congr 1
  funext p y
  obtain ⟨x, rfl⟩ := (recenterGridEquiv a J).surjective y
  change e (Brownian.gridHeights a 0 p.1 J p.2) (recenterGridEquiv a J x) =
    Brownian.gridHeights 0 0 p.1 K (e p.2) (recenterGridEquiv a J x)
  dsimp only [e]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  exact (translatedHeights_eq a p.1 J p.2 x).symm

private theorem gridLebesgue_as_height_sum (a : ℝ) (J : Finset ℝ) :
    Brownian.gridLebesgue a J = (volume.prod (Brownian.gridLaw 2 a 0 J)).map
      (fun p : ℝ × (J → ℝ) => fun x => p.1 + p.2 x) := by
  let μ := Brownian.gridGaussian 2 a J
  let H := Brownian.gridHeights a 0 0 J
  let A (p : ℝ × (J → ℝ)) (x : J) := p.1 + p.2 x
  let : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : J =>
      gaussianReal 0 (Brownian.gridIncrementVariance 2 a J j)))
  have hH : Measurable H := Brownian.measurable_gridHeights a 0 0 J
  have hA : Measurable A :=
    .of_eval fun x => measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  have hp := Measure.map_prod_map (volume : Measure ℝ) μ measurable_id hH
  rw [Measure.map_id] at hp
  change ((volume : Measure ℝ).prod μ).map _ = (volume.prod (μ.map H)).map A
  rw [hp, Measure.map_map hA (measurable_id.prodMap hH)]
  congr 1
  funext p x
  change Brownian.gridHeights a 0 p.1 J p.2 x = p.1 + Brownian.gridHeights a 0 0 J p.2 x
  simp only [Brownian.gridHeights, zero_mul, add_zero, zero_add]

/-- Restrict a Lebesgue Brownian sample to a finite subgrid. -/
theorem recenter_gridLebesgue_restrict (a : ℝ) {I J : Finset ℝ} (h : I ⊆ J) :
    (Brownian.gridLebesgue a J).map (fun b (x : I) => b ⟨x, h x.property⟩) =
      Brownian.gridLebesgue a I := by
  let restrict (b : J → ℝ) (x : I) := b ⟨x, h x.property⟩
  let A (K : Finset ℝ) (p : ℝ × (K → ℝ)) (x : K) := p.1 + p.2 x
  have hmA (K : Finset ℝ) : Measurable (A K) :=
    .of_eval fun x => measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  have hr : Measurable restrict := .of_eval fun _ => measurable_pi_apply _
  let : IsProbabilityMeasure (Brownian.gridGaussian 2 a J) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : J =>
      gaussianReal 0 (Brownian.gridIncrementVariance 2 a J j)))
  let : IsProbabilityMeasure (Brownian.gridLaw 2 a 0 J) :=
    inferInstanceAs (IsProbabilityMeasure ((Brownian.gridGaussian 2 a J).map
      (Brownian.gridHeights a 0 0 J)))
  have hp := Measure.map_prod_map (volume : Measure ℝ) (Brownian.gridLaw 2 a 0 J) measurable_id hr
  rw [Measure.map_id, Brownian.gridLaw_restrict 2 a 0 h] at hp
  rw [gridLebesgue_as_height_sum, gridLebesgue_as_height_sum]
  change ((volume.prod (Brownian.gridLaw 2 a 0 J)).map (A J)).map restrict =
    (volume.prod (Brownian.gridLaw 2 a 0 I)).map (A I)
  rw [hp, Measure.map_map (hmA I) (measurable_id.prodMap hr), Measure.map_map hr (hmA J)]
  rfl

end KPZDirectedLandscape.KPZFixedPoint
