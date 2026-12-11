/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofQuantileInverse
public import LeanPool.FermiWindowDepletion.C181Broader.MixedQuantileRigidity
import all LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofQuantileOrder
import all LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofQuantileExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical Midpoint Quantile Comparison -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Pointwise Topology
namespace C181Broader

private theorem lowerCut_interior {r p q : ℝ} (r0 : 0 < r)
    (p0 : p ∈ Ioo (0 : ℝ) 1) (q0 : q ∈ Ioo (0 : ℝ) 1) :
    lowerCut r p q ∈ Ioo (0 : ℝ) 1 := by
  have p1 := (Real.rpow_lt_one_iff' p0.1.le r0).2 p0.2
  have q1 := (Real.rpow_lt_one_iff' q0.1.le r0).2 q0.2
  have u0 := half_pos (add_pos (Real.rpow_pos_of_pos p0.1 r) (Real.rpow_pos_of_pos q0.1 r))
  have u1 : (p^r + q^r) / 2 < 1 := by linarith only [p1, q1]
  exact ⟨Real.rpow_pos_of_pos u0 _, (Real.rpow_lt_one_iff' u0.le (inv_pos.mpr r0)).2 u1⟩

private theorem complement_cut {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) (t : ℝ) :
    roofCutMass K (-u) (-t) = volume.real K - roofCutMass K u t := by
  let μ : Measure ((Fin d → ℝ) × ℝ) := volume.restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr kc.measure_ne_top
  have a : ∀ᵐ x ∂(volume : Measure ((Fin d → ℝ) × ℝ)), u x ≠ t := by
    rw [ae_iff];simpa only [not_not, Set.preimage, mem_singleton_iff] using
      roof_projection_atom_free u onto t
  have eq : ((-u) ⁻¹' Iic (-t)) =ᵐ[μ] (u ⁻¹' Iic t)ᶜ := by
    filter_upwards [a.filter_mono (ae_mono (Measure.restrict_le_self : μ ≤ volume))] with x ne
    change (-u x ≤ -t) ↔ (¬u x ≤ t)
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h ne.symm, le_of_lt⟩
  have totals := measureReal_add_measureReal_compl (μ:=μ) (u.continuous.measurable
    (measurableSet_Iic (a:=t)))
  rw [← measureReal_congr eq] at totals
  change roofCutMass K u t + roofCutMass K (-u) (-t) = (volume.restrict K).real univ at totals
  rw [measureReal_restrict_apply_univ] at totals
  linarith only [totals]

private theorem opposite_surject {d : ℕ} {u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ} (onto : Function.Surjective
  u) :
    Function.Surjective (-u) := fun y => by
  obtain ⟨x, h⟩ := onto (-y)
  exact ⟨x, by change -(u x)=y;rw [h, neg_neg]⟩

private theorem quantile_flip {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K)
    (kn : K.Nonempty) (cv : Convex ℝ K) (one : volume.real K = 1) (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ)
    (onto : Function.Surjective u) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    roofQuantile K (-u) (1-p) = -roofQuantile K u p := by
  have p0 : p ∈ Icc (0 : ℝ) (volume.real K) := by rw [one]; exact ⟨hp.1.le, hp.2.le⟩
  have opp : 1-p ∈ Ioo (0 : ℝ) (volume.real K) := by rw [one];constructor <;> linarith only
    [hp.1, hp.2]
  have hit := roofQuantile_hits K kc kn u onto p p0
  have flip := complement_cut K kc u onto (roofQuantile K u p)
  rw [one, hit] at flip
  have iff := roofQuantile_order K kc kn cv (-u) (opposite_surject onto) opp (-roofQuantile K u p)
  exact le_antisymm (iff.1.2 flip.ge) (iff.2.2 flip.le)

private theorem actual_mixed_lower {d : ℕ} (X Y Z : Set ((Fin d → ℝ) × ℝ))
    (xc : IsCompact X) (yc : IsCompact Y) (zc : IsCompact Z) (xn : X.Nonempty) (yn : Y.Nonempty)
    (zn : Z.Nonempty) (zv : Convex ℝ Z) (ox : volume.real X = 1) (oy : volume.real Y = 1) (oz :
      volume.real Z = 1)
    (inc : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ⊆ Z) (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto :
      Function.Surjective u)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    2 * roofQuantile Z u (lowerCut ((d : ℝ) + 1)⁻¹ p q) ≤ roofQuantile X u p + roofQuantile Y u q
      := by
  let x := roofQuantile X u p
  let y := roofQuantile Y u q
  let t := (x + y) / 2
  let r := ((d : ℝ) + 1)⁻¹
  have rp : 0 < r := by dsimp only [r];positivity
  have lx : roofCutMass X u x = p := by
    apply roofQuantile_hits X xc xn u onto p
    rw [ox]
    exact ⟨hp.1.le, hp.2.le⟩
  have ly : roofCutMass Y u y = q := by
    apply roofQuantile_hits Y yc yn u onto q
    rw [oy]
    exact ⟨hq.1.le, hq.2.le⟩
  have ic : (1 / 2 : ℝ) • lowBody X u x + (1 / 2 : ℝ) • lowBody Y u y ⊆ lowBody Z u t := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨inc (add_mem_add ⟨s, hs.1, rfl⟩ ⟨v, hv.1, rfl⟩), ?_⟩
    change u ((1 / 2 : ℝ) • s + (1 / 2 : ℝ) • v) ≤ (x + y) / 2
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith only [show u s ≤ x from hs.2, show u v ≤ y from hv.2]
  have weak := actual_weighted_roof_volume_BM (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    _ _ _ (compact_low xc u x) (compact_low yc u y) (compact_low zc u t)
    (by rw [lowMass, lx];exact hp.1) (by rw [lowMass, ly];exact hq.1) ic
  simp only [lowMass, lx, ly] at weak
  have mid : 0 ≤ (p^r + q^r) / 2 := div_nonneg (add_nonneg (Real.rpow_nonneg hp.1.le _)
    (Real.rpow_nonneg hq.1.le _)) (by norm_num)
  have lower : (p^r + q^r) / 2 ≤ (roofCutMass Z u t)^r := by linarith only [weak]
  have h := Real.rpow_le_rpow mid lower (inv_pos.mpr rp).le
  rw [Real.rpow_rpow_inv (show 0 ≤ roofCutMass Z u t from ENNReal.toReal_nonneg) rp.ne'] at h
  have p0 : lowerCut r p q ∈ Ioo (0 : ℝ) (volume.real Z) := by
    rw [oz]
    exact lowerCut_interior rp hp hq
  have qr := (roofQuantile_order Z zc zn zv u onto p0 t).1.mpr h
  change 2 * roofQuantile Z u (lowerCut r p q) ≤ x + y
  dsimp only [t] at qr
  linarith only [qr]

/-- Both quantified probes of the equality argument come from the ACTUAL
three equal-volume midpoint bodies, their positive normalized volumes, and
the weak BM theorem on actual sublevel sets. -/
theorem actual_midpoint_quantile_cuts {d : ℕ} (X Y Z : Set ((Fin d → ℝ) × ℝ))
    (xc : IsCompact X) (yc : IsCompact Y) (zc : IsCompact Z) (xn : X.Nonempty) (yn : Y.Nonempty)
    (zn : Z.Nonempty) (xv : Convex ℝ X) (yv : Convex ℝ Y) (zv : Convex ℝ Z)
    (ox : volume.real X = 1) (oy : volume.real Y = 1) (oz : volume.real Z = 1)
    (inc : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ⊆ Z) (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto :
      Function.Surjective u)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    let r := ((d : ℝ) + 1)⁻¹
    2 * roofQuantile Z u (lowerCut r p q) ≤ roofQuantile X u p + roofQuantile Y u q ∧
    roofQuantile X u p + roofQuantile Y u q ≤ 2 * roofQuantile Z u (upperCut r p q) := by
  let r := ((d : ℝ) + 1)⁻¹
  have rp : 0 < r := by dsimp only [r];positivity
  have inv {p : ℝ} (h : p ∈ Ioo (0 : ℝ) 1) : 1 - p ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith only [h.1, h.2]
  have a := actual_mixed_lower X Y Z xc yc zc xn yn zn zv ox oy oz inc u onto hp hq
  have b := actual_mixed_lower X Y Z xc yc zc xn yn zn zv ox oy oz inc (-u) (opposite_surject
    onto) (inv hp) (inv hq)
  have l := lowerCut_interior rp (inv hp) (inv hq)
  have z := quantile_flip Z zc zn zv oz u onto (inv l)
  rw [quantile_flip X xc xn xv ox u onto hp, quantile_flip Y yc yn yv oy u onto hq] at b
  rw [show 1-(1-lowerCut r (1-p) (1-q))=lowerCut r (1-p) (1-q) by ring] at z
  change 2 * roofQuantile Z (-u) (lowerCut r (1-p) (1-q)) ≤ _ at b
  rw [z] at b
  refine ⟨a, ?_⟩
  unfold upperCut
  linarith only [b]

end C181Broader
