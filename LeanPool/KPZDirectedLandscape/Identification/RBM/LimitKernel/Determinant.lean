/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Defs
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.KernelEq
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.Translation
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# NQR's Fredholm determinant (3.2) is `mqrCdf`

The reflection `(i,u) ↦ (i,−u)` carries counting ⊗ Lebesgue measure on `{u ≤ −a_i}` to the host's
`fredholmMeasure a` on `{u > a_i}` (the boundary is null), and turns NQR's kernel into the
transposed MQR kernel, so every term of the two Fredholm series agrees. For a finite wedge with
sites on both sides, NQR's shifted formula agrees with `mqrCdf` by the host's translation
invariance `mqrCdf_translate`.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

instance nqrFredholmMeasure_sigmaFinite {m : ℕ} (a : Fin m → ℝ) :
    SigmaFinite (nqrFredholmMeasure a) := by
  unfold nqrFredholmMeasure
  infer_instance

/-- The reflection `(i,u) ↦ (i,−u)` of the observation space. -/
@[expose] noncomputable def nqrReflect (m : ℕ) : Fin m × ℝ ≃ᵐ Fin m × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.neg ℝ)

theorem nqrReflect_apply {m : ℕ} (p : Fin m × ℝ) : nqrReflect m p = (p.1, -p.2) := rfl

/-- The reflection on `k`-tuples. -/
@[expose] noncomputable def nqrReflectTuple (m k : ℕ) : (Fin k → Fin m × ℝ) ≃ᵐ (Fin k → Fin m × ℝ)
  :=
  MeasurableEquiv.piCongrRight fun _ => nqrReflect m

private theorem nqr_map_count_prod_volume (m : ℕ) :
    (Measure.count.prod volume : Measure (Fin m × ℝ)).map (nqrReflect m) =
      Measure.count.prod volume := by
  have he : (nqrReflect m : Fin m × ℝ → Fin m × ℝ) = Prod.map id Neg.neg := rfl
  rw [he, ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
    Measure.map_neg_eq_self]

private theorem nqr_boundary_null {m : ℕ} (a : Fin m → ℝ) :
    (Measure.count.prod volume : Measure (Fin m × ℝ)) {p | p.2 = a p.1} = 0 := by
  have hmeas : MeasurableSet {p : Fin m × ℝ | p.2 = a p.1} :=
    measurableSet_eq_fun measurable_snd
      ((Measurable.of_discrete : Measurable a).comp measurable_fst)
  rw [Measure.prod_apply hmeas]
  have hslice (i : Fin m) : (volume : Measure ℝ) (Prod.mk i ⁻¹' {p | p.2 = a p.1}) = 0 := by
    have : Prod.mk i ⁻¹' {p : Fin m × ℝ | p.2 = a p.1} = {a i} := by
      ext u
      simp
    rw [this, Real.volume_singleton]
  simp only [hslice, MeasureTheory.lintegral_zero]

theorem measurePreserving_nqrReflect {m : ℕ} (a : Fin m → ℝ) :
    MeasurePreserving (nqrReflect m) (nqrFredholmMeasure a) (fredholmMeasure a) := by
  refine ⟨(nqrReflect m).measurable, ?_⟩
  have hpre : {p : Fin m × ℝ | p.2 ≤ -a p.1} = nqrReflect m ⁻¹' {p | a p.1 ≤ p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, nqrReflect_apply]
    exact le_neg
  have hae : {p : Fin m × ℝ | a p.1 ≤ p.2} =ᵐ[Measure.count.prod volume]
      {p | a p.1 < p.2} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nqr_boundary_null a)] with p hp
    apply propext
    have hp' : ¬p.2 = a p.1 := hp
    show a p.1 ≤ p.2 ↔ a p.1 < p.2
    exact ⟨fun hle => lt_of_le_of_ne hle fun he => hp' he.symm, le_of_lt⟩
  unfold nqrFredholmMeasure fredholmMeasure
  rw [hpre, ← (nqrReflect m).restrict_map, nqr_map_count_prod_volume,
    Measure.restrict_congr_set hae]

theorem measurePreserving_nqrReflectTuple {m : ℕ} (a : Fin m → ℝ) (k : ℕ) :
    letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
    MeasurePreserving (nqrReflectTuple m k) (Fredholm.tupleMeasure (nqrFredholmMeasure a) k)
      (Fredholm.tupleMeasure (fredholmMeasure a) k) :=
  letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
  measurePreserving_pi _ _ fun _ => measurePreserving_nqrReflect a

theorem minor_nqrLimitKernel {m k : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (hx : StrictMono x) (z : Fin k → Fin m × ℝ) :
    Fredholm.minor (nqrLimitKernel h t x) z =
      Fredholm.minor (mqrExtendedKernel h t x hx) (nqrReflectTuple m k z) := by
  unfold Fredholm.minor
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply,
    nqrLimitKernel_eq_mqrExtendedKernel h hh t x hx]
  rfl

/-- NQR's Fredholm determinant (3.2) of `K^FP` for a one-sided finite wedge is `mqrCdf`. -/
theorem nqrFpCdf_eq_mqrCdf {m : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (hx : StrictMono x) (a : Fin m → ℝ) :
    nqrFpCdf h t x a = mqrCdf h t x hx a := by
  let : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
  unfold nqrFpCdf nqrFredholmSeries mqrCdf
  congr 1
  funext k
  congr 1
  simp_rw [minor_nqrLimitKernel h hh t x hx]
  exact (measurePreserving_nqrReflectTuple a k).integral_comp'
    (fun z => Fredholm.minor (mqrExtendedKernel h t x hx) z)

/-- NQR's kernel is admissible on `{u ≤ −a_i}`: its Fredholm series converges absolutely. -/
theorem isAdmissible_nqrLimitKernel {m : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (hx : StrictMono x) (a : Fin m → ℝ) :
    Fredholm.IsAdmissible (nqrFredholmMeasure a) (nqrLimitKernel h t x) := by
  let : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
  have hhost := KPZFixedPoint.isAdmissible_mqrExtendedKernel h t x hx a
  have hminor (k : ℕ) : Fredholm.minor (k := k) (nqrLimitKernel h t x) =
      Fredholm.minor (mqrExtendedKernel h t x hx) ∘ nqrReflectTuple m k :=
    funext (minor_nqrLimitKernel h hh t x hx)
  constructor
  · intro k
    rw [hminor k, (measurePreserving_nqrReflectTuple a k).integrable_comp_emb
      (nqrReflectTuple m k).measurableEmbedding]
    exact hhost.integrable_minor k
  · convert hhost.summable_abs_integrals using 3 with k
    rw [hminor k]
    exact (measurePreserving_nqrReflectTuple a k).integral_comp'
      (fun z => ‖Fredholm.minor (mqrExtendedKernel h t x hx) z‖)

/-- `nqrFpCdf` is the certified Fredholm determinant `det(I − χ̄_{−a} K^FP χ̄_{−a})`. -/
theorem nqrFpCdf_eq_detOneSub {m : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (hx : StrictMono x) (a : Fin m → ℝ) :
    nqrFpCdf h t x a =
      Fredholm.detOneSub ⟨nqrLimitKernel h t x, isAdmissible_nqrLimitKernel h hh t x hx a⟩ :=
  rfl

theorem nqrRightmost_sites_nonpos (h : FiniteWedge) :
    ∀ y : (KPZFixedPoint.rescaleWedge ⟨1, zero_lt_one⟩ (nqrRightmostSite h) 0 h).sites,
      y.val ≤ 0 := by
  intro y
  have hy : (y : ℝ) ∈ h.sites.image (fun z => z - nqrRightmostSite h) :=
    KPZFixedPoint.rescaleWedge_one_sites (nqrRightmostSite h) h ▸ y.property
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
  rw [← he, sub_nonpos]
  exact h.sites.le_max' z hz

/-- NQR (3.2) for any finite wedge (shifted to be one-sided) is `mqrCdf`. -/
theorem nqrFpCdfShifted_eq_mqrCdf {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ))
    (x : Fin m → ℝ) (hx : StrictMono x) (a : Fin m → ℝ) :
    nqrFpCdfShifted h t x a = mqrCdf h t x hx a := by
  rw [KPZFixedPoint.mqrCdf_translate h t (nqrRightmostSite h) x hx a]
  exact nqrFpCdf_eq_mqrCdf _ (nqrRightmost_sites_nonpos h) t _ _ a

end KPZIdentification.RBM.LimitKernel

end
