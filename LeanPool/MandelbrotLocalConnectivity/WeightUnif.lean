/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverFacts
public import LeanPool.MandelbrotLocalConnectivity.Surface

/-!
# The uniformization of the structure pulled back by `F^n` ([Jas26a, Section 2.3(c), Lemma 2.3])

"`ϕ` is holomorphic for the structure `σ'` it pulls back, and the identity from `S'` to `(S', σ')`
is `κ`-quasiconformal." Here `ϕ = F^n` on `V = F^{-n}(U)` for a planar
pair, and `σ'` is uniformized by a homeomorphism `w` of the plane: `F^n = G ∘ w` on the plane, `G`
is holomorphic on `w(V)`, and off the finite set `C` of critical points
of `F^n` in `V` the map `w` is smooth with positive Jacobian and dilatation at most `κ`.

* `exists_unif`: `w` exists. Hypothesis: `CoverFacts.SmoothMRMT`, ACCEPTED (measurable Riemann
  mapping theorem).
* `PullUnif.area`, `PullUnif.speed`: the area `Surf.AN` and the speeds of `Surf.spd` in `w(V)`.
* `PullUnif.metric`: a metric `r` on `w(V)` gives a metric on `V` with the same area and the same
  lengths.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ContDiff

noncomputable section
namespace MLC.WeightUnif

/--
`w` uniformizes the structure pulled back by `g` on `V`: `g = G ∘ w`, `G` is holomorphic on
`w(V)`, and off the finite set `C` the map `w` is smooth with positive
Jacobian and dilatation at most `κ`, and `G' ≠ 0` on `w(V \ C)`. -/
structure PullUnif (g : ℂ → ℂ) (V C : Set ℂ) (κ : ℝ) (w : ℂ ≃ₜ ℂ) (G : ℂ → ℂ) : Prop where
  op : IsOpen V
  fin : C.Finite
  smooth : ContDiff ℝ ∞ g
  eq : ∀ z, G (w z) = g z
  hol : DifferentiableOn ℂ G (w '' V)
  sm : ContDiffOn ℝ ∞ w (V \ C)
  jac : ∀ z ∈ V \ C, 0 < (fderiv ℝ w z).det
  dil : ∀ z ∈ V \ C, ‖fderiv ℝ w z‖ ^ 2 ≤ κ * (fderiv ℝ w z).det
  ne : ∀ z ∈ V \ C, deriv G (w z) ≠ 0

/-- the critical points of a smooth map with positive Jacobian off a finite set -/
theorem exists_unif_of (hM : CoverFacts.SmoothMRMT) {g : ℂ → ℂ} {V C : Set ℂ} {κ : ℝ}
    (hκ : 1 ≤ κ) (hV : IsOpen V) (hC : C.Finite) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ z ∈ V \ C, 0 < (fderiv ℝ g z).det)
    (hq : ∀ z ∈ V \ C, ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (fderiv ℝ g z).det) :
    ∃ w G, PullUnif g V C κ w G :=
  by
  have hO : IsOpen (V \ C) := hV.sdiff hC.isClosed
  obtain ⟨w, w1, w2, w3⟩ :=
    hM κ (V \ C) g hκ hO hg.contDiffOn fun z hz => ⟨hd z hz, hq z hz⟩
  have hO' : IsOpen (w '' (V \ C)) := w.isOpenMap _ hO
  have hGc : Continuous fun u => g (w.symm u) := hg.continuous.comp w.symm.continuous
  refine
    ⟨w, fun u => g (w.symm u), hV, hC, hg, fun z => by simp, ?_, w1, fun z hz =>
      (w2 z hz).1, fun z hz => (w2 z hz).2, fun z hz h0 => ?_⟩
  · -- removable singularities
    rintro _ ⟨z, hz, rfl⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : (V \ (C \ { z })) ∈ 𝓝 z :=
      (hV.sdiff (hC.subset sdiff_subset).isClosed).mem_nhds ⟨hz, fun h => h.2 rfl⟩
    have h2 : w '' (V \ (C \ { z })) ∈ 𝓝 (w z) := w.isOpenMap.image_mem_nhds h1
    refine
      ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff h2).1
            ⟨?_, hGc.continuousAt⟩).differentiableAt
        h2
    refine w3.mono ?_
    rintro _ ⟨⟨y, hy, rfl⟩, hne⟩
    exact
      ⟨y,
        ⟨hy.1, fun h =>
          hy.2 ⟨h, fun h' => hne (by rw [mem_singleton_iff] at h' ⊢; rw [h'])⟩⟩,
        rfl⟩
  · -- `G' ≠ 0`
    have h1 : HasDerivAt (fun u => g (w.symm u)) 0 (w z) :=
      h0 ▸ ((w3 _ ⟨z, hz, rfl⟩).differentiableAt (hO'.mem_nhds ⟨z, hz, rfl⟩)).hasDerivAt
    have h2 : HasFDerivAt w (fderiv ℝ w z) z :=
      ((w1.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h3 := (h1.hasFDerivAt.restrictScalars ℝ).comp z h2
    have h4 : fderiv ℝ g z = 0 :=
      by
      have h5 : ((fun u => g (w.symm u)) ∘ w) = g := by funext y; simp
      rw [h5] at h3; rw [h3.fderiv]; ext; simp
    have h6 := hd z hz
    rw [h4, Pseudo.det_eq] at h6
    simp at h6

namespace PullUnif
variable {g : ℂ → ℂ} {V C : Set ℂ} {κ : ℝ} {w : ℂ ≃ₜ ℂ} {G : ℂ → ℂ} (P : PullUnif g V C κ w G)
include P

/-- the form without `G`: `g ∘ w⁻¹` is holomorphic on `w(V)` -/
lemma hol' : DifferentiableOn ℂ (fun u => g (w.symm u)) (w '' V) :=
  P.hol.congr fun u _ => by rw [← P.eq, w.apply_symm_apply]

lemma opC : IsOpen (V \ C) := P.op.sdiff P.fin.isClosed

lemma hasF {z : ℂ} (hz : z ∈ V \ C) : HasFDerivAt w (fderiv ℝ w z) z :=
  ((P.sm.contDiffAt (P.opC.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

/-- the chain rule -/
lemma chain {z : ℂ} (hz : z ∈ V \ C) :
    fderiv ℝ g z =
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G (w z))).restrictScalars ℝ).comp
        (fderiv ℝ w z) :=
  by
  have h1 : HasDerivAt G (deriv G (w z)) (w z) :=
    ((P.hol _ ⟨z, hz.1, rfl⟩).differentiableAt
        ((w.isOpenMap _ P.op).mem_nhds ⟨z, hz.1, rfl⟩)).hasDerivAt
  have h2 := (h1.hasFDerivAt.restrictScalars ℝ).comp z (P.hasF hz)
  have h3 : G ∘ w = g := funext P.eq
  rw [h3] at h2; exact h2.fderiv

/-- **the speed** of a vector, in the metric pulled back by `g` and in `w(V)` -/
lemma speed {z : ℂ} (hz : z ∈ V \ C) (v : ℂ) : ‖fderiv ℝ g z v‖ = ‖deriv G (w z)‖ * ‖fderiv ℝ w z
    v‖ := by
  rw [P.chain hz]; simp [mul_comm]

lemma det {z : ℂ} (hz : z ∈ V \ C) :
    (fderiv ℝ g z).det = ‖deriv G (w z)‖ ^ 2 * (fderiv ℝ w z).det := by
  rw [P.chain hz, Height.det_comp, Height.det_mul]

lemma ae_image : w '' V =ᵐ[volume] w '' (V \ C) := by
  rw [image_sdiff w.injective];
  exact (sdiff_null_ae_eq_self ((P.fin.image w).measure_zero volume)).symm

/-- **the area** pulled back by `g`, in `w(V)` -/
theorem area {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ y, ρ y ∂(Surf.AN g V) =
      ∫⁻ u in w '' V, ρ (w.symm u) * ENNReal.ofReal (‖deriv G u‖ ^ 2) :=
  by
  have hm : Measurable fun z => ENNReal.ofReal (fderiv ℝ g z).det :=
    by
    have h1 : Continuous fun z => fderiv ℝ g z := P.smooth.continuous_fderiv (by simp)
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [Pseudo.det_eq]
    fun_prop
  have hn : (V : Set ℂ) =ᵐ[volume] (V \ C : Set ℂ) :=
    (sdiff_null_ae_eq_self (P.fin.measure_zero volume)).symm
  rw [Surf.AN, lintegral_withDensity_eq_lintegral_mul _ hm hρ, setLIntegral_congr hn,
    setLIntegral_congr P.ae_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume P.opC.measurableSet
      (fun z hz => (P.hasF hz).hasFDerivWithinAt) w.injective.injOn]
  refine setLIntegral_congr_fun P.opC.measurableSet fun z hz => ?_
  simp only [Pi.mul_apply, Homeomorph.symm_apply_apply]
  rw [P.det hz, abs_of_pos (P.jac z hz), ENNReal.ofReal_mul (by positivity)]
  ring

/--
**Transfer of a metric** from `w(V)` to `V`: `ρ = (r ∘ w) / |G' ∘ w|` has the area of `r`, and the
`ρ`-length of a curve in `V`, in the metric pulled back by `g`, is
the `r`-length of its image under `w`. The points of the finite set `C` have to be avoided, or to
be negligible on the curve.
-/
theorem metric {r : ℂ → ℝ≥0∞} (hr : Measurable r) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y, ρ y ^ 2 ∂(Surf.AN g V) = ∫⁻ u in w '' V, r u ^ 2 ∧
          ∀ z ∈ V \ C,
            ∀ v,
              ρ z * ENNReal.ofReal ‖fderiv ℝ g z v‖ =
                r (w z) * ENNReal.ofReal ‖fderiv ℝ w z v‖ :=
  by
  have hm : Measurable fun z => r (w z) / ENNReal.ofReal ‖deriv G (w z)‖ :=
    (hr.comp w.continuous.measurable).div
      (ENNReal.measurable_ofReal.comp
        ((measurable_deriv G).comp w.continuous.measurable).norm)
  have h0 : ∀ z ∈ V \ C, ENNReal.ofReal ‖deriv G (w z)‖ ≠ 0 := fun z hz => by
    simpa using P.ne z hz
  refine ⟨_, hm, ?_, fun z hz v => ?_⟩
  · rw [P.area (hm.pow_const 2), setLIntegral_congr P.ae_image,
      setLIntegral_congr P.ae_image]
    refine setLIntegral_congr_fun (w.isOpenMap _ P.opC).measurableSet ?_
    rintro _ ⟨z, hz, rfl⟩
    simp only [Homeomorph.symm_apply_apply]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow,
      ENNReal.div_mul_cancel (h0 z hz) ENNReal.ofReal_ne_top]
  · rw [P.speed hz, ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc,
      ENNReal.div_mul_cancel (h0 z hz) ENNReal.ofReal_ne_top]

end PullUnif

/-! ## Planar pairs -/

variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {κ : ℝ} {N : ℕ}

/-- the critical points of `F^n` in `F^{-n}(U)` -/
def Cr (F : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : Set ℂ := {z ∈ F^[n] ⁻¹' U | (fderiv ℝ F^[n] z).det = 0}

/-- the critical points of `F^n` are the points whose orbit meets `x₀` before the time `n`
-/
lemma crit_iter (H : Height.PlanarPair F U x₀) {n : ℕ} {z : ℂ}
    (h : (fderiv ℝ F^[n] z).det = 0) : ∃ i < n, F^[i] z = x₀ :=
  by
  have hd : Differentiable ℝ F := H.smooth.differentiable (by simp)
  induction n with
  | zero => rw [Function.iterate_zero, fderiv_id] at h; simp [ContinuousLinearMap.det] at h
  | succ n
    ih =>
    rw [Function.iterate_succ', fderiv_comp z (hd _) (hd.iterate n z), Height.det_comp] at h
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨n, by omega, by by_contra h1; exact H.loc _ h1 h⟩
    · obtain ⟨i, hi, e⟩ := ih h; exact ⟨i, by omega, e⟩

lemma finite_Cr (H : Height.PlanarPair F U x₀) (n : ℕ) : (Cr F U n).Finite :=
  by
  have B : Surf.Dbl F x₀ := ⟨PlanarPairs.double_of_planarPair H⟩
  refine
    ((finite_lt_nat n).biUnion fun i _ => B.finite_pre (finite_singleton x₀) i).subset
      fun z hz => ?_
  obtain ⟨i, hi, e⟩ := crit_iter H hz.2
  exact mem_biUnion (show i ∈ {i | i < n} from hi) e

/--
**The uniformization of the structure pulled back by `F^n`** on `F^{-n}(U)`, `n ≤ N`. `hM`:
ACCEPTED (measurable Riemann mapping theorem), see its definition.
-/
theorem exists_unif (hM : CoverFacts.SmoothMRMT) (H : Height.PlanarPair F U x₀) (hκ : 1 ≤ κ)
    (hd : Height.DilLE F U N κ) {n : ℕ} (hn : n ≤ N) :
    ∃ w G, PullUnif F^[n] (F^[n] ⁻¹' U) (Cr F U n) κ w G :=
  by
  refine
    exists_unif_of hM hκ
      ((PlanarPairs.isOpen_of_unif H.disk).preimage (H.proper.continuous.iterate n))
      (finite_Cr H n) (Surf.contDiff_iter H.smooth n) (fun z hz => ?_) fun z hz =>
      hd n hn z hz.1
  have h1 := hd n hn z hz.1
  have h2 : (fderiv ℝ F^[n] z).det ≠ 0 := fun h => hz.2 ⟨hz.1, h⟩
  have h3 : 0 ≤ κ * (fderiv ℝ F^[n] z).det := (sq_nonneg _).trans h1
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h3 (by linarith)) h2.symm

end MLC.WeightUnif
