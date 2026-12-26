/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call12NativeQV
public import LeanPool.C173.C173Call33BridgeAlgebra
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Native edge-centered squares without rotating the physical path -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology

namespace C173.Call33

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- Normalizing scale for the difference of independent unit Brownian drivers. -/
def edgeScale : ℝ := (Real.sqrt 2)⁻¹

private theorem edgeScale_sq : edgeScale^2 = 1/2 := by
  unfold edgeScale
  rw [inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

private theorem edgeScale_sq_mul_two : 2*edgeScale^2=1 := by rw [edgeScale_sq]; norm_num

/-- The normalized projection on one edge, applied only to a noise vector. -/
def edgeProjection (i l : ι) (x : ι → ℝ) : ℝ := edgeScale*(x i-x l)

private theorem real_nndist_sub {s t : ℝ≥0} (hst : s ≤ t) :
    nnDist (t : ℝ) (s : ℝ) = t-s := by
  apply NNReal.eq
  rw [coe_nnDist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)),
    NNReal.coe_sub hst]

/-- The genuine native edge difference has the unit increment law only
after multiplying by 1/√2. This uses independence of the coordinate
paths, not separate marginal laws alone. -/
theorem edge_increment_law (path : GibbsQuarticPath P K g h T)
    {i l : ι} (hil : i ≠ l) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun w ↦ edgeProjection i l (Call01.rawIncrement path s t w))
      (gaussianReal 0 (t-s)) P := by
  let Z (j : ι) (w : Ω) := path.noise j t w-path.noise j s w
  have hI : iIndepFun Z P := path.independentCoordinates.comp
    (fun (_ : ι) (b : ℝ≥0 → ℝ) ↦ b t-b s)
    (fun _ ↦ (measurable_pi_apply t).sub (measurable_pi_apply s))
  have hL (j : ι) : HasLaw (Z j) (gaussianReal 0 (t-s)) P := by
    rw [← real_nndist_sub hst]
    exact (path.brownian j).hasLaw_sub t s
  have hn : HasLaw (-Z l) (gaussianReal 0 (t-s)) P := by
    simpa only [neg_zero] using gaussianReal_neg (hL l)
  have hind : IndepFun (Z i) (-Z l) P :=
    (hI.indepFun hil).comp measurable_id measurable_neg
  have hu : HasLaw (Z i + -Z l) (gaussianReal 0 ((t-s)+(t-s))) P :=
    ⟨(hL i).aemeasurable.add hn.aemeasurable, by
      simpa only [add_zero] using gaussianReal_add_gaussianReal_of_indepFun hind (hL i) hn⟩
  let scaleVar : ℝ≥0 := ⟨edgeScale ^ 2, sq_nonneg _⟩
  have hv : scaleVar * ((t-s)+(t-s)) = t-s := by
    apply NNReal.eq
    change edgeScale^2 * ((↑(t-s) : ℝ) + (↑(t-s) : ℝ)) = (↑(t-s) : ℝ)
    rw [edgeScale_sq]
    ring
  have hproj := gaussianReal_const_mul hu edgeScale
  change HasLaw _ (gaussianReal (edgeScale * 0) (scaleVar * ((t-s)+(t-s)))) P at hproj
  rw [mul_zero,hv] at hproj
  simpa only [edgeProjection, Call01.rawIncrement, Z, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    using hproj

/-- Project two compatible adapted versions and apply the pinned TauCeti
filtered-constructor. There is no path or Gibbs-law rotation. -/
theorem exists_filtered_edge (path : GibbsQuarticPath P K g h T)
    (hT : 0 < T) {i l : ι} (hil : i ≠ l) :
    ∃ W : ℝ≥0 → Ω → ℝ,
      TauCeti.Probability.IsFilteredPreBrownianReal (Call12.physicalFiltration path) W P ∧
      ∀ t, (fun w ↦ edgeScale*(path.noise i t w-path.noise l t w)) =ᵐ[P] W t := by
  obtain ⟨Wi, hi, hiEq⟩ := Call12.exists_filtered_driver path hT i
  obtain ⟨Wl, hl, hlEq⟩ := Call12.exists_filtered_driver path hT l
  let : IsProbabilityMeasure P := (path.brownian i).isGaussianProcess.isProbabilityMeasure
  let F := Call12.physicalFiltration path
  let W (t : ℝ≥0) (w : Ω) := edgeScale*(Wi t w-Wl t w)
  have had : Adapted F W := fun t ↦ measurable_const.mul ((hi.adapted t).sub (hl.adapted t))
  have hzero : ∀ᵐ w ∂P, W 0 w = 0 := by
    filter_upwards [hi.toIsPreBrownianReal.eval_zero_ae_eq_zero,
      hl.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hwi hwl
    simp [W,hwi,hwl]
  have hversions (t : ℝ≥0) :
      (fun w ↦ edgeScale*(path.noise i t w-path.noise l t w)) =ᵐ[P] W t := by
    filter_upwards [hiEq t,hlEq t] with w ei el
    simp [W,ei,el]
  have hinc (s t : ℝ≥0) :
      (fun w ↦ edgeProjection i l (Call01.rawIncrement path s t w)) =ᵐ[P]
        (W t-W s) := by
    filter_upwards [hiEq s,hiEq t,hlEq s,hlEq t] with w eis eit els elt
    simp only [edgeProjection, Call01.rawIncrement, Pi.sub_apply,W,eis,eit,els,elt]
    ring
  have hLaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw (W t-W s) (gaussianReal 0 (t-s)) P :=
    fun s t hst ↦ (edge_increment_law path hil hst).congr (hinc s t).symm
  have hInd : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (W t-W s) inferInstance) (F s) P := by
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hst
    · have hz : W s-W s = (fun _ ↦ 0) := by funext w; simp
      rw [hz,MeasurableSpace.comap_const]
      exact indep_bot_left (F s) (μ := P)
    · have ht_real : (s : ℝ) < t := by exact_mod_cast hst
      have hu : Indep (F s) (.comap (Call01.rawIncrement path s t) inferInstance) P := by
        have hbase := Call01.independent_native_increment path hT (t := (s : ℝ))
          (s := (t : ℝ)-s) s.coe_nonneg (sub_pos.mpr ht_real)
        change Indep (path.past (s : ℝ)) (.comap
          (fun ω j ↦ path.noise j t ω - path.noise j s ω) inferInstance) P
        simpa only [show (s : ℝ)+((t : ℝ)-s)=(t : ℝ) by ring, Real.toNNReal_coe]
          using hbase
      have hv : Indep (F s) (.comap
          (fun w ↦ edgeProjection i l (Call01.rawIncrement path s t w)) inferInstance) P := by
        apply indep_of_indep_of_le_right hu
        exact MeasurableSpace.comap_le_comap_of_eq_comp (edgeProjection i l)
          (by unfold edgeProjection; fun_prop) rfl
      have ho : @IndepFun Ω Ω ℝ _ (F s) _ id
          (fun w ↦ edgeProjection i l (Call01.rawIncrement path s t w)) P := by
        simpa [IndepFun_iff_Indep] using hv
      have hp := ho.congr Filter.EventuallyEq.rfl (hinc s t)
      simpa [IndepFun_iff_Indep] using hp.symm
  have hLaw0 : ∀ t, HasLaw (W t) (gaussianReal 0 t) P := by
    intro t
    have hEq : (fun w ↦ edgeProjection i l (Call01.rawIncrement path 0 t w)) =ᵐ[P] W t := by
      filter_upwards [hinc 0 t, hzero] with w hw hzero_w
      simpa [hzero_w] using hw
    simpa using (edge_increment_law path hil (s := 0) (t := t) (by simp)).congr hEq.symm
  exact ⟨W, had.isFilteredPreBrownianReal hLaw0 hInd, hversions⟩

/-- A predictable weighted centered-square term for the **unscaled**
edge increments. The subtraction uses twice the elapsed time. -/
def rawEdgeQV (path : GibbsQuarticPath P K g h T) (i l : ι)
    (t : ℕ → ℝ≥0) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range n, w j ω *
    ((Call01.rawIncrement path (t j) (t (j+1)) ω i -
      Call01.rawIncrement path (t j) (t (j+1)) ω l)^2 -
        2*((t (j+1) : ℝ)-t j))

/-- At fixed filtration, the edge quadratic variation has exactly the
expected factor eight. For the physical stop use w_j=1_{alive}, bounded
by one; independence is between an increment and its own past. -/
theorem native_edge_qv_exact (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    {i l : ι} (hil : i ≠ l) {n : ℕ} {t : ℕ → ℝ≥0} {w : ℕ → Ω → ℝ}
    (ht : MonotoneOn t (Set.Iic n))
    (hw : ∀ j < n, Measurable[path.past (t j : ℝ)] (w j))
    (hwi : ∀ j < n, MemLp (w j) 2 P) :
    MemLp (rawEdgeQV path i l t w n) 2 P ∧
    (∫ ω, (rawEdgeQV path i l t w n ω)^2 ∂P) =
      8 * ∑ j ∈ range n, (∫ ω, (w j ω)^2 ∂P) * ((t (j+1) : ℝ)-t j)^2 := by
  obtain ⟨W, hW, hWV⟩ := exists_filtered_edge path hT hil
  let U (ω : Ω) := ∑ j ∈ range n, w j ω *
      ((W (t (j+1)) ω-W (t j) ω)^2 - ((t (j+1) : ℝ)-t j))
  have he : rawEdgeQV path i l t w n =ᵐ[P] fun ω ↦ 2*U ω := by
    filter_upwards [ae_all_iff.mpr (fun j : ℕ ↦ hWV (t j))] with ω hω
    unfold rawEdgeQV U
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hx : W (t (j+1)) ω-W (t j) ω =
        edgeScale*(Call01.rawIncrement path (t j) (t (j+1)) ω i -
          Call01.rawIncrement path (t j) (t (j+1)) ω l) := by
      rw [← hω (j+1),← hω j]
      unfold Call01.rawIncrement
      ring
    rw [hx]
    have ha := edge_center_unscale
      (Call01.rawIncrement path (t j) (t (j+1)) ω i)
      (Call01.rawIncrement path (t j) (t (j+1)) ω l)
      edgeScale ((t (j+1) : ℝ)-t j) edgeScale_sq_mul_two
    rw [ha]; ring
  have hu : MemLp U 2 P := by
    apply memLp_finsetSum
    intro j hj
    have hjn := mem_range.1 hj
    exact hW.memLp_mul_sq_sub_sub (ht hjn.le hjn (Nat.le_succ j)) (hw j hjn) (hwi j hjn)
  refine ⟨(memLp_congr_ae he).2 (hu.const_mul 2), ?_⟩
  have h1 := integral_congr_ae (he.mono fun _ hh ↦ congrArg (fun x : ℝ ↦ x^2) hh)
  rw [h1]
  simp_rw [mul_pow,integral_const_mul]
  change (2 : ℝ)^2 * (∫ ω, U ω ^ 2 ∂P) = _
  rw [show (∫ ω, U ω ^ 2 ∂P) =
      2 * ∑ j ∈ range n, (∫ ω, (w j ω)^2 ∂P) * ((t (j+1) : ℝ)-t j)^2 from
       hW.integral_sq_sum_mul_sq_sub_sub ht hw hwi]
  ring

/-- The exact native edge term tends to zero in measure on deterministic
shrinking grids. The weights are allowed to vary with the grid, and the
unit bound is the one needed for the actual alive indicator. -/
theorem native_edge_qv_tendsto [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    {i l : ι} (hil : i ≠ l) {J : Type*} {F : Filter J}
    {n : J → ℕ} {t : J → ℕ → ℝ≥0} {w : J → ℕ → Ω → ℝ}
    {τ : ℝ} {δ : J → ℝ}
    (ht : ∀ a, MonotoneOn (t a) (Set.Iic (n a)))
    (hw : ∀ a j, j < n a → Measurable[path.past (t a j : ℝ)] (w a j))
    (hb : ∀ a j, j < n a → ∀ᵐ ω ∂P, |w a j ω| ≤ 1)
    (hτ : ∀ a, (t a (n a) : ℝ) - t a 0 ≤ τ)
    (hδ : ∀ a, 0 ≤ δ a)
    (hmesh : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ F (𝓝 0)) :
    TendstoInMeasure P (fun a ↦ rawEdgeQV path i l (t a) (w a) (n a))
      F (fun _ ↦ 0) := by
  have hwi a j (hj : j<n a) : MemLp (w a j) 2 P := by
    apply MemLp.of_bound (((hw a j hj).mono
      (path.past_le (t a j : ℝ) (t a j).coe_nonneg) le_rfl).aestronglyMeasurable) 1
    simpa only [Real.norm_eq_abs] using hb a j hj
  have hExact a := native_edge_qv_exact path hT hil (ht a) (hw a) (hwi a)
  apply Call12.tendstoInMeasure_zero_of_integral_sq (fun a ↦ (hExact a).1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.const_mul (8*τ)) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  intro a
  change (∫ ω, (rawEdgeQV path i l (t a) (w a) (n a) ω)^2 ∂P) ≤ 8 * τ * δ a
  rw [(hExact a).2]
  have hsum : (∑ j ∈ range (n a), (∫ ω, (w a j ω)^2 ∂P) *
      ((t a (j+1) : ℝ)-t a j)^2) ≤
      δ a * ∑ j ∈ range (n a), ((t a (j+1) : ℝ)-t a j) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hjn := mem_range.1 hj
    have hh : 0 ≤ (t a (j+1) : ℝ)-t a j :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr ((ht a) hjn.le hjn (Nat.le_succ j)))
    have hi : (∫ ω, (w a j ω)^2 ∂P) ≤ 1 := by
      calc
        _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
          integral_mono_ae (hwi a j hjn).integrable_sq (integrable_const _) (by
            filter_upwards [hb a j hjn] with ω hω
            simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hω)
        _ = _ := by simp
    calc
      _ ≤ 1*((t a (j+1) : ℝ)-t a j)^2 :=
        mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact mesh_square _ _ hh (hmesh a j hjn)
  rw [sum_range_sub (fun j ↦ (t a j : ℝ))] at hsum
  calc
    _ ≤ 8 * (δ a * ((t a (n a) : ℝ)-t a 0)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 8 * (δ a * τ) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hτ a) (hδ a)) (by norm_num)
    _ = _ := by ring


end C173.Call33
