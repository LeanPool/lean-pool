/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.Extended
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Body Continuum -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance MeasureTheory
open BigOperators Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Three-dimensional Euclidean space used for the fixed-point refinement limit. -/
abbrev PhysicalSpace := EuclideanSpace ℝ (Fin 3)

/-- Cell containing a physical point, obtained by flooring each coordinate in mesh units. -/
def cellOf (a : ℝ) (x : PhysicalSpace) : Site := fun j => ⌊x j/a⌋

/-- Integer site coordinates embedded as a real Euclidean vector. -/
def vectorOf (i : Site) : PhysicalSpace := WithLp.toLp 2 (fun j => (i j : ℝ))

private theorem floor_error {a : ℝ} (ha : 0 < a) (x : PhysicalSpace) :
    ‖a • vectorOf (cellOf a x)-x‖ ≤ 2*a := by
  let w := a • vectorOf (cellOf a x)-x
  have sq (j : Fin 3) : (w j)^2≤a^2 := by
    have upper := (le_div_iff₀ ha).mp (Int.floor_le (x j/a))
    have lower := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x j/a))
    change (a*(⌊x j/a⌋:ℤ)-x j)^2 ≤ a^2
    exact sq_le_sq' (by linarith) (by linarith)
  change ‖w‖ ≤ _
  rw [PiLp.norm_eq_of_L2,Real.sqrt_le_iff]
  simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  exact ⟨by positivity,by nlinarith only [sq 0,sq 1,sq 2,sq_nonneg a]⟩

/-- Rounding both the body and the detector to their containing cells
gives the distance-error bound used in the continuum theorem. -/
theorem cubic_rounding {a : ℝ} (ha : 0 < a) (x y : PhysicalSpace) :
    |a*latticeRadius (cellOf a x-cellOf a y)-‖x-y‖| ≤ 4*a := by
  let u := a • vectorOf (cellOf a x)
  let v := a • vectorOf (cellOf a y)
  have diff : u-v = a • vectorOf (cellOf a x-cellOf a y) := by
    apply PiLp.ext; intro j
    change a*(_ : ℤ)-a*(_ : ℤ) = a*((cellOf a x j-cellOf a y j : ℤ):ℝ)
    push_cast; ring
  have norm : ‖u-v‖=a*latticeRadius (cellOf a x-cellOf a y) := by
    rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos ha]; rfl
  rw [← norm]
  calc _ ≤ ‖(u-v)-(x-y)‖ := abs_norm_sub_norm_le _ _
       _ = ‖(u-x)-(v-y)‖ := by congr 1; abel
       _ ≤ ‖u-x‖+‖v-y‖ := norm_sub_le _ _
       _ ≤ _ := by linarith [floor_error ha x,floor_error ha y]

/-- The source is discretized by assigning each portion of its mass to
its containing cell. No clock data enter this allocation. -/
def cellMass (cell : Ω → Site) (i : Site) := μ.real (cell ⁻¹' {i})

theorem cell_quadrature (cell : Ω → Site) (meas : Measurable cell) (cut : Finset Site)
    (inside : ∀ x, cell x ∈ cut) (f : Site → ℝ) :
    ∑ i ∈ cut, f i*cellMass μ cell i = ∫ x,f (cell x) ∂μ := by
  classical
  let term := fun (i : Site) => (cell ⁻¹' {i}).indicator (fun _ : Ω => f i)
  have ms (i : Site) := meas (measurableSet_singleton i)
  have intg (i) : Integrable (term i) μ := (integrable_const _).indicator (ms i)
  calc _ = ∑ i ∈ cut, ∫ x,term i x ∂μ := by
          apply Finset.sum_congr rfl
          intro i _
          simpa only [term,cellMass,smul_eq_mul,mul_comm] using (integral_indicator_const (μ:=μ)
            (f i) (ms i)).symm
       _ = _ := by
          rw [← integral_finsetSum cut (fun i _ => intg i)]
          apply integral_congr_ae
          filter_upwards with x
          simpa [term,Set.indicator,eq_comm] using
            (Finset.sum_eq_single_of_mem (cell x) (inside x)
              (f:=fun i => (cell ⁻¹' {i}).indicator (fun _ : Ω => f i) x)
              (fun j _ h => by simp [Set.indicator,Ne.symm h]))

/-- The C19 Green kernel in fixed physical distance units. -/
theorem scaled_green (spacing : ℕ → ℝ) (offset : ℕ → Site) (steps : ∀ n, 0 < spacing n)
    (refineMesh : Tendsto spacing atTop (𝓝 0)) {d : ℝ} (hp : 0 < d)
    (separation : Tendsto (fun n => spacing n * latticeRadius (offset n)) atTop (𝓝 d)) :
    Tendsto (fun n => c19SliceKernel (offset n)/spacing n) atTop (𝓝 ((1/(4*Real.pi))/d)) := by
  let radius := fun n => latticeRadius (offset n)
  have inv := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨refineMesh,Eventually.of_forall steps⟩)
  have awayR : Tendsto radius atTop atTop := by
    have h := Filter.Tendsto.pos_mul_atTop hp separation inv
    exact h.congr' (Eventually.of_forall fun n => by dsimp [radius]; field_simp [(steps n).ne'])
  have away : Tendsto (fun n => offset n) atTop cofinite := by
    apply le_cofinite_iff_compl_singleton_mem.mpr
    intro i
    change ∀ᶠ n in atTop, offset n ≠ i
    filter_upwards [awayR.eventually_gt_atTop (latticeRadius i)] with n hn
    intro eq
    simp [radius,eq] at hn
  apply ((c19_slice_kernel_asymptotic.comp away).div separation hp.ne').congr'
  filter_upwards [awayR.eventually_gt_atTop 0] with n hn
  change radius n*c19SliceKernel _/(spacing n*radius n)=_
  field_simp [hn.ne',(steps n).ne']

/-- The inverse of the positive Laplacian, integrated against compact source mass.
This estimate also covers an interior detector where inverse distance is integrable. -/
theorem kernel_limit (cell : ℕ → Ω → Site) (meas : ∀ n, Measurable (cell n))
    (cut : ℕ → Finset Site) (inside : ∀ n x, cell n x ∈ cut n)
    (detector : ℕ → Site) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0))
    (distance : Ω → ℝ) (positive : ∀ᵐ x ∂μ, 0 < distance x)
    (integrableInv : Integrable (fun x => (distance x)⁻¹) μ)
    (C : ℝ) (hc : 1 ≤ C)
    (rounding : ∀ n, ∀ᵐ x ∂μ,
      |a n * latticeRadius (detector n - cell n x) - distance x| ≤ C * a n) :
    Tendsto (fun n => potential (cut n) (cellMass μ (cell n)) (detector n)/a n/χref) atTop
      (𝓝 (∫ x,(12*D/χref)/(4*Real.pi*(12*D)*distance x) ∂μ)) := by
  classical
  obtain ⟨M,hM,kernel⟩ := c19_slice_kernel_inverse_distance_bound
  let off := fun n x => detector n-cell n x
  let F := fun n x => c19SliceKernel (off n x)/a n/χref
  have fm (n) : AEStronglyMeasurable (F n) μ :=
    ((measurable_of_countable (fun i : Site => c19SliceKernel (detector n-i)/a n/χref)).comp
      (meas n)).aestronglyMeasurable
  have dom (n) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ (M*C)*(distance x)⁻¹ := by
    filter_upwards [positive,rounding n] with x dx err
    let z := latticeRadius (off n x)
    have zp : 0≤z := lattice_radius_nonnegative _
    have den : distance x≤C*((1+z)*a n) := by
      have lo := (abs_le.mp err).1
      change -(C*a n)≤a n*z-distance x at lo
      nlinarith only [lo,mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) zp) (ap n).le]
    have b := (le_div_iff₀ (by linarith : 0<1+z)).mp (kernel (off n x))
    change ‖c19SliceKernel (off n x)/a n/χref‖≤_
    rw [Real.norm_eq_abs,abs_div,abs_div,abs_of_pos (ap n),abs_of_pos (by norm_num : (0:ℝ)<χref),
      ← div_eq_mul_inv,le_div_iff₀ dx]
    have eq : |c19SliceKernel (off n x)|/a n/χref*distance x =
        (|c19SliceKernel (off n x)| * distance x)/(χref*a n) := by ring
    rw [eq,div_le_iff₀ (by positivity [ap n])]
    have h := mul_le_mul_of_nonneg_left den (abs_nonneg (c19SliceKernel (off n x)))
    nlinarith only [h,mul_le_mul_of_nonneg_right b (mul_nonneg (by linarith : 0≤C) (ap n).le),
      mul_nonneg (mul_nonneg hM (by linarith : 0≤C)) (ap n).le]
  have limits : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝
    ((12*D/χref)/(4*Real.pi*(12*D)*distance x))) := by
    filter_upwards [positive,ae_all_iff.mpr rounding] with x dx err
    have dist : Tendsto (fun n => a n*latticeRadius (off n x)) atTop (𝓝 (distance x)) := by
      rw [Metric.tendsto_nhds]
      intro b hb
      have sm := (mesh.const_mul C).eventually (gt_mem_nhds (by simpa using hb : C*0<b))
      filter_upwards [sm] with n hn
      exact (err n).trans_lt hn
    have v := (scaled_green a (fun n => off n x) ap mesh dx dist).div_const χref
    convert v using 2
    field_simp [background_interior.2.1.ne',Real.pi_ne_zero,dx.ne']
  have lim := tendsto_integral_of_dominated_convergence _ fm (integrableInv.const_mul (M*C)) dom
    limits
  apply lim.congr' (Eventually.of_forall fun n => ?_)
  rw [← cell_quadrature μ (cell n) (meas n) (cut n) (inside n)
    (fun i => c19SliceKernel (detector n-i)/a n/χref)]
  simp only [potential,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Cells covering a bounded body. Coordinates can straddle the boundary of any cell. -/
def cover (R a : ℝ) : Finset Site :=
  Finset.Icc (fun _ => ⌊-R/a⌋) (fun _ => ⌊R/a⌋)

theorem in_cover {R a : ℝ} (ha : 0 < a) (x : PhysicalSpace) (hx : ‖x‖ ≤ R) :
    cellOf a x ∈ cover R a := by
  unfold cover
  apply Finset.mem_Icc.mpr
  have coord (j : Fin 3) : |x j| ≤ R := (PiLp.norm_apply_le x j).trans hx
  exact ⟨fun j => Int.floor_le_floor (div_le_div_of_nonneg_right (abs_le.mp (coord j)).1 ha.le),
    fun j => Int.floor_le_floor (div_le_div_of_nonneg_right (abs_le.mp (coord j)).2 ha.le)⟩

/-- Source mass assigned to each mesh cell by the physical position map. -/
def loadAt (X : Ω → PhysicalSpace) (a : ℝ) := cellMass μ (fun x => cellOf a (X x))
/-- Green potential of the cell masses in the finite cover. -/
def bodyProfile (X : Ω → PhysicalSpace) (R a : ℝ) := potential (cover R a) (loadAt μ X a)

private theorem cell_meas (X : Ω → PhysicalSpace) (hX : Measurable X) (a : ℝ) :
    Measurable (fun x => cellOf a (X x)) := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun x => ⌊X x j/a⌋)
  apply Measurable.floor
  exact (((PiLp.continuous_apply 2 _ j).measurable.comp hX).div_const _)

/-- Arbitrary interior and exterior detectors share one physical normalization.
The measure μ specifies how the source material is distributed in space.
The actual first-order energy carried by each cell is measured from its native layers. -/
theorem extended_body (X : Ω → PhysicalSpace) (hX : Measurable X) (R : ℝ)
    (bounded : ∀ x, ‖X x‖ ≤ R) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    let u n := bodyProfile μ X R (a n)
    (∀ n, ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (bodyHistory (u n) (s/a n)) ∧
      ∀ k, (∀ j, 0 < density ((bodyHistory (u n) (s/a n) k).psi j)) ∧
        Tendsto (fun j => V37CycleClockLoad.clock (bodyHistory (u n) (s/a n) k) j) cofinite (𝓝
          (χref/19))) ∧
    (∀ n i, cellEnergy (u n) (a n) t i = (12*D/χref)*loadAt μ X (a n) i) ∧
    (∀ n i, FlatClock.L (cellDent (u n) (a n) t) i/(a n)^2 =
      (cellEnergy (u n) (a n) t i/(a n)^3)/(12*D)) ∧
    ∀ y : PhysicalSpace, (∀ᵐ x ∂μ, 0 < ‖y-X x‖) → Integrable (fun x => ‖y-X x‖⁻¹) μ →
      Tendsto (fun n => cellDent (u n) (a n) t (cellOf (a n) y)) atTop
        (𝓝 (∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y-X x‖) ∂μ)) := by
  classical
  intro u
  let cell := fun n x => cellOf (a n) (X x)
  have inside n x := in_cover (ap n) (X x) (bounded x)
  have out (n i) (hi : i ∉ cover R (a n)) : loadAt μ X (a n) i=0 := by
    have empty : (cell n) ⁻¹' {i} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x eq =>
      hi ((show cell n x=i from eq) ▸ inside n x)
    change μ.real ((cell n) ⁻¹' {i})=0
    simp [empty]
  have result n := measured_cells _ _ (out n) _ (ap n) t
  refine ⟨fun n => (result n).1, fun n => (result n).2.1, fun n => (result n).2.2.2,?_⟩
  intro y hy integ
  have lim := kernel_limit μ cell (fun n => cell_meas X hX _) _ inside
    (fun n => cellOf (a n) y) a ap mesh _ hy integ 4 (by norm_num)
    (fun n => Eventually.of_forall fun x => cubic_rounding (ap n) y (X x))
  apply lim.congr' (Eventually.of_forall fun n => ((result n).2.2.1 _).symm)

/-- Continuous bounded test functions read the same source measure in the mesh limit.
A physical cell mass is its measured energy derivative times the mesh spacing. -/
theorem continuum_energy (X : Ω → PhysicalSpace) (hX : Measurable X) (R : ℝ)
    (bounded : ∀ x, ‖X x‖ ≤ R) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) (f : PhysicalSpace → ℝ)
    (hf : Continuous f) (B : ℝ) (bound : ∀ z, |f z| ≤ B) :
    Tendsto (fun n => ∑ j ∈ cover R (a n), f (a n • vectorOf j) *
      cellEnergy (bodyProfile μ X R (a n)) (a n) t j) atTop
      (𝓝 ((12*D/χref)*(∫ x, f (X x) ∂μ))) := by
  let F := fun n x => f (a n • vectorOf (cellOf (a n) (X x)))
  have fm n : AEStronglyMeasurable (F n) μ :=
    ((measurable_of_countable (fun j : Site => f (a n • vectorOf j))).comp (cell_meas X hX (a
      n))).aestronglyMeasurable
  have lim x : Tendsto (fun n => F n x) atTop (𝓝 (f (X x))) := by
    apply hf.continuousAt.tendsto.comp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => floor_error (ap n) (X x))
    simpa using mesh.const_mul 2
  have h := tendsto_integral_of_dominated_convergence (fun _ : Ω => B) fm (integrable_const _)
    (fun n => Eventually.of_forall fun x => bound _) (Eventually.of_forall lim)
  apply (h.const_mul (12*D/χref)).congr' (Eventually.of_forall fun n => ?_)
  rw [← cell_quadrature μ _ (cell_meas X hX _) (cover R (a n)) (fun x => in_cover (ap n) _
    (bounded x))
    (fun j => f (a n • vectorOf j)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(extended_body μ X hX R bounded a ap mesh t).2.1]
  unfold loadAt
  ring

/-- Weak equation tested on any bounded continuous function. The left side is
the C19 clock curvature integrated over physical cells. Source cells and
their boundary all use the same stencil and the same coefficient. -/
theorem weak_clock_equation (X : Ω → PhysicalSpace) (hX : Measurable X) (R : ℝ)
    (bounded : ∀ x, ‖X x‖ ≤ R) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) (f : PhysicalSpace → ℝ)
    (hf : Continuous f) (B : ℝ) (bf : ∀ z, |f z| ≤ B) :
    let u n := bodyProfile μ X R (a n)
    Tendsto (fun n => ∑ i ∈ cover R (a n), f (a n • vectorOf i) *
      ((FlatClock.L (cellDent (u n) (a n) t) i/(a n)^2)*(a n)^3)) atTop
      (𝓝 (((12*D/χref)*(∫ x, f (X x) ∂μ))/(12*D))) := by
  intro u
  apply ((continuum_energy μ X hX R bounded a ap mesh t f hf B bf).div_const (12*D)).congr'
  filter_upwards with n
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [(extended_body μ X hX R bounded a ap mesh t).2.2.1 n i]
  field_simp [(ap n).ne',background_interior.2.1.ne']

/-- Normalization of the continuum exterior for every bounded mass distribution.
The numerator in the limiting coefficient is its integrated native energy. -/
theorem total_mass_tail (X : Ω → PhysicalSpace) (hX : Measurable X)
    (R : ℝ) (hb : ∀ x, ‖X x‖ ≤ R) (y : ℕ → PhysicalSpace)
    (escape : Tendsto (fun n => ‖y n‖) atTop atTop) :
    Tendsto (fun n => ‖y n‖ * ∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y n-X x‖) ∂μ) atTop
      (𝓝 (((12*D/χref)*μ.real Set.univ)/(4*Real.pi*(12*D)))) := by
  let F := fun n x => ‖y n‖ / ‖y n-X x‖
  have diff n x : |‖y n‖-‖y n-X x‖| ≤ R := by
    have h := abs_norm_sub_norm_le (y n) (y n-X x)
    simpa using h.trans (by simpa using hb x)
  have lower n x := (le_abs_self _).trans (diff n x)
  have far : ∀ᶠ n in atTop, 2*|R|+1 < ‖y n‖ := escape.eventually_gt_atTop _
  have bound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖≤2 := by
    filter_upwards [far] with n hn
    filter_upwards with x
    have pos : 0<‖y n-X x‖ := by linarith [lower n x, le_abs_self R, abs_nonneg R]
    change ‖‖y n‖ / ‖y n-X x‖‖ ≤ 2
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) pos.le),div_le_iff₀ pos]
    linarith [lower n x, le_abs_self R]
  have lim (x : Ω) : Tendsto (fun n => F n x) atTop (𝓝 1) := by
    have grow : Tendsto (fun n => ‖y n-X x‖) atTop atTop :=
      tendsto_atTop.2 fun b => (escape.eventually_ge_atTop (b+R)).mono fun n hn => by
        linarith [lower n x]
    rw [Metric.tendsto_nhds]
    intro ε pos
    have small := ((tendsto_inv_atTop_zero.comp grow).const_mul R).eventually (gt_mem_nhds (by
      simpa using pos : R*0<ε))
    filter_upwards [small,grow.eventually_gt_atTop 0] with n hn hd
    rw [Real.dist_eq]
    change |‖y n‖/‖y n-X x‖-1|<ε
    rw [show ‖y n‖/‖y n-X x‖-1=(‖y n‖-‖y n-X x‖)/‖y n-X x‖ by field_simp,
      abs_div,abs_of_pos hd,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (diff n x) (inv_nonneg.mpr hd.le)).trans_lt hn
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _ => (1:ℝ))
    (fun _ => (2:ℝ)) (Eventually.of_forall fun n => (measurable_const.div (measurable_const.sub
      hX).norm).aestronglyMeasurable)
    bound (integrable_const _) (Eventually.of_forall lim)
  let c := (12*D/χref)/(4*Real.pi*(12*D))
  have fact n : ‖y n‖ * (∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y n-X x‖) ∂μ) = c*∫ x, F n x ∂μ := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [F,c]
    ring
  simp_rw [fact]
  convert h.const_mul c using 2
  simp [c,div_eq_mul_inv]
  ring

end
end LeanEinstein.Stage2
