/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.ExteriorMap
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Candidate C182 single-mark bridge, deliberately not marked checked.
Target Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Native determinant, physical detector and frame are all unchanged.
-/

public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped ENNReal FourierTransform InnerProductSpace Pointwise
namespace C182TriadOp
open U22V

variable {d : ℕ} (a : TriadExteriorData d) (i : a.pockets)

/-- Native inputs fixed by the actual marked detector projection. -/
@[expose] def TriadExteriorData.Mark (i : a.pockets) : Submodule ℂ a.Mode where
  carrier := {q | a.marks.P i q = q}
  zero_mem' := map_zero _
  add_mem' := by
    intro q r hq hr
    change a.marks.P i q = q at hq
    change a.marks.P i r = r at hr
    change a.marks.P i (q+r) = q+r
    rw [map_add, hq, hr]
  smul_mem' := by
    intro c q hq
    change a.marks.P i q = q at hq
    change a.marks.P i (c • q) = c • q
    rw [map_smul, hq]

/-- L² of the scaled angular pocket, realized by zero extension. -/
@[expose] def TriadExteriorData.AngularMark (i : a.pockets) :
    Submodule ℂ (H2 (volume : Measure (Site d))) where
  carrier := {φ | ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → φ k = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Site d)))] with k hk _
    exact hk
  add_mem' := by
    intro φ ψ hφ hψ
    change ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → φ k = 0 at hφ
    change ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → ψ k = 0 at hψ
    change ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → (φ+ψ) k = 0
    filter_upwards [Lp.coeFn_add φ ψ,hφ,hψ] with k h h₁ h₂ hk
    simp only [h, Pi.add_apply, h₁ hk, h₂ hk, add_zero]
  smul_mem' := by
    intro c φ hφ
    change ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → φ k = 0 at hφ
    change ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → (c • φ) k = 0
    filter_upwards [Lp.coeFn_smul c φ,hφ] with k h h₁ hk
    simp only [h, Pi.smul_apply, h₁ hk, smul_zero]

private theorem pocketEvent {P : ProbePoint d a.pockets → Prop}
    (h : ∀ᵐ y ∂probeMeasure a.pockets a.Ω, P y) :
    ∀ᵐ p ∂(volume : Measure (Site d)).restrict (a.Ω i.val), P (i,p) := by
  have hh : ∀ᵐ y ∂(Measure.count : Measure a.pockets).prod (volume : Measure (Site d)),
      y ∈ taggedSet a.pockets a.Ω → P y :=
    (ae_restrict_iff' (taggedSet_measurable a.pockets a.Ω a.measurablePockets)).mp h
  apply (ae_restrict_iff' (a.measurablePockets i.val)).mpr
  exact Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hh) i

private theorem zeroOther (q : a.Mark i) (j : a.pockets) (hji : j ≠ i) :
    pocketZero q.val j =ᵐ[volume] (0 : Site d → ℂ) := by
  have hq : markProj i q.val = q.val := q.property
  have h := pocketEvent a j (markProj_rep i q.val)
  rw [hq] at h
  have hh := (ae_restrict_iff' (a.measurablePockets j.val)).mp h
  filter_upwards [hh] with p hp
  by_cases pj : p ∈ a.Ω j.val
  · simpa only [pocketZero, indicator_of_mem pj, Pi.zero_apply, ite_eq_right hji] using hp pj
  · simp [pocketZero, pj]

private theorem memLp_smul_comp {f : Site d → ℂ} (hf : MemLp f 2) {u : ℝ} (hu : u ≠ 0) :
    MemLp (fun x : Site d => f (u • x)) 2 := by
  exact (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hu))).mpr
    ((hf.integrable_norm_pow (p := 2) (by decide)).comp_smul hu)

private def jacRoot : ℝ := Real.sqrt (a.R^d)
private theorem jacRoot_pos : 0 < jacRoot a := Real.sqrt_pos.2 (pow_pos a.radius_pos _)
private theorem jacRoot_ne : (jacRoot a : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (jacRoot_pos a))

private def forwardFn (q : a.Mark i) (k : Site d) : ℂ :=
  (jacRoot a : ℂ)⁻¹ * pocketZero q.val i (a.R⁻¹ • k)

private theorem forwardMem (q : a.Mark i) : MemLp (forwardFn a i q) 2 :=
  (memLp_smul_comp (pocketZero_memLp a.measurablePockets a.boundedPockets q.val i)
    (inv_ne_zero a.radius_pos.ne')).const_mul _

private def angularOfMark (q : a.Mark i) : a.AngularMark i := by
  refine ⟨(forwardMem a i q).toLp _, ?_⟩
  change ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → ((forwardMem a i q).toLp _) k = 0
  filter_upwards [(forwardMem a i q).coeFn_toLp] with k hk h
  have h' : a.R⁻¹ • k ∉ a.Ω i.val :=
    fun p => h ((mem_smul_set_iff_inv_smul_mem₀ a.radius_pos.ne' _ _).mpr p)
  simp [hk, forwardFn, pocketZero, h']

private theorem angularOfMark_rep (q : a.Mark i) :
    ⇑(angularOfMark a i q).val =ᵐ[volume] forwardFn a i q :=
  (forwardMem a i q).coeFn_toLp

private theorem angularOfMark_norm (q : a.Mark i) :
    ‖angularOfMark a i q‖ = ‖q‖ := by
  have one (j : a.pockets) (_ : j ∈ Finset.univ) (h : j ≠ i) :
      (∫ x, ‖pocketZero q.val j x‖ ^ 2) = 0 := by
    calc
      _ = ∫ _x : Site d, (0 : ℝ) := integral_congr_ae ((zeroOther a i q j h).mono
        fun x hx => by rw [hx]; simp)
      _ = 0 := integral_zero _ _
  have raw : ‖q.val‖ ^ 2 = ∫ x, ‖pocketZero q.val i x‖ ^ 2 := by
    rw [pocketZero_energy a.measurablePockets q.val]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) one
  have hJ : (jacRoot a) ^ 2 = a.R^d := Real.sq_sqrt (pow_nonneg a.radius_pos.le _)
  have k : ‖(jacRoot a : ℂ)⁻¹‖ ^ 2 * a.R^d = 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (jacRoot_pos a),
      inv_pow, hJ, inv_mul_cancel₀ (pow_pos a.radius_pos _).ne']
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(angularOfMark a i q).val‖ ^ 2 = ‖q.val‖ ^ 2
  rw [normSq_of_rep _ (angularOfMark_rep a i q), raw]
  unfold forwardFn
  simp_rw [norm_mul, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : Site d => ‖pocketZero q.val i x‖ ^ 2) a.radius_pos.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, k, one_mul]

private def markToAngular : a.Mark i →ₗᵢ[ℂ] a.AngularMark i where
  toLinearMap := {
    toFun := angularOfMark a i
    map_add' := by
      intro q r
      apply Subtype.ext
      apply Lp.ext
      have h := (ae_restrict_iff' (a.measurablePockets i.val)).mp
        (pocketEvent a i (Lp.coeFn_add q.val r.val))
      have h' := (Measure.quasiMeasurePreserving_smul
        (volume : Measure (Site d)) (inv_ne_zero a.radius_pos.ne')).ae h
      filter_upwards [h', angularOfMark_rep a i (q+r), angularOfMark_rep a i q,
        angularOfMark_rep a i r, Lp.coeFn_add (angularOfMark a i q).val
          (angularOfMark a i r).val] with k hh ht hq hr hs
      change (angularOfMark a i (q+r)).val k =
        ((angularOfMark a i q).val + (angularOfMark a i r).val) k
      rw [ht, hs, Pi.add_apply, hq, hr]
      by_cases hk : a.R⁻¹ • k ∈ a.Ω i.val
      · simp only [forwardFn, pocketZero, indicator_of_mem hk, Submodule.coe_add,
          hh hk, Pi.add_apply, mul_add]
      · simp [forwardFn, pocketZero, hk]
    map_smul' := by
      intro c q
      apply Subtype.ext
      apply Lp.ext
      have h := (ae_restrict_iff' (a.measurablePockets i.val)).mp
        (pocketEvent a i (Lp.coeFn_smul c q.val))
      have h' := (Measure.quasiMeasurePreserving_smul
        (volume : Measure (Site d)) (inv_ne_zero a.radius_pos.ne')).ae h
      filter_upwards [h', angularOfMark_rep a i (c • q), angularOfMark_rep a i q,
        Lp.coeFn_smul c (angularOfMark a i q).val] with k hh ht hq hs
      change (angularOfMark a i (c • q)).val k = (c • (angularOfMark a i q).val) k
      rw [ht, hs, Pi.smul_apply, hq]
      by_cases hk : a.R⁻¹ • k ∈ a.Ω i.val
      · simp only [forwardFn, pocketZero, indicator_of_mem hk, Submodule.coe_smul,
          hh hk, Pi.smul_apply, smul_eq_mul]
        ring
      · simp [forwardFn, pocketZero, hk] }
  norm_map' := angularOfMark_norm a i

private def liftedFn (φ : a.AngularMark i) (p : ProbePoint d a.pockets) : ℂ :=
  (jacRoot a : ℂ) * φ.val (a.R • p.2)

private theorem liftedMem (φ : a.AngularMark i) :
    MemLp (liftedFn a i φ) 2 (probeMeasure a.pockets a.Ω) := by
  have h : MemLp (fun p : Site d => (jacRoot a : ℂ) * φ.val (a.R • p)) 2 :=
    (memLp_smul_comp (Lp.memLp φ.val) a.radius_pos.ne').const_mul _
  exact (h.comp_snd (Measure.count : Measure a.pockets)).mono_measure Measure.restrict_le_self

private def markOfAngular (φ : a.AngularMark i) : a.Mark i := by
  let z : a.Mode := (liftedMem a i φ).toLp _
  refine ⟨markProj i z, ?_⟩
  change markProj i (markProj i z) = markProj i z
  have h : markProj (m := probeMeasure a.pockets a.Ω) i * markProj i = markProj i := by
    simpa only [ite_true] using (markProj_mul (m := probeMeasure a.pockets a.Ω) i i)
  exact DFunLike.congr_fun h z

private theorem markOfAngular_rep (φ : a.AngularMark i) :
    ⇑(markOfAngular a i φ).val =ᵐ[probeMeasure a.pockets a.Ω]
      fun p => if p.1 = i then (jacRoot a : ℂ) * φ.val (a.R • p.2) else 0 := by
  let z : a.Mode := (liftedMem a i φ).toLp _
  change ⇑(markProj i z) =ᵐ[probeMeasure a.pockets a.Ω] _
  filter_upwards [markProj_rep i z, (liftedMem a i φ).coeFn_toLp] with p hp hq
  rw [hp]
  change z p = liftedFn a i φ p at hq
  rw [hq]
  rfl

private theorem angularOfMark_right_inv (φ : a.AngularMark i) :
    angularOfMark a i (markOfAngular a i φ) = φ := by
  apply Subtype.ext
  apply Lp.ext
  have h := (ae_restrict_iff' (a.measurablePockets i.val)).mp
    (pocketEvent a i (markOfAngular_rep a i φ))
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Site d)) (inv_ne_zero a.radius_pos.ne')).ae h
  have hs : ∀ᵐ k ∂volume, k ∉ a.R • a.Ω i.val → φ.val k = 0 := φ.property
  filter_upwards [hp, hs, angularOfMark_rep a i (markOfAngular a i φ)] with k hk hφ hr
  have he := mem_smul_set_iff_inv_smul_mem₀ a.radius_pos.ne' (a.Ω i.val) k
  by_cases h : a.R⁻¹ • k ∈ a.Ω i.val
  · rw [hr]
    simp only [forwardFn, pocketZero, indicator_of_mem h, hk h, ite_true,
      smul_inv_smul₀ a.radius_pos.ne']
    rw [← mul_assoc, inv_mul_cancel₀ (jacRoot_ne a), one_mul]
  · rw [hr, hφ (he.not.mpr h)]
    simp [forwardFn, pocketZero, h]

/-- Isometric identification of one actual mark with the scaled angular pocket. -/
def TriadExteriorData.angularMarkEquiv (i : a.pockets) : a.Mark i ≃ₗᵢ[ℂ] a.AngularMark i :=
  LinearIsometryEquiv.ofSurjective (markToAngular a i)
    (fun φ => ⟨markOfAngular a i φ, angularOfMark_right_inv a i φ⟩)

theorem TriadExteriorData.angularMarkEquiv_apply_ae (q : a.Mark i) :
    ⇑(a.angularMarkEquiv i q).val =ᵐ[volume]
      fun k : Site d => (Real.sqrt (a.R^d) : ℂ)⁻¹ * pocketZero q.val i (a.R⁻¹ • k) := by
  change ⇑(angularOfMark a i q).val =ᵐ[volume] forwardFn a i q
  exact angularOfMark_rep a i q

theorem TriadExteriorData.angularMarkEquiv_symm_apply_ae (φ : a.AngularMark i) :
    ⇑((a.angularMarkEquiv i).symm φ).val =ᵐ[probeMeasure a.pockets a.Ω]
      fun p => if p.1 = i then (Real.sqrt (a.R^d) : ℂ) * φ.val (a.R • p.2) else 0 := by
  have h : (a.angularMarkEquiv i).symm φ = markOfAngular a i φ := by
    apply (a.angularMarkEquiv i).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change φ = angularOfMark a i (markOfAngular a i φ)
    exact (angularOfMark_right_inv a i φ).symm
  rw [h]
  exact markOfAngular_rep a i φ

private def angularUnit : ℝ := Real.sqrt ((2*Real.pi)^d)

private def nativeScale : ℝ := a.R/(2*Real.pi)

private theorem nativeScale_pos : 0 < nativeScale a :=
  div_pos a.radius_pos (mul_pos (by norm_num) Real.pi_pos)

private def scalarWave (q : a.Mark i) (x : Site d) : ℂ :=
  (Real.sqrt ((nativeScale a)^d) : ℂ) *
    (𝓕⁻ (pocketZero q.val i)) (nativeScale a • x)

/-- Unitary angular-frequency convention, with the native positive phase. -/
def TriadExteriorData.angularWave (φ : a.AngularMark i) (x : Site d) : ℂ :=
  (Real.sqrt ((2*Real.pi)^d) : ℂ)⁻¹ *
    ∫ k : Site d, Complex.exp ((⟪x,k⟫_ℝ : ℂ) * Complex.I) * φ.val k

/-- Exact positive-phase integral of the native angular amplitude. -/
theorem TriadExteriorData.angularWave_apply (φ : a.AngularMark i) (x : Site d) :
    a.angularWave i φ x =
      (Real.sqrt ((2*Real.pi)^d) : ℂ)⁻¹ *
        ∫ k : Site d, Complex.exp ((⟪x,k⟫_ℝ : ℂ) * Complex.I) * φ.val k := by
  unfold TriadExteriorData.angularWave
  rfl

private theorem angularWave_eq_scalar (q : a.Mark i) (x : Site d) :
    a.angularWave i (a.angularMarkEquiv i q) x = scalarWave a i q x := by
  let φ := a.angularMarkEquiv i q
  let r := nativeScale a
  let j := jacRoot a
  let t := angularUnit (d := d)
  let F (k : Site d) := Complex.exp ((⟪x,k⟫_ℝ : ℂ) * Complex.I) * φ.val k
  let G (p : Site d) :=
    Complex.exp (((2*Real.pi*⟪p,r • x⟫_ℝ : ℝ) : ℂ) * Complex.I) * pocketZero q.val i p
  have ja : (∫ k, F k) = a.R^d • ∫ p, F (a.R • p) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Site d))
      (fun p : Site d => F (a.R • p)) a.radius_pos.le
    simpa only [smul_inv_smul₀ a.radius_pos.ne', finrank_euclideanSpace_fin] using h
  have ph (p : Site d) : ⟪x,a.R • p⟫_ℝ = 2*Real.pi * ⟪p,r • x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm p x]
    dsimp [r, nativeScale]
    field_simp [Real.pi_ne_zero]
  have av : (fun p => F (a.R • p)) =ᵐ[volume] fun p => (j:ℂ)⁻¹ * G p := by
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure (Site d))
      a.radius_pos.ne').ae (a.angularMarkEquiv_apply_ae i q)
    filter_upwards [h] with p hp
    change φ.val (a.R • p) = (j:ℂ)⁻¹ * pocketZero q.val i (a.R⁻¹ • a.R • p) at hp
    simp only [inv_smul_smul₀ a.radius_pos.ne'] at hp
    simp only [F,G,ph,hp]
    ring
  have j2r : j^2 = a.R^d := Real.sq_sqrt (pow_nonneg a.radius_pos.le _)
  have j2c : ((a.R^d : ℝ):ℂ) = (j:ℂ)^2 := by exact_mod_cast j2r.symm
  have ratio : (Real.sqrt (r^d) : ℂ) = (j:ℂ)/(t:ℂ) := by
    have rr : Real.sqrt (r^d) = j/t := by
      dsimp [r,nativeScale,j,jacRoot,t,angularUnit]
      rw [div_pow, Real.sqrt_div (pow_nonneg a.radius_pos.le d)]
    exact_mod_cast rr
  unfold TriadExteriorData.angularWave scalarWave
  rw [Real.fourierInv_eq']
  change (t:ℂ)⁻¹ * (∫ k, F k) =
    (Real.sqrt (r^d) : ℂ) * (∫ p, G p)
  rw [ja, integral_congr_ae av, integral_const_mul, RCLike.real_smul_eq_coe_mul]
  change (t:ℂ)⁻¹ * (((a.R^d : ℝ):ℂ) * ((j:ℂ)⁻¹ * ∫ p, G p)) =
    (Real.sqrt (r^d) : ℂ) * (∫ p, G p)
  rw [j2c, ratio, div_eq_mul_inv]
  have hp : (j:ℂ)^2 * (j:ℂ)⁻¹ = (j:ℂ) := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ (jacRoot_ne a), mul_one]
  calc
    _ = (t:ℂ)⁻¹ * (((j:ℂ)^2 * (j:ℂ)⁻¹) * (∫ p, G p)) := by ring
    _ = _ := by rw [hp]; ring

/-- The exact printed spin synthesis is one tag times the angular wave on
a marked input; this identity holds before restricting the detector. -/
theorem TriadExteriorData.fullTaggedWave_angularMark (q : a.Mark i) (θ : ℝ)
    (s : Fin 3) (x : Site d) :
    fullTaggedWave q.val a.R θ s x =
      unitPhaseTag (Complex.exp ((θ:ℂ)*Complex.I)) i.val s *
        a.angularWave i (a.angularMarkEquiv i q) x := by
  let tag := unitPhaseTag (Complex.exp ((θ:ℂ)*Complex.I)) i.val s
  let w := nativeScale a • x
  have zeros : ∀ᵐ p ∂volume, ∀ j : a.pockets, j ≠ i → pocketZero q.val j p = 0 := by
    apply Filter.eventually_all.2
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (zeroOther a i q j h).mono fun p hp _ => hp
  have fuse : fusedMomentum q.val θ s =ᵐ[volume] (fun p => tag * pocketZero q.val i p) := by
    filter_upwards [zeros] with p hp
    unfold fusedMomentum
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h => by rw [hp j h, mul_zero])
  have lin : 𝓕⁻ (fun p => tag * pocketZero q.val i p) w =
      tag * (𝓕⁻ (pocketZero q.val i)) w := by
    simp only [Real.fourierInv_eq', smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  rw [fullTaggedWave_repr a.measurablePockets a.boundedPockets,
    angularWave_eq_scalar a i q x]
  change (Real.sqrt ((nativeScale a)^d) : ℂ) * (𝓕⁻ (fusedMomentum q.val θ s)) w =
    tag * ((Real.sqrt ((nativeScale a)^d) : ℂ) * (𝓕⁻ (pocketZero q.val i)) w)
  rw [Real.fourierInv_congr_ae fuse w, lin]
  ring

private theorem angularWave_memLp (φ : a.AngularMark i) : MemLp (a.angularWave i φ) 2 := by
  let q := (a.angularMarkEquiv i).symm φ
  have h :
      MemLp (scalarWave a i q) 2 := by
    have hbase := C182Rank.inverse_memLp_of_L1_L2
      (pocketZero_integrable a.measurablePockets a.boundedPockets q.val i)
      (pocketZero_memLp a.measurablePockets a.boundedPockets q.val i)
    exact (memLp_smul_comp hbase (nativeScale_pos a).ne').const_mul _
  have e : scalarWave a i q =ᵐ[volume] a.angularWave i φ := by
    filter_upwards with x
    have h := (angularWave_eq_scalar a i q x).symm
    simpa only [q, LinearIsometryEquiv.apply_symm_apply] using h
  exact (memLp_congr_ae e).mp h

/-- The actual scalar wave restricted to the detector's genuine exterior. -/
def TriadExteriorData.angularOutside (φ : a.AngularMark i) :
    H2 (volume.restrict a.Aᶜ) :=
  ((angularWave_memLp a i φ).restrict a.Aᶜ).toLp _

theorem TriadExteriorData.angularOutside_rep (φ : a.AngularMark i) :
    ⇑(a.angularOutside i φ) =ᵐ[volume.restrict a.Aᶜ] a.angularWave i φ :=
  ((angularWave_memLp a i φ).restrict a.Aᶜ).coeFn_toLp

private theorem whitening_preserves_mark (θ : ℝ) (h : a.Mode)
    (hh : a.marks.P i h = h) :
    a.marks.P i (a.actualWhitening θ h) = a.actualWhitening θ h := by
  have e := DFunLike.congr_fun
    (a.marks.blockInverseRoot_commute (a.covariance θ) i).eq h
  change a.actualWhitening θ (a.marks.P i h) =
    a.marks.P i (a.actualWhitening θ h) at e
  rw [hh] at e
  exact e.symm

private theorem exterior_energy_from_angular (θ : ℝ) (q : a.Mark i) :
    ‖a.angularOutside i (a.angularMarkEquiv i q)‖ ^ 2 =
      (∑ s : Fin 3, ∫ x in a.Aᶜ, ‖fullTaggedWave (q : a.Mode) a.R θ s x‖ ^ 2) := by
  let u := unitPhaseTag (Complex.exp ((θ:ℂ)*Complex.I)) i.val
  let φ := a.angularMarkEquiv i q
  let f := a.angularWave i φ
  have hu : (∑ s : Fin 3, ‖u s‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]
    dsimp [u]
    rw [norm_unitPhaseTag (Complex.norm_exp_ofReal_mul_I θ)]
    simp
  rw [normSq_of_rep _ (a.angularOutside_rep i φ)]
  change (∫ x in a.Aᶜ, ‖f x‖ ^ 2) = _
  have hs (s : Fin 3) :
      (∫ x in a.Aᶜ, ‖fullTaggedWave (q : a.Mode) a.R θ s x‖ ^ 2) =
        ‖u s‖ ^ 2 * ∫ x in a.Aᶜ, ‖f x‖ ^ 2 := by
    simp_rw [a.fullTaggedWave_angularMark i q θ s,
      show ∀ x, a.angularWave i (a.angularMarkEquiv i q) x = f x from fun x => rfl]
    change (∫ x in a.Aᶜ, ‖u s * f x‖ ^ 2) = _
    simp_rw [norm_mul, mul_pow, integral_const_mul]
  simp_rw [hs, ← Finset.sum_mul, hu, one_mul]

/-- Unit-normalized exterior scalar field for an arbitrary actual whitened
coordinate on the selected mark, with the true detector aperture complement. -/
theorem TriadExteriorData.angularOutside_whitened (θ : ℝ) (h : a.Mark i) :
    let q : a.Mark i :=
      ⟨a.actualWhitening θ h.val, by exact whitening_preserves_mark a i θ h.val h.property⟩
    ‖a.angularOutside i (a.angularMarkEquiv i q)‖ ^ 2 = ‖(h : a.Mode)‖ ^ 2 := by
  dsimp only
  rw [exterior_energy_from_angular a i θ]
  exact a.actualSingleExterior_energy θ h.val i h.property

/-- For an arbitrary unitary angular amplitude on the scaled open or
measurable pocket, exact scalar exterior energy equals the actual diagonal
deficiency root energy of its native representative. -/
theorem TriadExteriorData.angularOutside_energy (θ : ℝ) (φ : a.AngularMark i) :
    ‖a.angularOutside i φ‖ ^ 2 =
      ‖a.actualRoot θ ((a.angularMarkEquiv i).symm φ : a.Mode)‖ ^ 2 := by
  let q := (a.angularMarkEquiv i).symm φ
  let h := a.actualRoot θ q.val
  have l : a.actualRoot θ * a.actualWhitening θ = 1 :=
    a.marks.root_mul_inverseRoot (a.covariance θ) (a.actualDiagonal_strict θ)
  have r : a.actualWhitening θ * a.actualRoot θ = 1 :=
    a.marks.inverseRoot_mul_root (a.covariance θ) (a.actualDiagonal_strict θ)
  have e : a.actualWhitening θ h = q.val := DFunLike.congr_fun r q.val
  have hj : Function.Injective (a.actualWhitening θ) := by
    intro x y he
    have lx : a.actualRoot θ (a.actualWhitening θ x) = x := DFunLike.congr_fun l x
    have ly : a.actualRoot θ (a.actualWhitening θ y) = y := DFunLike.congr_fun l y
    rw [← lx, ← ly, he]
  have hm : a.marks.P i h = h := by
    apply hj
    have c := DFunLike.congr_fun
      (a.marks.blockInverseRoot_commute (a.covariance θ) i).eq h
    change a.actualWhitening θ (a.marks.P i h) =
      a.marks.P i (a.actualWhitening θ h) at c
    rw [c, e, q.property]
  have E := a.angularOutside_whitened i θ (⟨h, hm⟩ : a.Mark i)
  dsimp only at E
  have qe :
      (⟨a.actualWhitening θ h, whitening_preserves_mark a i θ h hm⟩ : a.Mark i) = q :=
    Subtype.ext e
  rw [qe] at E
  simpa only [q, LinearIsometryEquiv.apply_symm_apply] using E

end C182TriadOp
