/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/C19Core at commit 08d4e14fc0b26857a08f631224cb58794a5abeae.
The upstream source is MIT-licensed; this downstream copy preserves the source attribution.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.TwoChiPhaseLimit
public import Mathlib.Analysis.Complex.RealDeriv

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section
namespace C19Core.CoarseGraining
open LeanDirac Complex Filter
open scoped Topology
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: polarizedLayer. -/
def polarizedLayer (a b c : Site → ℂ) : VectorLayer Site :=
  fun i => (![a i, 0, 0], ![0, b i, c i])

/-- Exported C19Core declaration: polarizedPsiForce. -/
def polarizedPsiForce (g : C19Lattice Site) (a b c : Site → ℂ) (i : Site) : ℂ :=
  let p := normSq (a i)
  let s := normSq (b i)+normSq (c i)
  (-(↑(p+s) : ℂ)*a i +
    (star (b i)*spectralRulerForce g (b*a) i+star (c i)*spectralRulerForce g (c*a) i)/361)

/-- Exported C19Core declaration: polarizedChiForce. -/
def polarizedChiForce (g : C19Lattice Site) (a b c : Site → ℂ) (i : Site) : ℂ :=
  let p := normSq (a i)
  let s := normSq (b i)+normSq (c i)
  (-(↑(p + calibrationWell s) : ℂ) * b i + spectralRulerForce g b i+
    star (a i)*spectralRulerForce g (b*a) i/361)

/-- Exported C19Core declaration: polarized_stencil. -/
private theorem polarized_stencil (g : C19Lattice Site) (a b c : Site → ℂ) (i : Site) :
    vectorStencil g (channels ∘ polarizedLayer a b c) i =
      (![-spectralRulerForce g (b*a) i, -spectralRulerForce g (c*a) i, 0],
        ![0, spectralRulerForce g b i, spectralRulerForce g c i]) := by
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ polarizedLayer a b c) i) = _
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, vectorStencil, Function.comp_apply, channels,
        polarizedLayer, Prod.mk_sub_mk, Matrix.sub_cons, Matrix.head_cons, sub_self,
        Matrix.tail_cons, Matrix.zero_empty, Prod.smul_mk, Matrix.smul_cons, smul_zero,
        real_smul, ofReal_mul, ofReal_ofNat, Matrix.smul_empty, map_sum,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_smul,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, wedge, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_sub, sub_neg_eq_add, smul_add, smul_neg,
        Nat.succ_eq_add_one, Nat.reduceAdd, spectralRulerForce, Pi.mul_apply,
        ← Finset.sum_neg_distrib, eval]
      apply Finset.sum_congr rfl
      intro n _
      ring
    · simp only [Fin.mk_one, Fin.isValue, vectorStencil, Function.comp_apply, channels,
        polarizedLayer, Prod.mk_sub_mk, Matrix.sub_cons, Matrix.head_cons, sub_self,
        Matrix.tail_cons, Matrix.zero_empty, Prod.smul_mk, Matrix.smul_cons, smul_zero,
        real_smul, ofReal_mul, ofReal_ofNat, Matrix.smul_empty, map_sum,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_smul,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, wedge, Matrix.cons_val_zero,
        Matrix.cons_val, mul_zero, zero_sub, sub_neg_eq_add, smul_add, smul_neg,
        Nat.succ_eq_add_one, Nat.reduceAdd, spectralRulerForce, Pi.mul_apply,
        ← Finset.sum_neg_distrib, Matrix.cons_val_one, eval]
      apply Finset.sum_congr rfl
      intro n _
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, vectorStencil, Function.comp_apply, channels,
        polarizedLayer, Prod.mk_sub_mk, Matrix.sub_cons, Matrix.head_cons, sub_self,
        Matrix.tail_cons, Matrix.zero_empty, Prod.smul_mk, Matrix.smul_cons, smul_zero,
        real_smul, ofReal_mul, ofReal_ofNat, Matrix.smul_empty, map_sum,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_smul,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, wedge, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val, mul_zero, Finset.sum_const_zero,
        Nat.succ_eq_add_one, Nat.reduceAdd, spectralRulerForce, Pi.mul_apply,
        ← Finset.sum_neg_distrib, eval]
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ polarizedLayer a b c) i) = _
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, vectorStencil, Function.comp_apply, channels,
        polarizedLayer, Prod.mk_sub_mk, Matrix.sub_cons, Matrix.head_cons, sub_self,
        Matrix.tail_cons, Matrix.zero_empty, Prod.smul_mk, Matrix.smul_cons, smul_zero,
        real_smul, ofReal_mul, ofReal_ofNat, Matrix.smul_empty, map_sum,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Finset.sum_const_zero,
        Nat.succ_eq_add_one, Nat.reduceAdd, spectralRulerForce, eval]
    · simp only [Fin.mk_one, Fin.isValue, vectorStencil, Function.comp_apply, channels,
        polarizedLayer, Prod.mk_sub_mk, Matrix.sub_cons, Matrix.head_cons, sub_self,
        Matrix.tail_cons, Matrix.zero_empty, Prod.smul_mk, Matrix.smul_cons, smul_zero,
        real_smul, ofReal_mul, ofReal_ofNat, Matrix.smul_empty, map_sum,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Nat.succ_eq_add_one, Nat.reduceAdd, spectralRulerForce, eval]
    · simp only [Fin.reduceFinMk, Fin.isValue, vectorStencil, Function.comp_apply, channels,
        polarizedLayer, Prod.mk_sub_mk, Matrix.sub_cons, Matrix.head_cons, sub_self,
        Matrix.tail_cons, Matrix.zero_empty, Prod.smul_mk, Matrix.smul_cons, smul_zero,
        real_smul, ofReal_mul, ofReal_ofNat, Matrix.smul_empty, map_sum,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, Matrix.cons_val, Nat.succ_eq_add_one,
        Nat.reduceAdd, spectralRulerForce, eval]

/-- This sector is invariant for arbitrary spatial profiles, including
phase and density ripples. Both area products have their native forces. -/
theorem polarized_vector_force (g : C19Lattice Site) (a b c : Site → ℂ) :
    vectorForce g (polarizedLayer a b c) =
      polarizedLayer (polarizedPsiForce g a b c)
        (polarizedChiForce g a b c) (polarizedChiForce g a c b) := by
  funext i
  unfold vectorForce
  rw [polarized_stencil]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [localForce, onsiteGradient, density, Fin.sum_univ_three, stateOfLayer, transportResponse,
      polarizedLayer, wedgeAdjoint, c3ScaleReal, Matrix.vecHead, Matrix.vecTail,
      polarizedPsiForce, polarizedChiForce, calibrationWell, add_comm] <;> ring

/-- Exported C19Core declaration: polarizedPhasePair. -/
def polarizedPhasePair (a b c : Site → ℂ) : Site → ℂ × ℂ :=
  fun i => (a i, b i*star (c i))

/-- Even recording the full complex Ψ and χ beat leaves the common χ phase
unobserved. All three densities can be retained and the ambiguity remains. -/
theorem common_chi_phase_unobserved (a b c v : Site → ℂ) (hv : ∀ i, normSq (v i) = 1) :
    polarizedPhasePair a (v*b) (v*c) = polarizedPhasePair a b c ∧
    (∀ i, normSq ((v*b) i) = normSq (b i) ∧ normSq ((v*c) i) = normSq (c i)) := by
  constructor
  · funext i
    apply Prod.ext
    · rfl
    · have he : v i*star (v i)=1 := by simpa [hv i] using Complex.mul_conj (v i)
      simp only [polarizedPhasePair, Pi.mul_apply, star_mul]
      linear_combination (b i*star (c i))*he
  · intro i
    simp [normSq_mul, hv]

/-- Exported C19Core declaration: phaseLinkShift. -/
def phaseLinkShift (g : C19Lattice Site) (v f : Site → ℂ) (i : Site) : ℂ :=
  ∑ n, (2*c19Weight n : ℝ) •
    ((star (v i)*v (g.neighbor i n)-1)*f (g.neighbor i n))

/-- Exported C19Core declaration: phase_link_stencil. -/
private theorem phase_link_stencil (g : C19Lattice Site) (v f : Site → ℂ) (i : Site)
    (hv : normSq (v i) = 1) :
    star (v i)*spectralRulerForce g (v*f) i-spectralRulerForce g f i =
      phaseLinkShift g v f i := by
  have he : star (v i)*v i = 1 := by simpa [mul_comm, hv] using Complex.mul_conj (v i)
  simp only [spectralRulerForce, phaseLinkShift, Complex.real_smul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro n _
  linear_combination -((2*c19Weight n : ℝ):ℂ)*f i*he

/-- The omitted variable enters through its changes across bonds. A common
rotation that is spatially constant contributes zero to this formula. -/
theorem common_chi_phase_psi_force (g : C19Lattice Site) (a b c v : Site → ℂ)
    (i : Site) (hv : normSq (v i) = 1) :
    polarizedPsiForce g a (v*b) (v*c) i-polarizedPsiForce g a b c i =
      (star (b i)*phaseLinkShift g v (b*a) i+star (c i)*phaseLinkShift g v (c*a) i)/361 := by
  unfold polarizedPsiForce
  have hb : (v*b)*a = v*(b*a) := mul_assoc v b a
  have hc : (v*c)*a = v*(c*a) := mul_assoc v c a
  rw [hb, hc]
  simp only [Pi.mul_apply, normSq_mul, hv, one_mul, star_mul]
  linear_combination (star (b i)/361)*phase_link_stencil g v (b*a) i hv +
    (star (c i)/361)*phase_link_stencil g v (c*a) i hv

/-- Exported C19Core declaration: phaseRipple. -/
def phaseRipple (ξ : Site → ℝ) (t : ℝ) (i : Site) : ℂ :=
  Complex.exp (((t*ξ i : ℝ):ℂ)*Complex.I)

/-- Exported C19Core declaration: phaseLinkTangent. -/
def phaseLinkTangent (g : C19Lattice Site) (ξ : Site → ℝ) (f : Site → ℂ) (i : Site) : ℂ :=
  ∑ n, (2*c19Weight n : ℝ) •
    ((((ξ (g.neighbor i n)-ξ i : ℝ):ℂ)*Complex.I)*f (g.neighbor i n))

/-- Exported C19Core declaration: phase_ripple_link. -/
private theorem phase_ripple_link (ξ : Site → ℝ) (t : ℝ) (i j : Site) :
    star (phaseRipple ξ t i)*phaseRipple ξ t j =
      Complex.exp (((t:ℂ)*((ξ j-ξ i : ℝ):ℂ))*Complex.I) := by
  unfold phaseRipple
  rw [show star (Complex.exp (((t*ξ i : ℝ):ℂ)*Complex.I)) =
      Complex.exp (-(((t*ξ i : ℝ):ℂ)*Complex.I)) by simp [← Complex.exp_conj, mul_neg],
    ← Complex.exp_add]
  push_cast
  ring_nf

/-- Exported C19Core declaration: phase_link_deriv. -/
private theorem phase_link_deriv (g : C19Lattice Site) (ξ : Site → ℝ) (f : Site → ℂ) (i : Site) :
    HasDerivAt (fun t => phaseLinkShift g (phaseRipple ξ t) f i) (phaseLinkTangent g ξ f i) 0 := by
  unfold phaseLinkShift phaseLinkTangent
  simp only [phase_ripple_link, Complex.real_smul, mul_assoc]
  let A (n : C19Neighbor) (t : ℝ) : ℂ := ((2*c19Weight n : ℝ):ℂ) *
    ((Complex.exp ((t:ℂ)*(((ξ (g.neighbor i n)-ξ i : ℝ):ℂ)*Complex.I))-1)*f (g.neighbor i n))
  let d (n : C19Neighbor) : ℂ := ((2*c19Weight n : ℝ):ℂ) *
    (((ξ (g.neighbor i n)-ξ i : ℝ):ℂ)*(Complex.I*f (g.neighbor i n)))
  change HasDerivAt (fun t => ∑ n, A n t) (∑ n, d n) 0
  rw [show (fun t => ∑ n, A n t) = ∑ n, A n by funext t; rw [Finset.sum_apply]]
  apply HasDerivAt.sum
  intro n _
  let j := g.neighbor i n
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).ofReal_comp
  have hv := ((ht.mul_const (((ξ j-ξ i : ℝ):ℂ)*Complex.I)).cexp.sub_const 1).mul_const (f j)
  simpa [A, d, j, mul_assoc] using hv.const_mul (((2*c19Weight n : ℝ):ℂ))

/-- An arbitrarily small common-phase ripple changes the Ψ row through
the neighbor-to-neighbor phase differences. The perturbation leaves the
two input readings and the densities exactly unchanged for every amplitude. -/
theorem common_chi_phase_ripple_tangent (g : C19Lattice Site) (a b c : Site → ℂ)
    (ξ : Site → ℝ) (i : Site) :
    HasDerivAt (fun t => polarizedPsiForce g a (phaseRipple ξ t*b) (phaseRipple ξ t*c) i)
      ((star (b i) * phaseLinkTangent g ξ (b * a) i +
          star (c i) * phaseLinkTangent g ξ (c * a) i) / 361) 0 := by
  have he (t : ℝ) : polarizedPsiForce g a (phaseRipple ξ t*b) (phaseRipple ξ t*c) i =
      polarizedPsiForce g a b c i +
        (star (b i)*phaseLinkShift g (phaseRipple ξ t) (b*a) i+
          star (c i)*phaseLinkShift g (phaseRipple ξ t) (c*a) i)/361 := by
    have hu : normSq (phaseRipple ξ t i) = 1 := by
      rw [normSq_eq_norm_sq,
        show ‖phaseRipple ξ t i‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_pow]
    linear_combination common_chi_phase_psi_force g a b c (phaseRipple ξ t) i hu
  simp_rw [he]
  exact ((((phase_link_deriv g ξ (b*a) i).const_mul (star (b i))).add
    ((phase_link_deriv g ξ (c*a) i).const_mul (star (c i)))).div_const 361).const_add _

/-- Exported C19Core declaration: spectral_mul_const. -/
private theorem spectral_mul_const (g : C19Lattice Site) (a : ℂ) (u : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => a*u j) i = a*spectralRulerForce g u i := by
  simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- Exported C19Core declaration: wave_force_scaled. -/
private theorem wave_force_scaled (g : C19Lattice Site) (u : Site → ℂ) (L : ℝ)
    (hu : ∀ i, spectralRulerForce g u i = -(L : ℂ) * u i) (a : ℂ) (i : Site) :
    spectralRulerForce g (fun j => a * u j) i = -(L : ℂ) * (a * u i) := by
  rw [spectral_mul_const, hu]
  ring

/-- Exported C19Core declaration: PolarizedRates. -/
structure PolarizedRates where
  /-- Exported field psi. -/
  psi : ℝ
  /-- Exported field probe. -/
  probe : ℝ
  /-- Exported field reference. -/
  reference : ℝ

/-- Exported C19Core declaration: polarizedRates. -/
def polarizedRates (p b c Lb Lc Db Dc : ℝ) : PolarizedRates :=
  ⟨p+b+c+(b*Db+c*Dc)/361,
    p + calibrationWell (b + c) + Lb + p * Db / 361,
    p + calibrationWell (b + c) + Lc + p * Dc / 361⟩

/-- Exported C19Core declaration: polarized_modal_force. -/
private theorem polarized_modal_force (g : C19Lattice Site) (u v w : Site → ℂ)
    (Lb Lc Db Dc : ℝ) (a b c : ℂ)
    (hu : ∀ i, normSq (u i) = 1) (hv : ∀ i, normSq (v i) = 1) (hw : ∀ i, normSq (w i) = 1)
    (hb : ∀ i, spectralRulerForce g v i = -(Lb : ℂ) * v i)
    (hc : ∀ i, spectralRulerForce g w i = -(Lc : ℂ) * w i)
    (hab : ∀ i, spectralRulerForce g (v * u) i = -(Db : ℂ) * (v * u) i)
    (hac : ∀ i, spectralRulerForce g (w * u) i = -(Dc : ℂ) * (w * u) i) :
    let r := polarizedRates (normSq a) (normSq b) (normSq c) Lb Lc Db Dc
    vectorForce g (polarizedLayer (fun i => a*u i) (fun i => b*v i) (fun i => c*w i)) =
      polarizedLayer (fun i => -(r.psi:ℂ)*(a*u i)) (fun i => -(r.probe:ℂ)*(b*v i))
        (fun i => -(r.reference:ℂ)*(c*w i)) := by
  rw [polarized_vector_force]
  have hprod (b a : ℂ) (v u : Site → ℂ) :
      ((fun i => b * v i) * (fun i => a * u i)) = fun i => (b * a) * (v * u) i := by
    funext i
    simp only [Pi.mul_apply]
    ring
  have hnorm (z : ℂ) : star z*z = normSq z := by simpa [mul_comm] using Complex.mul_conj z
  funext i
  have hu' : star (u i)*u i=1 := by rw [hnorm, hu]; norm_num
  have hv' : star (v i)*v i=1 := by rw [hnorm, hv]; norm_num
  have hw' : star (w i)*w i=1 := by rw [hnorm, hw]; norm_num
  have hB := wave_force_scaled g (v * u) Db hab (b * a) i
  have hC := wave_force_scaled g (w * u) Dc hac (c * a) i
  simp only [Pi.mul_apply] at hB hC
  apply Prod.ext <;> funext j <;> fin_cases j
  · simp only [polarizedLayer, polarizedPsiForce, normSq_mul, hu, mul_one, hv, hw,
      star_mul', hprod, Pi.mul_apply,
      polarizedChiForce, wave_force_scaled g v Lb hb, neg_mul,
      wave_force_scaled g w Lc hc, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      polarizedRates]
    rw [hB, hC]
    simp only [ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat]
    linear_combination
      (-(Db : ℂ) * a * u i / 361) * (b * star b * hv' + hnorm b) +
      (-(Dc : ℂ) * a * u i / 361) * (c * star c * hw' + hnorm c)
  · simp only [polarizedLayer, polarizedPsiForce, normSq_mul, hu, mul_one, hv, hw,
      star_mul', hprod, Pi.mul_apply,
      polarizedChiForce, wave_force_scaled g v Lb hb, neg_mul,
      wave_force_scaled g w Lc hc, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, polarizedRates]
  · simp only [polarizedLayer, polarizedPsiForce, normSq_mul, hu, mul_one, hv, hw,
      star_mul', hprod, Pi.mul_apply,
      polarizedChiForce, wave_force_scaled g v Lb hb, neg_mul,
      wave_force_scaled g w Lc hc, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      polarizedRates]
  · simp only [polarizedLayer, polarizedPsiForce, normSq_mul, hu, mul_one, hv, hw,
      star_mul', hprod, Pi.mul_apply,
      polarizedChiForce, wave_force_scaled g v Lb hb, neg_mul,
      wave_force_scaled g w Lc hc, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      polarizedRates]
  · simp only [polarizedLayer, polarizedPsiForce, normSq_mul, hu, mul_one, hv, hw,
      star_mul', hprod, Pi.mul_apply,
      polarizedChiForce, wave_force_scaled g v Lb hb, neg_mul,
      wave_force_scaled g w Lc hc, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, polarizedRates]
    rw [hB]
    simp only [ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat]
    linear_combination
      (-(Db : ℂ) * b * v i / 361) * (a * star a * hu' + hnorm a)
  · simp only [polarizedLayer, polarizedPsiForce, normSq_mul, hu, mul_one, hv, hw,
      star_mul', hprod, Pi.mul_apply,
      polarizedChiForce, wave_force_scaled g v Lb hb, neg_mul,
      wave_force_scaled g w Lc hc, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      polarizedRates]
    rw [hC, add_comm (normSq c) (normSq b)]
    simp only [ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat]
    linear_combination
      (-(Dc : ℂ) * c * w i / 361) * (a * star a * hu' + hnorm a)
/-- Exported C19Core declaration: polarizedHistory. -/
def polarizedHistory (u v w : Site → ℂ) (p b c h : ℝ) (r : PolarizedRates) (n : ℕ) : State Site :=
  stateOfLayer (polarizedLayer (fun i => clockAmplitude p h r.psi n*u i)
    (fun i => clockAmplitude b h r.probe n*v i) (fun i => clockAmplitude c h r.reference n*w i))

/-- Exported C19Core declaration: polarized_history_exact. -/
theorem polarized_history_exact [Fintype Site] (g : C19Lattice Site) (u v w : Site → ℂ)
    (p b c Lb Lc Db Dc h : ℝ) (hp : 0 ≤ p) (hb' : 0 ≤ b) (hc' : 0 ≤ c)
    (hu : ∀ i, normSq (u i) = 1) (hv : ∀ i, normSq (v i) = 1) (hw : ∀ i, normSq (w i) = 1)
    (hb : ∀ i, spectralRulerForce g v i = -(Lb : ℂ) * v i)
    (hc : ∀ i, spectralRulerForce g w i = -(Lc : ℂ) * w i)
    (hab : ∀ i, spectralRulerForce g (v * u) i = -(Db : ℂ) * (v * u) i)
    (hac : ∀ i, spectralRulerForce g (w * u) i = -(Dc : ℂ) * (w * u) i)
    (n : ℕ) (ht : let r := polarizedRates p b c Lb Lc Db Dc
      0 ≤ centeredPhaseRateSq h r.psi ∧ 0 ≤ centeredPhaseRateSq h r.probe ∧
        0 ≤ centeredPhaseRateSq h r.reference) :
    let history := polarizedHistory u v w p b c h (polarizedRates p b c Lb Lc Db Dc)
    LeanGauge.advance h (c19Bond g) (history n) (history (n+1)) = history (n+2) := by
  dsimp only at ht ⊢
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht
  rw [← stateOfLayer_vectorLayer (LeanGauge.advance _ (c19Bond g) _ _), native_vector_step]
  congr 1
  simp only [polarizedHistory, vectorLayer_stateOfLayer,
    polarized_modal_force g u v w Lb Lc Db Dc _ _ _ hu hv hw hb hc hab hac,
    clock_norm _ _ _ _ ht₁, clock_norm _ _ _ _ ht₂, clock_norm _ _ _ _ ht₃,
    normSq_ofReal, ← sq, Real.sq_sqrt hp, Real.sq_sqrt hb', Real.sq_sqrt hc']
  funext i
  simp only [two_nsmul]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [polarizedLayer, Complex.real_smul, clock_recurrence _ _ _ _ ht₁,
      clock_recurrence _ _ _ _ ht₂, clock_recurrence _ _ _ _ ht₃] <;> ring

/-- Exported C19Core declaration: twistedRates. -/
def twistedRates (N : ℕ) (p b c : ℝ) : PolarizedRates :=
  let θ := axisAngle N
  polarizedRates p b c (axisStencilRate (2*θ)) 0 (axisStencilRate (3*θ)) (axisStencilRate θ)

/-- The new preparation multiplies both χ components by the same native
spatial phase. Ψ and the χ beat have the original spatial phases. -/
def twistedChiHistory (N : ℕ) [NeZero N] (p b c h : ℝ) : ℕ → State (PeriodicCubicSite N) :=
  polarizedHistory (axisWave N) (fun j => axisWave N j ^ 2) (fun _ => 1) p b c h
    (twistedRates N p b c)

/-- Exported C19Core declaration: twisted_chi_history_exact. -/
theorem twisted_chi_history_exact (N : ℕ) [NeZero N] (p b c h : ℝ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ)
    (ht : let r := twistedRates N p b c
      0 ≤ centeredPhaseRateSq h r.psi ∧ 0 ≤ centeredPhaseRateSq h r.probe ∧
        0 ≤ centeredPhaseRateSq h r.reference) :
    LeanGauge.advance h (c19Bond (periodicC19Geometry N)) (twistedChiHistory N p b c h n)
      (twistedChiHistory N p b c h (n+1)) = twistedChiHistory N p b c h (n+2) := by
  refine polarized_history_exact (periodicC19Geometry N) (axisWave N)
    (fun j => axisWave N j ^ 2) (fun _ => 1) p b c
    (axisStencilRate (2*axisAngle N)) 0 (axisStencilRate (3*axisAngle N))
    (axisStencilRate (axisAngle N)) h hp hb hc (axisWave_norm N) ?_ ?_ ?_ ?_ ?_ ?_ n ht
  · intro i
    simp [map_pow, axisWave_norm]
  · simp
  · simpa [Complex.real_smul] using axisWave_square_stencil N
  · intro i
    simp [spectralRulerForce]
  · intro i
    have he : ((fun j => axisWave N j ^ 2)*(axisWave N)) = fun j => axisWave N j ^ 3 := by
      funext j
      simp only [Pi.mul_apply]
      ring
    rw [he]
    simpa [Complex.real_smul] using axisWave_power_stencil N 3 i
  · intro i
    change spectralRulerForce (periodicC19Geometry N) (1*axisWave N) i = _
    rw [one_mul]
    simpa [Complex.real_smul] using axisWave_stencil N i

/-- No population or observed spatial phase is changed by the twist at
the launch sample. In particular the native beat ruler agrees everywhere. -/
theorem twisted_initial_readouts (N : ℕ) [NeZero N] (p b c h : ℝ)
    (i : PeriodicCubicSite N) :
    let base := periodicTwoChi N p b c h 0
    let twist := twistedChiHistory N p b c h 0
    base.psi i = twist.psi i ∧ chiWaveBeat base i = chiWaveBeat twist i ∧
      normSq (base.chi i 1) = normSq (twist.chi i 1) ∧
      normSq (base.chi i 2) = normSq (twist.chi i 2) := by
  simp [periodicTwoChi, twoChiHistory, twistedChiHistory, polarizedHistory, stateOfLayer,
    polarizedLayer, twoChiLayer, chiWaveBeat, clockAmplitude, normSq_mul, map_pow, axisWave_norm]
  ring

/-- Compare the actual same-site Ψ phases across the two native histories.
The common initial Ψ phase disappears from the product. -/
theorem measured_twist_psi (N : ℕ) [NeZero N] (p b c h : ℝ) (hp : 0 ≤ p)
    (n : ℕ) (i : PeriodicCubicSite N) :
    (twistedChiHistory N p b c h n).psi i 0 * star ((periodicTwoChi N p b c h n).psi i 0) =
      (p:ℂ)*relativePhaseStep h (twoChiPsiRate p (b+c) b (axisStencilRate (2*axisAngle N)))
        (twistedRates N p b c).psi ^ n := by
  simp only [twistedChiHistory, polarizedHistory, periodicTwoChi, twoChiHistory,
    stateOfLayer, polarizedLayer, twoChiLayer, Matrix.cons_val_zero, clockAmplitude,
    relativePhaseStep, mul_pow, star_mul, star_pow]
  have hu : axisWave N i*star (axisWave N i) = 1 := by
    simpa [axisWave_norm N i] using Complex.mul_conj (axisWave N i)
  have hs : ((Real.sqrt p : ℝ) : ℂ)^2 = (p:ℂ) := by exact_mod_cast Real.sq_sqrt hp
  have hstar : star (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ) := Complex.conj_ofReal _
  rw [hstar]
  let v := harmonicPhaseStep h (twistedRates N p b c).psi ^ n *
    (star (harmonicPhaseStep h (twoChiPsiRate p (b+c) b (axisStencilRate (2*axisAngle N)))))^n
  calc
    _ = ((Real.sqrt p : ℝ) : ℂ)^2*v*(axisWave N i*star (axisWave N i)) := by dsimp [v]; ring
    _ = _ := by rw [hu, hs, mul_one]

/-- Exported C19Core declaration: tripledRulerRate. -/
def tripledRulerRate (x : ℝ) : ℝ := 24*(9*x-12*x^2+4*x^3)

/-- Exported C19Core declaration: tripled_ruler_rate. -/
theorem tripled_ruler_rate (θ : ℝ) :
    axisStencilRate (3*θ) = tripledRulerRate (1-Real.cos θ) := by
  unfold axisStencilRate tripledRulerRate
  rw [Real.cos_three_mul]
  ring

/-- Exported C19Core declaration: refinedTwistedPsi. -/
def refinedTwistedPsi (p b c x : ℝ) : ℝ :=
  p + (b + c) + (b * tripledRulerRate x + c * (24 * x)) / 361

/-- Exported C19Core declaration: twistPhaseRate. -/
def twistPhaseRate (h p b c : ℝ) : ℝ :=
  relativeClockRate h (p + calibrationWell (b + c)) (p + (b + c)) ((5 * b + c) / (4 * 361))

/-- Exported C19Core declaration: twist_phase_rate_limit. -/
theorem twist_phase_rate_limit (h p b c : ℝ) (hh : 0 < h)
    (hk : 0 < p + calibrationWell (b + c)) (ha : 0 < p + (b + c))
    (hb : h ^ 2 * (p + (b + c)) < 4) :
    Tendsto (fun x =>
      (centeredPhaseAngle h (refinedTwistedPsi p b c x) -
        centeredPhaseAngle h (twoChiPsiRate p (b+c) b (doubledRulerRate x))) /
          measuredSlowTick h (refinedReference p (b+c) x) x)
      (𝓝[≠] (0:ℝ)) (𝓝 (twistPhaseRate h p b c)) := by
  have hi := hasDerivAt_id (0:ℝ)
  have hL := hi.const_mul 24
  have hD₁ := (hi.const_mul 48).mul (hi.const_sub 2)
  have hD : HasDerivAt doubledRulerRate 96 0 := by
    change HasDerivAt doubledRulerRate (48*1*(2-0)+(48*0)*(-1)) 0 at hD₁
    norm_num at hD₁
    exact hD₁
  have hE₁ := (((hi.const_mul 9).sub ((hi.pow 2).const_mul 12)).add
    ((hi.pow 3).const_mul 4)).const_mul 24
  have hE : HasDerivAt tripledRulerRate 216 0 := by
    change HasDerivAt tripledRulerRate (24*(9*1-12*(2*0^(2-1)*1)+4*(3*0^(3-1)*1))) 0 at hE₁
    norm_num at hE₁
    exact hE₁
  have hd : HasDerivAt (fun x => twoChiPsiRate p (b+c) b (doubledRulerRate x)) (b*96/361) 0 := by
    unfold twoChiPsiRate
    norm_num
    exact (hD.const_mul b).div_const 361
  have he₁ := (((hE.const_mul b).add (hL.const_mul c)).div_const 361).const_add (p+(b+c))
  have he : HasDerivAt (refinedTwistedPsi p b c) ((b*216+c*24)/361) 0 := by
    change HasDerivAt (refinedTwistedPsi p b c) ((b*216+c*(24*1))/361) 0 at he₁
    simpa only [mul_one] using he₁
  have hzero : twoChiPsiRate p (b+c) b (doubledRulerRate 0) = p+(b+c) := by
    simp [twoChiPsiRate, doubledRulerRate]
  have hz : refinedTwistedPsi p b c 0 = p+(b+c) := by simp [refinedTwistedPsi, tripledRulerRate]
  have hr : refinedReference p (b + c) 0 = p + calibrationWell (b + c) := by
    simp [refinedReference, twoChiReferenceRate]
  have hcont : ContinuousAt (refinedReference p (b+c)) 0 := by
    unfold refinedReference twoChiReferenceRate
    fun_prop
  have hn : ((b*216+c*24)/361-b*96/361)/96 = (5*b+c)/(4*361) := by ring
  simpa only [hn, twistPhaseRate] using
    measured_relative_rate_limit hh hk ha hb hzero hz hr hd he hcont

/-- Exported C19Core declaration: twist_phase_rate_positive. -/
theorem twist_phase_rate_positive (h p b c : ℝ)
    (hk : 0 < p + calibrationWell (b + c)) (ha : 0 < p + (b + c))
    (hb : h ^ 2 * (p + (b + c)) < 4) (hb' : 0 < b) (hc : 0 ≤ c) :
    0 < twistPhaseRate h p b c := by
  unfold twistPhaseRate relativeClockRate
  have hk' : 0 < 1 - h ^ 2 * (p + (b + c)) / 4 := by linarith
  positivity

/-- The common χ winding leaves a finite Ψ phase difference on the same
measured chart. Obtaining it does not require an amplifying instability. -/
theorem measured_twist_at_fixed_time (h p b c T : ℝ) (hh : 0 < h) (hp : 0 ≤ p)
    (hk : 0 < p + calibrationWell (b + c)) (ha : 0 < p + (b + c))
    (hb : h ^ 2 * (p + (b + c)) < 4) (hT : 0 ≤ T) :
    ∃ steps : ℕ → ℕ,
      Tendsto (fun j => (steps j : ℝ)*measuredSlowTick h
        (refinedReference p (b+c) (periodicRulerRefinement j)) (periodicRulerRefinement j))
        atTop (𝓝 T) ∧
      Tendsto (fun j =>
        (twistedChiHistory (j+3) p b c h (steps j)).psi 0 0 *
          star ((periodicTwoChi (j+3) p b c h (steps j)).psi 0 0))
        atTop (𝓝 ((p:ℂ)*Complex.exp (((T*twistPhaseRate h p b c:ℝ):ℂ)*Complex.I))) := by
  obtain ⟨steps, ht⟩ := sample_fixed_measured_time h p (b+c) T hh hk hT
  refine ⟨steps, ht, ?_⟩
  let x := periodicRulerRefinement
  let A : ℝ → ℝ := fun z => twoChiPsiRate p (b+c) b (doubledRulerRate z)
  let B : ℝ → ℝ := refinedTwistedPsi p b c
  let R : ℝ → ℝ := refinedReference p (b+c)
  have hx := periodic_ruler_refines.mono_right nhdsWithin_le_nhds
  have hA : Tendsto (A ∘ x) atTop (𝓝 (p+(b+c))) := by
    have hc : Continuous A := by unfold A twoChiPsiRate doubledRulerRate; fun_prop
    simpa [A, twoChiPsiRate, doubledRulerRate] using (hc.tendsto 0).comp hx
  have hB : Tendsto (B ∘ x) atTop (𝓝 (p+(b+c))) := by
    have hc : Continuous B := by unfold B refinedTwistedPsi tripledRulerRate; fun_prop
    simpa [B, refinedTwistedPsi, tripledRulerRate] using (hc.tendsto 0).comp hx
  have hR : Tendsto (R ∘ x) atTop (𝓝 (p + calibrationWell (b + c))) := by
    have hc : Continuous R := by unfold R refinedReference twoChiReferenceRate; fun_prop
    simpa [R, refinedReference, twoChiReferenceRate] using (hc.tendsto 0).comp hx
  have hAd := (tendsto_const_nhds (x := h^2)).mul hA
  have hBd := (tendsto_const_nhds (x := h^2)).mul hB
  have hband : ∀ᶠ j in atTop, 0 ≤ A (x j) ∧ 0 ≤ B (x j) ∧
      h^2*A (x j) ≤ 4 ∧ h^2*B (x j) ≤ 4 := by
    filter_upwards [hA.eventually (lt_mem_nhds ha), hB.eventually (lt_mem_nhds ha),
      hAd.eventually (gt_mem_nhds hb), hBd.eventually (gt_mem_nhds hb)] with j h₁ h₂ h₃ h₄
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩
  have hx₀ : ∀ᶠ j in atTop, x j ≠ 0 := (tendsto_nhdsWithin_iff.mp periodic_ruler_refines).2
  have hx₂ : ∀ᶠ j in atTop, x j < 2 := hx.eventually (gt_mem_nhds (by norm_num))
  have htick : ∀ᶠ j in atTop, measuredSlowTick h (R (x j)) (x j) ≠ 0 := by
    filter_upwards [hx₀, hx₂, hR.eventually (lt_mem_nhds hk)] with j h₀ h₂ hr
    unfold measuredSlowTick doubledRulerRate
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₀) (by linarith))
      (mul_ne_zero hh.ne' (Real.sqrt_pos.mpr hr).ne')
  have hlimit := relative_phase_at_measured_time hh.le hband
    ((twist_phase_rate_limit h p b c hh hk ha hb).comp periodic_ruler_refines) htick ht
  refine ((tendsto_const_nhds (x := (p:ℂ))).mul hlimit).congr ?_
  intro j
  rw [measured_twist_psi _ _ _ _ _ hp]
  have hL := (periodic_ruler_rates j).1
  have hD := (periodic_ruler_rates j).2
  have hE := tripled_ruler_rate (axisAngle (j+3))
  change (p:ℂ)*relativePhaseStep h (A (x j)) (B (x j)) ^ steps j = _
  simp only [A, B, x, refinedTwistedPsi, twistedRates, polarizedRates,
    periodicRulerRefinement] at hL hD hE ⊢
  rw [hL, hD, hE]
  congr 4
  ring

/-- Exported C19Core declaration: phase_pair_separates_at_measured_time. -/
theorem phase_pair_separates_at_measured_time (h p b c : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hk : 0 < p + calibrationWell (b + c)) (ha : 0 < p + (b + c))
    (hb : h ^ 2 * (p + (b + c)) < 4) (hb' : 0 < b) (hc : 0 ≤ c) :
    ∃ T > 0, ∃ steps : ℕ → ℕ,
      Tendsto (fun j => (steps j : ℝ)*measuredSlowTick h
        (refinedReference p (b+c) (periodicRulerRefinement j)) (periodicRulerRefinement j))
        atTop (𝓝 T) ∧
      Tendsto (fun j => (twistedChiHistory (j+3) p b c h (steps j)).psi 0 0 *
          star ((periodicTwoChi (j+3) p b c h (steps j)).psi 0 0))
        atTop (𝓝 (-(p:ℂ))) := by
  have hω := twist_phase_rate_positive h p b c hk ha hb hb' hc
  let T := Real.pi/twistPhaseRate h p b c
  have hT : 0 < T := div_pos Real.pi_pos hω
  obtain ⟨steps,ht,he⟩ := measured_twist_at_fixed_time h p b c T hh hp.le hk ha hb hT.le
  have hz : T*twistPhaseRate h p b c = Real.pi := div_mul_cancel₀ Real.pi hω.ne'
  rw [hz, Complex.exp_pi_mul_I, mul_neg_one] at he
  exact ⟨T,hT,steps,ht,he⟩

/-- The parameters used in the replay satisfy the full native time-step
band for both histories at every lattice size. -/
theorem phase_closure_witness_histories (N : ℕ) [NeZero N] (n : ℕ) :
    let g := c19Bond (periodicC19Geometry N)
    let base := periodicTwoChi N 4 64 192 (1/64)
    let twist := twistedChiHistory N 4 64 192 (1/64)
    LeanGauge.advance (1/64) g (base n) (base (n+1)) = base (n+2) ∧
      LeanGauge.advance (1/64) g (twist n) (twist (n+1)) = twist (n+2) := by
  have hband (θ : ℝ) : 0 ≤ axisStencilRate θ ∧ axisStencilRate θ ≤ 48 := by
    unfold axisStencilRate
    constructor
    · linarith [Real.cos_le_one θ]
    · linarith [Real.neg_one_le_cos θ]
  obtain ⟨hL₀,hL₁⟩ := hband (axisAngle N)
  obtain ⟨hD₀,hD₁⟩ := hband (2*axisAngle N)
  obtain ⟨hE₀,hE₁⟩ := hband (3*axisAngle N)
  have hs (K : ℝ) (h₀ : 0 ≤ K) (h₁ : K ≤ 300) : 0 ≤ centeredPhaseRateSq (1/64) K := by
    unfold centeredPhaseRateSq
    exact mul_nonneg h₀ (by norm_num; linarith)
  dsimp only
  constructor
  · apply periodic_twoChi_exact _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _ _ n
    all_goals
      apply hs <;> norm_num [twoChiPsiRate, twoChiProbeRate, twoChiReferenceRate, calibrationWell]
      all_goals linarith
  · refine twisted_chi_history_exact N 4 64 192 (1 / 64)
      (by norm_num) (by norm_num) (by norm_num) n ?_
    dsimp only
    refine ⟨hs _ ?_ ?_, hs _ ?_ ?_, hs _ ?_ ?_⟩
    all_goals (norm_num [twistedRates, polarizedRates, calibrationWell]; linarith)

/-- One certified pair of native histories has the same launch data for
the proposed phase closure and opposite limiting Ψ phases at a fixed
measured time. Both reference waves are evolved by the native update. -/
theorem phase_only_closure_counterexample :
    let h : ℝ := 1/64
    let base := fun (j n : ℕ) => periodicTwoChi (j+3) 4 64 192 h n
    let twist := fun (j n : ℕ) => twistedChiHistory (j+3) 4 64 192 h n
    ∃ T > 0, ∃ steps : ℕ → ℕ,
      (∀ j n, let g := c19Bond (periodicC19Geometry (j+3))
        LeanGauge.advance h g (base j n) (base j (n+1)) = base j (n+2) ∧
        LeanGauge.advance h g (twist j n) (twist j (n+1)) = twist j (n+2)) ∧
      (∀ j i, (base j 0).psi i = (twist j 0).psi i ∧
        chiWaveBeat (base j 0) i = chiWaveBeat (twist j 0) i ∧
        normSq ((base j 0).chi i 1) = normSq ((twist j 0).chi i 1) ∧
        normSq ((base j 0).chi i 2) = normSq ((twist j 0).chi i 2)) ∧
      Tendsto (fun j => (steps j : ℝ)*measuredSlowTick h
        (refinedReference 4 256 (periodicRulerRefinement j)) (periodicRulerRefinement j))
        atTop (𝓝 T) ∧
      Tendsto (fun j => (twist j (steps j)).psi 0 0 * star ((base j (steps j)).psi 0 0))
        atTop (𝓝 (-4:ℂ)) := by
  dsimp only
  obtain ⟨T,hT,steps,ht,he⟩ := phase_pair_separates_at_measured_time (1/64) 4 64 192
    (by norm_num) (by norm_num) (by norm_num [calibrationWell]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T,hT,steps,fun j n => phase_closure_witness_histories (j+3) n,
    fun j i => twisted_initial_readouts (j+3) 4 64 192 (1/64) i, ?_, ?_⟩
  · norm_num at ht ⊢
    exact ht
  · simpa using he

end
end C19Core.CoarseGraining
