/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Staggered
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Native C19 symplecticity from the complete action -/

@[expose] public section

namespace Liouville

@[fun_prop] theorem contDiff_complex_re (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : ℂ => z.re) := by
  convert Complex.reCLM.contDiff (n := n) using 1
  funext z
  exact (Complex.reCLM_apply z).symm

@[fun_prop] theorem contDiff_complex_im (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : ℂ => z.im) := by
  convert Complex.imCLM.contDiff (n := n) using 1
  funext z
  exact (Complex.imCLM_apply z).symm

@[fun_prop] theorem contDiff_wedge {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (n : WithTop ℕ∞)
    {f g : α → LeanDirac.C3} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => LeanDirac.wedge (f x) (g x)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simp only [LeanDirac.wedge, Fin.zero_eta, Fin.isValue]
    fun_prop
  · simp only [LeanDirac.wedge, Fin.mk_one, Fin.isValue]
    fun_prop
  · simp only [LeanDirac.wedge, Fin.reduceFinMk, Fin.isValue]
    fun_prop

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Canonical real symplectic form on a configuration--momentum pair. -/
def canonicalForm (u v : G × G) : ℝ :=
  inner ℝ u.1 v.2 - inner ℝ u.2 v.1

/-- Tangent update of position-Verlet for a force with linear response `A`. -/
def tangentPairStep (h : ℝ) (A : G →ₗ[ℝ] G) (u : G × G) : G × G :=
  (u.2, 2 • u.2 - u.1 + h ^ 2 • A u.2)

/-- The exact symplectic defect of one tangent step is the antisymmetric
part of the force response. -/
theorem tangentPairStep_form_defect (h : ℝ) (A : G →ₗ[ℝ] G)
    (u v : G × G) :
    canonicalForm (tangentPairStep h A u) (tangentPairStep h A v) -
      canonicalForm u v =
      h ^ 2 * (inner ℝ u.2 (A v.2) - inner ℝ (A u.2) v.2) := by
  simp [canonicalForm, tangentPairStep, two_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- A symmetric force response preserves the canonical two-form exactly. -/
theorem tangentPairStep_symplectic (h : ℝ) (A : G →ₗ[ℝ] G)
    (hA : ∀ u v : G, inner ℝ (A u) v = inner ℝ u (A v))
    (u v : G × G) :
    canonicalForm (tangentPairStep h A u) (tangentPairStep h A v) =
      canonicalForm u v := by
  rw [← sub_eq_zero, tangentPairStep_form_defect, ← hA]
  ring

theorem nativePotential_contDiff {S E : Type} [Fintype S] [Fintype E]
    (bond : E → LeanDirac.Bond S) :
    ContDiff ℝ 2 (fun q : Coord S =>
      LeanDirac.substratePotential 19 (decode q) bond) := by
  unfold LeanDirac.substratePotential LeanDirac.substrateSitePotential
    LeanDirac.substrateRadialWell LeanDirac.substrateChiSpringBond
    LeanDirac.exteriorAreaBond LeanDirac.density LeanDirac.difference
    decode
  simp_rw [Complex.normSq_apply]
  fun_prop

/-- Mixed variations of the complete on-site, spring and wedge-area
potential commute at every finite native state. -/
theorem nativePotential_hessian_symmetric {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q u v : Coord S) :
    (fderiv ℝ (fderiv ℝ (fun x : Coord S =>
      LeanDirac.substratePotential 19 (decode x) bond)) q) u v =
    (fderiv ℝ (fderiv ℝ (fun x : Coord S =>
      LeanDirac.substratePotential 19 (decode x) bond)) q) v u := by
  have hs := ((nativePotential_contDiff bond).contDiffAt (x := q)).isSymmSndFDerivAt
    (by simp)
  exact hs u v

/-- The Fréchet derivative in the lossless complex coordinate chart equals
the exact action first variation for every joint Ψ--χ direction. -/
theorem nativePotential_fderiv {S E : Type} [Fintype S] [Fintype E]
    (bond : E → LeanDirac.Bond S) (q d : Coord S) :
    (fderiv ℝ (fun x : Coord S =>
      LeanDirac.substratePotential 19 (decode x) bond) q) d =
      LeanDirac.substratePotentialFirstVariation 19 (decode q) (decode d) bond := by
  have hline : (fun t : ℝ =>
      LeanDirac.substratePotential 19 (decode (q + t • d)) bond) =
      (fun t : ℝ => LeanDirac.substratePotential 19
        (LeanDirac.stateLine (decode q) (decode d) t) bond) := by
    funext t
    congr 1
  have hd : HasLineDerivAt ℝ
      (fun x : Coord S => LeanDirac.substratePotential 19 (decode x) bond)
      (LeanDirac.substratePotentialFirstVariation 19 (decode q) (decode d) bond)
      q d := by
    change HasDerivAt (fun t : ℝ =>
      LeanDirac.substratePotential 19 (decode (q + t • d)) bond) _ 0
    rw [hline]
    exact LeanDirac.substrate_potential_hasDerivAt 19 (decode q) (decode d) bond
  rw [← ((nativePotential_contDiff bond).differentiable (by decide) q).lineDeriv_eq_fderiv]
  exact hd.lineDeriv

/-- A single real or imaginary native coordinate variation. -/
noncomputable def coordProbe {S : Type} (c : Bool × S × Fin 3) (z : ℂ) : Coord S :=
  by
    classical
    exact fun d => if d = c then z else 0

theorem coord_decomposition {S : Type} [Fintype S] (v : Coord S) :
    v = (Finset.univ : Finset (Bool × S × Fin 3)).sum (fun c =>
      (v c).re • coordProbe c 1 + (v c).im • coordProbe c Complex.I) := by
  classical
  funext d
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, coordProbe]
  simp [Finset.sum_add_distrib]

theorem decode_real_probe {S : Type} (x : S) (i : Fin 3) (z : ℂ) :
    decode (coordProbe (false, x, i) z) =
      ⟨LeanGauge.probe x i z, 0⟩ := by
  classical
  unfold decode
  congr 1; funext y j; simp [coordProbe, LeanGauge.probe]

theorem decode_chi_probe {S : Type} (x : S) (i : Fin 3) (z : ℂ) :
    decode (coordProbe (true, x, i) z) =
      ⟨0, LeanGauge.probe x i z⟩ := by
  classical
  unfold decode
  congr 1; funext y j; simp [coordProbe, LeanGauge.probe]

theorem acceleration_psi_real_derivative {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) (x : S) (i : Fin 3) :
    (coordAcceleration bond q (false, x, i)).re =
      - (fderiv ℝ (fun z : Coord S =>
        LeanDirac.substratePotential 19 (decode z) bond) q)
          (coordProbe (false, x, i) 1) := by
  rw [nativePotential_fderiv, decode_real_probe]
  rfl

theorem acceleration_psi_imag_derivative {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) (x : S) (i : Fin 3) :
    (coordAcceleration bond q (false, x, i)).im =
      - (fderiv ℝ (fun z : Coord S =>
        LeanDirac.substratePotential 19 (decode z) bond) q)
          (coordProbe (false, x, i) Complex.I) := by
  rw [nativePotential_fderiv, decode_real_probe]
  rfl

theorem acceleration_chi_real_derivative {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) (x : S) (i : Fin 3) :
    (coordAcceleration bond q (true, x, i)).re =
      - (fderiv ℝ (fun z : Coord S =>
        LeanDirac.substratePotential 19 (decode z) bond) q)
          (coordProbe (true, x, i) 1) := by
  rw [nativePotential_fderiv, decode_chi_probe]
  rfl

theorem acceleration_chi_imag_derivative {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) (x : S) (i : Fin 3) :
    (coordAcceleration bond q (true, x, i)).im =
      - (fderiv ℝ (fun z : Coord S =>
        LeanDirac.substratePotential 19 (decode z) bond) q)
          (coordProbe (true, x, i) Complex.I) := by
  rw [nativePotential_fderiv, decode_chi_probe]
  rfl

/-- The real coordinate gradient of the exact native potential. -/
noncomputable def nativeGradient {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) : Coord S := fun c =>
  ⟨(fderiv ℝ (fun z : Coord S =>
      LeanDirac.substratePotential 19 (decode z) bond) q) (coordProbe c 1),
   (fderiv ℝ (fun z : Coord S =>
      LeanDirac.substratePotential 19 (decode z) bond) q) (coordProbe c Complex.I)⟩

/-- The force actually used by `LeanGauge.advance` is the negative
coordinate gradient of the entire native Ψ--χ potential. -/
theorem coordAcceleration_eq_neg_nativeGradient {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S) (q : Coord S) :
    coordAcceleration bond q = -nativeGradient bond q := by
  funext ⟨b, x, i⟩
  cases b
  · apply Complex.ext
    · simpa [nativeGradient] using acceleration_psi_real_derivative bond q x i
    · simpa [nativeGradient] using acceleration_psi_imag_derivative bond q x i
  · apply Complex.ext
    · simpa [nativeGradient] using acceleration_chi_real_derivative bond q x i
    · simpa [nativeGradient] using acceleration_chi_imag_derivative bond q x i

/-- The real Euclidean pairing in the finite complex coordinate chart. -/
def coordPair {S : Type} [Fintype S] (u v : Coord S) : ℝ :=
  (Finset.univ : Finset (Bool × S × Fin 3)).sum fun c =>
    (u c).re * (v c).re + (u c).im * (v c).im

theorem nativePotential_fderiv_eq_coordPair {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q d : Coord S) :
    (fderiv ℝ (fun z : Coord S =>
      LeanDirac.substratePotential 19 (decode z) bond) q) d =
      coordPair (nativeGradient bond q) d := by
  conv_lhs => rw [coord_decomposition d]
  simp [coordPair, nativeGradient, map_sum, map_add, map_smul,
    mul_comm]

theorem coordPair_comm {S : Type} [Fintype S] (u v : Coord S) :
    coordPair u v = coordPair v u := by
  simp only [coordPair]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem coordPair_probe_one {S : Type} [Fintype S]
    (u : Coord S) (c : Bool × S × Fin 3) :
    coordPair u (coordProbe c 1) = (u c).re := by
  classical
  have hterm (d : Bool × S × Fin 3) :
      (u d).re * (coordProbe c 1 d).re +
        (u d).im * (coordProbe c 1 d).im =
      if d = c then (u c).re else 0 := by
    by_cases hd : d = c <;> simp [coordProbe, hd]
  simp [coordPair, hterm]

theorem coordPair_probe_imag {S : Type} [Fintype S]
    (u : Coord S) (c : Bool × S × Fin 3) :
    coordPair u (coordProbe c Complex.I) = (u c).im := by
  classical
  have hterm (d : Bool × S × Fin 3) :
      (u d).re * (coordProbe c Complex.I d).re +
        (u d).im * (coordProbe c Complex.I d).im =
      if d = c then (u c).im else 0 := by
    by_cases hd : d = c <;> simp [coordProbe, hd]
  simp [coordPair, hterm]

theorem coordPair_zero_right {S : Type} [Fintype S] (u : Coord S) :
    coordPair u 0 = 0 := by simp [coordPair]

theorem coordPair_zero_left {S : Type} [Fintype S] (u : Coord S) :
    coordPair 0 u = 0 := by simp [coordPair]

theorem coordPair_add_left {S : Type} [Fintype S] (u v w : Coord S) :
    coordPair (u + v) w = coordPair u w + coordPair v w := by
  simp [coordPair, Finset.sum_add_distrib, add_mul, Pi.add_apply]
  abel

theorem coordPair_add_right {S : Type} [Fintype S] (u v w : Coord S) :
    coordPair u (v + w) = coordPair u v + coordPair u w := by
  rw [coordPair_comm, coordPair_add_left, coordPair_comm v u, coordPair_comm w u]

theorem coordPair_smul_left {S : Type} [Fintype S]
    (a : ℝ) (u v : Coord S) :
    coordPair (a • u) v = a * coordPair u v := by
  simp [coordPair, Finset.mul_sum, Pi.smul_apply, mul_add, mul_assoc]

theorem coordPair_smul_right {S : Type} [Fintype S]
    (a : ℝ) (u v : Coord S) :
    coordPair u (a • v) = a * coordPair u v := by
  rw [coordPair_comm, coordPair_smul_left, coordPair_comm v u]

theorem coordPair_neg_left {S : Type} [Fintype S] (u v : Coord S) :
    coordPair (-u) v = -coordPair u v := by
  simpa using coordPair_smul_left (-1) u v

theorem coordPair_neg_right {S : Type} [Fintype S] (u v : Coord S) :
    coordPair u (-v) = -coordPair u v := by
  simpa using coordPair_smul_right (-1) u v

/-- The force response given by the Hessian of the exact native potential.
Both fields and every bond are included before taking this derivative. -/
noncomputable def nativeHessianResponse {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q u : Coord S) : Coord S := fun c =>
  ⟨-((fderiv ℝ (fderiv ℝ (fun z : Coord S =>
      LeanDirac.substratePotential 19 (decode z) bond)) q) u)
        (coordProbe c 1),
   -((fderiv ℝ (fderiv ℝ (fun z : Coord S =>
      LeanDirac.substratePotential 19 (decode z) bond)) q) u)
        (coordProbe c Complex.I)⟩

/-- The Hessian response as a continuous real-linear operator on the
finite native configuration chart. -/
noncomputable def nativeHessianCLM {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) : Coord S →L[ℝ] Coord S := by
  let H := fderiv ℝ (fderiv ℝ (fun z : Coord S =>
    LeanDirac.substratePotential 19 (decode z) bond)) q
  exact ContinuousLinearMap.pi (fun c =>
    -((Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp
      ((H.flip (coordProbe c 1)).prod (H.flip (coordProbe c Complex.I)))))

theorem nativeHessianCLM_apply {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q u : Coord S) : nativeHessianCLM bond q u =
      nativeHessianResponse bond q u := by
  funext c
  apply Complex.ext <;> simp [nativeHessianCLM, nativeHessianResponse,
    Complex.equivRealProdCLM_symm_apply]

theorem nativeGradient_hasFDerivAt {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) :
    HasFDerivAt (nativeGradient bond) (-(nativeHessianCLM bond q)) q := by
  let U : Coord S → ℝ := fun z =>
    LeanDirac.substratePotential 19 (decode z) bond
  let H := fderiv ℝ (fderiv ℝ U) q
  have hU : ContDiff ℝ 2 U := nativePotential_contDiff bond
  have hf : HasFDerivAt (fderiv ℝ U) H q :=
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) q).hasFDerivAt
  let D : Coord S →L[ℝ] Coord S := ContinuousLinearMap.pi (fun c =>
    (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp
      ((H.flip (coordProbe c 1)).prod (H.flip (coordProbe c Complex.I))))
  have hpi : HasFDerivAt (nativeGradient bond) D q := by
    change HasFDerivAt (fun x c => nativeGradient bond x c) D q
    apply hasFDerivAt_pi.mpr
    intro c
    have hr : HasFDerivAt (fun x => (fderiv ℝ U x) (coordProbe c 1))
        (H.flip (coordProbe c 1)) q := by
      simpa using hf.clm_apply (hasFDerivAt_const (coordProbe c 1) q)
    have hi : HasFDerivAt (fun x => (fderiv ℝ U x) (coordProbe c Complex.I))
        (H.flip (coordProbe c Complex.I)) q := by
      simpa using hf.clm_apply (hasFDerivAt_const (coordProbe c Complex.I) q)
    have hc := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasFDerivAt.comp
      q (hr.prodMk hi)
    convert hc using 1
    funext x
    apply Complex.ext <;> simp [nativeGradient, U, Complex.equivRealProdCLM_symm_apply]
  apply hpi.congr_fderiv
  ext x c
  apply Complex.ext <;> simp [D, nativeHessianCLM, H, U,
    Complex.equivRealProdCLM_symm_apply]

theorem coordAcceleration_hasFDerivAt {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q : Coord S) :
    HasFDerivAt (coordAcceleration bond) (nativeHessianCLM bond q) q := by
  have heq : coordAcceleration bond = fun x => -nativeGradient bond x := by
    funext x
    exact coordAcceleration_eq_neg_nativeGradient bond x
  rw [heq]
  convert (nativeGradient_hasFDerivAt bond q).neg using 1
  module

/-- Linearized Verlet update determined by the native potential Hessian. -/
noncomputable def nativeTangentStep {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (q : Coord S)
    (u : Coord S × Coord S) : Coord S × Coord S :=
  (u.2, 2 • u.2 - u.1 + h ^ 2 • nativeHessianResponse bond q u.2)

/-- The exact tangent step as a continuous linear operator. -/
noncomputable def nativeTangentCLM {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (q : Coord S) :
    (Coord S × Coord S) →L[ℝ] (Coord S × Coord S) :=
  let fst := ContinuousLinearMap.fst ℝ (Coord S) (Coord S)
  let snd := ContinuousLinearMap.snd ℝ (Coord S) (Coord S)
  snd.prod (((2 : ℝ) • snd - fst) +
    h ^ 2 • (nativeHessianCLM bond q).comp snd)

theorem nativeTangentCLM_apply {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (q : Coord S)
    (u : Coord S × Coord S) :
    nativeTangentCLM h bond q u = nativeTangentStep h bond q u := by
  simp [nativeTangentCLM, nativeTangentStep, nativeHessianCLM_apply, two_smul]

theorem nativePairStep_hasFDerivAt {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (z : Coord S × Coord S) :
    HasFDerivAt (nativePairStep h bond) (nativeTangentCLM h bond z.2) z := by
  let F := coordAcceleration bond
  let A := nativeHessianCLM bond z.2
  have hf : HasFDerivAt F A z.2 := coordAcceleration_hasFDerivAt bond z.2
  have hfst : HasFDerivAt (fun x : Coord S × Coord S => x.1)
      (ContinuousLinearMap.fst ℝ (Coord S) (Coord S)) z := by fun_prop
  have hsnd : HasFDerivAt (fun x : Coord S × Coord S => x.2)
      (ContinuousLinearMap.snd ℝ (Coord S) (Coord S)) z := by fun_prop
  have hforce := hf.comp z hsnd
  have hsecond := ((hsnd.const_smul (2 : ℝ)).sub hfst).add
    (hforce.const_smul (h ^ 2))
  have hpair := hsnd.prodMk hsecond
  have heq (x : Coord S × Coord S) :
      nativePairStep h bond x =
        (x.2, (2 : ℝ) • x.2 - x.1 + h ^ 2 • F x.2) := by
    rw [nativePairStep_eq_pairStep]
    simp [pairStep, F, two_smul]
  have hstep := hpair.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  apply hstep.congr_fderiv
  rfl

theorem nativePairStep_fderiv {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (z u : Coord S × Coord S) :
    (fderiv ℝ (nativePairStep h bond) z) u =
      nativeTangentStep h bond z.2 u := by
  rw [(nativePairStep_hasFDerivAt h bond z).fderiv]
  exact nativeTangentCLM_apply h bond z.2 u

theorem coordPair_nativeHessianResponse {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q u v : Coord S) :
    coordPair (nativeHessianResponse bond q u) v =
      -((fderiv ℝ (fderiv ℝ (fun z : Coord S =>
        LeanDirac.substratePotential 19 (decode z) bond)) q) u) v := by
  conv_rhs => rw [coord_decomposition v]
  simp only [coordPair, nativeHessianResponse, map_sum, map_add, map_smul,
    smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem nativeHessianResponse_symmetric {S E : Type}
    [Fintype S] [Fintype E] (bond : E → LeanDirac.Bond S)
    (q u v : Coord S) :
    coordPair (nativeHessianResponse bond q u) v =
      coordPair u (nativeHessianResponse bond q v) := by
  calc
    coordPair (nativeHessianResponse bond q u) v =
        -((fderiv ℝ (fderiv ℝ (fun z : Coord S =>
          LeanDirac.substratePotential 19 (decode z) bond)) q) u) v :=
      coordPair_nativeHessianResponse bond q u v
    _ = -((fderiv ℝ (fderiv ℝ (fun z : Coord S =>
          LeanDirac.substratePotential 19 (decode z) bond)) q) v) u := by
      rw [nativePotential_hessian_symmetric bond q u v]
    _ = coordPair (nativeHessianResponse bond q v) u :=
      (coordPair_nativeHessianResponse bond q v u).symm
    _ = coordPair u (nativeHessianResponse bond q v) :=
      coordPair_comm _ _

/-- The canonical two-form in the actual finite complex-field chart. -/
def nativeCanonicalForm {S : Type} [Fintype S]
    (u v : Coord S × Coord S) : ℝ :=
  coordPair u.1 v.2 - coordPair u.2 v.1

/-- Coordinate probes show that the native two-form has no hidden null
directions in either Ψ or χ, real or imaginary. -/
theorem nativeCanonicalForm_nondegenerate {S : Type} [Fintype S]
    (u : Coord S × Coord S)
    (hu : ∀ v : Coord S × Coord S, nativeCanonicalForm u v = 0) :
    u = 0 := by
  rcases u with ⟨p, q⟩
  have hp (c : Bool × S × Fin 3) : p c = 0 := by
    have hre := hu (0, coordProbe c 1)
    have him := hu (0, coordProbe c Complex.I)
    have hre' : (p c).re = 0 := by
      simpa [nativeCanonicalForm, coordPair_probe_one,
        coordPair_zero_right] using hre
    have him' : (p c).im = 0 := by
      simpa [nativeCanonicalForm, coordPair_probe_imag,
        coordPair_zero_right] using him
    apply Complex.ext <;> simp [hre', him']
  have hq (c : Bool × S × Fin 3) : q c = 0 := by
    have hre := hu (coordProbe c 1, 0)
    have him := hu (coordProbe c Complex.I, 0)
    have hre' : (q c).re = 0 := by
      simpa [nativeCanonicalForm, coordPair_probe_one,
        coordPair_zero_right] using hre
    have him' : (q c).im = 0 := by
      simpa [nativeCanonicalForm, coordPair_probe_imag,
        coordPair_zero_right] using him
    apply Complex.ext <;> simp [hre', him']
  ext c
  · exact hp c
  · exact hq c

/-- The native action's symmetric Hessian makes the Verlet tangent update
preserve the canonical two-form at every finite state, with no small-step
assumption. -/
theorem nativeTangentStep_symplectic {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (q : Coord S)
    (u v : Coord S × Coord S) :
    nativeCanonicalForm (nativeTangentStep h bond q u)
      (nativeTangentStep h bond q v) = nativeCanonicalForm u v := by
  simp only [nativeCanonicalForm, nativeTangentStep]
  simp only [coordPair_add_left, coordPair_add_right, coordPair_smul_left,
    coordPair_smul_right, coordPair_neg_left, coordPair_neg_right,
    sub_eq_add_neg, two_smul]
  rw [nativeHessianResponse_symmetric bond q u.2 v.2]
  ring

/-- The Fréchet derivative of the *implemented* full two-field C19 update
preserves the canonical symplectic form at every finite configuration.
Unlike volume preservation, this uses the action's symmetric mixed Ψ--χ
variations and would fail for a generic nonconservative force. -/
theorem nativePairStep_symplectic {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (z u v : Coord S × Coord S) :
    nativeCanonicalForm
        ((fderiv ℝ (nativePairStep h bond) z) u)
        ((fderiv ℝ (nativePairStep h bond) z) v) =
      nativeCanonicalForm u v := by
  rw [nativePairStep_fderiv, nativePairStep_fderiv]
  exact nativeTangentStep_symplectic h bond z.2 u v

/-- No nonzero native two-field perturbation can collapse to zero under one
linearized update, at any step size or background. -/
theorem nativePairStep_fderiv_injective {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (z : Coord S × Coord S) :
    Function.Injective ((fderiv ℝ (nativePairStep h bond) z) :
      (Coord S × Coord S) → (Coord S × Coord S)) := by
  intro u v huv
  let d := u - v
  have hd : (fderiv ℝ (nativePairStep h bond) z) d = 0 := by
    simp [d, map_sub, huv]
  have hform (w : Coord S × Coord S) : nativeCanonicalForm d w = 0 := by
    have hs := nativePairStep_symplectic h bond z d w
    rw [hd] at hs
    simpa [nativeCanonicalForm, coordPair_zero_left] using hs.symm
  exact sub_eq_zero.mp (nativeCanonicalForm_nondegenerate d hform)

/-- Every finite native orbit is differentiable in its initial two field
layers, including the reciprocal χ response at every intermediate step. -/
theorem nativePairStep_iterate_differentiableAt {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (n : ℕ)
    (z : Coord S × Coord S) :
    DifferentiableAt ℝ ((nativePairStep h bond)^[n]) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      simpa [Function.iterate_succ] using
        (ih (nativePairStep h bond z)).comp z
          (nativePairStep_hasFDerivAt h bond z).differentiableAt

/-- The same action-derived symplectic form survives every finite number
of unrestricted native Ψ--χ updates. -/
theorem nativePairStep_iterate_symplectic {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ)
    (bond : E → LeanDirac.Bond S) (n : ℕ)
    (z u v : Coord S × Coord S) :
    nativeCanonicalForm
        ((fderiv ℝ ((nativePairStep h bond)^[n]) z) u)
        ((fderiv ℝ ((nativePairStep h bond)^[n]) z) v) =
      nativeCanonicalForm u v := by
  induction n generalizing z u v with
  | zero => simp [Function.iterate_zero]
  | succ n ih =>
      rw [Function.iterate_succ, fderiv_comp z
        (nativePairStep_iterate_differentiableAt h bond n
          (nativePairStep h bond z))
        (nativePairStep_hasFDerivAt h bond z).differentiableAt]
      simp only [ContinuousLinearMap.comp_apply]
      exact (ih (nativePairStep h bond z)
        ((fderiv ℝ (nativePairStep h bond) z) u)
        ((fderiv ℝ (nativePairStep h bond) z) v)).trans
          (nativePairStep_symplectic h bond z u v)

/-- Specialization to the pinned six face and twelve edge directions. -/
theorem c19_pair_symplectic {S : Type} [Fintype S]
    (geometry : LeanDirac.C19Lattice S) (h : ℝ)
    (z u v : Coord S × Coord S) :
    nativeCanonicalForm
        ((fderiv ℝ (nativePairStep h (LeanDirac.c19Bond geometry)) z) u)
        ((fderiv ℝ (nativePairStep h (LeanDirac.c19Bond geometry)) z) v) =
      nativeCanonicalForm u v :=
  nativePairStep_symplectic h (LeanDirac.c19Bond geometry) z u v

/-- Every finite C19 orbit preserves the same symplectic form. -/
theorem c19_iterate_symplectic {S : Type} [Fintype S]
    (geometry : LeanDirac.C19Lattice S) (h : ℝ) (n : ℕ)
    (z u v : Coord S × Coord S) :
    nativeCanonicalForm
        ((fderiv ℝ ((nativePairStep h (LeanDirac.c19Bond geometry))^[n]) z) u)
        ((fderiv ℝ ((nativePairStep h (LeanDirac.c19Bond geometry))^[n]) z) v) =
      nativeCanonicalForm u v :=
  nativePairStep_iterate_symplectic h (LeanDirac.c19Bond geometry) n z u v

end Liouville
