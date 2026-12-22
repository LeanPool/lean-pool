/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Denominator

public import Mathlib.Topology.Sequences

/-! # Five exact samples give compactness of fixed-degree Laurent inputs -/

@[expose] public section

noncomputable section
open Filter Set Matrix
open scoped Topology Matrix.Norms.Operator

namespace C153.FastPairC6

/-- Evaluate a Laurent polynomial with exponents minus one through one. -/
def evalL1 (a : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  a 0*z⁻¹+a 1+a 2*z

/-- Evaluate a Laurent polynomial with exponents minus two through two. -/
def evalL2 (a : Fin 5 → ℂ) (z : ℂ) : ℂ :=
  a 0*(z⁻¹)^2+a 1*z⁻¹+a 2+a 3*z+a 4*z^2

/-- Existence of Laurent coefficients of order at most one on nonzero arguments. -/
def HasL1 (f : ℂ → ℂ) : Prop := ∃ a : Fin 3 → ℂ, ∀ z ≠ 0, f z = evalL1 a z
/-- Existence of Laurent coefficients of order at most two on nonzero arguments. -/
def HasL2 (f : ℂ → ℂ) : Prop := ∃ a : Fin 5 → ℂ, ∀ z ≠ 0, f z = evalL2 a z

theorem const_hasL2 (a : ℂ) : HasL2 (fun _ => a) := by
  refine ⟨![0,0,a,0,0], fun z _ => ?_⟩
  simp [evalL2]

theorem hasL1_to_hasL2 {f : ℂ → ℂ} (h : HasL1 f) : HasL2 f := by
  obtain ⟨a,ha⟩ := h
  exact ⟨![0,a 0,a 1,a 2,0], fun z hz => by simp [ha z hz,evalL1,evalL2]⟩

theorem hasL1_const_mul {f : ℂ → ℂ} (h : HasL1 f) (k : ℂ) :
    HasL1 (fun z => k*f z) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i => k*a i, fun z hz => ?_⟩
  change k*f z = _
  rw [ha z hz]
  unfold evalL1
  ring

theorem hasL2_add {f g : ℂ → ℂ} (hf : HasL2 f) (hg : HasL2 g) :
    HasL2 (fun z => f z+g z) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun i => a i+b i, fun z hz => ?_⟩
  change f z+g z = _
  rw [ha z hz,hb z hz]
  unfold evalL2
  ring

theorem hasL1_mul_hasL1 {f g : ℂ → ℂ} (hf : HasL1 f) (hg : HasL1 g) :
    HasL2 (fun z => f z*g z) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨![a 0*b 0, a 0*b 1+a 1*b 0, a 0*b 2+a 1*b 1+a 2*b 0,
    a 1*b 2+a 2*b 1, a 2*b 2], fun z hz => ?_⟩
  change f z*g z = _
  rw [ha z hz,hb z hz]
  norm_num [evalL1, evalL2]
  field_simp
  ring

theorem evalL2_analyticAt (a : Fin 5 → ℂ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (evalL2 a) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have hi := h.inv hz
  exact ((((analyticAt_const.fun_mul (hi.pow 2)).fun_add
    (analyticAt_const.fun_mul hi)).fun_add analyticAt_const).fun_add
    (analyticAt_const.fun_mul h)).fun_add (analyticAt_const.fun_mul (h.pow 2))

/-- The five fixed nonzero points used to identify Laurent coefficients. -/
def samplePoint (j : Fin 5) : ℂ :=
  ![(1:ℂ),-1,Complex.I,-Complex.I,2] j

theorem samplePoint_in_band (j : Fin 5) : samplePoint j ∈ band 2 := by
  fin_cases j <;> norm_num [samplePoint, band, norm_inv, Complex.norm_I, Set.mem_ofPred_eq]

/-- Recover the five Laurent coefficients from five evaluation values. -/
def decodeL2 (v : Fin 5 → ℂ) : Fin 5 → ℂ :=
  let s := (v 0+v 1-v 2-v 3)/4
  let c := (v 0+v 1+v 2+v 3)/4
  let r := (v 0-v 1)/2
  let q := (-Complex.I/2)*(v 2-v 3)
  let b := (r-q)/2
  let d := (r+q)/2
  let e := (4/15)*(v 4-b/2-c-2*d-s/4)
  ![s-e,b,c,d,e]

/-- Exact fixed five-node interpolation; no numerical root fit is used. -/
theorem decodeL2_eval (a : Fin 5 → ℂ) : decodeL2 (fun j => evalL2 a (samplePoint j)) = a := by
  funext i
  fin_cases i <;>
    norm_num [decodeL2, samplePoint, evalL2, Complex.inv_I, Complex.I_sq] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem decodeL2_apply_of_rep {f : ℂ → ℂ} (hf : HasL2 f) (z : ℂ) (hz : z ≠ 0) :
    evalL2 (decodeL2 (fun j => f (samplePoint j))) z = f z := by
  obtain ⟨a,ha⟩ := hf
  have h : (fun j => f (samplePoint j)) = fun j => evalL2 a (samplePoint j) :=
    funext fun j => ha _ (samplePoint_in_band j).1
  rw [h, decodeL2_eval, ha z hz]

private theorem continuous_decodeL2_eval {I : Type*} (i : I) (z : ℂ) :
    Continuous (fun x : (I × Fin 5) → ℂ => evalL2 (decodeL2 (fun j => x (i,j))) z) := by
  let S := fun v : Fin 5 → ℂ => (v 0+v 1-v 2-v 3)/4
  let C := fun v : Fin 5 → ℂ => (v 0+v 1+v 2+v 3)/4
  let R := fun v : Fin 5 → ℂ => (v 0-v 1)/2
  let Q := fun v : Fin 5 → ℂ => (-Complex.I/2)*(v 2-v 3)
  let B := fun v : Fin 5 → ℂ => (R v-Q v)/2
  let D := fun v : Fin 5 → ℂ => (R v+Q v)/2
  let E := fun v : Fin 5 → ℂ => (4/15)*(v 4-B v/2-C v-2*D v-S v/4)
  have h (j : Fin 5) : Continuous (fun v : Fin 5 → ℂ => v j) := continuous_apply j
  have hS : Continuous S := (((h 0).add (h 1)).sub (h 2) |>.sub (h 3)).div_const _
  have hC : Continuous C := (((h 0).add (h 1)).add (h 2) |>.add (h 3)).div_const _
  have hR : Continuous R := ((h 0).sub (h 1)).div_const _
  have hQ : Continuous Q := continuous_const.mul ((h 2).sub (h 3))
  have hB : Continuous B := (hR.sub hQ).div_const _
  have hD : Continuous D := (hR.add hQ).div_const _
  have hE : Continuous E := continuous_const.mul
    ((((h 4).sub (hB.div_const _)).sub hC).sub (continuous_const.mul hD) |>.sub (hS.div_const _))
  have hdecode : Continuous decodeL2 := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact hS.sub hE
    · exact hB
    · exact hC
    · exact hD
    · exact hE
  have hEval : Continuous (fun a : Fin 5 → ℂ => evalL2 a z) :=
    ((((h 0).mul continuous_const).add ((h 1).mul continuous_const)).add (h 2) |>.add
      ((h 3).mul continuous_const)).add ((h 4).mul continuous_const)
  exact (hEval.comp hdecode).comp (continuous_pi fun j => continuous_apply (i,j))

/-- Extract one common subsequence of any finite family of fixed-degree
Laurent functions from uniform bounds at five nonzero test points. -/
theorem fixed_Laurent_family_subsequence {I : Type*} [Finite I]
    (F : ℕ → I → ℂ → ℂ) (B : ℝ)
    (hrep : ∀ k i, HasL2 (F k i))
    (hbound : ∀ᶠ k in atTop, ∀ i j, ‖F k i (samplePoint j)‖ ≤ B) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ a : I → Fin 5 → ℂ,
      ∀ (i : I) (z : ℂ), z ≠ 0 →
        Tendsto (fun k => F (f k) i z) atTop (𝓝 (evalL2 (a i) z)) := by
  let X : ℕ → (I × Fin 5) → ℂ := fun k p => F k p.1 (samplePoint p.2)
  let S := Set.pi (Set.univ : Set (I × Fin 5)) (fun _ => Metric.closedBall (0 : ℂ) B)
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hS : ∃ᶠ k in atTop, X k ∈ S := hbound.frequently.mono fun k hk => by
    intro p _
    simpa only [Metric.mem_closedBall, dist_zero_right, X] using hk p.1 p.2
  obtain ⟨x,_,f,hf,hl⟩ := hc.tendsto_subseq' hS
  refine ⟨f,hf,fun i => decodeL2 (fun j => x (i,j)),?_⟩
  intro i z hz
  have h := ((continuous_decodeL2_eval i z).tendsto x).comp hl
  apply h.congr
  intro k
  exact decodeL2_apply_of_rep (hrep (f k) i) z hz

end C153.FastPairC6
