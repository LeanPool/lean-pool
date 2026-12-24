/-
Adapted from gpartin/C19Core at commit 08d4e14fc0b26857a08f631224cb58794a5abeae.
The upstream source is MIT-licensed; this downstream copy preserves the source attribution.
-/

/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.SlowEnvelope

/-! LeanPool C19Core coarse-graining module. -/

set_option linter.style.whitespace false

@[expose] public section
namespace C19Core.CoarseGraining
open BigOperators LeanDirac Complex
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: rotatePsi. -/
def rotatePsi (z : ℂ) (p : SiteVector) : SiteVector := (z • p.1, p.2)

/-- Exported C19Core declaration: rotatePsiLinear. -/
def rotatePsiLinear (z : ℂ) : SiteVector →ₗ[ℝ] SiteVector where
  toFun := rotatePsi z
  map_add' x y := by simp [rotatePsi, smul_add]
  map_smul' r x := by
    apply Prod.ext
    · exact SMulCommClass.smul_comm z r x.1
    · rfl

/-- Exported C19Core declaration: channels_rotate. -/
theorem channels_rotate (z : ℂ) (p : SiteVector) :
    channels (rotatePsi z p) = rotatePsi z (channels p) := by
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [channels, rotatePsi, wedge, smul_eq_mul] <;> ring
  · rfl

/-- Exported C19Core declaration: localForce_rotate. -/
theorem localForce_rotate (z : ℂ) (hz : normSq z = 1) (p : SiteVector) :
    localForce (rotatePsi z p) = rotatePsi z (localForce p) := by
  have hd : density (z • p.1) = density p.1 := by simp [density, smul_eq_mul, normSq_mul, hz]
  apply Prod.ext
  · funext j
    simp [localForce, onsiteGradient, stateOfLayer, rotatePsi, hd,
      c3ScaleReal, smul_eq_mul]
    ring
  · simp [localForce, onsiteGradient, stateOfLayer, rotatePsi, hd]

/-- Exported C19Core declaration: response_rotate. -/
theorem response_rotate (z : ℂ) (hz : normSq z = 1) (p d : SiteVector) :
    transportResponse (rotatePsi z p) (rotatePsi z d) = rotatePsi z (transportResponse p d) := by
  have hzz : star z*z = 1 := by simpa [mul_comm, hz] using Complex.mul_conj z
  have pairwise (j k : Fin 3) : star (z*p.1 j)*(z*d.1 k) = star (p.1 j)*d.1 k := by
    rw [star_mul]
    calc
      _ = (star z*z)*star (p.1 j)*d.1 k := by ring
      _ = _ := by rw [hzz, one_mul]
  have hadj : wedgeAdjoint (z • p.1) (z • d.1) = wedgeAdjoint p.1 d.1 := by
    funext j
    fin_cases j <;>
      simp only [wedgeAdjoint, Pi.smul_apply, smul_eq_mul, neg_mul, pairwise]
  apply Prod.ext
  · funext j
    fin_cases j <;>
      simp [transportResponse, rotatePsi, c3ScaleReal, wedgeAdjoint, smul_eq_mul] <;> ring
  · simp [transportResponse, rotatePsi, hadj]

/-- Exported C19Core declaration: vectorForce_rotate. -/
theorem vectorForce_rotate (g : C19Lattice Site) (z : ℂ) (hz : normSq z = 1)
    (q : VectorLayer Site) :
    vectorForce g (rotatePsi z ∘ q) = rotatePsi z ∘ vectorForce g q := by
  funext i
  have hs : vectorStencil g (channels ∘ (rotatePsi z ∘ q)) i =
      rotatePsiLinear z (vectorStencil g (channels ∘ q) i) := by
    simp only [vectorStencil, Function.comp_apply, channels_rotate, map_sum, map_smul, map_sub]
    rfl
  change localForce (rotatePsi z (q i)) + transportResponse (rotatePsi z (q i)) _ =
    rotatePsi z (localForce (q i) + transportResponse (q i) _)
  rw [localForce_rotate z hz, hs]
  change _ + transportResponse (rotatePsi z (q i)) (rotatePsi z _) =
    rotatePsiLinear z (localForce (q i) + transportResponse (q i) _)
  rw [response_rotate z hz, map_add]
  rfl

/-- Exported C19Core declaration: carrierLayer. -/
def carrierLayer (z : ℂ) (q : State Site) : State Site :=
  stateOfLayer (rotatePsi z ∘ vectorLayer q)

@[simp] theorem carrierLayer_psi (z : ℂ) (q : State Site) (i : Site) (j : Fin 3) :
    (carrierLayer z q).psi i j = z * q.psi i j := rfl

@[simp] theorem carrierLayer_chi (z : ℂ) (q : State Site) (i : Site) (j : Fin 3) :
    (carrierLayer z q).chi i j = q.chi i j := rfl

/-- Exported C19Core declaration: centered_carrier_split. -/
theorem centered_carrier_split (z old now next : ℂ) :
    z*(next-now) - star z*(now-old) =
      (z.re:ℂ)*(next-2*now+old) + ((z.im:ℂ)*Complex.I)*(next-old) := by
  have hp : z = (z.re:ℂ)+(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  have hm : star z = (z.re:ℂ)-(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  calc
    _ = ((z.re:ℂ)+(z.im:ℂ)*Complex.I)*(next-now) -
        ((z.re:ℂ)-(z.im:ℂ)*Complex.I)*(now-old) := by rw [← hp, ← hm]
    _ = _ := by ring

/-- Exact rotating-frame equations on consecutive native layers.
The term with the difference of the carrier phases is retained. -/
theorem native_carrier_removed_pair [Fintype Site] (g : C19Lattice Site) (h K : ℝ)
    (hk : 0 ≤ centeredPhaseRateSq h K) (n : ℕ)
    (old now next : State Site)
    (hstep : LeanGauge.advance h (c19Bond g) (carrierLayer (harmonicPhaseStep h K ^ n) old)
      (carrierLayer (harmonicPhaseStep h K ^ (n+1)) now) =
        carrierLayer (harmonicPhaseStep h K ^ (n+2)) next)
    (i : Site) (j : Fin 3) :
    let z := harmonicPhaseStep h K
    let f := vectorForce g (vectorLayer now) i
    z*(next.psi i j-now.psi i j) - star z*(now.psi i j-old.psi i j) =
      (h:ℂ)^2*(f.1 j+(K:ℂ)*now.psi i j) ∧
    next.chi i j - 2*now.chi i j + old.chi i j = (h:ℂ)^2*f.2 j := by
  let z := harmonicPhaseStep h K
  have hz : normSq z = 1 := (harmonicPhaseStep_laws h K hk).1
  have hnz : z ≠ 0 := by
    intro hzero
    rw [hzero, normSq_zero] at hz
    norm_num at hz
  have hnorm : normSq (z^(n+1)) = 1 := by rw [map_pow, hz, one_pow]
  have hzstar : z*star z = 1 := by simpa [hz] using Complex.mul_conj z
  have hzadd : z+star z = ((2-h^2*K : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.add_re, show (star z).re = z.re from rfl, Complex.ofReal_re]
      change (1-h^2*K/2)+(1-h^2*K/2) = 2-h^2*K
      ring
    · rw [Complex.add_im, show (star z).im = -z.im from rfl, add_neg_cancel, Complex.ofReal_im]
  have hv :=
    (native_vector_step g h (carrierLayer (z^n) old) (carrierLayer (z^(n+1)) now))
  rw [hstep] at hv
  simp only [carrierLayer, vectorLayer_stateOfLayer, vectorForce_rotate g _ hnorm] at hv
  have hp := congrArg (fun w : VectorLayer Site => (w i).1 j) hv
  have hc := congrArg (fun w : VectorLayer Site => (w i).2 j) hv
  simp only [Pi.add_apply, Pi.sub_apply, two_nsmul, Prod.fst_add, Prod.fst_sub,
    Prod.snd_add, Prod.snd_sub, Pi.smul_apply, Function.comp_apply, rotatePsi,
    smul_eq_mul, vectorLayer, atSite] at hp hc
  change z^(n+2)*next.psi i j = z^(n+1)*now.psi i j+z^(n+1)*now.psi i j -
    z^n*old.psi i j + ((h^2:ℝ):ℂ)*(z^(n+1)*(vectorForce g (vectorLayer now) i).1 j) at hp
  change next.chi i j = now.chi i j + now.chi i j - old.chi i j +
    ((h^2:ℝ):ℂ)*(vectorForce g (vectorLayer now) i).2 j at hc
  push_cast at hp hc
  refine ⟨?_, by linear_combination hc⟩
  change z*(next.psi i j-now.psi i j)-star z*(now.psi i j-old.psi i j) =
    (h:ℂ)^2*((vectorForce g (vectorLayer now) i).1 j+(K:ℂ)*now.psi i j)
  apply mul_left_cancel₀ (pow_ne_zero (n+1) hnz)
  have hprev : z^(n+1)*star z = z^n := by rw [pow_succ, mul_assoc, hzstar, mul_one]
  have hnext : z^(n+1)*z = z^(n+2) := by rw [← pow_succ]
  have hsum : z^(n+1)*(z+star z) = z^(n+2)+z^n := by rw [mul_add, hprev, hnext]
  rw [hzadd] at hsum
  push_cast at hsum
  simp only [mul_sub, mul_add, ← mul_assoc, hprev, hnext]
  linear_combination hp + now.psi i j * hsum

end
end C19Core.CoarseGraining
