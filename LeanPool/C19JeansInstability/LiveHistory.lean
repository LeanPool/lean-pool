/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Readout

/-! # A density tangent is realized by exact nonlinear histories -/
@[expose] public section
namespace C19Jeans

open C19Core.CoarseGraining LeanDirac Complex
noncomputable section

variable {Site : Type}

/-- Scalar wave amplitudes along the two invariant field directions. -/
abbrev PolarizedState (Site : Type) := (Site → ℂ) × (Site → ℂ)

/-- Constant polarized fields at the rotating origin of the occupied orbit. -/
def restPair (b : ℝ) : PolarizedState Site :=
  (fun _ => (matterAmplitude b : ℂ), fun _ => (chiAmplitude b : ℂ))

/-- Matter update after division by its homogeneous carrier phase. -/
def psiCarrierStep (b : ℝ) (p n f : ℂ) : ℂ :=
  n+star (carrier b)*(star (carrier b)*(n-p)+(timeStep:ℂ)^2*(f+(restRate b:ℂ)*n))

/-- Exact polarized update, in the rotating coordinates of the same background. -/
def liveStep (g : C19Lattice Site) (b : ℝ) (p n : PolarizedState Site) :
    PolarizedState Site :=
  (fun i => psiCarrierStep b (p.1 i) (n.1 i) (polarizedPsiForce g n.1 n.2 (fun _ => 0) i),
    fun i => scalarCenteredStep timeStep (p.2 i) (n.2 i)
      (polarizedChiForce g n.1 n.2 (fun _ => 0) i))

theorem central_carrier_product {b : ℝ} (hb : Background b) :
    carrier b * star (carrier b) = 1 := by
  simpa [carrier_unit hb] using Complex.mul_conj (carrier b)

theorem central_carrier_sum (b : ℝ) :
    carrier b + star (carrier b) = 2-(timeStep:ℂ)^2*(restRate b:ℂ) := by
  apply Complex.ext <;> simp [carrier_re, carrierCos, Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem carrier_layer_eq (r : ℂ) (p : PolarizedState Site) :
    carrierLayer r (layer p.1 p.2) = layer (fun i => r*p.1 i) p.2 := by
  unfold carrierLayer layer
  rw [vectorLayer_stateOfLayer]
  congr 1
  funext i
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [rotatePsi, polarizedLayer, smul_eq_mul]
  · rfl

theorem scalar_forces_rotate (g : C19Lattice Site) (r : ℂ) (hr : normSq r = 1)
    (p : PolarizedState Site) (i : Site) :
    polarizedPsiForce g (fun j => r*p.1 j) p.2 (fun _ => 0) i =
        r*polarizedPsiForce g p.1 p.2 (fun _ => 0) i ∧
    polarizedChiForce g (fun j => r*p.1 j) p.2 (fun _ => 0) i =
        polarizedChiForce g p.1 p.2 (fun _ => 0) i := by
  have he : rotatePsi r ∘ polarizedLayer p.1 p.2 (fun _ => 0) =
      polarizedLayer (fun j => r*p.1 j) p.2 (fun _ => 0) := by
    funext j
    apply Prod.ext
    · funext k
      fin_cases k <;> simp [rotatePsi, polarizedLayer, smul_eq_mul]
    · rfl
  have h := vectorForce_rotate g r hr (polarizedLayer p.1 p.2 (fun _ => 0))
  rw [he, polarized_vector_force, polarized_vector_force] at h
  exact ⟨congrArg (fun l : VectorLayer Site => (l i).1 0) h,
    congrArg (fun l : VectorLayer Site => (l i).2 1) h⟩

theorem rotate_step_scalar {b : ℝ} (hb : Background b) (p v f : ℂ) (n : ℕ) :
    scalarCenteredStep timeStep (carrier b ^ n*p) (carrier b ^ (n + 1)*v) (carrier b ^ (n + 1)*f) =
      carrier b ^ (n + 2)*psiCarrierStep b p v f := by
  have h := central_carrier_product hb
  have hs := central_carrier_sum b
  unfold scalarCenteredStep psiCarrierStep
  simp only [pow_add, pow_one]
  calc
    _ = carrier b ^ n*(carrier b *
        ((carrier b+star (carrier b)+(timeStep:ℂ)^2*(restRate b:ℂ))*v) - p +
        (timeStep:ℂ)^2*carrier b*f) := by
      linear_combination -carrier b ^ n*carrier b*v*hs
    _ = _ := by
      linear_combination carrier b ^ n*(v +
        (p-v)*(carrier b*star (carrier b)+1) -
        carrier b*(timeStep:ℂ)^2*(f+(restRate b:ℂ)*v))*h

theorem state_vector_injective : Function.Injective (vectorLayer (Site := Site)) := by
  intro p q h
  exact congrArg stateOfLayer h

theorem live_step_exact [Fintype Site] (g : C19Lattice Site) {b : ℝ} (hb : Background b)
    (p v : PolarizedState Site) (n : ℕ) :
    LeanGauge.advance timeStep (c19Bond g)
      (carrierLayer (carrier b ^ n) (layer p.1 p.2))
      (carrierLayer (carrier b ^ (n + 1)) (layer v.1 v.2)) =
      carrierLayer (carrier b ^ (n + 2)) (layer (liveStep g b p v).1 (liveStep g b p v).2) := by
  rw [carrier_layer_eq, carrier_layer_eq, carrier_layer_eq]
  apply state_vector_injective
  unfold layer
  rw [polarized_centered_step, vectorLayer_stateOfLayer]
  have hr : normSq (carrier b ^ (n + 1)) = 1 := by
    rw [map_pow, carrier_unit hb, one_pow]
  have hm (i : Site) := (scalar_forces_rotate g _ hr v i).1
  have hc (i : Site) := (scalar_forces_rotate g _ hr v i).2
  have hz (u w : Site → ℂ) (i : Site) :
      polarizedChiForce g u (fun _ => 0) w i = 0 := by
    simp [polarizedChiForce, Pi.mul_def, stencil_const]
  simp only [hm, hc, hz, liveStep, rotate_step_scalar hb]
  congr 1
  funext i
  simp [scalarCenteredStep]

theorem homogeneous_forces {b : ℝ} (hb : Background b) (g : C19Lattice Site) (i : Site) :
    polarizedPsiForce g (restPair b).1 (restPair b).2 (fun _ => 0) i =
        -(restRate b : ℂ)*matterAmplitude b ∧
    polarizedChiForce g (restPair b).1 (restPair b).2 (fun _ => 0) i = 0 := by
  constructor
  · simp only [polarizedPsiForce, restPair, Pi.mul_def, stencil_const, real_population,
      matter_sq hb, chi_sq hb, restRate, normSq_zero, add_zero, mul_zero, zero_div]
  · simp only [polarizedChiForce, restPair, Pi.mul_def, stencil_const, real_population,
      matter_sq hb, chi_sq hb, normSq_zero, add_zero, mul_zero, zero_div, occupation,
      neg_add_cancel,
      ofReal_zero, neg_zero, zero_mul]

theorem live_step_rest {b : ℝ} (hb : Background b) (g : C19Lattice Site) :
    liveStep g b (restPair b) (restPair b) = restPair b := by
  apply Prod.ext <;> funext i
  · have h := (homogeneous_forces hb g i).1
    simp only [liveStep, h, psiCarrierStep, sub_self, mul_zero, zero_add]
    dsimp only [restPair]
    ring
  · have h := (homogeneous_forces hb g i).2
    simp only [liveStep, h, scalarCenteredStep, mul_zero, add_zero]
    ring

/-- One initial layer with a mode perturbation of variable strength. -/
def realModeLayer (b : ℝ) (φ : Site → ℝ) (u : Components ℝ) (x : ℝ) :
    PolarizedState Site :=
  (affineWave (matterAmplitude b) φ (complexMatter u) x,
    affineWave (chiAmplitude b) φ (complexChi u) x)

@[simp] theorem real_mode_layer_zero (b : ℝ) (φ : Site → ℝ) (u : Components ℝ) :
    realModeLayer b φ u 0 = restPair b := by
  apply Prod.ext <;> funext i <;> simp [realModeLayer, restPair, affineWave]

/-- Exact evolving polarized history generated by the two prescribed launch layers. -/
def nativeModeHistory (g : C19Lattice Site) (b : ℝ) (φ : Site → ℝ)
    (u : ℕ → Components ℝ) (x : ℝ) : ℕ → PolarizedState Site
  | 0 => realModeLayer b φ (u 0) x
  | 1 => realModeLayer b φ (u 1) x
  | n+2 => liveStep g b (nativeModeHistory g b φ u x n) (nativeModeHistory g b φ u x (n + 1))

theorem native_mode_history_at_zero (g : C19Lattice Site) {b : ℝ} (hb : Background b)
    (φ : Site → ℝ) (u : ℕ → Components ℝ) : ∀ n,
    nativeModeHistory g b φ u 0 n = restPair b
  | 0 => real_mode_layer_zero _ _ _
  | 1 => real_mode_layer_zero _ _ _
  | n+2 => by
    rw [nativeModeHistory, native_mode_history_at_zero g hb φ u n,
      native_mode_history_at_zero g hb φ u (n + 1), live_step_rest hb]

/-- The phase-restored field layers are iterates of the exact C19 update for
every initial ripple strength. -/
theorem perturbed_history_exact [Fintype Site] (g : C19Lattice Site) {b : ℝ} (hb : Background b)
    (φ : Site → ℝ) (u : ℕ → Components ℝ) (x : ℝ) (n : ℕ) :
    let a := nativeModeHistory g b φ u x
    let q := fun j => carrierLayer (carrier b ^ j) (layer (a j).1 (a j).2)
    LeanGauge.advance timeStep (c19Bond g) (q n) (q (n + 1)) = q (n + 2) := by
  dsimp only
  exact live_step_exact g hb _ _ n

/-- Sitewise first variation of both polarized fields with a common spatial profile. -/
def HistoryDerivative (φ : Site → ℝ)
    (u : Components ℝ) (p : ℝ → PolarizedState Site) : Prop :=
  ∀ i, HasDerivAt (fun x => (p x).1 i) (complexMatter u*(φ i:ℂ)) 0 ∧
    HasDerivAt (fun x => (p x).2 i) (complexChi u*(φ i:ℂ)) 0

theorem initial_mode_derivative (b : ℝ) (φ : Site → ℝ) (u : Components ℝ) :
    HistoryDerivative φ u (realModeLayer b φ u) :=
  fun i => ⟨affine_wave_derivative _ φ _ i, affine_wave_derivative _ φ _ i⟩

theorem force_from_history_tangent {g : C19Lattice Site} {b k : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ)
    {p : ℝ → PolarizedState Site} (h₀ : p 0 = restPair b)
    {u : Components ℝ} (hu : HistoryDerivative φ u p) (i : Site) :
    HasDerivAt (fun x => polarizedPsiForce g (p x).1 (p x).2 (fun _ => 0) i)
      (psiRippleForce b k (complexMatter u) (complexChi u)*φ i) 0 ∧
    HasDerivAt (fun x => polarizedChiForce g (p x).1 (p x).2 (fun _ => 0) i)
      (chiRippleForce b k (complexMatter u) (complexChi u)*φ i) 0 := by
  obtain ⟨ha, hc, _⟩ := polarized_force_derivative g
    (a := fun x => (p x).1) (b := fun x => (p x).2) (c := fun _ _ => 0) (t := 0)
    (fun j => (hu j).1) (fun j => (hu j).2) (fun _ => hasDerivAt_const 0 (0:ℂ)) i
  rw [h₀] at ha hc
  dsimp only [restPair] at ha hc
  rw [psi_variation_mode hb hm] at ha
  rw [chi_variation_mode hb hm] at hc
  exact ⟨ha, hc⟩

theorem tangent_step_eq {b k : ℝ} (hb : Background b)
    (u : ℕ → Components ℝ) (n : ℕ) (ht : RippleRows b k u n) :
    let a := fun j => complexMatter (u j)
    let c := fun j => complexChi (u j)
    psiCarrierStep b (a n) (a (n + 1)) (psiRippleForce b k (a (n + 1)) (c (n + 1))) = a (n + 2) ∧
    scalarCenteredStep timeStep (c n) (c (n + 1)) (chiRippleForce b k (a (n + 1)) (c (n + 1))) =
      c (n + 2) := by
  obtain ⟨ha, hc⟩ := mode_tangent_residual u n ht
  dsimp only at *
  refine ⟨?_, ?_⟩
  · have h : star (carrier b)*carrier b = 1 := by
      rw [mul_comm, central_carrier_product hb]
    unfold psiCarrierStep
    linear_combination -star (carrier b)*ha +
      (complexMatter (u (n + 2))-complexMatter (u (n + 1)))*h
  · unfold scalarCenteredStep
    linear_combination -hc

theorem live_history_step_derivative {g : C19Lattice Site} {b k : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) {p v : ℝ → PolarizedState Site}
    (h₀ : v 0 = restPair b) {u : ℕ → Components ℝ} (n : ℕ) (ht : RippleRows b k u n)
    (hp : HistoryDerivative φ (u n) p) (hv : HistoryDerivative φ (u (n + 1)) v) :
    HistoryDerivative φ (u (n + 2)) (fun x => liveStep g b (p x) (v x)) := by
  intro i
  obtain ⟨fa, fc⟩ := force_from_history_tangent hb hm h₀ hv i
  obtain ⟨ha, hc⟩ := tangent_step_eq hb u n ht
  have da := (hv i).1.add (((((hv i).1.sub (hp i).1).const_mul (star (carrier b))).add
    ((fa.add ((hv i).1.const_mul (restRate b:ℂ))).const_mul ((timeStep:ℂ)^2))).const_mul
      (star (carrier b)))
  have dc := centered_step_derivative timeStep (hp i).2 (hv i).2 fc
  constructor
  · convert da using 1
    · rfl
    · unfold psiCarrierStep at ha
      linear_combination -(φ i : ℂ)*ha
  · convert dc using 1
    · rfl
    · unfold scalarCenteredStep at hc ⊢
      linear_combination -(φ i : ℂ)*hc

/-- The Jacobian modes are derivatives of the exact trajectory from the
two perturbed initial layers, for every finite elapsed step count. -/
theorem exact_history_derivative {g : C19Lattice Site} {b k : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) (u : ℕ → Components ℝ)
    (hu : ∀ n, RippleRows b k u n) : ∀ n,
    HistoryDerivative φ (u n) (fun x => nativeModeHistory g b φ u x n)
  | 0 => initial_mode_derivative b φ _
  | 1 => initial_mode_derivative b φ _
  | n+2 => by
    exact live_history_step_derivative hb hm (native_mode_history_at_zero g hb φ u (n + 1)) n (hu n)
      (exact_history_derivative hb hm u hu n) (exact_history_derivative hb hm u hu (n + 1))

theorem exact_density_response {g : C19Lattice Site} {b k : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) (u : ℕ → Components ℝ)
    (hu : ∀ n, RippleRows b k u n) (n : ℕ) (i : Site) :
    HasDerivAt (fun x => normSq (carrier b ^ n*(nativeModeHistory g b φ u x n).1 i))
      (2*matterAmplitude b*(u n).matterRadial*φ i) 0 := by
  have hunit : normSq (carrier b ^ n) = 1 := by rw [map_pow, carrier_unit hb, one_pow]
  simp_rw [normSq_mul, hunit, one_mul]
  have h := population_derivative ((exact_history_derivative hb hm u hu n i).1)
  dsimp only at h
  rw [native_mode_history_at_zero g hb φ u n] at h
  dsimp only [restPair] at h
  rw [population_real_mode] at h
  exact h

end
end C19Jeans
