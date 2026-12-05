/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DiagonalNorm
public import LeanPool.C187.C187PhysicalWeakResolvent
import all LeanPool.C187.C187PhysicalWeakResolvent

/-! The occupation gap on the exact antisymmetric oscillator form.
The projected modes of a complete configuration-space tensor basis suffice. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

/-- The closed separate antisymmetric sector of the exact configuration L² space. -/
noncomputable def antisymmetricConfigurationSubmodule (N M : ℕ) :
    Submodule ℝ (ConfigurationL2 N M) :=
  ⨅ p : SpeciesPermutations N M, LinearMap.ker
    (Lp.compMeasurePreservingₗ ℝ (relabel p) (relabel p).measurePreserving -
      permutationSign p • LinearMap.id)

theorem mem_antisymmetricConfigurationSubmodule (u : ConfigurationL2 N M) :
    u ∈ antisymmetricConfigurationSubmodule N M ↔ ∀ p : SpeciesPermutations N M,
      (fun x ↦ u (relabel p x)) =ᵐ[volume] (fun x ↦ permutationSign p * u x) := by
  simp only [antisymmetricConfigurationSubmodule, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  apply forall_congr'
  intro p
  have hcomp := Lp.coeFn_compMeasurePreserving u (relabel p).measurePreserving
  have hsm := Lp.coeFn_smul (permutationSign p) u
  change Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u =
    permutationSign p • u ↔ _
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ hcomp.symm.trans (h.trans hsm), fun h ↦ hcomp.trans (h.trans hsm.symm)⟩

/-- The weak eigenmode identity on the full closed physical domain at zero coupling. -/
def IsPhysicalOscillatorMode (ωx ωy : ℝ) (w : KatoPlane → ℝ)
    (E : ℝ) (u : ConfigurationL2 N M) : Prop :=
  u ∈ physicalFormDomain ωx ωy w ∧
    ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy 0 w u v = E * ⟪u, v⟫_ℝ

/-- The exact ambient weak resolvent data used by the spectral transfer. -/
def IsShiftedOscillatorInverse (ωx ωy : ℝ) (w : KatoPlane → ℝ) (shift : ℝ)
    (R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M) : Prop :=
  ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
    (∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy 0 w (R f) v + shift * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
    (∀ u ∈ physicalFormDomain ωx ωy w,
      (∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy 0 w u v + shift * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R f)

/-- The exact top two Rayleigh values and inverse bounds, including simplicity
and an attained first gap, in the physical sector. -/
structure PhysicalOscillatorGap (S : Submodule ℝ (ConfigurationL2 N M))
    (ωx ωy : ℝ) (w : KatoPlane → ℝ) (shift E gap : ℝ)
    (R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M)
    (ground : ConfigurationL2 N M) : Prop where
  ground_mode : IsPhysicalOscillatorMode ωx ωy w E ground
  ground_norm : ‖ground‖ = 1
  positive_gap : 0 < gap
  ground_inverse : R ground = (E + shift)⁻¹ • ground
  inverse_bound : ∀ u ∈ S, ‖R u‖ ≤ (E + shift)⁻¹ * ‖u‖
  inverse_gap : ∀ u ∈ S, ⟪ground, u⟫_ℝ = 0 → ‖R u‖ ≤ (E + gap + shift)⁻¹ * ‖u‖
  inverse_simple : ∀ u ∈ S, R u = (E + shift)⁻¹ • u → u = ⟪ground, u⟫_ℝ • ground
  form_minimum : ∀ (u : ConfigurationL2 N M), u ∈ physicalFormDomain ωx ωy w → E * ‖u‖ ^ 2 ≤
      physicalForm ωx ωy 0 w u u
  form_simple : ∀ (u : ConfigurationL2 N M), u ∈ physicalFormDomain ωx ωy w →
    physicalForm ωx ωy 0 w u u = E * ‖u‖ ^ 2 → u = ⟪ground, u⟫_ℝ • ground
  form_gap : ∀ (u : ConfigurationL2 N M), u ∈ physicalFormDomain ωx ωy w → ⟪ground, u⟫_ℝ = 0 →
    (E + gap) * ‖u‖ ^ 2 ≤ physicalForm ωx ωy 0 w u u
  attained : ∃ v ≠ 0, IsPhysicalOscillatorMode ωx ωy w (E + gap) v ∧
    ⟪ground, v⟫_ℝ = 0 ∧ R v = (E + gap + shift)⁻¹ • v


/-- Weak oscillator eigenmodes are stable under real scaling on the exact physical domain. -/
theorem IsPhysicalOscillatorMode.smul {ωx ωy E : ℝ} {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) {u : ConfigurationL2 N M}
    (hu : IsPhysicalOscillatorMode ωx ωy w E u) (c : ℝ) :
    IsPhysicalOscillatorMode ωx ωy w E (c • u) := by
  let J := oscillatorHilbertState N M ωx ωy
  let A := shiftedFormBilin hw hrel ωx ωy 0 0
  have hA (x y : oscillatorHilbertGraph N M ωx ωy) :
      A x y = physicalForm ωx ωy 0 w (J x) (J y) := by
    simpa only [zero_mul, add_zero] using
      (shiftedFormBilin_apply hw hrel (g := 0) (shift := 0) x y)
  obtain ⟨x, hx⟩ := exists_oscillatorHilbertState_eq hrel hu.1
  change J x = u at hx
  have hcx : J (c • x) = c • u := (map_smul J c x).trans (congrArg (c • ·) hx)
  refine ⟨hcx ▸ oscillatorHilbertState_mem_formDomain hrel (c • x), ?_⟩
  intro v hv
  obtain ⟨y, hy⟩ := exists_oscillatorHilbertState_eq hrel hv
  change J y = v at hy
  subst v
  calc
    _ = physicalForm ωx ωy 0 w (J (c • x)) (J y) :=
      congrArg (fun q : ConfigurationL2 N M ↦ physicalForm ωx ωy 0 w q (J y)) hcx.symm
    _ = A (c • x) y := (hA _ _).symm
    _ = c * A x y := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = c * physicalForm ωx ωy 0 w (J x) (J y) := congrArg (c * ·) (hA x y)
    _ = c * physicalForm ωx ωy 0 w u (J y) :=
      congrArg (fun q : ConfigurationL2 N M ↦ c * physicalForm ωx ωy 0 w q (J y)) hx
    _ = c * (E * ⟪u, J y⟫_ℝ) :=
      congrArg (c * ·) (hu.2 _ (oscillatorHilbertState_mem_formDomain hrel y))
    _ = E * (c * ⟪u, J y⟫_ℝ) := by ring
    _ = _ := congrArg (E * ·) (real_inner_smul_left _ _ _).symm

private theorem shiftedOscillatorInverse_form_bound
    {w : KatoPlane → ℝ} (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy shift : ℝ} (hshift : 0 < shift)
    (R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M)
    (hR : IsShiftedOscillatorInverse ωx ωy w shift R)
    {u : ConfigurationL2 N M} (hu : u ∈ physicalFormDomain ωx ωy w)
    {k : ℝ} (hk : 0 < k) (hb : ‖R u‖ ≤ k⁻¹ * ‖u‖) :
    k * ‖u‖ ^ 2 ≤ physicalForm ωx ωy 0 w u u + shift * ‖u‖ ^ 2 ∧
      (physicalForm ωx ωy 0 w u u + shift * ‖u‖ ^ 2 = k * ‖u‖ ^ 2 →
        R u = k⁻¹ • u) := by
  let J := oscillatorHilbertState N M ωx ωy
  let A := shiftedFormBilin hw hrel ωx ωy 0 shift
  have hA x y : A x y = physicalForm ωx ωy 0 w (J x) (J y) + shift * ⟪J x, J y⟫_ℝ :=
    shiftedFormBilin_apply hw hrel x y
  have hPos (u : ConfigurationL2 N M) : 0 ≤ physicalForm ωx ωy 0 w u u := by
    unfold physicalForm weightedSchrodingerForm
    rw [zero_mul, add_zero]
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      integral_nonneg fun x ↦ mul_self_nonneg (formPartials u i x))) ?_
    apply integral_nonneg
    intro x
    change 0 ≤ oscillatorWeight ωx ωy x * u x * u x
    rw [mul_assoc]
    exact mul_nonneg (oscillatorWeight_nonneg ωx ωy x) (mul_self_nonneg (u x))
  have hASymm (x y : oscillatorHilbertGraph N M ωx ωy) : A x y = A y x :=
    @shiftedFormBilin_symmetric N M w hw hrel ωx ωy 0 shift x y
  obtain ⟨x, hx⟩ := exists_oscillatorHilbertState_eq hrel hu
  obtain ⟨y, hy⟩ := exists_oscillatorHilbertState_eq hrel (hR u).1
  change J x = u at hx
  change J y = R u at hy
  have hsolve (z : oscillatorHilbertGraph N M ωx ωy) : A y z = ⟪J x, J z⟫_ℝ := by
    calc
      _ = physicalForm ωx ωy 0 w (J y) (J z) + shift * ⟪J y, J z⟫_ℝ := hA y z
      _ = physicalForm ωx ωy 0 w (R u) (J z) + shift * ⟪R u, J z⟫_ℝ :=
        congrArg (fun q : ConfigurationL2 N M ↦
          physicalForm ωx ωy 0 w q (J z) + shift * ⟪q, J z⟫_ℝ) hy
      _ = ⟪u, J z⟫_ℝ := (hR u).2.1 _ (oscillatorHilbertState_mem_formDomain hrel z)
      _ = _ := congrArg (fun q : ConfigurationL2 N M ↦ ⟪q, J z⟫_ℝ) hx.symm
  have hb' : ‖J y‖ ≤ k⁻¹ * ‖J x‖ := by
    rw [hx, hy]
    exact hb
  have hAx : A x x = physicalForm ωx ωy 0 w u u + shift * ‖u‖ ^ 2 := by
    calc
      _ = physicalForm ωx ωy 0 w (J x) (J x) + shift * ⟪J x, J x⟫_ℝ := hA x x
      _ = physicalForm ωx ωy 0 w u u + shift * ⟪u, u⟫_ℝ :=
        congrArg (fun q : ConfigurationL2 N M ↦ physicalForm ωx ωy 0 w q q + shift * ⟪q, q⟫_ℝ) hx
      _ = _ := by rw [real_inner_self_eq_norm_sq]
  have hpositive (z : oscillatorHilbertGraph N M ωx ωy) : shift * ‖J z‖ ^ 2 ≤ A z z := by
    calc
      _ ≤ physicalForm ωx ωy 0 w (J z) (J z) + shift * ‖J z‖ ^ 2 :=
        le_add_of_nonneg_left (hPos _)
      _ = physicalForm ωx ωy 0 w (J z) (J z) + shift * ⟪J z, J z⟫_ℝ :=
        congrArg (fun r : ℝ ↦ physicalForm ωx ωy 0 w (J z) (J z) + shift * r)
          (real_inner_self_eq_norm_sq (J z)).symm
      _ = _ := (hA z z).symm
  have h := shifted_form_bound_of_inverse_bound A J.toLinearMap hASymm hshift hpositive x y hk
      hsolve hb'
  change k * ‖J x‖ ^ 2 ≤ A x x ∧
    (A x x = k * ‖J x‖ ^ 2 → J y = k⁻¹ • J x) at h
  simpa only [hAx, hx, hy] using h

/-- Parseval for the complete ambient oscillator basis transfers the diagonal
mode data to the exact form and its shifted inverse. The basis vectors may
be projected into the antisymmetric sector before testing the weak equation. -/
theorem physicalOscillatorGap_of_projectedBasis {I : Type*}
    (S : Submodule ℝ (ConfigurationL2 N M))
    (hS : ∀ u, u ∈ S ↔ ∀ p : SpeciesPermutations N M,
      (fun x ↦ u (relabel p x)) =ᵐ[volume] (fun x ↦ permutationSign p * u x))
    {w : KatoPlane → ℝ} (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy shift E gap : ℝ} (hEshift : 0 < E + shift) (hgap : 0 < gap)
    (hshift : 0 < shift)
    (R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M)
    (hR : IsShiftedOscillatorInverse ωx ωy w shift R)
    (b : HilbertBasis I ℝ (ConfigurationL2 N M)) (mode : I → ConfigurationL2 N M)
    (energy : I → ℝ)
    (hprojection : ∀ i u, u ∈ S → ⟪b i, u⟫_ℝ = ⟪mode i, u⟫_ℝ)
    (hmodes : ∀ i, IsPhysicalOscillatorMode ωx ωy w (energy i) (mode i))
    {ground first : ConfigurationL2 N M} (hground : IsPhysicalOscillatorMode ωx ωy w E ground)
    (hgroundNorm : ‖ground‖ = 1) (hfirst : IsPhysicalOscillatorMode ωx ωy w (E + gap) first)
    (hfirstNZ : first ≠ 0)
    (henergy : ∀ i, mode i ≠ 0 → E ≤ energy i)
    (henergyOrth : ∀ i u, u ∈ S → ⟪ground, u⟫_ℝ = 0 → ⟪b i, u⟫_ℝ ≠ 0 →
      E + gap ≤ energy i) :
    PhysicalOscillatorGap S ωx ωy w shift E gap R ground := by
  have hDomS {u : ConfigurationL2 N M} (hu : u ∈ physicalFormDomain ωx ωy w) : u ∈ S :=
    (hS u).2 hu.2.2.2
  have hModeInv {e : ℝ} {u : ConfigurationL2 N M}
      (hmode : IsPhysicalOscillatorMode ωx ωy w e u) (he : 0 < e + shift) :
      R u = (e + shift)⁻¹ • u := by
    let c := (e + shift)⁻¹
    have hScaled := hmode.smul hw hrel c
    symm
    refine (hR u).2.2 (c • u) hScaled.1 ?_
    intro v hv
    calc
      _ = e * ⟪c • u, v⟫_ℝ + shift * ⟪c • u, v⟫_ℝ :=
        congrArg (fun a : ℝ ↦ a + shift * ⟪c • u, v⟫_ℝ) (hScaled.2 v hv)
      _ = (e + shift) * (c * ⟪u, v⟫_ℝ) := by rw [← add_mul, real_inner_smul_left]
      _ = _ := by rw [← mul_assoc, show (e + shift) * c = 1 from mul_inv_cancel₀ he.ne', one_mul]
  have hk1 : 0 < E + gap + shift := by linarith
  have hSelf : R.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (physicalWeakResolvent_isSelfAdjoint (N := N) (M := M) (R := R) (g := 0)
        (fun f ↦ ⟨(hR f).1, (hR f).2.1⟩))
  have hCoeff (i : I) (u : ConfigurationL2 N M) (hu : u ∈ S) :
      ⟪b i, R u⟫_ℝ = (energy i + shift)⁻¹ * ⟪b i, u⟫_ℝ := by
    rw [hprojection i _ (hDomS (hR u).1), hprojection i _ hu]
    by_cases hzero : mode i = 0
    · simp [hzero]
    · have he : 0 < energy i + shift := hEshift.trans_le (add_le_add (henergy i hzero)
          (le_refl shift))
      calc
        _ = ⟪R (mode i), u⟫_ℝ := (hSelf (mode i) u).symm
        _ = ⟪(energy i + shift)⁻¹ • mode i, u⟫_ℝ :=
          congrArg (fun q : ConfigurationL2 N M ↦ ⟪q, u⟫_ℝ) (hModeInv (hmodes i) he)
        _ = _ := real_inner_smul_left _ _ _
  have hBound (u : ConfigurationL2 N M) (hu : u ∈ S) :
      ‖R u‖ ≤ (E + shift)⁻¹ * ‖u‖ := by
    apply norm_le_of_hilbertBasis_diagonal b _ (inv_nonneg.mpr hEshift.le) (fun i ↦ hCoeff i u hu)
    intro i hi
    have hne : mode i ≠ 0 := by
      intro hz
      exact hi (by simp [hprojection i u hu, hz])
    have he := henergy i hne
    have he' : 0 < energy i + shift := hEshift.trans_le (add_le_add he (le_refl shift))
    rw [abs_of_pos (inv_pos.mpr he')]
    simpa only [one_div] using one_div_le_one_div_of_le hEshift (add_le_add he (le_refl shift))
  have hBoundOrth (u : ConfigurationL2 N M) (hu : u ∈ S) (hort : ⟪ground, u⟫_ℝ = 0) :
      ‖R u‖ ≤ (E + gap + shift)⁻¹ * ‖u‖ := by
    apply norm_le_of_hilbertBasis_diagonal b _ (inv_nonneg.mpr hk1.le) (fun i ↦ hCoeff i u hu)
    intro i hi
    have he := henergyOrth i u hu hort hi
    have he' : 0 < energy i + shift := hk1.trans_le (add_le_add he (le_refl shift))
    rw [abs_of_pos (inv_pos.mpr he')]
    simpa only [one_div] using one_div_le_one_div_of_le hk1 (add_le_add he (le_refl shift))
  have hsimple {u} (hu : u ∈ S) (heig : R u = (E + shift)⁻¹ • u) :
      u = ⟪ground, u⟫_ℝ • ground := by
    apply eq_smul_of_eigen_of_orthogonal_norm_bound S R (hDomS hground.1) hgroundNorm
      (inv_nonneg.mpr hk1.le) _ (hModeInv hground hEshift) hBoundOrth hu heig
    simpa only [one_div] using one_div_lt_one_div_of_lt hEshift (show E + shift < E + gap +
        shift by linarith)
  refine ⟨hground, hgroundNorm, hgap, hModeInv hground hEshift, hBound, hBoundOrth,
    fun u hu heig ↦ hsimple hu heig, ?_, ?_, ?_, ⟨first, hfirstNZ, hfirst, ?_, hModeInv hfirst hk1⟩⟩
  · intro u hu
    linarith only [(shiftedOscillatorInverse_form_bound hw hrel hshift R hR hu hEshift (hBound
        u (hDomS hu))).1]
  · intro u hu he
    exact hsimple (hDomS hu) ((shiftedOscillatorInverse_form_bound hw hrel hshift R hR hu
        hEshift (hBound u (hDomS hu))).2 (by linarith only [he]))
  · intro u hu hort
    linarith only [(shiftedOscillatorInverse_form_bound hw hrel hshift R hR hu hk1 (hBoundOrth
        u (hDomS hu) hort)).1]
  · have h1 := hground.2 _ hfirst.1
    have h2 : physicalForm ωx ωy 0 w ground first = (E + gap) * ⟪ground, first⟫_ℝ := calc
      _ = physicalForm ωx ωy 0 w first ground := physicalForm_symmetric ωx ωy 0 w ground first
      _ = (E + gap) * ⟪first, ground⟫_ℝ := hfirst.2 _ hground.1
      _ = _ := congrArg ((E + gap) * ·) (real_inner_comm ground first)
    have hmul : gap * ⟪ground, first⟫_ℝ = 0 := by linarith only [h1, h2]
    exact (mul_eq_zero.mp hmul).resolve_left hgap.ne'

end C187.PassB

end
