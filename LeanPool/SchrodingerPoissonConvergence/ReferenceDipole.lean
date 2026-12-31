/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.GreenDirichlet
public import LeanPool.SchrodingerPoissonConvergence.StepForce
public import LeanPool.SchrodingerPoissonConvergence.ChargePoisson

/-! # Cancel the monopole in the evolving reference -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac Stage1Native Stage1Native.SharedAction
noncomputable section

private theorem translate_bound {p : ℕ} {f : Profile CubicSite} {M : ℝ}
    (hf : SpatialBound p f M) (j : CubicSite) :
    SpatialBound p (fun i => f (i + j)) M := by
  refine ⟨hf.1, fun s => ?_⟩
  have h := hf.2 (s.map (Equiv.addRight j).toEmbedding)
  rw [Finset.sum_map] at h
  exact h

/-- A translated Green kernel with the common monopole removed. -/
def greenDipole (j : CubicSite) : Profile CubicSite :=
  fun i => (LeanEinstein.c19SliceKernel (i + j) : ℂ) - LeanEinstein.c19SliceKernel i

private theorem green_dipole_add (a b : CubicSite) {A B : ℝ}
    (ha : SpatialBound 2 (greenDipole a) A) (hb : SpatialBound 2 (greenDipole b) B) :
    SpatialBound 2 (greenDipole (a + b)) (A + B) := by
  refine (ha.add_sq (translate_bound hb a)).of_site_norm_le ?_
  intro i
  have he : greenDipole (a + b) i = greenDipole a i + greenDipole b (i + a) := by
    simp only [greenDipole, add_assoc]
    ring
  exact (congrArg norm he).le

private theorem green_dipole_neg (a : CubicSite) {A : ℝ}
    (ha : SpatialBound 2 (greenDipole a) A) : SpatialBound 2 (greenDipole (-a)) A := by
  refine (translate_bound ha (-a)).of_site_norm_le ?_
  intro i
  have he : greenDipole (-a) i = -greenDipole a (i + (-a)) := by
    simp only [greenDipole, show i + (-a) + a = i by abel, neg_sub]
  rw [he, norm_neg]

private theorem green_dipole_axis (a : Fin 3) (i : CubicSite) :
    i + (Pi.single a 1 : CubicSite) = infiniteC19.neighbor i (compactPositiveFace a) := by
  have hcoord (j : Fin 3) : LeanDirac.c19Coord j (compactPositiveFace a) = if j = a then 1 else 0
    := by
    fin_cases a <;> fin_cases j <;> decide
  ext j
  change i j + (Pi.single a 1 : CubicSite) j = i j + LeanDirac.c19Coord j (compactPositiveFace a)
  rw [hcoord]
  simp [Pi.single_apply, eq_comm]

/-- Every fixed translated Green difference is in ℓ². Finite bond
    energy gives the face differences, and the three positive faces
    generate all lattice translations. -/
theorem green_dipole_square_bound (j : CubicSite) : ∃ A : ℝ, SpatialBound 2 (greenDipole j) A := by
  let L : AddSubgroup CubicSite :=
    { carrier := { j | ∃ A, SpatialBound 2 (greenDipole j) A }
      zero_mem' := ⟨0, by simp [SpatialBound, greenDipole]⟩
      add_mem' := fun ⟨_, h₁⟩ ⟨_, h₂⟩ => ⟨_, green_dipole_add _ _ h₁ h₂⟩
      neg_mem' := fun ⟨_, h⟩ => ⟨_, green_dipole_neg _ h⟩ }
  have hass (a : Fin 3) : (Pi.single a 1 : CubicSite) ∈ L := by
    let E := 12 * |LeanEinstein.c19SliceKernel 0|
    have hE : 0 ≤ E := by positivity [abs_nonneg (LeanEinstein.c19SliceKernel 0)]
    have h := green_finite_dirichlet
    have hB (d : LeanDirac.C19Neighbor) := bond_bound_from_energy (Real.sqrt_nonneg E) h.1
      (h.2.trans_eq (Real.sq_sqrt hE).symm) d
    refine ⟨Real.sqrt E, ?_⟩
    have hprofile : greenDipole (Pi.single a 1) = fun i => edgeDifference infiniteC19
        (fun k => (LeanEinstein.c19SliceKernel k : ℂ)) i (compactPositiveFace a) := by
      funext i
      unfold greenDipole edgeDifference
      rw [green_dipole_axis]
    rw [hprofile]
    exact hB _
  have hj : (∑ a : Fin 3, (j a) • (Pi.single a 1 : CubicSite)) = j := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hmem : j ∈ L := hj ▸ L.sum_mem (fun a _ => L.zsmul_mem (hass a) (j a))
  exact hmem

/-- A geometric bound attached to each source displacement. -/
def greenDipoleBound (j : CubicSite) : ℝ := (green_dipole_square_bound j).choose

theorem green_dipole_bound (j : CubicSite) : SpatialBound 2 (greenDipole (-j)) (greenDipoleBound
  (-j)) :=
  (green_dipole_square_bound (-j)).choose_spec

private theorem sum_square_bounds {I : Type*} (s : Finset I)
    (f : I → Profile CubicSite) (M : I → ℝ)
    (hf : ∀ j ∈ s, SpatialBound 2 (f j) (M j)) :
    SpatialBound 2 (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SpatialBound]
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hf j (mem_insert_self _ _)).add_sq (ih fun k hk => hf k (mem_insert_of_mem hk))

/-- Every neutral finite source gives an ℓ² potential. Its bound is
    the weighted total of the source times the translated Green norms. -/
theorem neutral_source_potential_bound (s : Finset CubicSite) (r D : CubicSite → ℝ)
    (hmass : ∑ j ∈ s, r j = 0)
    (hD : ∀ j ∈ s, SpatialBound 2 (greenDipole (-j)) (D j)) :
    SpatialBound 2 (fun i => (finiteSourcePotential s r i : ℂ))
      (∑ j ∈ s, |-(19 / 12) * r j| * D j) := by
  have he (i : CubicSite) : (finiteSourcePotential s r i : ℂ) =
      ∑ j ∈ s, (↑(-(19 / 12) * r j : ℝ) : ℂ) * greenDipole (-j) i := by
    unfold finiteSourcePotential greenDipole
    push_cast
    simp only [← sub_eq_add_neg, mul_sub, sum_sub_distrib, ← sum_mul]
    have hmass' : (∑ j ∈ s, (r j : ℂ)) = 0 := by exact_mod_cast hmass
    simp only [← mul_sum, hmass', mul_zero, zero_mul, sub_zero]
  refine (sum_square_bounds s (fun j i => (↑(-(19 / 12) * r j : ℝ) : ℂ) * greenDipole (-j) i)
    (fun j => |-(19 / 12) * r j| * D j) (fun j hj => ?_)).of_site_norm_le ?_
  · simpa only [norm_real, Real.norm_eq_abs] using (hD j hj).mul_const (↑(-(19 / 12) * r j : ℝ) : ℂ)
  · intro i
    exact (congrArg norm (he i)).le

/-- The reference regulator is prepared from the source at each reference
    time. The live regulator still advances under its own native update. -/
def poissonReferenceHistory (s : Finset CubicSite) (p : ℕ → Profile CubicSite)
    (rho : ℕ → CubicSite → ℝ) : History :=
  fun n => (p n, fun i => 19 + (finiteSourcePotential s (rho n) i : ℂ))

/-- The centered reference tail has no monopole if all three reference
    layers have the same total matter source. -/
theorem centered_reference_tail_bound (s : Finset CubicSite) (p : ℕ → Profile CubicSite)
    (rho : ℕ → CubicSite → ℝ) (n : ℕ) (D : CubicSite → ℝ)
    (h₀ : (∑ j ∈ s, rho n j) = ∑ j ∈ s, rho (n + 1) j)
    (h₂ : (∑ j ∈ s, rho (n + 2) j) = ∑ j ∈ s, rho (n + 1) j)
    (hD : ∀ j ∈ s, SpatialBound 2 (greenDipole (-j)) (D j)) :
    let r := fun j => rho (n + 2) j - 2 * rho (n + 1) j + rho n j
    SpatialBound 2 (fun i => centerDifference (fun k => (poissonReferenceHistory s p rho k).2 i) n)
      (∑ j ∈ s, |-(19 / 12) * r j| * D j) := by
  intro r
  have hr : ∑ j ∈ s, r j = 0 := by
    simp only [r, sum_add_distrib, sum_sub_distrib, ← mul_sum, h₀, h₂]
    ring
  refine (neutral_source_potential_bound s r D hr hD).of_site_norm_le ?_
  intro i
  have he : centerDifference (fun k => (poissonReferenceHistory s p rho k).2 i) n =
      (finiteSourcePotential s r i : ℂ) := by
    unfold centerDifference poissonReferenceHistory finiteSourcePotential
    push_cast
    simp only [mul_add]
    have hx : (∑ j ∈ s, (-(19 / 12 : ℂ) * rho (n + 2) j) * LeanEinstein.c19SliceKernel (i - j)) -
        2 * (∑ j ∈ s, (-(19 / 12 : ℂ) * rho (n + 1) j) * LeanEinstein.c19SliceKernel (i - j)) +
        (∑ j ∈ s, (-(19 / 12 : ℂ) * rho n j) * LeanEinstein.c19SliceKernel (i - j)) =
        ∑ j ∈ s, (-(19 / 12 : ℂ) * r j) * LeanEinstein.c19SliceKernel (i - j) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp only [r]
      push_cast
      ring
    linear_combination hx
  exact (congrArg norm he).le

/-- The cancellation applies to the native conserved phase charge on
    any common finite set covering the three source layers. -/
theorem centered_native_charge_tail_bound (h : ℝ) {s₀ s₁ s : Finset CubicSite}
    {p₀ p₁ : Profile CubicSite} (c₀ c₁ : Profile CubicSite)
    (h₀ : ∀ i ∉ s₀, p₀ i = 0) (h₁ : ∀ i ∉ s₁, p₁ i = 0) (z : ℂ) (n : ℕ)
    (hs : ∀ k ∈ ({n, n + 1, n + 2} : Finset ℕ), matterSupport s₀ s₁ k ⊆ s)
    (D : CubicSite → ℝ) (hD : ∀ j ∈ s, SpatialBound 2 (greenDipole (-j)) (D j)) :
    let p := fun k => (polarizedHistory h p₀ c₀ p₁ c₁ k).1
    let rho := carrierDensity p z
    let r := fun j => rho (n + 2) j - 2 * rho (n + 1) j + rho n j
    SpatialBound 2 (fun i => centerDifference (fun k => (poissonReferenceHistory s p rho k).2 i) n)
      (∑ j ∈ s, |-(19 / 12) * r j| * D j) := by
  intro p rho r
  have hconst (k : ℕ) (hk : k ∈ ({n, n + 1, n + 2} : Finset ℕ)) :
      (∑ j ∈ s, rho k j) = ∑ j ∈ s₀, rho 0 j := by
    calc
      _ = ∑ j ∈ matterSupport s₀ s₁ k, rho k j := by
        apply (sum_subset (hs k hk) ?_).symm
        intro j _ hj
        have hz := polarized_matter_supported h c₀ c₁ h₀ h₁ k j hj
        change p k j = 0 at hz
        simp [rho, carrierDensity, linkCharge, LeanGauge.Matter.cross, hz]
      _ = _ := live_carrier_source_total h c₀ c₁ h₀ h₁ z k
  exact centered_reference_tail_bound s p rho n D
    ((hconst n (by simp)).trans (hconst (n + 1) (by simp)).symm)
    ((hconst (n + 2) (by simp)).trans (hconst (n + 1) (by simp)).symm) hD

/-- Using the conserved staggered charge in the comparison Poisson
    source leaves this explicit ℓ² mismatch against the layer density. -/
theorem carrier_reference_density_mismatch (p : ℕ → Profile CubicSite) (z : ℂ)
    (hz : z.im ≠ 0) (n : ℕ) {P J : ℝ} (hP : 0 ≤ P) (hp : ∀ i, ‖p n i‖ ≤ P)
    (hJ : SpatialBound 2 (carrierMismatch p z n) J) :
    SpatialBound 2 (fun i => ((carrierDensity p z n i - normSq (p n i) : ℝ) : ℂ))
      (P/|z.im| * J) := by
  have hP' := div_nonneg hP (abs_nonneg z.im)
  refine (hJ.scale_real hP').of_site_norm_le ?_
  intro i
  rw [norm_real, Real.norm_eq_abs, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hP',
    div_mul_eq_mul_div]
  exact (carrier_density_error_bound p z hz n i).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _)) (abs_nonneg _))

/-- Bound the actual χ reference defect. The neutral change of the
    Poisson potential, source-density mismatch, and exact higher-order
    native terms each enter with their own spatial bound. -/
theorem reference_regulator_defect_bound (h : ℝ) (hh : 0 < h) (s : Finset CubicSite)
    (p : ℕ → Profile CubicSite) (rho : ℕ → CubicSite → ℝ) (n : ℕ) (D : CubicSite → ℝ)
    {M Q : ℝ}
    (h₀ : (∑ j ∈ s, rho n j) = ∑ j ∈ s, rho (n + 1) j)
    (h₂ : (∑ j ∈ s, rho (n + 2) j) = ∑ j ∈ s, rho (n + 1) j)
    (hD : ∀ j ∈ s, SpatialBound 2 (greenDipole (-j)) (D j))
    (hs : ∀ j ∉ s, rho (n + 1) j = 0)
    (hm : SpatialBound 2 (fun i => ((rho (n + 1) i - normSq (p (n + 1) i) : ℝ) : ℂ)) M)
    (hq : SpatialBound 2 (regulatorSourceCorrection (p (n + 1)) (poissonReferenceHistory s p rho
      (n + 1)).2) Q) :
    let ref := poissonReferenceHistory s p rho
    let r := fun j => rho (n + 2) j - 2 * rho (n + 1) j + rho n j
    SpatialBound 2 (fun i => regulatorStepDefect h ref n i / (h : ℂ) ^ 2)
      ((∑ j ∈ s, |-(19 / 12) * r j| * D j) / h ^ 2 + (19 * M + Q)) := by
  intro ref r
  let T i := centerDifference (fun k => (ref k).2 i) n / (h : ℂ) ^ 2
  let H i := (↑(rho (n + 1) i - normSq (p (n + 1) i) : ℝ) : ℂ)
  let Qc := regulatorSourceCorrection (p (n + 1)) (ref (n + 1)).2
  have hT : SpatialBound 2 T ((∑ j ∈ s, |-(19 / 12) * r j| * D j) / h ^ 2) := by
    simpa only [ofReal_pow] using (centered_reference_tail_bound s p rho n D h₀ h₂ hD).div_real
      (sq_pos_of_pos hh)
  have hsplit (i : CubicSite) : regulatorStepDefect h ref n i / (h : ℂ) ^ 2 = T i - ((19 : ℂ) * H
    i + Qc i) := by
    have hStencil : stencil infiniteC19 (ref (n + 1)).2 i = 19 * (rho (n + 1) i : ℂ) := by
      change stencil infiniteC19 (fun j => 19 + (finiteSourcePotential s (rho (n + 1)) j : ℂ)) i = _
      rw [stencil_add, stencil_const, zero_add, finite_source_stencil s _ hs]
    have hExact : chiForce infiniteC19 (ref (n + 1)).1 (ref (n + 1)).2 i = (19 : ℂ) * H i + Qc i
      := by
      change chiForce infiniteC19 (p (n + 1)) (ref (n + 1)).2 i = _
      have hR := regulator_source_density_split (p (n + 1)) (ref (n + 1)).2 i
      unfold regulatorSource at hR
      rw [hStencil] at hR
      dsimp only [H, Qc]
      push_cast
      linear_combination hR
    unfold regulatorStepDefect
    rw [hExact, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne'))]
  have hF : SpatialBound 2 (fun i => (19 : ℂ) * H i + Qc i) (19 * M + Q) := by
    have hm' : SpatialBound 2 (fun i => (19 : ℂ) * H i) (19 * M) := by
      simpa only [ofReal_ofNat] using hm.scale_real (show 0 ≤ (19 : ℝ) by norm_num)
    have hq' : SpatialBound 2 Qc Q := hq
    exact hm'.add_sq hq'
  refine (hT.sub_sq hF).of_site_norm_le ?_
  intro i
  exact (congrArg norm (hsplit i)).le

/-- Square-summable higher-order reference load from matter amplitude,
    regulator Sobolev decay, and the exact exterior-area stencil. -/
theorem reference_regulator_correction_l2 (p b : Profile CubicSite) {P U K S : ℝ}
    (hP : 0 ≤ P) (hP₁ : P ≤ 1) (hK : 0 < K) (hp : ∀ i, ‖p i‖ ≤ P) (hb : ∀ i, ‖b i‖ ≤ P)
    (hp₂ : SpatialBound 2 p U) (hb₆ : SpatialBound 6 b K)
    (hA : SpatialBound 2 (stencil infiniteC19 (fun i => (19 + b i) * p i)) S) :
    SpatialBound 2 (regulatorSourceCorrection p (fun i => 19 + b i))
      (P ^ 2 * U + 20 * P ^ 2 * (K ^ 2 * K + K ^ 2 * K) + P * S / 361) := by
  let c i := (19 : ℂ) + b i
  let F i := (↑(normSq (p i)) : ℂ) * b i
  let W i := (↑(C19Core.CoarseGraining.calibrationWell (normSq (c i))) : ℂ) * c i
  let A i := star (p i) * stencil infiniteC19 (fun j => c j * p j) i / 361
  have hpb (i : CubicSite) : ‖(star (p i)) * b i‖ ≤ P ^ 2 := by
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul (hp i) (hb i) (norm_nonneg _) hP
  have hF : SpatialBound 2 F (P ^ 2 * U) := by
    refine (SpatialBound.mul_bounded_left (sq_nonneg P) hpb hp₂).of_site_norm_le ?_
    intro i
    have he : F i = (star (p i) * b i) * p i := by
      unfold F
      rw [← Complex.mul_conj, ← Complex.star_def]
      ring
    exact (congrArg norm he).le
  have hZero : SpatialBound 6 (0 : Profile CubicSite) K := by
    refine ⟨hK.le, fun s => ?_⟩
    simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : (6 : ℕ) ≠ 0), sum_const_zero]
    positivity
  have hW := flat_well_spatial_weak (0 : Profile CubicSite) b hP₁ hK hK
    (fun _ => by simpa only [Pi.zero_apply, norm_zero] using hP) hb hZero hb₆
  have hwell0 : C19Core.CoarseGraining.calibrationWell (normSq (19 : ℂ)) = 0 := by
    norm_num [C19Core.CoarseGraining.calibrationWell, Complex.normSq_apply]
  have hW' : SpatialBound 2 W (20 * P ^ 2 * (K ^ 2 * K + K ^ 2 * K)) := by
    simpa only [Pi.zero_apply, add_zero, hwell0, Complex.ofReal_zero, zero_mul, sub_zero, W,
      c] using hW
  have harea := SpatialBound.mul_bounded_left hP (fun i => by rw [norm_star]; exact hp i) hA
  have hA' : SpatialBound 2 A (P * S / 361) := by
    simpa only [ofReal_ofNat] using harea.div_real (show 0 < (361 : ℝ) by norm_num)
  have hFW : SpatialBound 2 (fun i => -F i - W i) (P ^ 2 * U + 20 * P ^ 2 * (K ^ 2 * K + K ^ 2 *
    K)) := by
    have hneg : SpatialBound 2 (fun i => -F i) (P ^ 2 * U) := by
      simpa only [neg_one_mul, norm_neg, norm_one, one_mul] using hF.mul_const (-1 : ℂ)
    exact hneg.sub_sq hW'
  refine (hFW.add_sq hA').of_site_norm_le ?_
  intro i
  have hsub (j : CubicSite) : c j - 19 = b j := by dsimp only [c]; ring
  have he : regulatorSourceCorrection p c i = -F i - W i + A i := by
    unfold regulatorSourceCorrection
    rw [hsub]
    dsimp only [F, W, A]
    ring
  exact (congrArg norm he).le

end
end C19SchrodingerPoisson
