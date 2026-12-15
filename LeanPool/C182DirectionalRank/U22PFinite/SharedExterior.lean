/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ActualSharedExterior
import all LeanPool.C182DirectionalRank.U22P.ActualSharedExterior
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-! Exact retained aligned and clipped scalar construction, on an arbitrary
nonempty finite family. One coefficient array and one full exterior target
are shared across all carriers, with true frequency support in every pocket. -/

@[expose] public section
noncomputable section

namespace U22P
open C182Rank MeasureTheory Set Filter
open scoped FourierTransform Topology
variable {ι : Type*}

/-- A joint family on the actual full cap exterior and individually supported
physical Paley--Wiener pockets. No separate exterior target per pocket. -/
structure FiniteSharedExterior (d : ℕ) (R c γ : ℝ)
    (Ω : ι → Set (TensorSpace (d + 1) × ℝ))
    (B : Set (TensorSpace (d + 1) × ℝ)) where
  /-- The transverse cutoff for each coordinate of the trial array. -/
  M : ℕ
  /-- The maximum normal packet degree of the trial array. -/
  n : ℕ
  dim : c*R^(d+2) ≤ Module.finrank ℂ (trialArray d M n)
  /-- The common linear exterior target for the trial coefficients. -/
  target : trialArray d M n →ₗ[ℂ] exteriorL2 (volume : Measure (TensorSpace (d+1))) B
  inj : Function.Injective target
  /-- The linear packet map for each pocket on the shared trial coefficient space. -/
  packets : ∀ i, trialArray d M n →ₗ[ℂ] pocketSector d (Ω i)
  error : ∀ i z, ‖exteriorRestriction d (Ω i) B (packets i z) - target z‖ ≤
    Real.exp (-(γ*R))*‖target z‖

/-- Exact shared packet construction for arbitrary nonempty finite aligned
carriers. One uniform geometry/frame choice precedes all carrier-specific
rates. The scalar Fourier certificates use the same published cropped
normal packet and transverse sinc family as the retained three-pocket proof. -/
theorem finite_aligned_shared_exterior_modes_with_smallness [Finite ι] [Nonempty ι]
    (d : ℕ) (p : ι → ℝ) {A H S C P : ℝ}
    (hA : 0 < A) (hH : 0 < H) (hS : 0 < S) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hp : ∀ i, |p i| ≤ 2 * P) :
    ∃ t c γ : ℝ, 0<t ∧ t^4<S ∧ 0<c ∧ 0<γ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (Ω : ι → Set (TensorSpace (d+1) × ℝ)) (B : Set (TensorSpace (d+1) × ℝ)),
      (∀ i, MeasurableSet (Ω i)) → (∀ i, cyclePocket d A R (p i) H ⊆ Ω i) →
        capExterior (d+1) (t^6) (C*t^12) S B →
        Nonempty (FiniteSharedExterior d R c γ Ω B) := by
  classical
  let _ := Fintype.ofFinite ι
  let rate := Real.log 2/40*A
  have hrate : 0<rate := by dsimp [rate]; positivity
  obtain ⟨t,ht,hs,g⟩ := (compatible_geometry (C:=C) hP hrate hH hS).exists
  obtain ⟨δ,hδ,_,hn,hc,hd,hf⟩ := g.exists
  let w := t^6
  let b := t^4
  let η := C*t^12
  let K := 1+P/b
  let σ := fun i => p i/(2*b)
  have hw : 0<w := pow_pos ht _
  have hb : 0<b := pow_pos ht _
  have hη : 0≤η := by dsimp [η]; positivity
  have hK (i : ι) : 1+|σ i|≤K := by
    dsimp [K,σ]; rw [abs_div,abs_of_pos (by positivity : 0<2*b)]
    have := (div_le_div_iff₀ (by positivity : 0<2*b) hb).mpr
      (show |p i| * b≤P*(2*b) by nlinarith only [mul_le_mul_of_nonneg_right (hp i) hb.le])
    linarith
  have pw (i : ι) := product_exterior_match (μ:= (volume : Measure (TensorSpace (d+1)))) (hK i)
    hb hη (r:=1/2) (by norm_num) (by norm_num) hH hs hδ (pow_pos ht 7) hn hc hd hf
  choose ki hki match' using pw
  let κ := Finset.univ.inf' Finset.univ_nonempty ki
  have hκ : 0<κ := (Finset.lt_inf'_iff _).2 fun i _ => hki i
  have small (i : ι) : κ≤ki i := Finset.inf'_le _ (Finset.mem_univ i)
  let c := (A*w/10)^(d+1)*δ
  have hcr : 0<c := by dsimp [c]; positivity
  refine ⟨t,c,κ/4,ht,hs,hcr,by positivity,?_⟩
  filter_upwards [actual_tensor_frame hw hA d, Filter.eventually_all.mpr match',
    absorb_sqrt hκ, eventually_gt_atTop (0:ℝ)] with R fdata hmatch ha hR
  obtain ⟨M,card,frame,leak⟩ := fdata
  intro Ω B meas boxes cap
  /- The three repeated labels here are solely a way to use the existing
     single-carrier norm/support serializers. They do not index the result
     or enter its target, dimension, constants, or any physical observation. -/
  have scalar (i : ι) : triadRowApprox d M t δ ht C R (fun _ => p i) H B κ := by
    dsimp only [triadRowApprox]
    intro z _
    let u := capFamily d M ht
    obtain ⟨v,band,err⟩ := hmatch i _ u (tensor_family_orthonormal _ _ _ _)
      (transverseCubeTail w⁻¹ (d+1)) (cubeTail_measurable _ _) B cap.1 cap.2.1 cap.2.2 leak z
    have center : 2*b*R*σ i=R*p i := by dsimp [σ]; field_simp
    refine ⟨v,?_,?_⟩
    · intro j
      specialize band j
      rwa [center] at band
    · apply err.trans
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (small i))
            hR.le)) (by norm_num)
  let L := fun i => trialWave d M ht δ C hR (p i) H
  have mem i z : L i z ∈ pocketSector d (Ω i) :=
    density_in_sector (meas i) (boxes i) (trialWave_in_pocket ht hR frame (scalar i) z 0)
  refine ⟨⟨M,⌊δ*R⌋₊,?_,trialTarget d M ht δ C hR B,trialTarget_injective ht hC hR cap,
    fun i => (L i).codRestrict (pocketSector d (Ω i)) (mem i),?_⟩⟩
  · have gcard : δ*R ≤ (⌊δ*R⌋₊:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have h := mul_le_mul card gcard (mul_nonneg hδ.le hR.le) (by positivity)
    rw [trialArray_dim]
    push_cast
    apply h.trans'
    dsimp [c]
    rw [show d+2=(d+1)+1 by omega,pow_succ,show A*w*R/10=(A*w/10)*R by ring,mul_pow]
    exact le_of_eq (by ring)
  · intro i z
    exact (linear_triad_error ht hR (scalar i) z 0).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

end U22P
