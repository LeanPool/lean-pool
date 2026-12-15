/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.LinearTriadJoin
public import LeanPool.C182DirectionalRank.U22P.CompactNormalInverse
public import LeanPool.C182DirectionalRank.U22P.CartesianProductSpectrum

/-! Each of the three linear maps takes values in its genuine physical
band, including arbitrary nonseparable coefficient arrays. The support
is the product of the known bounded transverse and normal intervals. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set
open scoped FourierTransform

/-- Product of the transverse frequency box with the scaled normal cycle band. -/
def cyclePocket (d : ℕ) (A R p H : ℝ) : Set (TensorSpace (d+1) × ℝ) :=
  {x | (∀ l, x.1 l∈Icc (-(A*R)) (A*R)) ∧ x.2 ∈ cycleBand (R*p) (R*H)}

/-- Existence of an L¹ and L² density supported in the pocket whose inverse Fourier
transform represents `v`. -/
def hasPocketDensity (d : ℕ) (Ω : Set (TensorSpace (d + 1) × ℝ)) (v : Lp ℂ 2 (capMeasure d)) :=
  ∃ q : TensorSpace (d+1) × ℝ → ℂ, Integrable q (capMeasure d) ∧ MemLp q 2 (capMeasure d) ∧
    (∀ x, x∉Ω → q x=0) ∧
    ⇑v =ᵐ[capMeasure d] (fun x => cartesianAngular q ((2*Real.pi) • x.1) ((2*Real.pi)*x.2))

theorem trialWave_in_pocket {d M : ℕ} {t δ C R H A κ : ℝ} (ht : 0 < t) (hR : 0 < R)
    {p : Fin 3 → ℝ} {B : Set (TensorSpace (d + 1) × ℝ)}
    (frame : ∀ j, ∃ f : TensorSpace (d + 1) → ℂ, Integrable f ∧ MemLp f 2 ∧
      (∀ x, (∃ l, x l ∉ Icc (-(A * R)) (A * R)) → f x = 0) ∧ ⇑(capFamily d M ht j) =ᵐ[volume] (𝓕⁻
          f : TensorSpace (d + 1) → ℂ))
    (triad : triadRowApprox d M t δ ht C R p H B κ)
    (X : rowIndex (d + 1) M → Fin (⌊δ * R⌋₊ + 1) → ℂ) (i : Fin 3) :
    hasPocketDensity d (cyclePocket d A R (p i) H) (trialWave d M ht δ C hR (p i) H X) := by
  classical
  choose f f1 f2 fs fe using frame
  let b := t^4
  let η := C*t^12
  have hb : 0<b := pow_pos ht _
  have center : 2*b*R*(p i/(2*b))=R*p i := by field_simp
  obtain ⟨v,hv,_⟩ := triad X i
  have ve : v = fun j => normalCropMap ⌊δ*R⌋₊ ⌊t^7*R⌋₊ hR hb η (p i/(2*b)) H (X j) := by
    funext j; apply normalCrop_unique; rw [center]; exact hv j
  choose g g1 g2 gs ge using fun j => compact_density_of_band (v j) _ (hv j)
  obtain ⟨l1,l2⟩ := cartDensity_mem f g f1 g1 f2 g2
  refine ⟨cartDensity f g,l1,l2,?_,?_⟩
  · intro x hx
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : x.2 ∈ cycleBand (R*p i) (R*H)
    · have bad : ∃ l, x.1 l ∉ Icc (-(A*R)) (A*R) := by
        by_contra! H'; exact hx ⟨H',h⟩
      rw [fs j _ bad,zero_mul]
    · rw [gs j _ h,mul_zero]
  · have fin := cartesian_row_rep (capFamily d M ht) v f g f1 g1 fe ge
    rw [ve] at fin; exact fin

end U22P
