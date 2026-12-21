/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BoundedLeibniz
public import LeanPool.LiYau.Form.JumpAmbient

/-! # The energy-measure identity with bounded measurable domain tests -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable [SigmaFinite μ] (d : h.EnergyDominant)
  {w z : Lp ℝ 2 μ} {M N : ℝ} {a₂ y r : F}

theorem gamma_bounded_test (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M)
    (j : ∀ᵐ x ∂μ, |D.j b x| ≤ N)
    (e : ∀ᵐ x ∂μ, D.j a₂ x = (D.j a x) ^ 2)
    (k : ∀ᵐ x ∂μ, D.j y x = D.j a x * D.j b x) :
    D.energy a₂ b = 2 * (D.energy a y - ∫ x, h.formGamma d a x * D.j b x ∂μ) := by
  let f := fun x => min |M| (D.j a x)
  let g := fun x => min |N| (D.j b x)
  let F' := fun x => max (-|M|) (f x)
  let G' := fun x => max (-|N|) (g x)
  have bf : ∀ x, |F' x| ≤ |M| := fun x =>
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [abs_nonneg M]) (min_le_left _ _)⟩
  have bg : ∀ x, |G' x| ≤ |N| := fun x =>
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [abs_nonneg N]) (min_le_left _ _)⟩
  have u : ⇑(D.j a) =ᵐ[μ] F' := by
    filter_upwards [i] with x hx
    obtain ⟨l,r⟩ := abs_le.mp (hx.trans (le_abs_self _))
    exact ((congrArg (max (-|M|)) (min_eq_right r)).trans (max_eq_right l)).symm
  have v : ⇑(D.j b) =ᵐ[μ] G' := by
    filter_upwards [j] with x hx
    obtain ⟨l,r⟩ := abs_le.mp (hx.trans (le_abs_self _))
    exact ((congrArg (max (-|N|)) (min_eq_right r)).trans (max_eq_right l)).symm
  have l : ⇑(D.j a₂) =ᵐ[μ] fun x => F' x * F' x := by
    filter_upwards [u,e] with x hx he
    rw [he,hx,sq]
  have r : ⇑(D.j y) =ᵐ[μ] fun x => F' x * G' x := by
    filter_upwards [u,v,k] with x hx hy he
    rw [he,hx,hy]
  have s := LocalDomain.of_global (U := univ) u
  have t := LocalDomain.of_global (U := univ) v
  obtain ⟨a₁,q⟩ := h.localBilin_mass d v l
  obtain ⟨b₁,p⟩ := h.localBilin_mass d u r
  have I : Integrable (fun x => h.formGamma d a x * D.j b x) μ :=
    (h.formGamma_integrable d _).mul_bdd (Lp.stronglyMeasurable _).aestronglyMeasurable j
  rw [h.symm a₂,← q,← p,← integral_sub b₁ I,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.bounded_leibniz d t s s ⟨_,bf⟩ ⟨_,bf⟩,
    h.bounded_leibniz d s s t ⟨_,bf⟩ ⟨_,bg⟩,h.localBilin_self d s,h.localGamma_global d u,v]
    with x hx hy he hi hj
  rw [hx,hy,he,hi,hj,h.localBilin_symm d F' G']
  ring

end IsDirichlet
end
end LiYau.FormData
