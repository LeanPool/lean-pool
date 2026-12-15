/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSpeedEndpointJet
public import LeanPool.Hilbert16.Analysis.Calculus.ClosedIntervalSmoothExtension

/-!
# Scalar source edge speeds and their endpoint jets

Source: source TeX §2.2, lines 205–213, and §2.3, lines 232–250;
PROOF_ROUTE Section 2 items 2–4. DAG node: G11D_SourceEdgeSpeedJet.
This separates the scalar-speed and spectral construction from orbit normalization
and from assembly of the source local-data interface. No new gap or field is defined.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
open scoped ContDiff

/-- A smooth scalar speed for one exact source edge, with its two signed endpoint jets.

Source: §2.2, lines 205–213, and §2.3, lines 232–250. DAG node:
`G11D_SourceEdgeSpeedJet`. This expands the source's exact edge and saddle computation.

Proof: Transfer the geometric curve from real pairs to Plane. Extend each coordinate
from [0,1] by `closedIntervalSmoothExtension`, giving a globally smooth curve cHat.
On the closed interval it equals the original curve c, and uniqueness of derivatives
within [0,1] identifies their ordinary derivatives, including at both endpoints.
The nonzero derivative locus O of cHat is open and contains the closed interval.
Define A(τ,r) by the coordinate dot product of V(0,τ,cHat(r)) and cHat'(r), divided by
the sum of squares of the two coordinates of cHat'(r). This denominator is positive
on O. The given joint smoothness of parameterField and the smoothness of cHat and its
derivative prove joint smoothness of A on all real τ times O.

For each allowed τ, `hostEdgeSpeed` supplies a finite-order scalar speed a for the
same original edge and field. Transfer its tangent identity to Plane. Substitution
in the quotient shows A(τ,r)=a(r) on [0,1], because the numerator is a(r) times
the nonzero denominator. Its endpoint zeros, interior positivity and tangent identity
therefore transfer to A. This directly reuses the source algebraic tangent-speed
construction and does not need an inverse orbit coordinate or an ODE uniqueness step.

Apply `sourceEdgeSpeedEndpointJet` to this same O and A for the smooth endpoint rates,
their strict signs, the tangent eigenvector identities, and the opposite eigenvectors.
That endpoint bridge remains a separately named proof obligation. The radius is
exactly ratioRadius d; the original edge is preserved on the entire closed interval.
No normalized infinite-time ray limit is a hypothesis or conclusion here. -/
theorem sourceEdgeSpeedJet {s : ℕ} (d : HostSourceFamily.Data s) (T : ℝ) (hT : 0 < T)
    (e : Edge s) :
    ∃ (O : Set ℝ) (A : ℝ → ℝ → ℝ),
      IsOpen O ∧ Icc (0 : ℝ) 1 ⊆ O ∧
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ A x.1 x.2) (univ ×ˢ O) ∧
      (∀ τ, |τ| < ratioRadius d → A τ 0 = 0) ∧
      (∀ τ, |τ| < ratioRadius d → A τ 1 = 0) ∧
      (∀ τ, |τ| < ratioRadius d → ∀ r ∈ Ioo (0 : ℝ) 1, 0 < A τ r) ∧
      (∀ τ, |τ| < ratioRadius d → ∀ r ∈ Icc (0 : ℝ) 1,
        parameterField d T (0, τ) (edgePoint d e r) = A τ r • deriv (edgePoint d e) r) ∧
      ContDiffOn ℝ ∞ (fun τ ↦ deriv (A τ) 0) (Ioo (-ratioRadius d) (ratioRadius d)) ∧
      ContDiffOn ℝ ∞ (fun τ ↦ deriv (A τ) 1) (Ioo (-ratioRadius d) (ratioRadius d)) ∧
      (∀ (q : Edge s → ℝ) τ, |τ| < ratioRadius d →
        0 < deriv (A τ) 0 ∧ deriv (A τ) 1 < 0 ∧
        fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 0)
          (deriv (edgePoint d e) 0) = deriv (A τ) 0 • deriv (edgePoint d e) 0 ∧
        fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 1)
          (deriv (edgePoint d e) 1) = deriv (A τ) 1 • deriv (edgePoint d e) 1 ∧
        (∃ (κ : ℝ) (v : Plane), κ < 0 ∧ v ≠ 0 ∧
          fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 0) v = κ • v) ∧
        (∃ (rate : ℝ) (v : Plane), 0 < rate ∧ v ≠ 0 ∧
          fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 1) v = rate • v)) := by
  classical
  let C : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let c : ℝ → Plane := edgePoint d e
  have hc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ c r :=
    C.contDiff.contDiffAt.comp r (d.labeling.geometry.edge_smooth e r hr)
  have hcd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv c r = C (deriv (d.labeling.geometry.edge e) r) :=
    (C.hasFDerivAt.comp_hasDerivAt r
      ((d.labeling.geometry.edge_smooth e r hr).differentiableAt (by simp)).hasDerivAt).deriv
  have hreg (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : deriv c r ≠ 0 := by
    rw [hcd r hr]
    intro h
    exact d.labeling.geometry.edge_regular e r hr
      (C.injective (h.trans (map_zero C).symm))
  have hex (i : Fin 2) := closedIntervalSmoothExtension (fun r ↦ c r i) 0 1
    zero_lt_one (fun r hr ↦ (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).contDiffAt.comp r (hc r hr))
  choose g hg hge using hex
  let cHat : ℝ → Plane := fun r i ↦ g i r
  have hcHat : ContDiff ℝ ∞ cHat := contDiff_pi.mpr hg
  have hceq : EqOn cHat c (Icc (0 : ℝ) 1) := fun r hr ↦ funext fun i ↦ hge i hr
  have hdeq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : deriv cHat r = deriv c r := by
    have hu := uniqueDiffOn_Icc zero_lt_one r hr
    rw [← (hcHat.differentiable (by simp) r).derivWithin hu,
      ← ((hc r hr).differentiableAt (by simp)).derivWithin hu]
    exact derivWithin_congr hceq (hceq hr)
  have hdc : ContDiff ℝ ∞ (deriv cHat) := hcHat.deriv'
  let O : Set ℝ := {r | deriv cHat r ≠ 0}
  have hO : IsOpen O := hdc.continuous.isOpen_preimage _ isOpen_ne
  have hOc : Icc (0 : ℝ) 1 ⊆ O := by
    intro r hr
    change deriv cHat r ≠ 0
    rw [hdeq r hr]
    exact hreg r hr
  let A : ℝ → ℝ → ℝ := fun τ r ↦
    (parameterField d T (0, τ) (cHat r) 0 * deriv cHat r 0 +
      parameterField d T (0, τ) (cHat r) 1 * deriv cHat r 1) /
      ((deriv cHat r 0) ^ 2 + (deriv cHat r 1) ^ 2)
  have hden (r : ℝ) (hr : r ∈ O) : 0 < (deriv cHat r 0) ^ 2 + (deriv cHat r 1) ^ 2 := by
    by_contra hn
    have h0 : deriv cHat r 0 = 0 := by nlinarith [sq_nonneg (deriv cHat r 1)]
    have h1 : deriv cHat r 1 = 0 := by nlinarith [sq_nonneg (deriv cHat r 0)]
    apply hr
    funext i
    fin_cases i <;> assumption
  have hp : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ ((0 : Edge s → ℝ), x.1)) :=
    contDiff_const.prodMk contDiff_fst
  have harg : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ (((0 : Edge s → ℝ), x.1), cHat x.2)) :=
    hp.prodMk (hcHat.comp contDiff_snd)
  have hV : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ parameterField d T (0, x.1) (cHat x.2)) :=
    by
      have hh := (parameterField_contDiff d T).comp harg
      change ContDiff ℝ ∞
        ((fun y : Parameters s × Plane ↦ parameterField d T y.1 y.2) ∘
          (fun x : ℝ × ℝ ↦ (((0 : Edge s → ℝ), x.1), cHat x.2)))
      exact hh
  have happly (i : Fin 2) : ContDiff ℝ ∞ (fun v : Plane ↦ v i) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i
  have hA : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ A x.1 x.2) (univ ×ˢ O) := by
    apply ContDiffOn.div
    · exact (((happly 0).comp hV).mul ((happly 0).comp (hdc.comp contDiff_snd))).add
        (((happly 1).comp hV).mul ((happly 1).comp (hdc.comp contDiff_snd))) |>.contDiffOn
    · exact (((happly 0).comp (hdc.comp contDiff_snd)).pow 2).add
        (((happly 1).comp (hdc.comp contDiff_snd)).pow 2) |>.contDiffOn
    · intro x hx
      exact (hden x.2 hx.2).ne'
  have hproperties (τ : ℝ) (hτ : |τ| < ratioRadius d) :
      A τ 0 = 0 ∧ A τ 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < A τ r) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, parameterField d T (0, τ) (c r) = A τ r • deriv c r) := by
    obtain ⟨a, Uc, Ua, _, _, _, _, _, _, ha0, ha1, hpos, htan⟩ :=
      hostEdgeSpeed d T hT.le τ hτ e
    have hv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        parameterField d T (0, τ) (c r) = a r • deriv c r := by
      calc
        parameterField d T (0, τ) (c r) =
            C (InvariantSaddles.pairValue (polynomialField d T 0 τ)
              (d.labeling.geometry.edge e r)) := by
          ext i
          fin_cases i <;> rfl
        _ = a r • deriv c r := by rw [htan r hr, map_smul, ← hcd r hr]
    have heq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : A τ r = a r := by
      have hn := (hden r (hOc hr)).ne'
      rw [hdeq r hr] at hn
      dsimp [A]
      rw [hceq hr, hdeq r hr, hv r hr]
      simp only [Pi.smul_apply, smul_eq_mul]
      apply (div_eq_iff hn).mpr
      ring
    refine ⟨(heq 0 (by norm_num)).trans ha0, (heq 1 (by norm_num)).trans ha1, ?_, ?_⟩
    · intro r hr
      rw [heq r (Ioo_subset_Icc_self hr)]
      exact hpos r hr
    · intro r hr
      rw [heq r hr]
      exact hv r hr
  have hA0 := fun τ hτ ↦ (hproperties τ hτ).1
  have hA1 := fun τ hτ ↦ (hproperties τ hτ).2.1
  have hpos := fun τ hτ ↦ (hproperties τ hτ).2.2.1
  have htan := fun τ hτ ↦ (hproperties τ hτ).2.2.2
  obtain ⟨hsm0, hsm1, hspec⟩ :=
    sourceEdgeSpeedEndpointJet d T hT e O A hO hOc hA hA0 hA1 hpos htan
  exact ⟨O, A, hO, hOc, hA, hA0, hA1, hpos, htan, hsm0, hsm1, hspec⟩

end Hilbert16
