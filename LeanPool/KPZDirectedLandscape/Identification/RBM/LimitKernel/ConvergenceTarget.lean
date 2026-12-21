/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Determinant
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible
import LeanPool.KPZDirectedLandscape.Fredholm.Limit.Dominated

/-!
# The target statement of M3 and its consequence

M3 (NQR Prop. 3.2 at kernel level) says that the 1:2:3-rescaled finite-`N` RBM kernels converge to
`K^FP_t` (3.1) in a sense that makes their Fredholm determinants converge. NQR argue in trace norm,
which they only sketch; this file fixes the sense used by the host's Fredholm series instead:
after one diagonal conjugation (needed for the heat term, as NQR also remark), the kernels have
a common rank-one envelope `A(p) B(q)` with `A B` integrable on `{u ≤ −a_i}`, eventually as
`ε → 0+`, and converge pointwise on a conull set (`IsNqrFredholmLimit`).

`tendsto_nqrFredholmSeries_mqrCdf` shows that this suffices: the Fredholm series of the rescaled
kernels then converges to `mqrCdf`. `nqrRescaledKernel` records NQR's change of variables and
`NqrKernelConvergence` is the statement M3 for a given family of finite-`N` kernels.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

/-- The convergence mode of M3, as `ε → 0+`. There are a nowhere-zero diagonal conjugation `d`,
an envelope `A(p) B(q)` with `A B` integrable on `{u ≤ −a_i}`, and a conull set `s` such that,
eventually, the conjugated kernels are strongly measurable and bounded by the envelope, and on
`s × s` the kernels converge pointwise to `K₀`. -/
def IsNqrFredholmLimit {m : ℕ} (a : Fin m → ℝ)
    (K : TASEP.Positive → Fin m × ℝ → Fin m × ℝ → ℝ) (K₀ : Fin m × ℝ → Fin m × ℝ → ℝ) :
    Prop :=
  ∃ (d : Fin m × ℝ → ℝˣ) (A B : Fin m × ℝ → ℝ) (s : Set (Fin m × ℝ)),
    (∀ p, 0 ≤ A p) ∧ (∀ p, 0 ≤ B p) ∧
    Integrable (fun p => A p * B p) (nqrFredholmMeasure a) ∧
    (∀ᶠ ε in KPZFixedPoint.positiveAtZero,
      StronglyMeasurable (Function.uncurry (Fredholm.conjugate d (K ε))) ∧
      ∀ p q, ‖Fredholm.conjugate d (K ε) p q‖ ≤ A p * B q) ∧
    (∀ᵐ p ∂nqrFredholmMeasure a, p ∈ s) ∧
    ∀ p ∈ s, ∀ q ∈ s, Tendsto (fun ε => K ε p q) KPZFixedPoint.positiveAtZero (𝓝 (K₀ p q))

/-- NQR's change of variables (§3, before (3.6)): the raw finite-`N` kernel `Kraw ε` (the
kernel `tilde(K)^RBM` of (2.3) at time `ε^{−3/2} t` for the initial data `X₀^{(ε)}`) at rows
`n ε i ≈ ε^{−3/2} t − 2ε^{−1} x_i` and positions `z = −2ε^{−3/2} t + 2ε^{−1} x_i + ε^{−1/2} u`,
times the Jacobian `ε^{−1/2}`. The row rounding is left to the caller (NQR ignore it). -/
noncomputable def nqrRescaledKernel {m : ℕ} (Kraw : TASEP.Positive → ℕ × ℝ → ℕ × ℝ → ℝ)
    (n : TASEP.Positive → Fin m → ℕ) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (ε : TASEP.Positive)
    (p q : Fin m × ℝ) : ℝ :=
  let z : Fin m × ℝ → ℝ := fun r =>
    -2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x r.1 + ε.val ^ (-(1 / 2) : ℝ) * r.2
  ε.val ^ (-(1 / 2) : ℝ) * Kraw ε (n ε p.1, z p) (n ε q.1, z q)

/-- Statement M3 for a family `Kscaled m h t x` of rescaled finite-`N` kernels (for instance
`nqrRescaledKernel` of the RBM kernels with the multi-narrow-wedge data approximating `h`): for
every one-sided finite wedge, time, increasing observation points and thresholds, the kernels
converge to `K^FP_t` in the sense `IsNqrFredholmLimit`. -/
def NqrKernelConvergence
    (Kscaled : ∀ m : ℕ, FiniteWedge → Ioi (0 : ℝ) → (Fin m → ℝ) →
      TASEP.Positive → Fin m × ℝ → Fin m × ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (h : FiniteWedge), (∀ y : h.sites, y.val ≤ 0) →
    ∀ (t : Ioi (0 : ℝ)) (x : Fin m → ℝ), StrictMono x → ∀ a : Fin m → ℝ,
      IsNqrFredholmLimit a (Kscaled m h t x) (nqrLimitKernel h t x)

private theorem nqrFredholmSeries_eq_detOneSub_conjugate {m : ℕ} (a : Fin m → ℝ)
    (d : Fin m × ℝ → ℝˣ) (K : Fin m × ℝ → Fin m × ℝ → ℝ)
    (hK : Fredholm.IsAdmissible (nqrFredholmMeasure a) (Fredholm.conjugate d K)) :
    Fredholm.detOneSub (⟨Fredholm.conjugate d K, hK⟩ :
      Fredholm.Kernel ℝ (nqrFredholmMeasure a)) = nqrFredholmSeries a K := by
  unfold Fredholm.detOneSub Fredholm.term nqrFredholmSeries
  simp only [Fredholm.minor_conjugate]

/-- M3 in the sense `IsNqrFredholmLimit` gives convergence of the Fredholm series of the rescaled
kernels to `mqrCdf`, for one-sided finite wedges. -/
theorem tendsto_nqrFredholmSeries_mqrCdf {m : ℕ} (h : FiniteWedge)
    (hh : ∀ y : h.sites, y.val ≤ 0) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (hx : StrictMono x)
    (a : Fin m → ℝ) (K : TASEP.Positive → Fin m × ℝ → Fin m × ℝ → ℝ)
    (hK : IsNqrFredholmLimit a K (nqrLimitKernel h t x)) :
    Tendsto (fun ε => nqrFredholmSeries a (K ε)) KPZFixedPoint.positiveAtZero
      (𝓝 (mqrCdf h t x hx a)) := by
  classical
  have : KPZFixedPoint.positiveAtZero.IsCountablyGenerated := by
    unfold KPZFixedPoint.positiveAtZero
    infer_instance
  obtain ⟨d, A, B, s, hA, hB, hAB, hev, hs, hlim⟩ := hK
  set μ := nqrFredholmMeasure a
  have h₀ : Fredholm.IsAdmissible μ (Fredholm.conjugate d (nqrLimitKernel h t x)) :=
    (Fredholm.isAdmissible_conjugate_iff d _).2 (isAdmissible_nqrLimitKernel h hh t x hx a)
  let K₀ : Fredholm.Kernel ℝ μ := ⟨Fredholm.conjugate d (nqrLimitKernel h t x), h₀⟩
  let Kf : TASEP.Positive → Fredholm.Kernel ℝ μ := fun ε =>
    if hε : Fredholm.IsAdmissible μ (Fredholm.conjugate d (K ε)) then
      ⟨Fredholm.conjugate d (K ε), hε⟩ else K₀
  have hadm : ∀ᶠ ε in KPZFixedPoint.positiveAtZero,
      Fredholm.IsAdmissible μ (Fredholm.conjugate d (K ε)) :=
    hev.mono fun ε hε => Fredholm.isAdmissible_of_bound hε.1 hA hB hAB hε.2
  have hKf : ∀ᶠ ε in KPZFixedPoint.positiveAtZero,
      (Kf ε).val = Fredholm.conjugate d (K ε) :=
    hadm.mono fun ε hε => by simp only [Kf, dite_eq_left hε]
  have hdet := Fredholm.tendsto_detOneSub_of_bound (K := Kf) (K₀ := K₀) hA hB hAB
    ((hev.and hKf).mono fun ε hε => by rw [hε.2]; exact hε.1.2) hs
    (fun p hp q hq => by
      have hc : Tendsto (fun ε => Fredholm.conjugate d (K ε) p q)
          KPZFixedPoint.positiveAtZero (𝓝 (K₀.val p q)) :=
        ((hlim p hp q hq).const_mul (d p : ℝ)).mul_const _
      exact hc.congr' (hKf.mono fun ε hε => by
        change _ = (Kf ε).val p q
        rw [hε]))
  have hlimit : Fredholm.detOneSub K₀ = mqrCdf h t x hx a := by
    rw [nqrFredholmSeries_eq_detOneSub_conjugate, ← nqrFpCdf, nqrFpCdf_eq_mqrCdf h hh t x hx]
  rw [hlimit] at hdet
  refine hdet.congr' (hadm.mono fun ε hε => ?_)
  simp only [Kf, dite_eq_left hε]
  exact nqrFredholmSeries_eq_detOneSub_conjugate a d (K ε) hε

end KPZIdentification.RBM.LimitKernel

end
