/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Vertical.Ai
public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HeatKernel
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates

/-!
# The KPZ fixed point kernel of Nica–Quastel–Remenik

Nica–Quastel–Remenik, arXiv:2002.02922v3, §3, the displays before (3.1), (3.1) and (3.2), for
finite wedges `h₀`. A finite wedge is `h₀(y) = h.height y` at the sites and `−∞` elsewhere; it is
one-sided (`h₀(y) = −∞` for `y > 0`) when every site is `≤ 0`.

Conventions (all forced by the source, see the notes):
* `S_{−t,x}(u) = t^{−1/3} e^{2x³/(3t²) + ux/t} Ai(t^{−1/3}u + t^{−4/3}x²)`. The source prints `zx/t`
  in the exponent; `z` is not a variable of the display, and `ux/t` is the only reading that makes
  `S_{−t,x}` the kernel of `e^{x∂² − t∂³/3}` (as the source states).
* The convolution operator `S_{−t,x}` has kernel `S_{−t,x}(v,u) = S_{−t,x}(v − u)` (this is the
  Fourier kernel of `e^{x∂² − t∂³/3}`, and matches (3.8) and the decay used in (3.10)).
* `B` is a Brownian motion with diffusion coefficient `2` started at `v`, realised as `v + f(y)`,
  `y ≥ 0`, under the two-sided Brownian law `brownianLaw 2 0`; `τ` is its hitting time of
  `epi(−h₀⁻)`, `h₀⁻(y) = h₀(−y)`.
* The first term of (3.1) is printed `−e^{(x_j−x_i)∂²} 1_{x_i>x_j}`, a backward heat kernel. The
  proof of Prop. 3.2 derives it as the limit `−e^{(x_i−x_j)∂²}(u_i,u_j)` for `x_i > x_j`; that
  forward heat kernel is used here.
* `bar(χ)_{−a}` is multiplication by `1_{u ≤ −a_i}` on `L²({x_1,…,x_m} × ℝ)`; the determinant is the
  Fredholm series on that domain.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

/-- NQR's `S_{−t,x}(u) = t^{−1/3} e^{2x³/(3t²) + ux/t} Ai(t^{−1/3}u + t^{−4/3}x²)`
(arXiv:2002.02922v3, §3, display before (3.1)). -/
noncomputable def nqrAiryProfile (t : Ioi (0 : ℝ)) (x u : ℝ) : ℝ :=
  t.val ^ (-(1 / 3) : ℝ) * Real.exp (2 * x ^ 3 / (3 * t.val ^ 2) + u * x / t.val) *
    Airy.airyAi (t.val ^ (-(1 / 3) : ℝ) * u + t.val ^ (-(4 / 3) : ℝ) * x ^ 2)

/-- The integral kernel `S_{−t,x}(v,u) = S_{−t,x}(v − u)` of `e^{x∂² − t∂³/3}`. -/
noncomputable def nqrAiryOp (t : Ioi (0 : ℝ)) (x v u : ℝ) : ℝ :=
  nqrAiryProfile t x (v - u)

/-- The times `y ≥ 0` at which the path `B = v + f` lies in `epi(−h₀⁻)`, `h₀⁻(y) = h₀(−y)`:
`y = −s` for a site `s` and `B(y) ≥ −h₀(s)`. -/
def nqrEpiHitSet (h : FiniteWedge) (v : ℝ) (f : C(ℝ, ℝ)) : Set ℝ :=
  {y | 0 ≤ y ∧ ∃ s : h.sites, (s : ℝ) = -y ∧ -h.height s ≤ v + f y}

open Classical in
/-- `S_{−t,x−τ}(B(τ),u) 1_{τ<∞}` with `τ` the hitting time of `epi(−h₀⁻)` by `B = v + f`. -/
noncomputable def nqrEpiHitIntegrand (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x v u : ℝ)
    (f : C(ℝ, ℝ)) : ℝ :=
  if (nqrEpiHitSet h v f).Nonempty then
    nqrAiryOp t (x - sInf (nqrEpiHitSet h v f)) (v + f (sInf (nqrEpiHitSet h v f))) u
  else 0

open Classical in
/-- `S^{epi(−h₀⁻)}_{−t,x}(v,u) = E_{B(0)=v}[S_{−t,x−τ}(B(τ),u) 1_{τ<∞}]`, `B` a Brownian motion
with diffusion coefficient `2` (arXiv:2002.02922v3, §3, display before (3.1)). -/
noncomputable def nqrEpiHitKernel (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x v u : ℝ) : ℝ :=
  ∫ f, nqrEpiHitIntegrand h t x v u f ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

open Classical in
/-- NQR's KPZ fixed point kernel (3.1),
`K^FP_t(x_i,·;x_j,·) = −e^{(x_i−x_j)∂²} 1_{x_i>x_j} + (S_{−t,x_i})^* S^{epi(−h₀⁻)}_{−t,−x_j}`,
on `{x_1,…,x_m} × ℝ` (heat exponent as derived in the proof of Prop. 3.2, see the module note). -/
noncomputable def nqrLimitKernel {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (p q : Fin m × ℝ) : ℝ :=
  (∫ z, nqrAiryOp t (x p.1) z p.2 * nqrEpiHitKernel h t (-x q.1) z q.2) -
    if hpq : x q.1 < x p.1 then heatKernel ⟨x p.1 - x q.1, sub_pos.mpr hpq⟩ p.2 q.2 else 0

open Classical in
/-- Counting measure times Lebesgue measure on `{(i,u) | u ≤ −a_i}`: the range of `bar(χ)_{−a}`. -/
noncomputable def nqrFredholmMeasure {m : ℕ} (a : Fin m → ℝ) : Measure (Fin m × ℝ) :=
  (Measure.count.prod volume).restrict {p | p.2 ≤ -a p.1}

open Classical in
/-- The Fredholm series of `det(I − bar(χ)_{−a} K bar(χ)_{−a})` on `L²({x_1,…,x_m} × ℝ)`. -/
noncomputable def nqrFredholmSeries {m : ℕ} (a : Fin m → ℝ)
    (K : Fin m × ℝ → Fin m × ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ z, Fredholm.minor K z ∂Fredholm.tupleMeasure (nqrFredholmMeasure a) k

open Classical in
/-- NQR (3.2) for a one-sided finite wedge: `det(I − bar(χ)_{−a} K^FP_t bar(χ)_{−a})`. -/
noncomputable def nqrFpCdf {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ))
    (x a : Fin m → ℝ) : ℝ :=
  nqrFredholmSeries a (nqrLimitKernel h t x)

open Classical in
/-- The rightmost site of a finite wedge. -/
noncomputable def nqrRightmostSite (h : FiniteWedge) : ℝ :=
  h.sites.max' h.nonempty

open Classical in
/-- NQR (3.2) for a finite wedge supported in `(−∞, c]`, `c` its rightmost site, recovered from
the one-sided formula by spatial invariance: the wedge and the observation points are shifted
by `−c` (arXiv:2002.02922v3, §3, sentence after (3.2)). -/
noncomputable def nqrFpCdfShifted {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ))
    (x a : Fin m → ℝ) : ℝ :=
  nqrFpCdf (KPZFixedPoint.rescaleWedge ⟨1, zero_lt_one⟩ (nqrRightmostSite h) 0 h) t
    (fun i => x i - nqrRightmostSite h) a

end KPZIdentification.RBM.LimitKernel

end
