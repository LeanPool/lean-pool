/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.ConvergenceTarget
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Determinant
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible
import LeanPool.KPZDirectedLandscape.Fredholm.Limit.Dominated
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.OnDomain

/-!
# The M3 statement, repaired (PK5 audit)

`IsNqrFredholmLimit` (PK5) asks for the rank-one envelope `A(p) B(q)` at *all* pairs `p, q`. The
rescaled RBM kernels admit such a bound only on the domain `{u ≤ −a}` of `bar(χ)_{−a}` (the Volterra
term `∂^{−m}(x, y)` grows polynomially in `x − y`, and the conjugations that tame it blow up on
the other side). `IsNqrFredholmLimitOn` asks for the bound only on pairs in `{u ≤ −a}`;
`tendsto_nqrFredholmSeries_mqrCdf_of_on` is its consumer (cut-off kernels, then PK5's
`tendsto_nqrFredholmSeries_mqrCdf`).

`NqrRbmKernelConvergence` is M3 bound to the concrete RBM kernel of M2 (`rbmHitKernelAt`),
conjugated by `e^{z_j − z_i}` (NQR (2.3)) and rescaled by PK5's `nqrRescaledKernel`, for NQR's
approximate multiple narrow wedges `X₀^{(ε)}` (§3, before Prop. 3.2) and rows
`n_i = ⌈ε^{−3/2} t − 2ε^{−1} x_i⌉`. NQR's data are `+∞` on the rows before the first block
`l₁ = ⌈−2ε^{−1} a₁⌉`; those particles do not influence the others, so we relabel the rows by
`l₁ − 1` (our row `1` is NQR's row `l₁`). The kernel (2.2) should be unchanged by this relabelling
(the walk makes `l₁ − 1` free steps before it can hit, and `(S_{−t,−n})^* Q_exp^{l} =
(S_{−t,−n+l})^*`, NQR (2.4), as used for (3.7)); this is the reading of NQR's convention, not a
proved statement. Shifts of the rows by `O(1)` leave the limit unchanged; a shift by `l₁` does so
only when the rows and the data are shifted together (shifting the rows alone moves `x` by `a₁`).
NQR's data `X₀^{(ε)}(i) = 2ε^{−1} a_k − ε^{−1/2} b_k` on block `k`: the paper (p. 6) prints
`−2ε^{−1} a_k`, which violates (3.3) and the ordering of the particles; the sign
`+2ε^{−1} a_k` is the one forced by (3.3) (`−ε^{1/2}(X₀(−2ε^{−1} a_k) − 2ε^{−1} a_k) = b_k`) and
agrees with NQR's single-wedge case.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KPZIdentification.RBM.TasepLimit

open KPZDirectedLandscape KPZIdentification.RBM.LimitKernel

/-- M3's convergence mode with the envelope required only on the domain `{u ≤ −a}`. -/
@[expose] def IsNqrFredholmLimitOn {m : ℕ} (a : Fin m → ℝ)
    (K : TASEP.Positive → Fin m × ℝ → Fin m × ℝ → ℝ) (K₀ : Fin m × ℝ → Fin m × ℝ → ℝ) :
    Prop :=
  ∃ (d : Fin m × ℝ → ℝˣ) (A B : Fin m × ℝ → ℝ) (s : Set (Fin m × ℝ)),
    (∀ p, 0 ≤ A p) ∧ (∀ p, 0 ≤ B p) ∧
    Integrable (fun p => A p * B p) (nqrFredholmMeasure a) ∧
    (∀ᶠ ε in KPZFixedPoint.positiveAtZero,
      StronglyMeasurable (Function.uncurry (Fredholm.conjugate d (K ε))) ∧
      ∀ p, p.2 ≤ -a p.1 → ∀ q, q.2 ≤ -a q.1 → ‖Fredholm.conjugate d (K ε) p q‖ ≤ A p * B q) ∧
    (∀ᵐ p ∂nqrFredholmMeasure a, p ∈ s) ∧
    ∀ p ∈ s, ∀ q ∈ s, Tendsto (fun ε => K ε p q) KPZFixedPoint.positiveAtZero (𝓝 (K₀ p q))

/-- The domain `{(i, u) | u ≤ −a_i}` of `bar(χ)_{−a}`. -/
@[expose] def nqrDomain {m : ℕ} (a : Fin m → ℝ) : Set (Fin m × ℝ) := {p | p.2 ≤ -a p.1}

theorem measurableSet_nqrDomain {m : ℕ} (a : Fin m → ℝ) : MeasurableSet (nqrDomain a) :=
  measurableSet_le measurable_snd ((Measurable.of_discrete : Measurable a).comp measurable_fst).neg

theorem ae_mem_nqrDomain {m : ℕ} (a : Fin m → ℝ) :
    ∀ᵐ p ∂nqrFredholmMeasure a, p ∈ nqrDomain a :=
  ae_restrict_mem (measurableSet_nqrDomain a)

theorem nqrFredholmSeries_tlCutKernel {m : ℕ} (a : Fin m → ℝ) (K : Fin m × ℝ → Fin m × ℝ → ℝ) :
    nqrFredholmSeries a (tlCutKernel (nqrDomain a) K) = nqrFredholmSeries a K := by
  unfold nqrFredholmSeries
  simp only [integral_minor_tlCutKernel (ae_mem_nqrDomain a)]

theorem conjugate_tlCutKernel {X : Type*} (D : Set X) (d : X → ℝˣ) (K : X → X → ℝ) :
    Fredholm.conjugate d (tlCutKernel D K) = tlCutKernel D (Fredholm.conjugate d K) := by
  classical
  funext x y
  by_cases h : x ∈ D ∧ y ∈ D
  · rw [tlCutKernel_of_mem _ h.1 h.2]
    simp only [Fredholm.conjugate, tlCutKernel_of_mem K h.1 h.2]
  · simp only [Fredholm.conjugate, tlCutKernel, h, ite_false, mul_zero, zero_mul]

theorem nqrFredholmSeries_eq_detOneSub_of_ae {m : ℕ} (a : Fin m → ℝ)
    (Kk : Fredholm.Kernel ℝ (nqrFredholmMeasure a)) (K : Fin m × ℝ → Fin m × ℝ → ℝ)
    (hK : ∀ k, Fredholm.minor (k := k) Kk.val =ᵐ[Fredholm.tupleMeasure (nqrFredholmMeasure a) k]
      Fredholm.minor K) :
    Fredholm.detOneSub Kk = nqrFredholmSeries a K := by
  unfold Fredholm.detOneSub Fredholm.term nqrFredholmSeries
  exact tsum_congr fun k => by rw [integral_congr_ae (hK k)]

/-- Consumer of the repaired M3: the Fredholm series of the rescaled kernels converge to
`mqrCdf`, for one-sided finite wedges. -/
theorem tendsto_nqrFredholmSeries_mqrCdf_of_on {m : ℕ} (h : FiniteWedge)
    (hh : ∀ y : h.sites, y.val ≤ 0) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (hx : StrictMono x)
    (a : Fin m → ℝ) (K : TASEP.Positive → Fin m × ℝ → Fin m × ℝ → ℝ)
    (hK : IsNqrFredholmLimitOn a K (nqrLimitKernel h t x)) :
    Tendsto (fun ε => nqrFredholmSeries a (K ε)) KPZFixedPoint.positiveAtZero
      (𝓝 (mqrCdf h t x hx a)) := by
  classical
  have : KPZFixedPoint.positiveAtZero.IsCountablyGenerated := by
    unfold KPZFixedPoint.positiveAtZero
    infer_instance
  obtain ⟨d, A, B, s, hA, hB, hAB, hev, hs, hlim⟩ := hK
  set μ := nqrFredholmMeasure a
  set D := nqrDomain a
  have hDm : MeasurableSet D := measurableSet_nqrDomain a
  have hD : ∀ᵐ p ∂μ, p ∈ D := ae_mem_nqrDomain a
  have hA' : ∀ p, 0 ≤ D.indicator A p := fun p => indicator_nonneg (fun p _ => hA p) p
  have hB' : ∀ p, 0 ≤ D.indicator B p := fun p => indicator_nonneg (fun p _ => hB p) p
  have hAB' : Integrable (fun p => D.indicator A p * D.indicator B p) μ := by
    have : (fun p => D.indicator A p * D.indicator B p) = D.indicator (fun p => A p * B p) := by
      funext p
      by_cases hp : p ∈ D <;> simp [hp]
    rw [this]
    exact hAB.indicator hDm
  let Kc : TASEP.Positive → Fin m × ℝ → Fin m × ℝ → ℝ := fun ε =>
    tlCutKernel D (Fredholm.conjugate d (K ε))
  have hbd : ∀ᶠ ε in KPZFixedPoint.positiveAtZero,
      StronglyMeasurable (Function.uncurry (Kc ε)) ∧
        ∀ p q, ‖Kc ε p q‖ ≤ D.indicator A p * D.indicator B q := by
    refine hev.mono fun ε hε => ⟨stronglyMeasurable_tlCutKernel hDm hε.1, fun p q => ?_⟩
    by_cases hpq : p ∈ D ∧ q ∈ D
    · simp only [Kc, tlCutKernel_of_mem _ hpq.1 hpq.2, indicator_of_mem hpq.1,
        indicator_of_mem hpq.2]
      exact hε.2 p hpq.1 q hpq.2
    · simp only [Kc, tlCutKernel, hpq, ite_false, norm_zero]
      exact mul_nonneg (hA' p) (hB' q)
  have h₀ : Fredholm.IsAdmissible μ (Fredholm.conjugate d (nqrLimitKernel h t x)) :=
    (Fredholm.isAdmissible_conjugate_iff d _).2 (isAdmissible_nqrLimitKernel h hh t x hx a)
  let K₀ : Fredholm.Kernel ℝ μ := ⟨Fredholm.conjugate d (nqrLimitKernel h t x), h₀⟩
  let Kf : TASEP.Positive → Fredholm.Kernel ℝ μ := fun ε =>
    if hε : Fredholm.IsAdmissible μ (Kc ε) then ⟨Kc ε, hε⟩ else K₀
  have hadm : ∀ᶠ ε in KPZFixedPoint.positiveAtZero, Fredholm.IsAdmissible μ (Kc ε) :=
    hbd.mono fun ε hε => Fredholm.isAdmissible_of_bound hε.1 hA' hB' hAB' hε.2
  have hKf : ∀ᶠ ε in KPZFixedPoint.positiveAtZero, (Kf ε).val = Kc ε :=
    hadm.mono fun ε hε => by simp only [Kf, dite_eq_left hε]
  have hdet := Fredholm.tendsto_detOneSub_of_bound (K := Kf) (K₀ := K₀) (s := s ∩ D) hA' hB'
    hAB' ((hbd.and hKf).mono fun ε hε => by rw [hε.2]; exact hε.1.2)
    (by filter_upwards [hs, hD] with p hp hpD using ⟨hp, hpD⟩)
    (fun p hp q hq => by
      have hc : Tendsto (fun ε => Kc ε p q) KPZFixedPoint.positiveAtZero (𝓝 (K₀.val p q)) := by
        simp only [Kc, tlCutKernel_of_mem _ hp.2 hq.2, Fredholm.conjugate]
        exact ((hlim p hp.1 q hq.1).const_mul (d p : ℝ)).mul_const _
      exact hc.congr' (hKf.mono fun ε hε => by
        change _ = (Kf ε).val p q
        rw [hε]))
  have hlimit : Fredholm.detOneSub K₀ = mqrCdf h t x hx a := by
    rw [nqrFredholmSeries_eq_detOneSub_of_ae a K₀ (nqrLimitKernel h t x) fun k =>
        Filter.Eventually.of_forall (Fredholm.minor_conjugate d _), ← nqrFpCdf,
      nqrFpCdf_eq_mqrCdf h hh t x hx]
  rw [hlimit] at hdet
  refine hdet.congr' (hadm.mono fun ε hε => ?_)
  refine nqrFredholmSeries_eq_detOneSub_of_ae a (Kf ε) (K ε) fun k => ?_
  simp only [Kf, dite_eq_left hε]
  filter_upwards [minor_tlCutKernel_ae hD (Fredholm.conjugate d (K ε)) k] with z hz
  rw [hz, Fredholm.minor_conjugate]

/-! ### NQR's approximate multiple narrow wedges and the rescaled RBM kernel -/

/-- The total height of a finite wedge (`0` off the sites; only used on the sites). -/
noncomputable def nqrWedgeHeight (h : FiniteWedge) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ h.sites then h.height ⟨s, hs⟩ else 0

/-- NQR's block start row `⌈−2ε^{−1} s⌉` of the site `s ≤ 0`. -/
noncomputable def nqrWedgeRow (ε : TASEP.Positive) (s : ℝ) : ℕ :=
  (⌈-2 * ε.val⁻¹ * s⌉).toNat

/-- The first occupied NQR row `l₁ = ⌈−2ε^{−1} a₁⌉`, `a₁` the rightmost site. -/
noncomputable def nqrWedgeFirstRow (h : FiniteWedge) (ε : TASEP.Positive) : ℕ :=
  nqrWedgeRow ε (nqrRightmostSite h)

/-- The site whose block contains the NQR row `i`: the leftmost site whose block starts at or
before `i` (an empty block loses to the next one). -/
noncomputable def nqrWedgeActiveSite (h : FiniteWedge) (ε : TASEP.Positive) (i : ℕ) : ℝ :=
  sInf {s : ℝ | s ∈ h.sites ∧ nqrWedgeRow ε s ≤ i}

/-- NQR's data `X₀^{(ε)}(i) = 2ε^{−1} a_k − ε^{−1/2} b_k` on block `k`, relabelled so that our row
`r ≥ 1` is NQR's row `r − 1 + l₁`. -/
noncomputable def nqrWedgeData (h : FiniteWedge) (ε : TASEP.Positive) (r : ℕ) : ℝ :=
  let s := nqrWedgeActiveSite h ε (r - 1 + nqrWedgeFirstRow h ε)
  2 * ε.val⁻¹ * s - ε.val ^ (-(1 / 2) : ℝ) * nqrWedgeHeight h s

/-- The rows `n_i = ⌈ε^{−3/2} t − 2ε^{−1} x_i⌉` of NQR §3, relabelled as in `nqrWedgeData`. -/
noncomputable def nqrWedgeRows {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (i : Fin m) : ℕ :=
  (⌈ε.val ^ (-(3 / 2) : ℝ) * t.val - 2 * ε.val⁻¹ * x i⌉).toNat + 1 - nqrWedgeFirstRow h ε

/-- NQR (2.3): `tilde(K)^RBM(n_i, z_i; n_j, z_j) = e^{z_j − z_i} K^RBM(n_i, z_i; n_j, z_j)` for the
data
`X₀^{(ε)}` at time `ε^{−3/2} t`, on `ℕ × ℝ`. -/
noncomputable def nqrWedgeRbmKernel (h : FiniteWedge) (t : Ioi (0 : ℝ)) (ε : TASEP.Positive)
    (p q : ℕ × ℝ) : ℝ :=
  Real.exp (q.2 - p.2) * rbmHitKernelAt (nqrWedgeData h ε) (ε.val ^ (-(3 / 2) : ℝ) * t.val) p q

/-- The 1:2:3-rescaled RBM kernel of NQR §3 for approximate multiple narrow wedges. -/
noncomputable def nqrRbmScaledKernel {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ))
    (x : Fin m → ℝ) : TASEP.Positive → Fin m × ℝ → Fin m × ℝ → ℝ :=
  nqrRescaledKernel (nqrWedgeRbmKernel h t) (nqrWedgeRows h t x) t x

/-- **M3** (NQR Prop. 3.2 at kernel level), bound to the RBM kernel of M2: for every one-sided
finite wedge, time, increasing observation points and thresholds, the rescaled RBM kernels for
NQR's approximate multiple narrow wedges converge to `K^FP_t` in the sense
`IsNqrFredholmLimitOn`. -/
@[expose] def NqrRbmKernelConvergence : Prop :=
  ∀ (m : ℕ) (h : FiniteWedge), (∀ y : h.sites, y.val ≤ 0) →
    ∀ (t : Ioi (0 : ℝ)) (x : Fin m → ℝ), StrictMono x → ∀ a : Fin m → ℝ,
      IsNqrFredholmLimitOn a (nqrRbmScaledKernel h t x) (nqrLimitKernel h t x)

/-- Under M3, the Fredholm series of the rescaled RBM kernels converge to `mqrCdf`. -/
theorem tendsto_nqrRbmScaledKernel_mqrCdf (hM3 : NqrRbmKernelConvergence) {m : ℕ}
    (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (hx : StrictMono x) (a : Fin m → ℝ) :
    Tendsto (fun ε => nqrFredholmSeries a (nqrRbmScaledKernel h t x ε))
      KPZFixedPoint.positiveAtZero (𝓝 (mqrCdf h t x hx a)) :=
  tendsto_nqrFredholmSeries_mqrCdf_of_on h hh t x hx a _ (hM3 m h hh t x hx a)

end KPZIdentification.RBM.TasepLimit

end
