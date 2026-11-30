/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.PositiveTimeChangeOrbit
public import LeanPool.Hilbert16.Proof.Analysis.PositiveTimeChangeSmooth
public import LeanPool.Hilbert16.Proof.Analysis.PositiveTimeChangeHits
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive changes of time on complete or half-complete trajectories

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–249,
especially `dt0 = h_T dt`; `coord/PROOF_ROUTE.md`, Section 2, item 3.
DAG node: `G06A_PositiveTimeChange`.

The clock is an actual signed integral, with no free normalization constant.
Total functions are used only to represent maps on `J`. At the finite endpoint
of a half-line, smoothness means existence of a local smooth extension, not
smoothness of an arbitrary totalization. The finite-dimensional parameter space
may be zero-dimensional, so a constant family gives the single-orbit statement.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A positive bounded change of speed preserves actual oriented trajectories,
infinite half-times, limits, and selected local section-hit germs.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–249;
`coord/PROOF_ROUTE.md`, Section 2, item 3. The nine steps below are the proof of
DAG node `G06A_PositiveTimeChange`.

The fields are smooth on `W × U`. Each supplied `eta q` is an actual integral
curve in `C`; only its time-zero point is assumed smooth in `q`. Smooth ODE
uniqueness then supplies local joint smoothness, including across time zero.
This includes the source's already-smooth families without imposing global
existence on the opposite half-line or global parameter derivative bounds.

The first block describes the restricted clocks and the actual reparametrized
curve `x`. The second block gives local smooth extensions of the clocks and `x`
at every finite parameter/time pair. The third block transports an already
selected smooth hit in an old window `(a,b)` to a possibly different window
`(c,d)`. Its hypotheses assert existence and local uniqueness of the old hit;
there is no existence claim for an arbitrary section. In particular it applies
to a transverse section with its previously established smooth continued hit.
The last block gives the converse for every actual `h V`-orbit, not only the
orbits constructed in the first block. Parameter-dependent converse regularity
is also obtained by applying this same theorem with fields `h V` and factor
`1/h`, bounds `1/M,1/m`, and the smooth initial points of that family.

Proof:

1. Set `w(s)=1/h(q,eta(q,s))`. Its bounds are `1/M <= w <= 1/m` on `J`.
Apply `G06A_BoundedScalarClock` to this continuous density. It gives the actual
anchored primitive, a strictly increasing bijection of `J`, and the inverse
`psi`, with `psi' = h(q,eta(q,psi))`. It also gives both increment bounds.
At zero of a half-line these are initially derivatives within `J`. The scalar
child's constant extension outside `J` is only a tool for obtaining its inverse;
it is not asserted to be a smooth extension of the original trajectory.

2. The scalar-vector chain rule, including its within-set version, yields
`(eta o psi)' = psi' • V(eta o psi) = h(eta o psi) • V(eta o psi)`.
The inverse maps into `J`, so every derivative and field value is in its stated
domain. Time zero stays fixed. This is `ds/dt=h`, equivalently `dt=ds/h`.

3. For any actual `h V`-orbit `xi`, apply the scalar child to `h(q,xi(t))`.
Its primitive `S` has inverse `kappa`, and the chain rule makes `xi o kappa`
an actual `V`-orbit. For a curve constructed in step 2, `S' = psi'`.
`M_G11A_ConstOnOpenOfDerivZero` makes their difference constant on the interior
of `J`; continuity at zero and their zero values make it zero, also on either
closed half-line. This proves the exact round-trip identity. The same argument
for `xi o kappa` identifies its reciprocal primitive with `kappa`.

4. The clock bounds at zero give `s/M <= theta(s) <= s/m` for positive `s`,
and the reversed signed inequalities for negative `s`. The inverse satisfies
`m*abs(t) <= abs(psi(t)) <= M*abs(t)`. Hence both maps preserve every available
infinite end. Composition in both directions proves the stated equivalence of
limits for every observable `B`. Taking `B=id` gives equilibrium limits; taking
`B(z)=norm(z-p)⁻¹ • (z-p)` gives normalized displacement limits. No ray is
asserted to exist for a constant orbit.

5. The inverse identities give equal images. They biject section-hit times,
preserving their strict order. They also biject every closed time subinterval
with its transformed interval, so residence, avoidance and ordered crossing
properties on a subarc are preserved. No equality of numerical durations is
asserted.

6. On any finite reference interval containing zero, apply
`G09D_SmoothODEDependence` to the smooth augmented field
`(z,A)'=(V(q,z),1/h(q,z))`, with smooth initial data `(eta(q,0),0)`.
The actual reference pair `(eta,theta)` has a compact graph in the open domain.
The solution map extends past both finite endpoints. Uniqueness identifies it
with the supplied curves and their actual integral clocks on `J`. This gives
local jointly smooth extensions of `eta` and `theta`. The analogous augmented
field `(h(q,z) • V(q,z),h(q,z))` handles the converse. Only finite reference
intervals are used, and extension outside `J` need not stay in `C`.

7. Apply the existing smooth implicit-function leaves to
`F((q,t),s)=theta(q,s)-t`. The scalar partial derivative in `s` is positive,
hence an invertible continuous linear map. The base value, root equation and
local uniqueness identify the smooth local root with the restricted `psi`.
At zero shrink until the extended clock has positive derivative on both sides;
since it fixes zero, the local inverse has the sign of its input and therefore
stays in `J`. The local inverse derivative leaf gives the same derivative as
step 1. Compose the smooth local extensions of `eta` and `psi` to obtain the
extension of `x`. This proves the three local extension clauses.

8. For an already selected smooth old hit `r(q)`, set
`t_*(q)=theta(q,r(q))`. The preceding local extensions make this smooth, and
the hit points agree exactly. Choose a sufficiently small new time window
whose inverse image lies in `(a,b)` near the reference parameter. Continuity
keeps the selected hit in this new window after shrinking parameters.
Every other hit there would pull back to an old hit in `(a,b)`, so uniqueness
identifies it with the selected one. Thus the hit-point functions agree as
germs. This argument also covers a half-line endpoint by intersecting both
windows with `J`. Positive speed preserves transversality since
`d rho(h V)=h*d rho(V)`; the window argument already uses the given unique hit.

9. For the source application fix finite `T>=0`, set `h=1+TZ` and
`V_q=h⁻¹ X_(T,q)`. The parent supplies the common compact corridors and saddle
tails and the bounds `1<=h<=M`. At `q=0`, `V_0=X0`, so the clock direction is
exactly the manuscript's `dt0=h_T dt`; its divided forcing has denominator
`1+TZ`. Constants and neighborhoods need not be uniform as `T` tends to infinity.
-/
theorem positiveTimeChange
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Set Q) (U C : Set E) (J : Set ℝ)
    (hW : IsOpen W) (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hJ : J = univ ∨ J = Ici 0 ∨ J = Iic 0)
    (V : Q → E → E) (h : Q → E → ℝ)
    (hV : ContDiffOn ℝ ∞ (fun qz : Q × E ↦ V qz.1 qz.2) (W ×ˢ U))
    (hh : ContDiffOn ℝ ∞ (fun qz : Q × E ↦ h qz.1 qz.2) (W ×ˢ U))
    (hpos : ∀ q ∈ W, ∀ z ∈ U, 0 < h q z)
    (m M : ℝ) (hm : 0 < m)
    (hbounds : ∀ q ∈ W, ∀ z ∈ C, m ≤ h q z ∧ h q z ≤ M)
    (eta : Q → ℝ → E)
    (heta : ∀ q ∈ W, IsIntegralCurveOn (eta q) (fun _ ↦ V q) J)
    (hetaC : ∀ q ∈ W, MapsTo (eta q) J C)
    (heta0 : ContDiffOn ℝ ∞ (fun q ↦ eta q 0) W) :
    let theta : Q → ℝ → ℝ := fun q s ↦ ∫ u in (0 : ℝ)..s, (h q (eta q u))⁻¹
    ∃ psi : Q → ℝ → ℝ,
      let x : Q → ℝ → E := fun q t ↦ eta q (psi q t)
      (∀ q ∈ W,
        theta q 0 = 0 ∧ psi q 0 = 0 ∧
        StrictMonoOn (theta q) J ∧ BijOn (theta q) J J ∧
        StrictMonoOn (psi q) J ∧ BijOn (psi q) J J ∧
        (∀ s ∈ J, psi q (theta q s) = s) ∧
        (∀ t ∈ J, theta q (psi q t) = t) ∧
        (∀ s ∈ J, HasDerivWithinAt (theta q) (h q (eta q s))⁻¹ J s) ∧
        (∀ t ∈ J, HasDerivWithinAt (psi q) (h q (x q t)) J t) ∧
        (∀ s₁ ∈ J, ∀ s₂ ∈ J,
          |s₂ - s₁| / M ≤ |theta q s₂ - theta q s₁| ∧
          |theta q s₂ - theta q s₁| ≤ |s₂ - s₁| / m) ∧
        (∀ t₁ ∈ J, ∀ t₂ ∈ J,
          m * |t₂ - t₁| ≤ |psi q t₂ - psi q t₁| ∧
          |psi q t₂ - psi q t₁| ≤ M * |t₂ - t₁|) ∧
        IsIntegralCurveOn (x q) (fun _ z ↦ h q z • V q z) J ∧
        MapsTo (x q) J C ∧ x q 0 = eta q 0 ∧ x q '' J = eta q '' J ∧
        (∀ s ∈ J, x q (theta q s) = eta q s) ∧
        (∀ t ∈ J, (∫ u in (0 : ℝ)..t, h q (x q u)) = psi q t) ∧
        (∀ S : Set E, BijOn (theta q)
          {s | s ∈ J ∧ eta q s ∈ S} {t | t ∈ J ∧ x q t ∈ S}) ∧
        (∀ s₁ ∈ J, ∀ s₂ ∈ J,
          BijOn (theta q) (Icc s₁ s₂) (Icc (theta q s₁) (theta q s₂))) ∧
        (∀ L : Filter ℝ,
          ((L = atTop ∧ Ici 0 ⊆ J) ∨ (L = atBot ∧ Iic 0 ⊆ J)) →
          Tendsto (theta q) L L ∧ Tendsto (psi q) L L ∧
          ∀ (B : E → E) (z : E),
            (Tendsto (fun t ↦ B (x q t)) L (𝓝 z) ↔
              Tendsto (fun s ↦ B (eta q s)) L (𝓝 z)))) ∧
      (∀ q ∈ W, ∀ t ∈ J,
        ∃ (O : Set (Q × ℝ)) (f g : Q × ℝ → ℝ) (y : Q × ℝ → E),
          IsOpen O ∧ (q, t) ∈ O ∧ O ⊆ W ×ˢ univ ∧
          ContDiffOn ℝ ∞ f O ∧ ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ y O ∧
          EqOn f (fun qt ↦ theta qt.1 qt.2) (O ∩ (W ×ˢ J)) ∧
          EqOn g (fun qt ↦ psi qt.1 qt.2) (O ∩ (W ×ˢ J)) ∧
          EqOn y (fun qt ↦ x qt.1 qt.2) (O ∩ (W ×ˢ J))) ∧
      (∀ (q₀ : Q), q₀ ∈ W → ∀ (S : Set E) (r : Q → ℝ) (a b : ℝ),
        ContDiffAt ℝ ∞ r q₀ → r q₀ ∈ Ioo a b → r q₀ ∈ J →
        (∀ᶠ q in 𝓝 q₀,
          q ∈ W ∧ r q ∈ Ioo a b ∧ r q ∈ J ∧ eta q (r q) ∈ S ∧
          ∀ s ∈ Ioo a b ∩ J, eta q s ∈ S → s = r q) →
        ContDiffAt ℝ ∞ (fun q ↦ theta q (r q)) q₀ ∧
        ∃ c d : ℝ, theta q₀ (r q₀) ∈ Ioo c d ∧
          ∀ᶠ q in 𝓝 q₀,
            theta q (r q) ∈ Ioo c d ∩ J ∧
            MapsTo (psi q) (Ioo c d ∩ J) (Ioo a b ∩ J) ∧
            x q (theta q (r q)) = eta q (r q) ∧
            ∀ t ∈ Ioo c d ∩ J, (x q t ∈ S ↔ t = theta q (r q))) ∧
      (∀ q ∈ W, ∀ xi : ℝ → E,
        IsIntegralCurveOn xi (fun _ z ↦ h q z • V q z) J → MapsTo xi J C →
        let S : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, h q (xi u)
        ∃ kappa : ℝ → ℝ,
          S 0 = 0 ∧ kappa 0 = 0 ∧ StrictMonoOn S J ∧ BijOn S J J ∧
          StrictMonoOn kappa J ∧ BijOn kappa J J ∧
          (∀ s ∈ J, S (kappa s) = s) ∧ (∀ t ∈ J, kappa (S t) = t) ∧
          (∀ t ∈ J, HasDerivWithinAt S (h q (xi t)) J t) ∧
          (∀ s ∈ J, HasDerivWithinAt kappa (h q (xi (kappa s)))⁻¹ J s) ∧
          IsIntegralCurveOn (xi ∘ kappa) (fun _ ↦ V q) J ∧
          MapsTo (xi ∘ kappa) J C ∧ (xi ∘ kappa) '' J = xi '' J ∧
          (∀ s ∈ J, (∫ u in (0 : ℝ)..s, (h q (xi (kappa u)))⁻¹) = kappa s)) := by
  classical
  have hcont (q) (hq : q ∈ W) : ContinuousOn (h q) C :=
    hh.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz ↦ ⟨hq, hCU hz⟩)
  have hex : ∀ q : Q, ∃ psi : ℝ → ℝ,
      q ∈ W → PositiveOrbitClock C J (V q) (h q) m M (eta q) psi := by
    intro q
    by_cases hq : q ∈ W
    · obtain ⟨psi, hp⟩ := positiveTimeChangeOrbit C J hJ (V q) (h q) (hcont q hq)
        m M hm (hbounds q hq) (eta q) (heta q hq) (hetaC q hq)
      exact ⟨psi, fun _ ↦ hp⟩
    · exact ⟨id, fun hq' ↦ (hq hq').elim⟩
  choose psi hclock using hex
  have hsmooth := positiveTimeChangeSmooth W U C J hW hU hC hCU hJ V h hV hh hpos
    m M hm hbounds eta heta hetaC heta0 psi hclock
  refine ⟨psi, ?_, hsmooth, ?_, ?_⟩
  · intro q hq
    let R := hclock q hq
    exact ⟨R.primitive_zero, R.inverse_zero, R.primitive_strictMono, R.primitive_bij,
      R.inverse_strictMono, R.inverse_bij, R.left_inv, R.right_inv, R.primitive_deriv,
      (fun t ht ↦ (R.inverse_deriv t ht).hasDerivWithinAt), R.primitive_bounds,
      R.inverse_bounds, R.orbit, R.maps, R.initial, R.image, R.anchor, R.roundtrip,
      R.hits, R.intervals, R.ends⟩
  · intro q₀ hq₀ S r a b hr hrab hrJ hselected
    apply positiveTimeChangeHits W J eta
      (fun q s ↦ ∫ u in (0 : ℝ)..s, (h q (eta q u))⁻¹) psi
      (fun q hq ↦ ⟨(hclock q hq).primitive_bij.mapsTo, (hclock q hq).inverse_bij.mapsTo⟩)
      (fun q hq ↦ (hclock q hq).left_inv) (fun q hq ↦ (hclock q hq).right_inv)
      ?_ q₀ hq₀ S r a b hr hrab hrJ hselected
    intro q hq t ht
    obtain ⟨O, f, g, y, hO, hbase, _, hf, hg, _, hef, heg, _⟩ := hsmooth q hq t ht
    exact ⟨O, f, g, hO, hbase, hf, hg, hef, heg⟩
  · intro q hq xi hxi hxiC
    have hzero : (0 : ℝ) ∈ J := by rcases hJ with rfl | rfl | rfl <;> simp
    have hp (z) (hz : z ∈ C) : 0 < h q z := lt_of_lt_of_le hm (hbounds q hq z hz).1
    have hM : 0 < M := lt_of_lt_of_le (hp (xi 0) (hxiC hzero))
      (hbounds q hq (xi 0) (hxiC hzero)).2
    obtain ⟨kappa, R⟩ := positiveTimeChangeOrbit C J hJ
      (fun z ↦ h q z • V q z) (fun z ↦ (h q z)⁻¹)
      ((hcont q hq).inv₀ (fun z hz ↦ (hp z hz).ne'))
      M⁻¹ m⁻¹ (inv_pos.mpr hM)
      (fun z hz ↦ ⟨(inv_le_inv₀ hM (hp z hz)).mpr (hbounds q hq z hz).2,
        (inv_le_inv₀ (hp z hz) hm).mpr (hbounds q hq z hz).1⟩) xi hxi hxiC
    refine ⟨kappa, ?_, R.inverse_zero, ?_, ?_, R.inverse_strictMono, R.inverse_bij,
      ?_, ?_, ?_, (fun s hs ↦ (R.inverse_deriv s hs).hasDerivWithinAt),
      ?_, R.maps, R.image, R.roundtrip⟩
    · simpa only [inv_inv] using R.primitive_zero
    · simpa only [inv_inv] using R.primitive_strictMono
    · simpa only [inv_inv] using R.primitive_bij
    · simpa only [inv_inv] using R.right_inv
    · simpa only [inv_inv] using R.left_inv
    · simpa only [inv_inv] using R.primitive_deriv
    · intro s hs
      have hd := R.orbit s hs
      have hn : h q ((xi ∘ kappa) s) ≠ 0 := (hp _ (R.maps hs)).ne'
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hd

end Hilbert16
