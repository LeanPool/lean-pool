/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith

/-!
# Bounded positive scalar clocks on a line or closed half-line

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 236–249,
especially the time substitution `dt₀ = h_T dt` in the Melnikov lemma;
`coord/PROOF_ROUTE.md`, §2 item 3. DAG node: `G06A_BoundedScalarClock`.

This is the scalar-calculus expansion of the source's omitted completeness argument.
The primitive of the given density is retained as an oriented interval integral. Only the
density is extended, by an explicit retraction onto the chosen time domain, to construct
a global C¹ inverse. The original density has no hypotheses outside that domain.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A continuous density between two positive bounds gives a complete increasing clock
on the real line or either closed half-line, with a global C¹ inverse after extension.

Source: manuscript §2.3, lines 236–249, and `coord/PROOF_ROUTE.md`, §2 item 3;
DAG node `G06A_BoundedScalarClock`. This expands the scalar completeness step behind
the time substitution in the proof of the Melnikov lemma.

Proof, following the twelve steps of the DAG:

1. In the three cases for J, r is respectively the identity, max with zero, or min with
   zero. It is continuous, maps every real number into J, and fixes J pointwise.
   Therefore wbar = w ∘ r is globally continuous, equals w on J, and satisfies
   ell ≤ wbar ≤ L everywhere. Since 0 belongs to J, L ≥ w(0) ≥ ell > 0.

2. Restrict continuity of wbar to each closed interval between 0 and s. The continuous
   interval-integrability theorem, with symmetry when s < 0, makes wbar integrable
   from 0 to s. Continuity on the open set univ also gives strong measurability at
   every neighborhood filter. Continuity at the endpoint supplies the remaining
   hypothesis of the fundamental theorem of calculus.

3. Apply `intervalIntegral.integral_hasDerivAt_right` to get the actual derivative
   Theta'(s) = wbar(s). Thus Theta is differentiable and continuous. Its derivative
   is continuous, so `contDiff_one_iff_deriv` gives C¹ regularity. The integral with
   equal endpoints gives Theta(0) = 0.

4. For s in J, the whole unordered interval between 0 and s lies in J. Integral
   congruence gives Theta(s) = theta(s), including negative s with the correct sign.
   Transfer continuity and the derivative within J through this equality, using
   wbar(s) = w(s). At interior points J is a neighborhood, so the within derivative
   becomes an ordinary derivative. The integral from 0 to 0 gives theta(0) = 0.

5. For x ≤ y, the derivative lower-growth theorem applied to Theta gives
   ell * (y - x) ≤ Theta(y) - Theta(x). Apply it to -Theta with lower bound -L to get
   the opposite bound Theta(y) - Theta(x) ≤ L * (y - x). Positivity of ell gives
   strict increase. Exchange x and y as necessary to obtain the absolute increment
   bounds. Restriction and step 4 give the corresponding statements for theta on J.

6. For any target t, set R = (|t| + 1) / ell > 0. The lower bound at zero gives
   Theta(-R) ≤ -(|t| + 1) < t < |t| + 1 ≤ Theta(R). The intermediate value theorem
   on [-R,R] supplies a preimage of t. Strict increase gives injectivity, so Theta
   is bijective on the whole line.

7. Form `StrictMono.orderIsoOfSurjective` from Theta, and let psi be its inverse.
   The order-isomorphism laws give both global inverse identities, strict increase
   and bijectivity of psi. `OrderIso.continuous` gives continuity before inverse
   differentiation. The inverse identity at zero gives psi(0) = 0. Any other right
   inverse chi satisfies Theta(chi(t)) = Theta(psi(t)); injectivity gives chi = psi.

8. At any t, Theta has positive derivative wbar(psi(t)), psi is continuous, and the
   right inverse identity holds on a neighborhood. `HasDerivAt.of_local_left_inverse`
   gives psi'(t) = (wbar(psi(t)))⁻¹. This reciprocal is continuous, since wbar ∘ psi
   is continuous and nowhere zero. The C¹ derivative criterion now applies to psi.

9. A strictly increasing map fixing zero preserves each sign in both directions.
   Thus Theta and psi map each allowed J into itself. Their inverse laws make both
   restrictions bijections of J. Equality on J transfers this to theta. For t in J,
   psi(t) belongs to J, so its ordinary derivative is also (w(psi(t)))⁻¹; the global
   inverse identities restrict to theta(psi(t)) = t and psi(theta(s)) = s.

10. Apply the global bounds of step 5 at psi(t₁), psi(t₂) and use the right inverse
    identity. Divide by ell > 0 and L > 0 to obtain the two asserted inverse bounds.
    This works for all real inputs, including equal inputs.

11. At zero, the direct bounds and sign preservation give Theta(s) ≥ ell*s for
    s ≥ 0 and Theta(s) ≤ ell*s for s ≤ 0. For any bound B, thresholds max(0,B/ell)
    and min(0,B/ell) therefore prove the limits at +∞ and -∞. The inverse bounds
    give psi(t) ≥ t/L for t ≥ 0 and psi(t) ≤ t/L for t ≤ 0, so thresholds
    max(0,L*B) and min(0,L*B) prove its two limits. At an end contained in J,
    theta eventually equals Theta, which transfers the corresponding limit.

12. In the source application take w(s) = 1/h(eta(s)), ell = 1/M and L = 1/m.
    Then theta expresses dt = ds/h, and psi' = h(eta(psi)) expresses ds = h dt.
    The bounds and infinite-end limits supply completeness. This is a source
    correspondence, not an extra hypothesis or an appeal to the parent ODE result.

For a constant density c > 0 the clocks are c*s and t/c, including negative times.
At a half-line endpoint only the original primitive's derivative within J is asserted;
the constructed extension and inverse have ordinary derivatives there. No limit of the
original primitive at an end outside J, or higher regularity than C¹, is asserted.
-/
theorem boundedScalarClock (J : Set ℝ)
    (hJ : J = univ ∨ J = Ici 0 ∨ J = Iic 0)
    (w : ℝ → ℝ) (hw : ContinuousOn w J)
    (ell L : ℝ) (hell : 0 < ell)
    (hbounds : ∀ s ∈ J, ell ≤ w s ∧ w s ≤ L) :
    letI : DecidablePred (fun K : Set ℝ ↦ J = K) := fun _ ↦ Classical.propDecidable _
    let r : ℝ → ℝ := fun s ↦
      if J = univ then s else if J = Ici 0 then max s 0 else min s 0
    let wbar : ℝ → ℝ := w ∘ r
    let theta : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, w u
    let Theta : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, wbar u
    theta 0 = 0 ∧ ContinuousOn theta J ∧ StrictMonoOn theta J ∧ BijOn theta J J ∧
      (∀ s ∈ J, HasDerivWithinAt theta (w s) J s) ∧
      (∀ s ∈ interior J, HasDerivAt theta (w s) s) ∧
      (∀ s₁ ∈ J, ∀ s₂ ∈ J,
        ell * |s₂ - s₁| ≤ |theta s₂ - theta s₁| ∧
        |theta s₂ - theta s₁| ≤ L * |s₂ - s₁|) ∧
      EqOn Theta theta J ∧ Theta 0 = 0 ∧ ContDiff ℝ 1 Theta ∧
      StrictMono Theta ∧ Function.Bijective Theta ∧ BijOn Theta J J ∧
      (∀ s, HasDerivAt Theta (wbar s) s) ∧
      (∀ s₁ s₂,
        ell * |s₂ - s₁| ≤ |Theta s₂ - Theta s₁| ∧
        |Theta s₂ - Theta s₁| ≤ L * |s₂ - s₁|) ∧
      Tendsto Theta atTop atTop ∧ Tendsto Theta atBot atBot ∧
      (Ici 0 ⊆ J → Tendsto theta atTop atTop) ∧
      (Iic 0 ⊆ J → Tendsto theta atBot atBot) ∧
      ∃ psi : ℝ → ℝ,
        psi 0 = 0 ∧ ContDiff ℝ 1 psi ∧ StrictMono psi ∧ Function.Bijective psi ∧
        BijOn psi J J ∧
        (∀ t, Theta (psi t) = t) ∧ (∀ s, psi (Theta s) = s) ∧
        (∀ chi : ℝ → ℝ, (∀ t, Theta (chi t) = t) → chi = psi) ∧
        (∀ t, HasDerivAt psi (wbar (psi t))⁻¹ t) ∧
        (∀ t ∈ J, HasDerivAt psi (w (psi t))⁻¹ t) ∧
        (∀ t ∈ J, theta (psi t) = t) ∧ (∀ s ∈ J, psi (theta s) = s) ∧
        (∀ t₁ t₂,
          |t₂ - t₁| / L ≤ |psi t₂ - psi t₁| ∧
          |psi t₂ - psi t₁| ≤ |t₂ - t₁| / ell) ∧
        Tendsto psi atTop atTop ∧ Tendsto psi atBot atBot := by
  classical
  intro r wbar theta Theta
  have hzero : (0 : ℝ) ∈ J := by rcases hJ with rfl | rfl | rfl <;> simp
  have hconn : OrdConnected J := by
    rcases hJ with rfl | rfl | rfl <;> infer_instance
  have hrc : Continuous r := by
    dsimp [r]
    split_ifs
    · exact continuous_id
    · exact continuous_id.max continuous_const
    · exact continuous_id.min continuous_const
  have hrmem (s : ℝ) : r s ∈ J := by
    dsimp [r]
    split_ifs with hu hi
    · simp [hu]
    · simp [hi]
    · have hj := (hJ.resolve_left hu).resolve_left hi
      simp [hj]
  have hrfix (s : ℝ) (hs : s ∈ J) : r s = s := by
    dsimp [r]
    split_ifs with hu hi
    · rfl
    · exact max_eq_left (by simpa [hi] using hs)
    · exact min_eq_left (by simpa [(hJ.resolve_left hu).resolve_left hi] using hs)
  have hwbar : Continuous wbar := hw.comp_continuous hrc hrmem
  have hwbounds (s : ℝ) : ell ≤ wbar s ∧ wbar s ≤ L := hbounds _ (hrmem s)
  have hwpos (s : ℝ) : 0 < wbar s := hell.trans_le (hwbounds s).1
  have hwEq (s : ℝ) (hs : s ∈ J) : wbar s = w s := congrArg w (hrfix s hs)
  have hL : 0 < L := (hwpos 0).trans_le (hwbounds 0).2
  have hd (s : ℝ) : HasDerivAt Theta (wbar s) s :=
    intervalIntegral.integral_hasDerivAt_right (hwbar.intervalIntegrable _ _)
      (hwbar.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (mem_univ s))
      hwbar.continuousAt
  have hdiff : Differentiable ℝ Theta := fun s ↦ (hd s).differentiableAt
  have hc1 : ContDiff ℝ 1 Theta := contDiff_one_iff_deriv.mpr
    ⟨hdiff, by simpa only [funext (fun s ↦ (hd s).deriv)] using hwbar⟩
  have hTheta0 : Theta 0 = 0 := intervalIntegral.integral_same
  have htheta0 : theta 0 = 0 := intervalIntegral.integral_same
  have heq : EqOn Theta theta J := by
    intro s hs
    exact intervalIntegral.integral_congr (fun u hu ↦ hwEq u (hconn.uIcc_subset hzero hs hu))
  have hwithin (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt theta (w s) J s := by
    rw [← hwEq s hs]
    exact (hd s).hasDerivWithinAt.congr_of_mem (fun x hx ↦ (heq hx).symm) hs
  have hlow {x y : ℝ} (hxy : x ≤ y) : ell * (y - x) ≤ Theta y - Theta x :=
    mul_sub_le_image_sub_of_le_deriv hdiff
      (fun s ↦ by simpa only [(hd s).deriv] using (hwbounds s).1) hxy
  have hupp {x y : ℝ} (hxy : x ≤ y) : Theta y - Theta x ≤ L * (y - x) := by
    have h := mul_sub_le_image_sub_of_le_deriv hdiff.neg (C := -L)
      (fun s ↦ by simpa only [((hd s).neg).deriv, neg_le_neg_iff] using (hwbounds s).2) hxy
    change -L * (y - x) ≤ -Theta y - -Theta x at h
    linarith only [h]
  have hmono : StrictMono Theta := by
    intro x y hxy
    have h := hlow hxy.le
    have hp := mul_pos hell (sub_pos.mpr hxy)
    linarith
  have habs (x y : ℝ) : ell * |y - x| ≤ |Theta y - Theta x| ∧
      |Theta y - Theta x| ≤ L * |y - x| := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy),
        abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hxy))]
      exact ⟨hlow hxy, hupp hxy⟩
    · rw [abs_sub_comm y x, abs_sub_comm (Theta y) (Theta x),
        abs_of_nonneg (sub_nonneg.mpr hyx),
        abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hyx))]
      exact ⟨hlow hyx, hupp hyx⟩
  have hsurj : Function.Surjective Theta := by
    intro t
    let R := (|t| + 1) / ell
    have hR : 0 < R := div_pos (by positivity) hell
    have heR : ell * R = |t| + 1 := mul_div_cancel₀ _ hell.ne'
    have hl := hlow (x := -R) (y := 0) (by linarith)
    have hr := hlow (x := 0) (y := R) hR.le
    rw [hTheta0] at hl hr
    have hRR : -R ≤ R := by linarith
    obtain ⟨s, _, hs⟩ := hdiff.continuous.continuousOn.surjOn_Icc
      (left_mem_Icc.mpr hRR) (right_mem_Icc.mpr hRR)
      (show t ∈ Icc (Theta (-R)) (Theta R) from
        ⟨by nlinarith [neg_abs_le t], by nlinarith [le_abs_self t]⟩)
    exact ⟨s, hs⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective Theta hsurj
  let psi : ℝ → ℝ := e.symm
  have hright (t : ℝ) : Theta (psi t) = t := e.apply_symm_apply t
  have hleft (s : ℝ) : psi (Theta s) = s := e.symm_apply_apply s
  have hpsimono : StrictMono psi := e.symm.strictMono
  have hpsicont : Continuous psi := e.symm.continuous
  have hpsi0 : psi 0 = 0 := by simpa only [hTheta0] using hleft 0
  have hpsid (t : ℝ) : HasDerivAt psi (wbar (psi t))⁻¹ t :=
    HasDerivAt.of_local_left_inverse hpsicont.continuousAt (hd (psi t))
      (hwpos (psi t)).ne' (Eventually.of_forall hright)
  have hpsic1 : ContDiff ℝ 1 psi := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hpsid t).differentiableAt, by
      have hc : Continuous (fun t ↦ (wbar (psi t))⁻¹) :=
        (hwbar.comp hpsicont).inv₀ (fun t ↦ (hwpos (psi t)).ne')
      simpa only [funext (fun t ↦ (hpsid t).deriv)] using hc⟩
  have hmaps (f : ℝ → ℝ) (hf : Monotone f) (hf0 : f 0 = 0) : MapsTo f J J := by
    intro s hs
    rcases hJ with hu | hi | hi
    · simp [hu]
    · rw [hi] at hs ⊢
      simpa only [mem_Ici, hf0] using hf hs
    · rw [hi] at hs ⊢
      simpa only [mem_Iic, hf0] using hf hs
  have hThetamaps := hmaps Theta hmono.monotone hTheta0
  have hpsimaps := hmaps psi hpsimono.monotone hpsi0
  have hbij : BijOn Theta J J :=
    ⟨hThetamaps, hmono.injective.injOn, fun t ht ↦ ⟨psi t, hpsimaps ht, hright t⟩⟩
  have hpsibij : BijOn psi J J :=
    ⟨hpsimaps, hpsimono.injective.injOn, fun s hs ↦ ⟨Theta s, hThetamaps hs, hleft s⟩⟩
  have htop : Tendsto Theta atTop atTop := tendsto_atTop_atTop.mpr (fun B ↦
    ⟨psi B, fun s hs ↦ by simpa only [hright] using hmono.monotone hs⟩)
  have hbot : Tendsto Theta atBot atBot := tendsto_atBot_atBot.mpr (fun B ↦
    ⟨psi B, fun s hs ↦ by simpa only [hright] using hmono.monotone hs⟩)
  have hpsitop : Tendsto psi atTop atTop := tendsto_atTop_atTop.mpr (fun B ↦
    ⟨Theta B, fun t ht ↦ by simpa only [hleft] using hpsimono.monotone ht⟩)
  have hpsibot : Tendsto psi atBot atBot := tendsto_atBot_atBot.mpr (fun B ↦
    ⟨Theta B, fun t ht ↦ by simpa only [hleft] using hpsimono.monotone ht⟩)
  refine ⟨htheta0, hdiff.continuous.continuousOn.congr heq.symm, ?_, ?_, hwithin, ?_, ?_,
    heq, hTheta0, hc1, hmono, ⟨hmono.injective, hsurj⟩, hbij, hd, habs,
    htop, hbot, ?_, ?_, psi, hpsi0, hpsic1, hpsimono, e.symm.bijective, hpsibij,
    hright, hleft, ?_, hpsid, ?_, ?_, ?_, ?_, hpsitop, hpsibot⟩
  · intro x hx y hy hxy
    rw [← heq hx, ← heq hy]
    exact hmono hxy
  · exact hbij.congr heq
  · intro s hs
    exact (hwithin s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  · intro x hx y hy
    rw [← heq hx, ← heq hy]
    exact habs x y
  · intro hJpos
    apply htop.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact heq (hJpos hs)
  · intro hJneg
    apply hbot.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    exact heq (hJneg hs)
  · intro chi hchi
    funext t
    apply hmono.injective
    exact (hchi t).trans (hright t).symm
  · intro t ht
    simpa only [hwEq _ (hpsimaps ht)] using hpsid t
  · intro t ht
    rw [← heq (hpsimaps ht), hright]
  · intro s hs
    rw [← heq hs, hleft]
  · intro t₁ t₂
    have h := habs (psi t₁) (psi t₂)
    rw [hright, hright] at h
    exact ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using h.2),
      (le_div_iff₀ hell).mpr (by simpa only [mul_comm] using h.1)⟩

end Hilbert16
