/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SignedPathTimeLaplace
public import LeanPool.C187.C187PhysicalCutoffPathSign
public import LeanPool.C187.C187NativeGraphBasics
public import LeanPool.C187.C187HeatWeakResolvent
public import LeanPool.C187.C187BrownianTimePairing
public import LeanPool.C187.C187TimeComparison

/-! Positive-time identification on each fixed physical cutoff. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}
local notation "Cfg" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

/-- The physical weak cutoff pairing on the oscillator graph. -/
noncomputable def physicalCutoffWeakPair (W : Z → ℝ) (s : ℝ) (x y : G) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
    ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ) +
      (∫ a : Cfg, W (labeledPositions a) * J x a * J y a) + s * ⟪J x, J y⟫_ℝ

/-- The spatial test pairing against the Brownian Feynman–Kac evolution. -/
noncomputable def pathMatrixElement (W F ψ : Z → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Z, ψ x * continuousConfigBrownianFeynmanKacValue x t W F

private theorem integral_Ioi_eq_Ici_real (F : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), F t) = ∫ t in Ici (0 : ℝ), F t := by
  rw [restrict_Ioi_eq_restrict_Ici]

attribute [local irreducible] realCutoffHeatPair continuousConfigBrownianFeynmanKacValue in
private theorem boundedPhysicalCutoff_discounted
    {W F ψ : Z → ℝ} (hW : Measurable W) {b a s : ℝ} (hWb : ∀ x, |W x| ≤ b)
    (hF : Continuous F) (hFb : ∀ x, |F x| ≤ a) (hF1 : Integrable F) (hψ1 : Integrable ψ)
    (f k : State)
    (hf : (f : Cfg → ℝ) =ᵐ[volume] fun x => F (labeledPositions x))
    (hk : (k : Cfg → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x))
    (hsign : ∀ t, SeparatelyAntisymmetric (fun x : Cfg =>
      continuousConfigBrownianFeynmanKacValue (labeledPositions x) t W F))
    {B : G →L[ℝ] G →L[ℝ] ℝ} (hB : IsCoercive B)
    (hSym : ∀ x y, B x y = B y x)
    (hPair : ∀ x y, B x y = physicalCutoffWeakPair W s x y)
    (S : State →L[ℝ] G) (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) :
    ∀ d : ℝ, s < d → b < d →
      (∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * pathMatrixElement (N := N) (M := M) W F ψ t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * realCutoffHeatPair (X := Cfg) (μ := (volume :
            Measure Cfg)) ((J).comp S) s f k t := by
  intro d hds hdb
  let Path := pathMatrixElement (N := N) (M := M) W F ψ
  let U (x : Cfg) := configRealSignedPathLaplace W F d (labeledPositions x)
  have htime (x : Z) := configRealSignedPathLaplace_eq_integral (L := N + M) (W := W) (F := F)
      hW hWb hdb hF.measurable hFb hF1 x
  have hanti (p : SpeciesPermutations N M) :
      (fun x : Cfg => U (relabel p x)) =ᵐ[volume] fun x => permutationSign p * U x := by
    refine ae_of_all _ fun x => ?_
    change U (relabel p x) = permutationSign p * U x
    unfold U
    rw [htime, htime, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    have hh := hsign t p x
    change continuousConfigBrownianFeynmanKacValue (labeledPositions (relabel p x)) t W F =
      permutationSign p * continuousConfigBrownianFeynmanKacValue (labeledPositions x) t W F at hh
    change Real.exp (-d * t) *
        continuousConfigBrownianFeynmanKacValue (labeledPositions (relabel p x)) t W F =
      permutationSign p * (Real.exp (-d * t) * continuousConfigBrownianFeynmanKacValue
          (labeledPositions x) t W F)
    rw [hh]
    ring
  have hgot := bounded_configRealSignedPathLaplace_physical_graph (N := N) (M := M)
    (W := W) (F := F) (B := b) (rate := d) hW hWb hdb hF.measurable hFb hF1
  rcases hgot hanti with ⟨hU, hFmem, z, hz, hweak⟩
  have hfeq : hFmem.toLp (fun x : Cfg => F (labeledPositions x)) = f := by
    apply Lp.ext
    have hFae : (hFmem.toLp (fun x : Cfg => F (labeledPositions x)) : Cfg → ℝ)
        =ᵐ[volume] fun x => F (labeledPositions x) := hFmem.coeFn_toLp
    exact hFae.trans hf.symm
  have hEq (y : G) : B z y + (d - s) * ⟪J z, J y⟫_ℝ = ⟪f, J y⟫_ℝ := by
    have hRaw : physicalCutoffWeakPair W d z y =
        ⟪hFmem.toLp (fun x : Cfg => F (labeledPositions x)), J y⟫_ℝ := hweak y
    have hWeak := hRaw.trans (congrArg (fun t : State => ⟪t, J y⟫_ℝ) hfeq)
    have hShift : B z y + (d - s) * ⟪J z, J y⟫_ℝ = physicalCutoffWeakPair W d z y := by
      rw [hPair z y]
      let Xkin : ℝ := (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
        ⟪weakGraphDerivative i z, weakGraphDerivative i y⟫_ℝ)
      let Xpot : ℝ := ∫ a : Cfg, W (labeledPositions a) * J z a * J y a
      let mass : ℝ := ⟪J z, J y⟫_ℝ
      change Xkin + Xpot + s * mass + (d - s) * mass = Xkin + Xpot + d * mass
      ring
    exact hShift.trans hWeak
  have hψd := boundedBrownian_timePairing (L := N + M) (W := W) (F := F) (ψ := ψ) (A := a) (B := b)
    hW (fun x => by rw [Real.norm_eq_abs]; exact hWb x)
    hF (fun x => by rw [Real.norm_eq_abs]; exact hFb x) hψ1 hdb
  have hPath : (∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * Path t) =
      ∫ a : Z, ψ a * configRealSignedPathLaplace W F d a := by
    calc
      _ = ∫ t in Ici (0 : ℝ), Real.exp (-d * t) * Path t := integral_Ioi_eq_Ici_real _
      _ = ∫ a : Z, ψ a * (∫ t in Ici (0 : ℝ), Real.exp (-d * t) *
            continuousConfigBrownianFeynmanKacValue a t W F) := hψd.2.2.symm
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => congrArg (ψ x * ·)
          ((htime x).trans (integral_Ioi_eq_Ici_real _)).symm
  have hState : (∫ a : Z, ψ a * configRealSignedPathLaplace W F d a) = ⟪J z, k⟫_ℝ := by
    let e := labeledPositionEquiv N M
    let Pair (x : Z) := ψ x * configRealSignedPathLaplace W F d x
    let u : State := hU.toLp U
    have hRep : (u : Cfg → ℝ) =ᵐ[volume] U := hU.coeFn_toLp
    have hRead : J z = u := hz
    calc
      _ = ∫ x : Cfg, Pair (e x) :=
        ((measurePreserving_labeledPositionEquiv (N := N) (M := M)).integral_comp
          e.measurableEmbedding Pair).symm
      _ = ∫ x : Cfg, ⟪u x, k x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hRep, hk] with x hx hxk
        have hcoord : e x = labeledPositions x := labeledPositionEquiv_apply x
        change ψ (e x) * configRealSignedPathLaplace W F d (e x) = ⟪u x, k x⟫_ℝ
        change u x = U x at hx
        change k x = ψ (labeledPositions x) at hxk
        rw [hcoord, Real.inner_apply, hx, hxk]
        exact mul_comm _ _
      _ = ⟪u, k⟫_ℝ := (L2.inner_def (𝕜 := ℝ) u k).symm
      _ = _ := congrArg (fun v : State => ⟪v, k⟫_ℝ) hRead.symm
  let R : State →L[ℝ] State := (J).comp S
  have hpos : R.IsPositive := native_cutoff_ambient_positive (N := N) (M := M) hB hSym S hS
  have hShift : J z + (d - s) • R (J z) = R f :=
    native_cutoff_resolvent_shift (N := N) (M := M) hB S hS f z (d - s) hEq
  have hHeat := integral_discount_realCutoffHeatPair_eq_of_shift (X := Cfg)
    (μ := (volume : Measure Cfg)) R hpos hds f k (J z) hShift
  exact hPath.trans (hState.trans hHeat.symm)


attribute [local irreducible] realCutoffHeatPair continuousConfigBrownianFeynmanKacValue in
/-- A fixed bounded physical cutoff path pairing equals its positive-time
evolution on the real antisymmetric graph, through the same resolvent. -/
theorem boundedPhysicalCutoff_timeIdentity
    {W F ψ : Z → ℝ} (hW : Measurable W) {b a s : ℝ} (hWb : ∀ x, |W x| ≤ b)
    (hF : Continuous F) (hFb : ∀ x, |F x| ≤ a) (hF1 : Integrable F) (hψ1 : Integrable ψ)
    (f k : State)
    (hf : (f : Cfg → ℝ) =ᵐ[volume] fun x => F (labeledPositions x))
    (hk : (k : Cfg → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x))
    (hsign : ∀ t, SeparatelyAntisymmetric (fun x : Cfg =>
      continuousConfigBrownianFeynmanKacValue (labeledPositions x) t W F))
    {B : G →L[ℝ] G →L[ℝ] ℝ} (hB : IsCoercive B)
    (hSym : ∀ x y, B x y = B y x)
    (hPair : ∀ x y, B x y = physicalCutoffWeakPair W s x y)
    (S : State →L[ℝ] G) (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) :
    EqOn (pathMatrixElement (N := N) (M := M) W F ψ)
      (realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg)) ((J).comp S) s f k) (Ioi 0) := by
  let R : State →L[ℝ] State := (J).comp S
  let Path := pathMatrixElement (N := N) (M := M) W F ψ
  let Heat := realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg)) R s f k
  let q := max s b + 1
  change EqOn Path Heat (Ioi (0 : ℝ))
  have hqs : s < q := (le_max_left s b).trans_lt (lt_add_one _)
  have hqb : b < q := (le_max_right s b).trans_lt (lt_add_one _)
  have hpos : R.IsPositive := native_cutoff_ambient_positive (N := N) (M := M) hB hSym S hS
  have hWn (x : Z) : ‖W x‖ ≤ b := by rw [Real.norm_eq_abs]; exact hWb x
  have hFn (x : Z) : ‖F x‖ ≤ a := by rw [Real.norm_eq_abs]; exact hFb x
  have hψq := boundedBrownian_timePairing (L := N + M) (W := W) (F := F) (ψ := ψ)
    (A := a) (B := b) (q := q) hW hWn hF hFn hψ1 hqb
  have hMeasure : (volume : Measure ℝ).restrict (Ioi 0) = volume.restrict (Ici 0) :=
    restrict_Ioi_eq_restrict_Ici
  have hContPath : ContinuousOn Path (Ioi (0 : ℝ)) :=
    hψq.1.mono Ioi_subset_Ici_self
  have hContHeat : ContinuousOn Heat (Ioi (0 : ℝ)) :=
    continuousOn_realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg)) R hpos s f k
  apply eqOn_positive_time_of_laplace (q := q) hContPath hContHeat
  intro d hd
  have hds : s < d := hqs.trans_le hd
  have hdb : b < d := hqb.trans_le hd
  have hI : IntegrableOn (fun t => Real.exp (-d * t) * Path t) (Ioi 0) := by
    unfold IntegrableOn
    rw [hMeasure]
    exact (boundedBrownian_timePairing (L := N + M) (W := W) (F := F) (ψ := ψ)
      (A := a) (B := b) (q := d) hW hWn hF hFn hψ1 hdb).2.1
  have hIH : IntegrableOn (fun t => Real.exp (-d * t) * Heat t) (Ioi 0) :=
    integrableOn_discount_realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg))
      R hpos hds f k
  have hMatch := boundedPhysicalCutoff_discounted (N := N) (M := M)
    hW hWb hF hFb hF1 hψ1 f k hf hk hsign hB hSym hPair S hS d hds hdb
  exact ⟨hI, hIH, hMatch⟩

/-- The positive-time comparison for the exact simultaneous physical cutoff.
The only form inputs are its original bounded graph and weak solver at the base shift. -/
theorem boundedPhysicalCutoff_nativeTimeIdentity
    {w : KatoPlane → ℝ} (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (ωx ωy g s : ℝ) (n : ℕ) {F ψ : Z → ℝ} (hF : Continuous F)
    {a : ℝ} (hFb : ∀ x, |F x| ≤ a) (hF1 : Integrable F) (hψ1 : Integrable ψ)
    (hFsign : SeparatelyAntisymmetric (fun x : Cfg => F (labeledPositions x)))
    (f k : State)
    (hf : (f : Cfg → ℝ) =ᵐ[volume] fun x => F (labeledPositions x))
    (hk : (k : Cfg → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x))
    {B : G →L[ℝ] G →L[ℝ] ℝ} (hB : IsCoercive B) (hSym : ∀ x y, B x y = B y x)
    (hPair : ∀ x y, B x y =
      (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
        ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ) +
        (∫ a, signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n a *
          J x a * J y a) + s * ⟪J x, J y⟫_ℝ)
    (S : State →L[ℝ] G) (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) :
    ∀ t : ℝ, 0 < t → (∫ x : Z, ψ x * continuousConfigBrownianFeynmanKacValue x t
      (pathPhysicalCutoff N M ωx ωy g w n) F) =
        realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg)) ((J).comp S) s f k t := by
  let W := pathPhysicalCutoff N M ωx ωy g w n
  have hm : Measurable W := measurable_pathPhysicalCutoff hw _ _ _ _
  have hb (x : Z) : |W x| ≤ (n : ℝ) + |g| * n := by
    exact (Real.norm_eq_abs (W x)) ▸ norm_pathPhysicalCutoff ωx ωy g n x
  have hSign (t : ℝ) : SeparatelyAntisymmetric (fun x : Cfg =>
      continuousConfigBrownianFeynmanKacValue (labeledPositions x) t W F) :=
    pathPhysicalCutoff_preserves_sign hw heven ωx ωy g n F hFsign t
  have hBRead (x y : G) : B x y = physicalCutoffWeakPair W s x y := by
    have hInt : (∫ a : Cfg, W (labeledPositions a) * J x a * J y a) =
        ∫ a : Cfg, signedTrapPairCutoff (oscillatorWeight ωx ωy)
          (configurationPairWeight w) g n a * J x a * J y a := by
      apply integral_congr_ae
      refine ae_of_all _ fun a => ?_
      exact congrArg (fun v : ℝ => v * J x a * J y a)
        (signedTrapPairCutoff_labeledPositions ωx ωy g w n a)
    exact (hPair x y).trans (congrArg (fun v : ℝ =>
      (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
        ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ) +
          v + s * ⟪J x, J y⟫_ℝ) hInt.symm)
  have he := boundedPhysicalCutoff_timeIdentity (N := N) (M := M) (W := W) (F := F) (ψ := ψ)
    hm hb hF hFb hF1 hψ1 f k hf hk hSign hB hSym hBRead S hS
  exact fun t ht => he ht

end C187.PassB
