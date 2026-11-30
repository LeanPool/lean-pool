/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.WeightedPerronOperator
public import LeanPool.Hilbert16.Proof.Analysis.SmoothContractionFixedPoint
public import Mathlib.Tactic.FieldSimp

/-!
# Smooth fixed paths for the weighted saddle Perron operator

Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267;
G09A2F_CutoffInvariantGraphs, proof step 1. This is the Banach fixed-point
part of the agent expansion of the omitted invariant-manifold argument.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff
namespace Hilbert16

/-- The weighted fixed paths depend smoothly on the parameter and initial stable
coordinate. Their norm is at most `(8/7)|b|`, they vanish for `b=0`, and they have
initial first coordinate `b`. Their derivative in b at zero is the linear stable
exponential path. Both weighted integral equations and their absolute
integrability are retained for conversion to actual saddle orbits.

Source: §2.4, proof of `lem:dulac`, lines 265–267, expanded in
G09A2F_CutoffInvariantGraphs, step 1.

Proof: specialize `weightedPerronOperator` to lower rates `m`, weight `m/2`,
and Lipschitz bound `m/16`. The two Green bounds are `1/8` and `1/24`.
Reassociate parameters to `(p,b)` and apply `smoothContractionFixedPoint`
on the open set `V × ℝ`. Its norm estimate gives `(8/7)|b|`, and uniqueness
identifies the path at `b=0` with zero. Evaluation of the first integral at
`t=0` gives the initial coordinate. At `(p,0)` the state derivative of the
operator vanishes, so the implicit derivative formula reduces to the parameter
derivative of the operator at the zero path. Composing with `b ↦ (p,b)` and
using the operator derivative in b identifies the derivative with its stable
exponential path. Bounded linear evaluation gives the pointwise derivative
formula. Finally substitute the fixed-point identity
into the explicit operator formulas. This construction uses one parameter domain
and one path selector for every smoothness order, including empty V.
-/
theorem smoothWeightedPerronPaths
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (V : Set Q) (hV : IsOpen V) (m : ℝ) (hm : 0 < m)
    (mu lam : Q → ℝ) (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (hrates : ∀ p ∈ V, m ≤ mu p ∧ m ≤ lam p)
    (R : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hR : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (V ×ˢ univ))
    (hjet : ∀ p ∈ V, R p 0 = 0 ∧ fderiv ℝ (R p) 0 = 0)
    (hlip : ∀ p ∈ V, LipschitzWith (Real.toNNReal (m / 16)) (R p))
    (hbounds : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ V, ∀ w,
      ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M) :
    let I := Ici (0 : ℝ)
    let B := BoundedContinuousFunction I (ℝ × ℝ)
    let c : ℝ → I := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
    let S : Q → B → ℝ → ℝ × ℝ :=
      fun p y s ↦ Real.exp ((m / 2) * s) • R p (Real.exp (-(m / 2) * s) • y (c s))
    ∃ y : Q → ℝ → B,
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ y z.1 z.2) (V ×ˢ univ) ∧
      (∀ p ∈ V, ∀ b, ‖y p b‖ ≤ (8 / 7 : ℝ) * |b|) ∧
      (∀ p ∈ V, y p 0 = 0) ∧
      (∀ p ∈ V, ∀ b, (y p b ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).1 = b) ∧
      (∀ p ∈ V, ∀ t : I,
        HasDerivAt (fun b ↦ y p b t) (Real.exp (-(mu p - m / 2) * (t : ℝ)), 0) 0) ∧
      (∀ p ∈ V, ∀ b, ∀ t : I,
        IntervalIntegrable
          (fun s ↦ Real.exp (-(mu p - m / 2) * ((t : ℝ) - s)) * (S p (y p b) s).1)
          volume 0 (t : ℝ) ∧
        IntegrableOn
          (fun s ↦ Real.exp (-(lam p + m / 2) * (s - (t : ℝ))) * (S p (y p b) s).2)
          (Ioi (t : ℝ))) ∧
      (∀ p ∈ V, ∀ b, ∀ t : I,
        y p b t =
          (Real.exp (-(mu p - m / 2) * (t : ℝ)) * b +
            ∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (-(mu p - m / 2) * ((t : ℝ) - s)) * (S p (y p b) s).1,
           -(∫ s in Ioi (t : ℝ),
              Real.exp (-(lam p + m / 2) * (s - (t : ℝ))) * (S p (y p b) s).2))) := by
  let I := Ici (0 : ℝ)
  let B := BoundedContinuousFunction I (ℝ × ℝ)
  have hell : 0 ≤ m / 16 := by positivity
  have hK : Real.toNNReal (m / 16) = ⟨m / 16, hell⟩ := Real.toNNReal_of_nonneg hell
  have hq : max ((m / 16) / (m - m / 2)) ((m / 16) / (m + m / 2)) = (1 / 8 : ℝ) := by
    have h1 : (m / 16) / (m - m / 2) = (1 / 8 : ℝ) := by
      field_simp [ne_of_gt hm]
      ring
    have h2 : (m / 16) / (m + m / 2) = (1 / 24 : ℝ) := by
      field_simp [ne_of_gt hm]
      ring
    rw [h1, h2]
    norm_num
  obtain ⟨Phi, hint, hform, hsmooth, hcontract, hnorm, hzero, hD, hb, _⟩ :=
    weightedPerronOperator V hV mu lam hmu hlam m m hm hm
      (fun p hp ↦ (hrates p hp).1) (fun p hp ↦ (hrates p hp).2)
      R hR (fun p hp ↦ (hjet p hp).1) (fun p hp ↦ (hjet p hp).2)
      (m / 16) hell (fun p hp ↦ hK ▸ hlip p hp)
      (fun K _ hKV n ↦ by
        obtain ⟨M, hM, hbound⟩ := hbounds n
        exact ⟨M, hM, fun p hp w ↦ hbound p (hKV hp) w⟩)
      (m / 2) (by positivity) (by linarith)
  let Psi : (Q × ℝ) × B → B := fun z ↦ Phi z.1.1 z.1.2 z.2
  have hPsi : ContDiffOn ℝ ∞ Psi ((V ×ˢ univ) ×ˢ univ) := by
    exact hsmooth.comp (contDiff_prodAssoc.contDiffOn) (fun z hz ↦ ⟨hz.1.1, mem_univ _⟩)
  obtain ⟨f, hf, hfix, huniq, hnormf, _, hdf⟩ :=
    smoothContractionFixedPoint (V ×ˢ univ) (hV.prod isOpen_univ) Psi hPsi
      (1 / 8) (by norm_num) (by norm_num)
      (fun p hp x z ↦ by simpa only [Psi, hq] using hcontract p.1 hp.1 p.2 x z)
  have hz : ∀ p ∈ V, f (p, 0) = 0 := fun p hp ↦
    (huniq (p, 0) ⟨hp, mem_univ _⟩ 0 (hzero p hp)).symm
  refine ⟨fun p b ↦ f (p, b), hf, ?_, hz, ?_, ?_, ?_, ?_⟩
  · intro p hp b
    calc
      ‖f (p, b)‖ ≤ ‖Phi p b 0‖ / (1 - 1 / 8) := hnormf (p, b) ⟨hp, mem_univ _⟩
      _ ≤ |b| / (1 - 1 / 8) := div_le_div_of_nonneg_right (hnorm p hp b) (by norm_num)
      _ = (8 / 7 : ℝ) * |b| := by ring
  · intro p hp b
    have he := congrArg (fun v : B ↦ (v ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).1) (hfix (p, b)
      ⟨hp, mem_univ _⟩)
    dsimp only [Psi] at he
    rw [hform p hp] at he
    simpa using he.symm
  · intro p hp t
    have hmem : V ×ˢ (univ : Set ℝ) ∈ 𝓝 (p, (0 : ℝ)) :=
      (hV.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
    have hdf0 := hdf (p, 0) ⟨hp, mem_univ _⟩
    dsimp only [Psi] at hdf0
    rw [hz p hp, (hD p hp 0).fderiv] at hdf0
    simp only [sub_zero, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp] at hdf0
    have hparam : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ Phi z.1 z.2 0) (V ×ˢ univ) :=
      hsmooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        (fun z hz ↦ ⟨hz.1, mem_univ _⟩)
    have hline : HasDerivAt (fun b : ℝ ↦ (p, b)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id (0 : ℝ))
    have hparamD := ((hparam.contDiffAt hmem).differentiableAt (by
      simp)).hasFDerivAt.comp_hasDerivAt 0 hline
    have hparamEq := hparamD.unique ((hb p hp).1 0 0)
    have hslice := ((hf.contDiffAt hmem).differentiableAt (by
      simp)).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [hdf0, hparamEq] at hslice
    have hev := (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt 0 hslice
    change HasDerivAt (fun b ↦ f (p, b) t) (Phi p 1 0 t) 0 at hev
    rw [(hb p hp).2 t] at hev
    exact hev
  · intro p hp b t
    exact hint p hp (f (p, b)) t
  · intro p hp b t
    have he := congrArg (fun v : B ↦ v t) (hfix (p, b) ⟨hp, mem_univ _⟩)
    exact he.symm.trans (hform p hp b (f (p, b)) t)

end Hilbert16
