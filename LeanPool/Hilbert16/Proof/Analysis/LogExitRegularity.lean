/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regularity of the logarithmic residual of a positive exit

Source: `coord/PROOF_ROUTE.md`, Section 2 item 4, and the regularity assembly of
`G09C_LogPassageEstimate`, manuscript §2.4 lines 265–267.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- The logarithmic exit identity transports continuity of a positive exit and its scalar
 derivative to its logarithmic residual and exponential error.

Source: `coord/PROOF_ROUTE.md`, Section 2 item 4; DAG `G09C_LogExitRegularity`.
Proof: at fixed p differentiate I=log d-nu*log s on the open interval (0,1), obtaining
I'=d'/d-nu/s. The chain rule gives e'=exp(I)*I'. All denominators are nonzero by
positivity. These formulas prove relative continuity using continuity of d,d',nu.
Given a smooth extension d0 on W0, intersect W0 with V times (0,1) and with the
open relative set d0>0. This contains P times (0,1). Define I0=log d0-nu*log s
and e0=exp I0-1 there. Smooth composition proves the extensions, and the supplied
exit identity identifies them with the original functions on the parameter set.
-/
theorem logExitRegularity
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : Set Q) (nu : Q → ℝ) (d I : Q → ℝ → ℝ)
    (hpos : ∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < d p s)
    (hd : ∀ p ∈ P, ContDiffOn ℝ ∞ (d p) (Ioo (0 : ℝ) 1))
    (hI : ∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1,
      I p s = Real.log (d p s) - nu p * Real.log s)
    (hcont : ContinuousOn nu P →
      ContinuousOn (fun z : Q × ℝ ↦ d z.1 z.2) (P ×ˢ Ioo 0 1) ∧
      ContinuousOn (fun z : Q × ℝ ↦ deriv (d z.1) z.2) (P ×ˢ Ioo 0 1))
    (hext : ∀ V : Set Q, IsOpen V → P ⊆ V → ContDiffOn ℝ ∞ nu V →
      ∃ (W : Set (Q × ℝ)) (d0 : Q × ℝ → ℝ),
        IsOpen W ∧ P ×ˢ Ioo (0 : ℝ) 1 ⊆ W ∧ ContDiffOn ℝ ∞ d0 W ∧
          ∀ z ∈ P ×ˢ Ioo (0 : ℝ) 1, d0 z = d z.1 z.2) :
    let e : Q → ℝ → ℝ := fun p s ↦ Real.exp (I p s) - 1
    (ContinuousOn nu P →
      ContinuousOn (fun z : Q × ℝ ↦ d z.1 z.2) (P ×ˢ Ioo 0 1) ∧
      ContinuousOn (fun z : Q × ℝ ↦ deriv (d z.1) z.2) (P ×ˢ Ioo 0 1) ∧
      ContinuousOn (fun z : Q × ℝ ↦ I z.1 z.2) (P ×ˢ Ioo 0 1) ∧
      ContinuousOn (fun z : Q × ℝ ↦ deriv (I z.1) z.2) (P ×ˢ Ioo 0 1) ∧
      ContinuousOn (fun z : Q × ℝ ↦ e z.1 z.2) (P ×ˢ Ioo 0 1) ∧
      ContinuousOn (fun z : Q × ℝ ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 1)) ∧
    (∀ V : Set Q, IsOpen V → P ⊆ V → ContDiffOn ℝ ∞ nu V →
      ∃ (W : Set (Q × ℝ)) (d0 I0 e0 : Q × ℝ → ℝ),
        IsOpen W ∧ P ×ˢ Ioo (0 : ℝ) 1 ⊆ W ∧
        ContDiffOn ℝ ∞ d0 W ∧ ContDiffOn ℝ ∞ I0 W ∧ ContDiffOn ℝ ∞ e0 W ∧
        ∀ z ∈ P ×ˢ Ioo (0 : ℝ) 1,
          d0 z = d z.1 z.2 ∧ I0 z = I z.1 z.2 ∧ e0 z = e z.1 z.2) := by
  dsimp only
  have hDI (p : Q) (hp : p ∈ P) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (I p) (deriv (d p) s / d p s - nu p / s) s := by
    have hd' := ((hd p hp).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      (by simp)
    have h := (hd'.hasDerivAt.log (hpos p hp s hs).ne').sub
      ((Real.hasDerivAt_log hs.1.ne').const_mul (nu p))
    have heq : I p =ᶠ[𝓝 s] (fun t ↦ Real.log (d p t) - nu p * Real.log t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hI p hp t ht
    simpa only [div_eq_mul_inv] using h.congr_of_eventuallyEq heq
  constructor
  · intro hn
    obtain ⟨hcd, hcdd⟩ := hcont hn
    have hcn : ContinuousOn (fun z : Q × ℝ ↦ nu z.1) (P ×ˢ Ioo 0 1) :=
      hn.comp continuousOn_fst (fun _ hz ↦ hz.1)
    have hcs : ContinuousOn (fun z : Q × ℝ ↦ z.2) (P ×ˢ Ioo 0 1) := continuousOn_snd
    have hcl := hcs.log (fun _ hz ↦ hz.2.1.ne')
    have hci : ContinuousOn (fun z : Q × ℝ ↦ I z.1 z.2) (P ×ˢ Ioo 0 1) :=
      ((hcd.log (fun z hz ↦ (hpos z.1 hz.1 z.2 hz.2).ne')).sub
        (hcn.mul hcl)).congr (fun z hz ↦ hI z.1 hz.1 z.2 hz.2)
    have hcdi : ContinuousOn (fun z : Q × ℝ ↦ deriv (I z.1) z.2)
        (P ×ˢ Ioo 0 1) :=
      ((hcdd.div hcd (fun z hz ↦ (hpos z.1 hz.1 z.2 hz.2).ne')).sub
        (hcn.div hcs (fun _ hz ↦ hz.2.1.ne'))).congr
          (fun z hz ↦ (hDI z.1 hz.1 z.2 hz.2).deriv)
    refine ⟨hcd, hcdd, hci, hcdi, hci.rexp.sub continuousOn_const, ?_⟩
    apply (hci.rexp.mul hcdi).congr
    intro z hz
    exact ((hDI z.1 hz.1 z.2 hz.2).exp.sub_const 1).deriv.trans
      (by dsimp only [Pi.mul_apply]; rw [(hDI z.1 hz.1 z.2 hz.2).deriv])
  · intro V hV hPV hn
    obtain ⟨W0, d0, hW0, hPW0, hd0, heq⟩ := hext V hV hPV hn
    let W := (W0 ∩ (V ×ˢ Ioo (0 : ℝ) 1)) ∩ {z | 0 < d0 z}
    have hW : IsOpen W := by
      convert ((hd0.continuousOn.isOpen_inter_preimage hW0
        (isOpen_Ioi (a := (0 : ℝ)))).inter (hV.prod (isOpen_Ioo (a := (0 : ℝ))
          (b := 1)))) using 1
      ext z
      simp [W, and_comm, and_left_comm, and_assoc]
    have hPW : P ×ˢ Ioo (0 : ℝ) 1 ⊆ W := by
      intro z hz
      exact ⟨⟨hPW0 hz, hPV hz.1, hz.2⟩, by simpa [heq z hz] using hpos z.1 hz.1 z.2 hz.2⟩
    have hwd : W ⊆ W0 := fun _ hz ↦ hz.1.1
    have hws : ∀ z ∈ W, z.2 ≠ 0 := fun _ hz ↦ hz.1.2.2.1.ne'
    have hdw := hd0.mono hwd
    have hnw : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ nu z.1) W :=
      hn.comp contDiffOn_fst (fun _ hz ↦ hz.1.2.1)
    let I0 : Q × ℝ → ℝ := fun z ↦ Real.log (d0 z) - nu z.1 * Real.log z.2
    have hI0 : ContDiffOn ℝ ∞ I0 W :=
      (hdw.log (fun _ hz ↦ hz.2.ne')).sub (hnw.mul (contDiffOn_snd.log hws))
    refine ⟨W, d0, I0, fun z ↦ Real.exp (I0 z) - 1, hW, hPW, hdw, hI0,
      hI0.exp.sub contDiffOn_const, ?_⟩
    intro z hz
    have hi : I0 z = I z.1 z.2 := by
      dsimp [I0]
      rw [heq z hz, hI z.1 hz.1 z.2 hz.2]
    exact ⟨heq z hz, hi, by change Real.exp (I0 z) - 1 = _; rw [hi]⟩

end Hilbert16
