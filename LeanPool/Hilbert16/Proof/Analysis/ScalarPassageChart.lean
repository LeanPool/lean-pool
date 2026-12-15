/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Tactic.Linarith

/-!
# A parameter-preserving smooth scalar passage chart

Source: local-passage construction steps 6–7, expanding
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- A smooth scalar map with nonzero scalar derivative gives a smooth passage chart on
a product source, with one orientation and the reciprocal inverse derivative.

Source: source §2.4, lines 269–274; the inverse-function construction underlying regular
section changes. Proof: the derivative of F(p,x)=(p,u(p,x)) is triangular. If uₓ≠0,
its kernel is zero, so finite dimension makes it invertible. Choose the sign of uₓ at
the base point and restrict to its open strict-sign locus. The inverse function theorem
gives a local chart, which is restricted to a product ball inside that locus and the
given domain. Smoothness of the inverse is proved at every target point. The first
component of the inverse follows from the right-inverse identity. Differentiate the
left-inverse identity on each parameter slice to get inverse_derivative * uₓ = 1;
division yields the asserted reciprocal. No rectangular target is assumed.
-/
theorem scalarPassageChart
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (p₀ : Q) (B : Set (Q × ℝ)) (U : Set Q) (r₀ R : ℝ)
    (hB : IsOpen B) (hpB : (p₀, 0) ∈ B) (hBU : B ⊆ U ×ˢ Ioo (-r₀) r₀)
    (hr₀ : 0 < r₀) (u : Q → ℝ → ℝ)
    (hu : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ u z.1 z.2) B)
    (hu₀ : u p₀ 0 = 0) (hd₀ : deriv (u p₀) 0 ≠ 0)
    (hbound : ∀ z ∈ B, u z.1 z.2 ∈ Ioo (-R) R) :
    ∃ (V : Set Q) (r : ℝ) (P : OpenPartialHomeomorph (Q × ℝ) (Q × ℝ)) (s : ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ 0 < r ∧ r < r₀ ∧
      P.source = V ×ˢ Ioo (-r) r ∧ P.source ⊆ B ∧
      P.target ⊆ V ×ˢ Ioo (-R) R ∧
      (∀ z, P z = (z.1, u z.1 z.2)) ∧
      (∀ z ∈ P.target, (P.symm z).1 = z.1) ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      P (p₀, 0) = (p₀, 0) ∧
      (∀ z ∈ P.source, deriv (fun x ↦ (P (z.1, x)).2) z.2 ≠ 0) ∧
      (s = 1 ∨ s = -1) ∧
      (∀ z ∈ P.source, 0 < s * deriv (fun x ↦ (P (z.1, x)).2) z.2) ∧
      (∀ z ∈ P.target, deriv (fun y ↦ (P.symm (z.1, y)).2) z.2 =
        (deriv (fun x ↦ (P (z.1, x)).2) (P.symm z).2)⁻¹) := by
  classical
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  let f : Q × ℝ → ℝ := fun z ↦ u z.1 z.2
  let F : Q × ℝ → Q × ℝ := fun z ↦ (z.1, f z)
  let D (z : Q × ℝ) : (Q × ℝ) →L[ℝ] (Q × ℝ) :=
    (ContinuousLinearMap.fst ℝ Q ℝ).prod (fderiv ℝ f z)
  let a : Q × ℝ → ℝ := fun z ↦ fderiv ℝ f z (0, 1)
  have hf (z) (hz : z ∈ B) : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hu.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have ha (p x) (hz : (p, x) ∈ B) : a (p, x) = deriv (u p) x := by
    have h := (hf (p, x) hz).comp x (hasFDerivAt_prodMk_right p x)
    simpa [a, f, Function.comp_def] using h.hasDerivAt.deriv.symm
  have hF : ContDiffOn ℝ ∞ F B := contDiffOn_fst.prodMk hu
  have hD (z) (hz : z ∈ B) : HasFDerivAt F (D z) z :=
    hasFDerivAt_fst.prodMk (hf z hz)
  have hE (z) (hz : a z ≠ 0) : ∃ L : (Q × ℝ) ≃L[ℝ] (Q × ℝ),
      (L : _ →L[ℝ] _) = D z := by
    have hinj : Function.Injective (D z).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hp : v.1 = 0 := congrArg Prod.fst hv
      have hx : fderiv ℝ f z (0, v.2) = 0 := by
        have hh : fderiv ℝ f z v = 0 := congrArg Prod.snd hv
        have he : v = (0, v.2) := Prod.ext hp rfl
        rw [he] at hh
        exact hh
      have hv₂ : ((0 : Q), v.2) = v.2 • ((0 : Q), (1 : ℝ)) := by simp
      rw [hv₂, map_smul] at hx
      exact Prod.ext hp ((mul_eq_zero.mp hx).resolve_right hz)
    exact ⟨(LinearEquiv.ofInjectiveEndo (D z).toLinearMap hinj).toContinuousLinearEquiv,
      by ext v <;> rfl⟩
  have ha₀ : a (p₀, 0) ≠ 0 := (ha p₀ 0 hpB).trans_ne hd₀
  obtain ⟨s, hs, hspos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * a (p₀, 0) := by
    rcases lt_or_gt_of_ne ha₀ with h | h
    · exact ⟨-1, Or.inr rfl, by nlinarith⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hac : ContinuousOn a B :=
    (hu.continuousOn_fderiv_of_isOpen hB (by simp)).clm_apply continuousOn_const
  let G := B ∩ {z | 0 < s * a z}
  have hG : IsOpen G := (hac.const_mul s).isOpen_inter_preimage hB isOpen_Ioi
  have hpG : (p₀, (0 : ℝ)) ∈ G := ⟨hpB, hspos⟩
  have hnonzero (z) (hz : z ∈ G) : a z ≠ 0 := by
    intro heq
    have hh : 0 < s * a z := hz.2
    simp only [heq, mul_zero, lt_self_iff_false] at hh
  obtain ⟨L, hL⟩ := hE (p₀, 0) ha₀
  have hbaseF := hF.contDiffAt (hB.mem_nhds hpB)
  have hbaseD : HasFDerivAt F (L : _ →L[ℝ] _) (p₀, 0) := hL ▸ hD _ hpB
  let e := hbaseF.toOpenPartialHomeomorph F hbaseD (by simp)
  have hpe : (p₀, (0 : ℝ)) ∈ e.source :=
    hbaseF.mem_toOpenPartialHomeomorph_source hbaseD (by simp)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (e.open_source.inter hG)
    (p₀, (0 : ℝ)) ⟨hpe, hpG⟩
  let r := min δ r₀ / 2
  have hr : 0 < r := half_pos (lt_min hδ hr₀)
  have hrδ : r < δ := (half_lt_self (lt_min hδ hr₀)).trans_le (min_le_left _ _)
  have hrr₀ : r < r₀ := (half_lt_self (lt_min hδ hr₀)).trans_le (min_le_right _ _)
  let V := Metric.ball p₀ r
  let S := V ×ˢ Ioo (-r) r
  have hS : IsOpen S := Metric.isOpen_ball.prod isOpen_Ioo
  have hsub : S ⊆ e.source ∩ G := by
    intro z hz
    apply hδsub
    change dist z (p₀, 0) < δ
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hz.1.trans hrδ,
      (by simpa [Real.dist_eq, abs_lt] using hz.2 : dist z.2 0 < r).trans hrδ⟩
  let P := e.restrOpen S hS
  have hPS : P.source = S := inter_eq_right.mpr (fun _ hz ↦ (hsub hz).1)
  have hPG (z) (hz : z ∈ P.source) : z ∈ G := (hsub (hPS ▸ hz)).2
  have hPF (z) : P z = F z := rfl
  have hPB : P.source ⊆ B := fun z hz ↦ (hPG z hz).1
  have hPsmooth : ContDiffOn ℝ ∞ P P.source := hF.mono hPB
  have hPinv : ContDiffOn ℝ ∞ P.symm P.target := by
    intro z hz
    obtain ⟨M, hM⟩ := hE (P.symm z) (hnonzero _ (hPG _ (P.map_target hz)))
    exact (P.contDiffAt_symm hz (hM ▸ hD _ (hPB (P.map_target hz)))
      (hF.contDiffAt (hB.mem_nhds (hPB (P.map_target hz))))).contDiffWithinAt
  have hpres (z) (hz : z ∈ P.target) : (P.symm z).1 = z.1 := by
    have h := congrArg Prod.fst (P.right_inv hz)
    exact h
  have hrecip (z) (hz : z ∈ P.target) :
      deriv (fun y ↦ (P.symm (z.1, y)).2) z.2 =
        (deriv (u z.1) (P.symm z).2)⁻¹ := by
    let x := P.symm z
    have hx : x ∈ P.source := P.map_target hz
    have hxp : x.1 = z.1 := hpres z hz
    have hxu : u z.1 x.2 = z.2 := by
      have h := congrArg Prod.snd (P.right_inv hz)
      change u x.1 x.2 = z.2 at h
      simpa only [hxp] using h
    have hud : HasDerivAt (u z.1) (deriv (u z.1) x.2) x.2 := by
      have h : DifferentiableAt ℝ (u x.1) x.2 :=
        ((hu.contDiffAt (hB.mem_nhds (hPB hx))).comp x.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      simpa only [hxp] using h.hasDerivAt
    have hgd : HasDerivAt (fun y ↦ (P.symm (z.1, y)).2)
        (deriv (fun y ↦ (P.symm (z.1, y)).2) z.2) (u z.1 x.2) := by
      rw [hxu]
      exact (((hPinv.contDiffAt (P.open_target.mem_nhds hz)).snd.comp z.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have heq : (fun t ↦ (P.symm (z.1, u z.1 t)).2) =ᶠ[𝓝 x.2] (fun t ↦ t) := by
      have hmem : ∀ᶠ t in 𝓝 x.2, (z.1, t) ∈ P.source :=
        (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
          (P.open_source.mem_nhds (by
            change (z.1, x.2) ∈ P.source
            rw [← hxp]
            exact hx))
      filter_upwards [hmem] with t ht
      exact congrArg Prod.snd (P.left_inv ht)
    have hmul := (hgd.comp x.2 hud).unique
      ((hasDerivAt_id x.2).congr_of_eventuallyEq heq)
    exact eq_inv_of_mul_eq_one_left hmul
  refine ⟨V, r, P, s, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_, hr, hrr₀,
    hPS, hPB, ?_, (fun _ ↦ rfl), hpres, hPsmooth, hPinv, ?_, ?_, hs, ?_, ?_⟩
  · intro p hp
    exact (hBU (hsub (show (p, (0 : ℝ)) ∈ S from
      ⟨hp, neg_lt_zero.mpr hr, hr⟩)).2.1).1
  · intro z hz
    have hx := P.map_target hz
    have hsrc := hPS ▸ hx
    refine ⟨?_, ?_⟩
    · simpa only [hpres z hz] using hsrc.1
    · have hb := hbound (P.symm z) (hPB hx)
      have heq := congrArg Prod.snd (P.right_inv hz)
      change u (P.symm z).1 (P.symm z).2 = z.2 at heq
      simpa only [heq] using hb
  · change (p₀, u p₀ 0) = (p₀, 0)
    rw [hu₀]
  · intro z hz
    change deriv (u z.1) z.2 ≠ 0
    rw [← ha z.1 z.2 (hPB hz)]
    exact hnonzero z (hPG z hz)
  · intro z hz
    change 0 < s * deriv (u z.1) z.2
    rw [← ha z.1 z.2 (hPB hz)]
    exact (hPG z hz).2
  · exact hrecip

end Hilbert16
