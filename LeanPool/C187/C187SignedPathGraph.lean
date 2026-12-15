/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalCutoffWeakBridge
public import LeanPool.C187.C187WeakGraphBilinear
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Real terminal data and its weak path equation on the physical sector graph. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "I" => (Fin (N + M) × Fin 2)
local notation "Graph" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

/-- The real signed terminal transform formed from its exact nonnegative parts. -/
noncomputable def configRealSignedPathLaplace {L : ℕ} (W F : KatoConfiguration L → ℝ)
    (rate : ℝ) (a : KatoConfiguration L) : ℝ :=
  (configSignedPathLaplace W (fun x ↦ ENNReal.ofReal (F x)) rate a).toReal -
    (configSignedPathLaplace W (fun x ↦ ENNReal.ofReal (-F x)) rate a).toReal

theorem lintegral_ofReal_terminal_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ := by
  have hn : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_nonneg (f x))).2 hf.norm
  refine ne_top_of_le_ne_top hn (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
  simpa only [Real.norm_eq_abs] using le_abs_self (f x)

private theorem hasWeakPartials_sub_memLp
    {u v : X → ℝ} {Du Dv : I → X → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (hDv : ∀ i, MemLp (Dv i) 2 volume)
    (hWu : HasWeakPartials u Du) (hWv : HasWeakPartials v Dv) :
    HasWeakPartials (u - v) (fun i ↦ Du i - Dv i) := by
  intro i φ hφ hc
  let testDerivative (x : X) := fderiv ℝ φ x (EuclideanSpace.basisFun I ℝ i)
  have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have ht : MemLp testDerivative 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  change (∫ x, (u x - v x) * testDerivative x) = -(∫ x, (Du i x - Dv i x) * φ x)
  simp only [sub_mul]
  have h1 : Integrable (fun x => u x * testDerivative x) := hu.integrable_mul ht
  have h2 : Integrable (fun x => v x * testDerivative x) := hv.integrable_mul ht
  have h3 : Integrable (fun x => Du i x * φ x) := (hDu i).integrable_mul hφ₂
  have h4 : Integrable (fun x => Dv i x * φ x) := (hDv i).integrable_mul hφ₂
  rw [integral_sub h1 h2, integral_sub h3 h4]
  have hu' : (∫ x, u x * testDerivative x) = -(∫ x, Du i x * φ x) := hWu i φ hφ hc
  have hv' : (∫ x, v x * testDerivative x) = -(∫ x, Dv i x * φ x) := hWv i φ hφ hc
  rw [hu', hv']
  ring

private theorem integrable_cutoff_mul {W u v : X → ℝ} {B : ℝ} (hW : Measurable W)
    (hWbound : ∀ x, |W x| ≤ B) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x ↦ W x * u x * v x) := by
  refine ((hu.integrable_mul hv).mul_bdd (c := B) hW.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hWbound x)).congr ?_
  exact ae_of_all _ fun x ↦ by
    change (u x * v x) * W x = W x * u x * v x
    ring

/-- Bounded integrable real terminals give an actual weak physical equation
with the original signed potential and ordinary H¹ tests. -/
theorem bounded_configRealSignedPathLaplace_physical_weak_form
    {W F : Z → ℝ} (hW : Measurable W) {B rate : ℝ} (hWbound : ∀ x, |W x| ≤ B)
    (hRate : B < rate) (hF : Measurable F) {A : ℝ} (hFa : ∀ x, |F x| ≤ A)
    (hFi : Integrable F) :
    let u (x : X) := configRealSignedPathLaplace W F rate (labeledPositions x)
    let f (x : X) := F (labeledPositions x)
    ∃ hu : MemLp u 2 volume, ∃ hf : MemLp f 2 volume, ∃ Du : I → X → ℝ,
      ∃ hDu : ∀ i, MemLp (Du i) 2 volume, HasWeakPartials u Du ∧
        ∀ {v : X → ℝ} {Dv : I → X → ℝ} (hv : MemLp v 2 volume)
          (hDv : ∀ i, MemLp (Dv i) 2 volume) (_hWv : HasWeakPartials v Dv),
          (1 / 2 : ℝ) * (∑ i, ⟪(hDu i).toLp (Du i), (hDv i).toLp (Dv i)⟫_ℝ) +
            (∫ x, W (labeledPositions x) * u x * v x) +
            rate * ⟪hu.toLp u, hv.toLp v⟫_ℝ = ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  intro u f
  let Fp (x : Z) := ENNReal.ofReal (F x)
  let Fm (x : Z) := ENNReal.ofReal (-F x)
  let up (x : X) := (configSignedPathLaplace W Fp rate (labeledPositions x)).toReal
  let um (x : X) := (configSignedPathLaplace W Fm rate (labeledPositions x)).toReal
  let fp (x : X) := (Fp (labeledPositions x)).toReal
  let fm (x : X) := (Fm (labeledPositions x)).toReal
  have hFpb (x : Z) : Fp x ≤ ENNReal.ofReal A :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hFa x))
  have hFmb (x : Z) : Fm x ≤ ENNReal.ofReal A :=
    ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hFa x))
  obtain ⟨hup, hfp, Dp, hDp, hWp, hEp⟩ :=
    bounded_configSignedPathLaplace_physical_weak_form (N := N) (M := M)
      hW hWbound hRate hF.ennreal_ofReal ENNReal.ofReal_ne_top hFpb
      (lintegral_ofReal_terminal_ne_top hFi)
  obtain ⟨hum, hfm, Dm, hDm, hWm, hEm⟩ :=
    bounded_configSignedPathLaplace_physical_weak_form (N := N) (M := M)
      hW hWbound hRate hF.neg.ennreal_ofReal ENNReal.ofReal_ne_top hFmb
      (lintegral_ofReal_terminal_ne_top hFi.neg)
  change MemLp up 2 volume at hup
  change MemLp um 2 volume at hum
  change MemLp fp 2 volume at hfp
  change MemLp fm 2 volume at hfm
  have hfae : f =ᵐ[volume] fp - fm := ae_of_all _ fun x ↦ by
    change F (labeledPositions x) = (ENNReal.ofReal (F (labeledPositions x))).toReal -
      (ENNReal.ofReal (-F (labeledPositions x))).toReal
    simp only [ENNReal.toReal_ofReal']
    by_cases h : 0 ≤ F (labeledPositions x)
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' := le_of_not_ge h
      rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  let Du (i : I) := Dp i - Dm i
  have hu : MemLp u 2 volume := hup.sub hum
  have hf : MemLp f 2 volume := (memLp_congr_ae hfae).2 (hfp.sub hfm)
  have hDu (i : I) : MemLp (Du i) 2 volume := (hDp i).sub (hDm i)
  have hWu : HasWeakPartials u Du := hasWeakPartials_sub_memLp hup hum hDp hDm hWp hWm
  refine ⟨hu, hf, Du, hDu, hWu, ?_⟩
  intro v Dv hv hDv hWv
  have hFp : hf.toLp f = hfp.toLp fp - hfm.toLp fm :=
    (hf.toLp_congr (hfp.sub hfm) hfae).trans (hfp.toLp_sub hfm)
  have hMass : hu.toLp u = hup.toLp up - hum.toLp um := hup.toLp_sub hum
  have hGrad (i : I) : (hDu i).toLp (Du i) = (hDp i).toLp (Dp i) - (hDm i).toLp (Dm i) :=
    (hDp i).toLp_sub (hDm i)
  let V (x : X) := W (labeledPositions x)
  have hV : Measurable V := hW.comp continuous_labeledPositions.measurable
  have hVb (x : X) : |V x| ≤ B := hWbound _
  have hPot : (∫ x, V x * u x * v x) =
      (∫ x, V x * up x * v x) - (∫ x, V x * um x * v x) := by
    rw [← integral_sub (integrable_cutoff_mul hV hVb hup hv) (integrable_cutoff_mul hV hVb hum hv)]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change V x * (up x - um x) * v x = V x * up x * v x - V x * um x * v x
      ring
  change (1 / 2 : ℝ) * (∑ i, ⟪(hDu i).toLp (Du i), (hDv i).toLp (Dv i)⟫_ℝ) +
    (∫ x, V x * u x * v x) + rate * ⟪hu.toLp u, hv.toLp v⟫_ℝ = ⟪hf.toLp f, hv.toLp v⟫_ℝ
  simp_rw [hGrad, hPot, hMass, hFp, inner_sub_left]
  rw [Finset.sum_sub_distrib, mul_sub, mul_sub]
  have hp := hEp hv hDv hWv
  have hm := hEm hv hDv hWv
  change (1 / 2 : ℝ) * (∑ i, ⟪(hDp i).toLp (Dp i), (hDv i).toLp (Dv i)⟫_ℝ) +
    (∫ x, V x * up x * v x) + rate * ⟪hup.toLp up, hv.toLp v⟫_ℝ =
    ⟪hfp.toLp fp, hv.toLp v⟫_ℝ at hp
  change (1 / 2 : ℝ) * (∑ i, ⟪(hDm i).toLp (Dm i), (hDv i).toLp (Dv i)⟫_ℝ) +
    (∫ x, V x * um x * v x) + rate * ⟪hum.toLp um, hv.toLp v⟫_ℝ =
    ⟪hfm.toLp fm, hv.toLp v⟫_ℝ at hm
  linarith only [hp, hm]

private theorem exists_zeroTrapGraph_of_weakPartials {u : X → ℝ} {Du : I → X → ℝ}
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hWu : HasWeakPartials u Du)
    (hanti : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x)) :
    ∃ z : Graph, J z = hu.toLp u ∧
      ∀ i, weakGraphDerivative i z = (hDu i).toLp (Du i) := by
  let U : ConfigurationL2 N M := hu.toLp u
  let G (i : I) : ConfigurationL2 N M := (hDu i).toLp (Du i)
  let z₀ : OscillatorHilbertSpace N M := WithLp.toLp 2 (U, WithLp.toLp 2 (WithLp.toLp 2 G, 0))
  have hz : z₀ ∈ oscillatorHilbertGraph N M 0 0 := by
    change (U, (G, 0)) ∈ oscillatorGraph (N := N) (M := M) 0 0
    refine ⟨?_, ?_, ?_⟩
    · intro i φ hφ hc
      have hi := (hWu.congr hu.coeFn_toLp) i φ hφ hc
      change (∫ x, U x * fderiv ℝ φ x (EuclideanSpace.basisFun I ℝ i)) =
        -(∫ x, G i x * φ x)
      refine hi.trans (congrArg Neg.neg ?_)
      apply integral_congr_ae
      filter_upwards [(hDu i).coeFn_toLp] with x hx
      change G i x = Du i x at hx
      rw [hx]
    · have hzero : (⇑(0 : ConfigurationL2 N M)) =ᵐ[volume] 0 := Lp.coeFn_zero ℝ 2 volume
      filter_upwards [hzero] with x hx
      change (0 : ConfigurationL2 N M) x = 0 at hx
      change (0 : ConfigurationL2 N M) x = Real.sqrt (oscillatorWeight 0 0 x) * U x
      rw [hx]
      simp [oscillatorWeight]
    · intro p
      have hpre := (relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp
      filter_upwards [hpre, hu.coeFn_toLp, hanti p] with x hprex hx hsign
      change U (relabel p x) = u (relabel p x) at hprex
      change U x = u x at hx
      change u (relabel p x) = permutationSign p * u x at hsign
      change U (relabel p x) = permutationSign p * U x
      rw [hprex, hx, hsign]
  let z : Graph := ⟨z₀, hz⟩
  exact ⟨z, rfl, fun _ ↦ rfl⟩

attribute [local irreducible] oscillatorHilbertState in
private theorem zeroTrap_readback_weak_equation
    {u : X → ℝ} {Du : I → X → ℝ} (hu : MemLp u 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (W : X → ℝ) (rate : ℝ)
    (b : ConfigurationL2 N M) (z y : Graph)
    (hstate : J z = hu.toLp u)
    (hgrad : ∀ i, weakGraphDerivative i z = (hDu i).toLp (Du i))
    (heq : (1 / 2 : ℝ) * (∑ i : I, ⟪(hDu i).toLp (Du i), weakGraphDerivative i y⟫_ℝ) +
      (∫ x, W x * u x * J y x) + rate * ⟪hu.toLp u, J y⟫_ℝ = ⟪b, J y⟫_ℝ) :
    (1 / 2 : ℝ) * (∑ i : I, ⟪weakGraphDerivative i z, weakGraphDerivative i y⟫_ℝ) +
      (∫ x, W x * J z x * J y x) + rate * ⟪J z, J y⟫_ℝ = ⟪b, J y⟫_ℝ := by
  have hpot :
      (∫ x, W x * J z x * J y x) =
        ∫ x, W x * u x * J y x := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hstate, hx]
  simp_rw [hgrad, hpot, hstate]
  exact heq

private theorem exists_path_graph_from_weak_tests {u f : X → ℝ} {Du : I → X → ℝ}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hWu : HasWeakPartials u Du) (W : X → ℝ) (rate : ℝ)
    (hanti : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x))
    (hEq : ∀ y : Graph,
      (1 / 2 : ℝ) * (∑ i : I, ⟪(hDu i).toLp (Du i), weakGraphDerivative i y⟫_ℝ) +
        (∫ x, W x * u x * J y x) + rate * ⟪hu.toLp u, J y⟫_ℝ = ⟪hf.toLp f, J y⟫_ℝ) :
    ∃ z : Graph, J z = hu.toLp u ∧ ∀ y : Graph,
      (1 / 2 : ℝ) * (∑ i : I, ⟪weakGraphDerivative i z, weakGraphDerivative i y⟫_ℝ) +
        (∫ x, W x * J z x * J y x) + rate * ⟪J z, J y⟫_ℝ = ⟪hf.toLp f, J y⟫_ℝ := by
  have hGraph := @exists_zeroTrapGraph_of_weakPartials N M u Du hu hDu hWu hanti
  obtain ⟨z, hstate, hgrad⟩ := hGraph
  exact ⟨z, hstate, fun y =>
    zeroTrap_readback_weak_equation hu hDu W rate (hf.toLp f) z y hstate hgrad (hEq y)⟩

private theorem zeroTrap_hasWeakPartials (y : Graph) :
    HasWeakPartials (J y) (fun i ↦ weakGraphDerivative i y) :=
  (show oscillatorHilbertData N M y ∈ oscillatorGraph 0 0 from y.property).1

attribute [local irreducible] configRealSignedPathLaplace oscillatorHilbertState in
/-- A separately antisymmetric a.e. path transform gives the actual bounded
weak solver on the zero-trap Hilbert graph. Its derivatives are the ordinary
weak derivatives and its state is the literal path transform. -/
theorem bounded_configRealSignedPathLaplace_physical_graph
    {W F : Z → ℝ} (hW : Measurable W) {B rate : ℝ} (hWbound : ∀ x, |W x| ≤ B)
    (hRate : B < rate) (hF : Measurable F) {A : ℝ} (hFa : ∀ x, |F x| ≤ A)
    (hFi : Integrable F) :
    let u (x : X) := configRealSignedPathLaplace (L := N + M) W F rate (labeledPositions x)
    let f (x : X) := F (labeledPositions x)
    (∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x)) →
    ∃ hu : MemLp u 2 volume, ∃ hf : MemLp f 2 volume, ∃ z : Graph,
      J z = hu.toLp u ∧ ∀ y : Graph,
        (1 / 2 : ℝ) * (∑ i : I, ⟪weakGraphDerivative i z, weakGraphDerivative i y⟫_ℝ) +
          (∫ x, W (labeledPositions x) * J z x * J y x) + rate * ⟪J z, J y⟫_ℝ =
          ⟪hf.toLp f, J y⟫_ℝ := by
  intro u f hanti
  have hwform := bounded_configRealSignedPathLaplace_physical_weak_form (N := N) (M := M)
    hW hWbound hRate hF hFa hFi
  rcases hwform with ⟨hu, hf, Du, hDu, hWu, hEq⟩
  refine ⟨hu, hf, exists_path_graph_from_weak_tests hu hf hDu hWu
    (fun x => W (labeledPositions x)) rate hanti ?_⟩
  intro y
  have hy := zeroTrap_hasWeakPartials y
  simpa only [Lp.toLp_coeFn] using
    (hEq (Lp.memLp (J y)) (fun i ↦ Lp.memLp (weakGraphDerivative i y)) hy)

end C187.PassB
