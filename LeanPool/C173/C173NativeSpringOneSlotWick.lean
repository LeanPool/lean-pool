/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringOriginalFinitePair
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # C173 Native Spring One Slot Wick -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

private theorem occurrence_replicate {I : Type} (x : I → ℝ) (s : I) (n : ℕ) :
    C173.Call29.occurrenceProduct x (List.replicate n s) = x s ^ n := by
  induction n with
  | zero => simp [C173.Call29.occurrenceProduct]
  | succ n ih => rw [List.replicate_succ, C173.Call29.occurrenceProduct, ih, pow_succ']

/-- One disjoint covariance gap kills the whole centered bridge-square
witness against any power of a single observation, at its actual law. -/
theorem actual_spring_one_slot_centered_square
    {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I} {C : Matrix I I ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (u v s : I) (n : ℕ) (huv : C u v = 0) (hus : C u s = 0) :
    (∫ w, (X w u ^ 2-C u u) * (X w v ^ 2-C v v) * X w s ^ n ∂P) = 0 := by
  let l := List.replicate n s
  have hZ (j : I) (hj : j ∈ l) : C u j = 0 := by
    rw [List.eq_of_mem_replicate hj]
    exact hus
  have hZ₂ (j : I) (hj : j ∈ v::v::l) : C u j = 0 := by
    simp only [List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    · exact huv
    · exact huv
    · exact hZ j hj
  have h₀ := actual_spring_absent_probe_centered_square hC hX u l hZ
  have h₂ := actual_spring_absent_probe_centered_square hC hX u (v::v::l) hZ₂
  simp only [l, occurrence_replicate] at h₀
  have e₂ : (∫ w, (X w u ^ 2-C u u) * (X w v ^ 2 * X w s ^ n) ∂P) = 0 := by
    simpa only [l, C173.Call29.occurrenceProduct, occurrence_replicate, pow_two, mul_assoc] using h₂
  let f (w : Ω) := (X w u ^ 2-C u u) * (X w v ^ 2 * X w s ^ n)
  let g (w : Ω) := (X w u ^ 2-C u u) * X w s ^ n
  have hg : Integrable g P := by
    dsimp only [g]
    simp_rw [sub_mul]
    exact (by simpa only [C173.Call29.occurrenceProduct, l, occurrence_replicate, pow_two,
      mul_assoc]
      using (actual_spring_gaussian_occurrence hC hX (u::u::l)).1 :
      Integrable (fun w => X w u ^ 2 * X w s ^ n) P).sub
      (by simpa only [l, occurrence_replicate] using
        ((actual_spring_gaussian_occurrence hC hX l).1.const_mul (C u u)))
  have hf : Integrable f P := by
    dsimp only [f]
    simp_rw [sub_mul]
    exact (by simpa only [C173.Call29.occurrenceProduct, l, occurrence_replicate, pow_two,
      mul_assoc]
      using (actual_spring_gaussian_occurrence hC hX (u::u::v::v::l)).1 :
      Integrable (fun w => X w u ^ 2 * (X w v ^ 2 * X w s ^ n)) P).sub
      (by simpa only [C173.Call29.occurrenceProduct, l, occurrence_replicate, pow_two,
        mul_assoc] using
         ((actual_spring_gaussian_occurrence hC hX (v::v::l)).1.const_mul (C u u)))
  calc
    _ = ∫ w, f w-(C v v) * g w ∂P := by
      apply integral_congr_ae
      filter_upwards with w
      dsimp only [f, g]
      ring
    _ = _ := by rw [integral_sub hf (hg.const_mul _), integral_const_mul, e₂, h₀, mul_zero,
      sub_self]

/-- On the actual original harmonic sixteen-site observed window, the
true bridge-square witness annihilates every single-date power. No
hypothesis on the measured Gaussian covariance is added. -/
theorem actual_original_harmonic_bridge_one_slot
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r s : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) (n : ℕ) :
    let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    (∫ w, W w * Y s w ^ n ∂P) = 0 := by
  let d : Fin 7 → Horizon (H : ℝ) := ![a, b, c, p, q, r, s]
  let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
  let f (j : Fin 7) := Y (d j)
  let t (j : Fin 7) : ℝ := d j
  obtain ⟨g, cv⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT path hind hH d
  have hm (j : Fin 7) : (∫ w, f j w ∂P) = 0 :=
    actual_bright_finite_window_mean_zero G h16 hα hκ hT path hind hH d j
  let I := Fin 2 ⊕ Fin 7
  let A (w : Ω) : I → ℝ :=
    Sum.elim (fun j : Fin 2 => if j=0 then U w else V w) (fun j => f j w)
  let X (w : Ω) := WithLp.toLp 2 (A w)
  have gA : HasGaussianLaw A P :=
    actual_bright_bridge_augmented_gaussian α t f 0 1 2 3 4 5 g
  have gX : HasGaussianLaw X P :=
    gA.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  have mi (j : Fin 7) : Integrable (f j) P := (g.eval j).integrable
  have mX (j : I) : (∫ w, X w j ∂P) = 0 := by
    cases j with
    | inl j =>
      fin_cases j
      · exact measured_bright_bridge_mean_zero α t f 0 1 2 mi hm
      · exact measured_bright_bridge_mean_zero α t f 3 4 5 mi hm
    | inr j => exact hm j
  let C := Matrix.of (fun i j : I => cov[fun w => X w i, fun w => X w j;P])
  have hCV : ∀ i j, cov[f i, f j;P] = brightOUCovariance α T (t i) (t j) := cv
  have h2 (j : Fin 7) : MemLp (f j) 2 P := (g.eval j).memLp_two
  obtain ⟨hC, hX⟩ := actual_centered_gaussian_covariance_seat X gX mX
  change C.PosSemidef at hC
  change HasLaw X (multivariateGaussian 0 C) P at hX
  let i : I := Sum.inl 0
  let j : I := Sum.inl 1
  let k : I := Sum.inr 6
  have hij : C i j = 0 :=
    measured_bright_bridge_pair_orthogonal α T t f 0 1 2 3 4 5 h2 hCV hab hbc hsep hpq hqr
  have hji : C j i = 0 := (covariance_comm _ _).trans hij
  have hii : C i i = Var[U;P] := covariance_self (gA.eval i).aemeasurable
  have hjj : C j j = Var[V;P] := covariance_self (gA.eval j).aemeasurable
  have hU : C i k = brightBridgeCovariance α T a b c s :=
    measured_bright_bridge_covariance α T t f 0 1 2 6 h2 hCV
  have hV : C j k = brightBridgeCovariance α T p q r s :=
    measured_bright_bridge_covariance α T t f 3 4 5 6 h2 hCV
  have hd : C i k * C j k = 0 := by
    rw [hU, hV]
    exact bright_bridge_covariance_disjoint α T hab hbc hsep hpq hqr (s : ℝ)
  rcases mul_eq_zero.mp hd with hz|hz
  · have h := actual_spring_one_slot_centered_square hC hX i j k n hij hz
    rw [hii, hjj] at h
    exact h
  · have h := actual_spring_one_slot_centered_square hC hX j i k n hji hz
    rw [hii, hjj] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with w
    change (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P]) * Y s w ^ n =
      (V w ^ 2-Var[V;P]) * (U w ^ 2-Var[U;P]) * Y s w ^ n
    ring

end C173.SpringBridge
