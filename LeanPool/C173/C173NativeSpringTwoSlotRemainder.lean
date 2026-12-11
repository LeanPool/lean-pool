/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringVanishingRemainders
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Two Slot Remainder -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

private theorem first_of_choose {I : Type} (l : List I) (p : I × List I)
    (hp : p ∈ C173.Call17.chooseOne l) : p.1 ∈ l := by
  induction l generalizing p with
  | nil => simp [C173.Call17.chooseOne] at hp
  | cons j l ih =>
    simp only [C173.Call17.chooseOne, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl|⟨q, hq, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q hq)

private theorem replicate_product {I : Type} (X : I → ℝ) (s t : I) (m n : ℕ) :
    Call29.occurrenceProduct X (List.replicate m s ++ List.replicate n t) = X s ^ m * X t ^ n := by
  have hs (j : I) (k : ℕ) : Call29.occurrenceProduct X (List.replicate k j) = X j ^ k := by
    induction k with
    | zero => simp [Call29.occurrenceProduct]
    | succ k ih => rw [List.replicate_succ, Call29.occurrenceProduct, ih, pow_succ']
  induction m with
  | zero => simp only [List.replicate_zero, List.nil_append, hs, pow_zero, one_mul]
  | succ m ih => rw [List.replicate_succ, List.cons_append, Call29.occurrenceProduct, ih,
    pow_succ', mul_assoc]

/-- If one native centered probe is absent from every bright slot and
from the other probe, the entire centered pair annihilates the original
measurement polynomial. This also covers arbitrary endpoint powers. -/
theorem actual_spring_absent_pair_occurrence_zero
    {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I} {C : Matrix I I ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (u v : I) (l : List I)
    (hUV : C u v = 0) (hA : ∀ j ∈ l, C u j = 0) :
    (∫ w, (X w u ^ 2-C u u) * (X w v ^ 2-C v v)*
        Call29.occurrenceProduct (fun j => X w j) l ∂P) = 0 := by
  let M := C173.gaussianOccurrenceMoment 0 C
  have hpair (q : List I) (hQ : ∀ j ∈ q, C u j = 0) : M (u::u::q) = C u u * M q := by
    unfold M
    rw [C173.gaussian_occurrence_moment_recurrence 0 hC u (u::q)]
    simp only [PiLp.zero_apply, zero_mul, zero_add, C173.Call17.chooseOne, List.map_cons,
      List.sum_cons, List.map_map, add_eq_left]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    change C u p.1 * C173.gaussianOccurrenceMoment 0 C (u :: p.2) = 0
    rw [hQ p.1 (first_of_choose q p hp), zero_mul]
  have hV (j : I) (hj : j ∈ v::v::l) : C u j = 0 := by
    simp only [List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    · exact hUV
    · exact hUV
    · exact hA j hj
  have e := (actual_spring_centered_pair_occurrence hC hX u v l).2
  change _ = M (u::u::v::v::l)-C u u * M (v::v::l)-C v v * M (u::u::l) + C u u * C v v * M l at e
  rw [e, hpair (v::v::l) hV, hpair l hA]
  ring

/-- The exact two-time remainder pairings on the original stationary
harmonic observed window: bidegree (1,1) always vanishes; an arbitrary
power product vanishes if its first date is outside both probes. -/
theorem actual_original_harmonic_bridge_two_time_remainders
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r s t : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let Y (v : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) v
    let U := measuredBrightBridge α (fun v : Horizon (H : ℝ) => (v : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun v : Horizon (H : ℝ) => (v : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    (∫ w, W w * (Y s w * Y t w) ∂P) = 0 ∧
    (brightBridgeCovariance α T a b c s = 0 → brightBridgeCovariance α T p q r s = 0 →
      ∀ m n : ℕ, (∫ w, W w * (Y s w ^ m * Y t w ^ n) ∂P) = 0) := by
  let d : Fin 8 → Horizon (H : ℝ) := ![a, b, c, p, q, r, s, t]
  let Y (v : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) v
  let U := measuredBrightBridge α (fun v : Horizon (H : ℝ) => (v : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun v : Horizon (H : ℝ) => (v : ℝ)) Y p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let f (j : Fin 8) := Y (d j)
  let time (j : Fin 8) : ℝ := d j
  obtain ⟨g, cv⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT path hind hH d
  have hm (j : Fin 8) : (∫ w, f j w ∂P) = 0 :=
    actual_bright_finite_window_mean_zero G h16 hα hκ hT path hind hH d j
  let I := Fin 2 ⊕ Fin 8
  let A (w : Ω) : I → ℝ :=
    Sum.elim (fun j : Fin 2 => if j=0 then U w else V w) (fun j => f j w)
  let X (w : Ω) := WithLp.toLp 2 (A w)
  have gA : HasGaussianLaw A P :=
    actual_bright_bridge_augmented_gaussian α time f 0 1 2 3 4 5 g
  have gX : HasGaussianLaw X P :=
    gA.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  have mi (j : Fin 8) : Integrable (f j) P := (g.eval j).integrable
  have mX (j : I) : (∫ w, X w j ∂P) = 0 := by
    cases j with
    | inl j =>
      fin_cases j
      · exact measured_bright_bridge_mean_zero α time f 0 1 2 mi hm
      · exact measured_bright_bridge_mean_zero α time f 3 4 5 mi hm
    | inr j => exact hm j
  let C := Matrix.of (fun i j : I => cov[fun w => X w i, fun w => X w j;P])
  have hCV : ∀ i j, cov[f i, f j;P] = brightOUCovariance α T (time i) (time j) := cv
  have hL (j : Fin 8) : MemLp (f j) 2 P := (g.eval j).memLp_two
  obtain ⟨hC, hX⟩ := actual_centered_gaussian_covariance_seat X gX mX
  change C.PosSemidef at hC
  change HasLaw X (multivariateGaussian 0 C) P at hX
  let i : I := Sum.inl 0
  let j : I := Sum.inl 1
  let k : I := Sum.inr 6
  let e : I := Sum.inr 7
  have hij : C i j = 0 :=
    measured_bright_bridge_pair_orthogonal α T time f 0 1 2 3 4 5 hL hCV hab hbc hsep hpq hqr
  have hji : C j i = 0 := (covariance_comm _ _).trans hij
  have hii : C i i = Var[U;P] := covariance_self (gA.eval i).aemeasurable
  have hjj : C j j = Var[V;P] := covariance_self (gA.eval j).aemeasurable
  have hu (q : Fin 8) : C i (Sum.inr q) = brightBridgeCovariance α T a b c (time q) :=
    measured_bright_bridge_covariance α T time f 0 1 2 q hL hCV
  have hv (bLabel : Fin 8) : C j (Sum.inr bLabel) = brightBridgeCovariance α T p q r (time
    bLabel) := by
    exact measured_bright_bridge_covariance α T time f 3 4 5 bLabel hL hCV
  change (∫ w, W w * (Y s w * Y t w) ∂P) = 0 ∧ _
  refine ⟨?_, ?_⟩
  · have h := actual_spring_linear_pair_zero hC hX i j k e hij hji
    rw [hii, hjj] at h
    exact h
  · intro hUs hVs m n
    let L := List.replicate m k ++ List.replicate n e
    have hUK : C i k = 0 := (hu 6).trans hUs
    have hVK : C j k = 0 := (hv 6).trans hVs
    have hz : C i e * C j e = 0 := by
      rw [show C i e = brightBridgeCovariance α T a b c (t : ℝ) from hu 7,
        show C j e = brightBridgeCovariance α T p q r (t : ℝ) from hv 7]
      exact bright_bridge_covariance_disjoint α T hab hbc hsep hpq hqr (t : ℝ)
    have hh (l : I) (hl : l ∈ L) : l=k ∨ l=e := by
      rcases List.mem_append.mp hl with h|h
      · exact Or.inl (List.eq_of_mem_replicate h)
      · exact Or.inr (List.eq_of_mem_replicate h)
    rcases mul_eq_zero.mp hz with zu|zv
    · have h := actual_spring_absent_pair_occurrence_zero hC hX i j L hij (fun l hl => by
        rcases hh l hl with rfl|rfl
        · exact hUK
        · exact zu)
      rw [hii, hjj] at h
      simp only [L, replicate_product] at h
      exact h
    · have h := actual_spring_absent_pair_occurrence_zero hC hX j i L hji (fun l hl => by
        rcases hh l hl with rfl|rfl
        · exact hVK
        · exact zv)
      rw [hii, hjj] at h
      simp only [L, replicate_product] at h
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards with w
      change (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P]) * (Y s w ^ m * Y t w ^ n) =
        (V w ^ 2-Var[V;P]) * (U w ^ 2-Var[U;P]) * (Y s w ^ m * Y t w ^ n)
      ring

end C173.SpringBridge
