/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.UniformCommutingCircleDecomposition
public import LeanPool.OrdinaryChowla.Terminal.Native
public import LeanPool.OrdinaryChowla.Vertical.Central
public import LeanPool.OrdinaryChowla.Vertical.Circle
public import LeanPool.OrdinaryChowla.Vertical.Test
import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous central frequency extraction for separated blocks -/

@[expose] public section
noncomputable section

/-! ## A polynomial-size Fejér expansion on a fixed-dimensional central torus

The frequencies and the indexing set work simultaneously for all
observables with the prescribed bounds. Each summand inherits every
equivariance commuting with the torus action.
-/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

/-- Frequency height allowing the error to be shared among the coordinates. -/
def height (d : ℕ) (O δ : ℝ) := cap O (δ / (d + 1))

theorem height_pos (d : ℕ) {O δ : ℝ} (h : 0 ≤ O) (hδ : 0 < δ) :
    0 < height d O δ := cap_pos h (by positivity)

/-- The frequency bound is cubic in the Lipschitz constant, the orbit
speed, and the inverse tolerance. The number of summands is at most
the frequency bound raised to twice the torus dimension. -/
theorem torus (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (ν : J → ι → ℤ) (V : J → (X → ℂ) → X → ℂ),
        (Fintype.card J : ℝ) ≤
          (height (Fintype.card ι) (L * (D : ℝ)) δ) ^ (2 * Fintype.card ι) ∧
        (∀ j i, |(ν j i : ℝ)| ≤ height (Fintype.card ι) (L * (D : ℝ)) δ) ∧
        ∀ f : X → ℂ, LipschitzWith L f → (∀ y, ‖f y‖ ≤ 1) →
          (∀ j, LipschitzWith L (V j f) ∧ ∀ y, ‖V j f y‖ ≤ 1) ∧
          (∀ j i (t : Angle) y, V j f ((A i).act t y) = character (ν j i • t) * V j f y) ∧
          (∀ (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
            (∀ y, f (g y) = z * f y) → ∀ j y, V j f (g y) = z * V j f y) ∧
          ∀ y, ‖(∑ j, V j f y) - f y‖ ≤ δ := by
  classical
  let s := (univ : Finset ι).toList
  have hs : s.length = Fintype.card ι := by simp [s]
  have hi (i : ι) : ∃ t : Fin s.length, s.get t = i :=
    List.mem_iff_get.mp (by simp [s])
  choose u hu using hi
  let O := (L : ℝ) * D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (s.length + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N, hN, hcut, hcap⟩ := exists_fejer_cutoff hO hε
  have hmax : (N : ℝ) ≤ height (Fintype.card ι) O δ := by rw [←hs]; exact hcap
  let J := Fin s.length → FejerChoice N
  let ν (j : J) (i : ι) := -(j (u i) : ℤ)
  let V (j : J) := iteratedCircleComponent N A s (fun r => (j r : ℤ))
  refine ⟨J, inferInstance, ν, V, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (card_fejerChoices N s.length)).trans ?_
    rw [Nat.cast_pow, hs]
    exact pow_le_pow_left₀ (Nat.cast_nonneg N) hmax _
  · intro j i
    have h : |(j (u i) : ℤ)| < (N : ℤ) := abs_lt_of_mem_fejerFrequencies (j (u i)).property
    simp only [ν, Int.cast_neg, abs_neg]
    exact (show |((j (u i) : ℤ) : ℝ)| ≤ N by exact_mod_cast h.le).trans hmax
  · intro f hf hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      refine ⟨iteratedCircleComponent_lipschitz hN A s _ hf, ?_⟩
      have h := iteratedCircleComponent_norm_le hN A s (fun r => (j r : ℤ)) (B:=1)
        (f:=f) (by simpa using hb)
      simpa only [NNReal.coe_one] using h
    · intro j i t x
      have h := iteratedCircleComponent_character N A s (fun r => (j r : ℤ))
        (fun i _ j _ => hc i j) f (u i) t x
      rw [hu i] at h
      exact h
    · intro g z hg hz j
      exact iteratedCircleComponent_equivariant N A s _ g z (fun i _ => hg i) hz
    · intro y
      have hη : 0 < ε / (2 * (O + 1)) := by positivity
      unfold V
      rw [← iteratedCircleSmooth_eq_sum hN A s hf y]
      refine (iteratedCircleSmooth_orbit_error hN A s hf hη
        (fun i _ => hd i) y).trans ?_
      refine (mul_le_mul_of_nonneg_left (fejer_error_le_of_cutoff hO hε hN hcut)
        (Nat.cast_nonneg _)).trans ?_
      unfold ε
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

end Chowla.Vertical

end

/-! ## Common torus frequency on weighted subintervals -/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι Ω V J : Type*} [Fintype J]

/-- Uniform approximation of a test only costs its error times the
total mass. Individual weights may be arbitrarily large. -/
theorem weighted_component (S : Finset Ω) (w u : Ω → ℂ) (v : J → Ω → ℂ)
    {δ B M : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hM : 0 < M)
    (hm : (Fintype.card J : ℝ) ≤ M) (hw : ∑ i ∈ S, ‖w i‖ ≤ B)
    (he : ∀ i ∈ S, ‖(∑ j, v j i) - u i‖ ≤ δ / 2)
    (hc : δ * B ≤ ‖∑ i ∈ S, w i * u i‖) :
    ∃ j, δ * B / (2 * M) ≤ ‖∑ i ∈ S, w i * v j i‖ := by
  let r := fun j => ∑ i ∈ S, w i * v j i
  have he' : ‖(∑ j, r j) - ∑ i ∈ S, w i * u i‖ ≤ B * (δ / 2) := by
    unfold r
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ δ / 2))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
  have hr : δ * B / 2 ≤ ∑ j, ‖r j‖ := by
    have h := norm_le_norm_add_norm_sub (∑ j, r j) (∑ i ∈ S, w i * u i)
    linarith only [h, hc, he', norm_sum_le univ r]
  have hn : (univ : Finset J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hr
    exact (not_lt_of_ge hr) (by positivity)
  have hsmall : (∑ _j : J, δ * B / (2 * M)) ≤ δ * B / 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ δ * B / (2 * M))).trans_eq ?_
    field_simp
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le hn (hsmall.trans hr)
  exact ⟨j, hj⟩

theorem large_colour [Fintype V] [Nonempty V] (c : V → J) {M : ℝ}
    (hm : (Fintype.card J : ℝ) ≤ M) :
    ∃ (j : J) (W : Finset V), W.Nonempty ∧ (Fintype.card V : ℝ) ≤ M * W.card ∧
      ∀ t ∈ W, c t = j := by
  classical
  have hJ : Nonempty J := Nonempty.map c inferInstance
  let w := fun j => univ.filter (fun t => c t = j)
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => (w j).card) univ_nonempty
  have hs : Fintype.card V ≤ Fintype.card J * (w j).card := calc
    Fintype.card V = ∑ t : V, (1 : ℕ) := by simp
    _ = ∑ i : J, ∑ _ ∈ w i, (1 : ℕ) :=
      (sum_fiberwise_of_maps_to (fun v _ => mem_univ (c v)) _).symm
    _ ≤ ∑ _i : J, (w j).card := sum_le_sum fun i hi => by simpa using hj i hi
    _ = _ := by simp
  have hn : (w j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at hs
    exact Fintype.card_pos.not_ge hs
  refine ⟨j, w j, hn, ?_, fun t ht => (mem_filter.mp ht).2⟩
  have hreal : (Fintype.card V : ℝ) ≤ (Fintype.card J : ℝ) * (w j).card := by exact_mod_cast hs
  exact hreal.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

variable [Fintype ι] [PseudoMetricSpace X] [Fintype V] [Nonempty V]

/-- Bound on the number of modes in the truncated expansion. -/
def count (d : ℕ) (O δ : ℝ) := (height d O (δ / 2)) ^ (2 * d)

/-- Each vertex can carry its own weighted interval, orbit and
observable. Both extraction costs are explicit, independent of the
number of vertices and of the number of points on an interval. -/
theorem common_frequency (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (B : V → ℝ) (hB : ∀ v, 0 < B v)
    (S : V → Finset Ω) (w : V → Ω → ℂ) (x : V → Ω → X)
    (F : V → X → ℂ) (hl : ∀ v, LipschitzWith L (F v)) (hb : ∀ v y, ‖F v y‖ ≤ 1)
    (hw : ∀ v, ∑ i ∈ S v, ‖w v i‖ ≤ B v)
    (hu : ∀ v, δ * B v ≤ ‖∑ i ∈ S v, w v i * F v (x v i)‖) :
    ∃ (ν : ι → ℤ) (W : Finset V) (G : V → X → ℂ),
      W.Nonempty ∧ (Fintype.card V : ℝ) ≤ count (Fintype.card ι) (L * (D : ℝ)) δ * W.card ∧
      (∀ i, |(ν i : ℝ)| ≤ height (Fintype.card ι) (L * (D : ℝ)) (δ / 2)) ∧
      (∀ v, LipschitzWith L (G v) ∧ ∀ y, ‖G v y‖ ≤ 1) ∧
      (∀ v i (t : Angle) y, G v ((A i).act t y) = character (ν i • t) * G v y) ∧
      (∀ v (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
        (∀ y, F v (g y) = z * F v y) → ∀ y, G v (g y) = z * G v y) ∧
      ∀ v ∈ W, δ * B v / (2 * count (Fintype.card ι) (L * (D : ℝ)) δ) ≤
        ‖∑ i ∈ S v, w v i * G v (x v i)‖ := by
  obtain ⟨J, inst, ν, U, hcard, hfreq, hU⟩ := torus A hc hd L (show 0 < δ / 2 by positivity)
  let R := count (Fintype.card ι) (L * (D : ℝ)) δ
  have hR : 0 < R := pow_pos (height_pos _ (mul_nonneg L.coe_nonneg D.coe_nonneg)
    (by positivity : 0 < δ / 2)) _
  have hgood (v : V) := hU (F v) (hl v) (hb v)
  have pick (v : V) : ∃ j : J, δ * B v / (2 * R) ≤
      ‖∑ i ∈ S v, w v i * U j (F v) (x v i)‖ :=
    weighted_component (S v) (w v) (fun i => F v (x v i))
      (fun j i => U j (F v) (x v i)) hδ (hB v) hR hcard (hw v)
      (fun i _ => (hgood v).2.2.2 (x v i)) (hu v)
  choose c hchoose using pick
  obtain ⟨j, W, hn, hm, hconst⟩ := large_colour c hcard
  exact ⟨ν j, W, fun v => U j (F v), hn, hm, hfreq j, fun v => (hgood v).1 j,
    fun v => (hgood v).2.1 j, fun v g z hg hz => (hgood v).2.2.1 g z hg hz j,
    fun v hv => hconst v hv ▸ hchoose v⟩

end Chowla.Vertical

end

/-! ## Selecting a common component of native interval tests -/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {u : ℕ}
  {p q T U M : ℝ} {f : Word} {J : Type*} [Fintype J]

theorem mass_bound (D : Scene) (u : ℕ) :
    (∑ n ∈ Ico u (u + D.h), ‖(Band.F D.S (Band.mark D.U) D.j n : ℂ)‖) ≤ D.massAt u := by
  apply sum_le_sum
  intro n _
  rw [Complex.norm_real, Real.norm_eq_abs, Band.F, mul_assoc, mul_comm (Band.mark D.U n),
    abs_mul, ← weight, abs_of_nonneg (weight_nonneg D.S D.U D.j n)]
  exact mul_le_of_le_one_left (weight_nonneg ..) (Law.abs_L n)

theorem large_component (hd : 0 < D.h) (ht : 1 ≤ T) (hm : 0 < M)
    (hj : (Fintype.card J : ℝ) ≤ M) (hu : 2 * T * M ≤ U)
    (hl : D.Large T u f) (g : J → Word)
    (he : ∀ n, ‖(∑ j, g j n) - f n‖ ≤ 1 / (2 * T) / 2)
    (hs : ∀ j, Supported u D.h (g j)) (hb : ∀ j, UnitTest (g j)) :
    ∃ j, D.Large U u (g j) := by
  have ht' := zero_lt_one.trans_le ht
  have hδ : 0 < 1 / (2 * T) := by positivity
  have hB : 0 < 2 * (D.h : ℝ) := by positivity
  have heq : 1 / (2 * T) * (2 * D.h) = (D.h : ℝ) / T := by field_simp
  have h₁ : 1 / (2 * T) * (2 * D.h) ≤ D.sizeAt u f := by
    rw [heq, div_le_iff₀ ht', mul_comm]
    exact hl.corr
  obtain ⟨j, hj'⟩ := weighted_component (Ico u (u + D.h))
    (fun n => (Band.F D.S (Band.mark D.U) D.j n : ℂ)) f g hδ hB hm hj
      ((mass_bound D u).trans hl.mass) (fun n _ => he n) h₁
  refine ⟨j, hs j, hb j, hl.mass, ?_⟩
  rw [heq, div_div, div_le_iff₀ (by positivity), mul_comm, show T * (2 * M) =
    2 * T * M by ring] at hj'
  exact hj'.trans (mul_le_mul_of_nonneg_right hu (Scene.size_nonneg D u (g j)))

/-- Keep all cutoffs and periodic multipliers unchanged. The only
pigeonhole step is over the common list of frequencies. -/
theorem many_component (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many T (NativeTest G D.h p)) (hTU : T ≤ U) (hpq : p ≤ q)
    (hm : 0 < M) (hj : (Fintype.card J : ℝ) ≤ M) (hu : 2 * T * M ≤ U)
    (P : J → Nil G → Prop)
    (hv : ∀ t : Nil G, t.ComplexityLE p → t.normBound ≤ 1 →
      ∃ V : J → Nil G, (∀ j, (V j).ComplexityLE q ∧ (V j).normBound ≤ 1 ∧ P j (V j)) ∧
        ∀ x, ‖(∑ j, (V j).eval x) - t.eval x‖ ≤ 1 / (2 * T) / 2) :
    ∃ j : J, D.Many U (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t) := by
  classical
  have hT := zero_lt_one.trans_le h.one
  have hA : T * (univ : Finset J).card ≤ U := by
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_left hj hT.le).trans
      ((by nlinarith only [mul_pos hT hm] : T * M ≤ 2 * T * M).trans hu)
  have hm' := h.partition (F:=fun j u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t)
    hy hTU hA
  suffices H : ∀ u, D.X ≤ u → u < 2 * D.X → ∀ f, D.Large T u f → NativeTest G D.h p u f →
      ∃ j ∈ (univ : Finset J), ∃ g, (∃ t : Nil G, Native G D.h q u g t ∧ P j t) ∧
        D.Large U u g by
    obtain ⟨j, _, h'⟩ := hm' H
    exact ⟨j, h'⟩
  rintro u _ _ f hl ⟨t, ht⟩
  obtain ⟨V, hV, herr⟩ := hv t ht.complexity ht.norm
  obtain ⟨a, b, m, ha, hab, hb, hm₀, hmp, ψ, hψ, hψ', hf⟩ := ht.data
  let g (j : J) (n : ℕ) : ℂ := if n ∈ Ico a b then ψ n * (V j).eval (fun _ => n) else 0
  have hnorm (j : J) (n : ℕ) : ‖ψ n * (V j).eval (fun _ => n)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (((V j).norm_eval_le _).trans
      (by simpa using NNReal.coe_le_coe.mpr (hV j).2.1))
  have hs (j : J) : Supported u D.h (g j) := by
    intro n hn
    have h₁ : n ∈ Ico a b := by by_contra h₁; exact hn (ite_eq_right h₁)
    exact ⟨ha.trans (mem_Ico.mp h₁).1, (mem_Ico.mp h₁).2.trans_le hb⟩
  have hunit (j : J) : UnitTest (g j) := by
    intro n
    simp only [g]
    split
    · exact hnorm _ _
    · simp
  have he (n : ℕ) : ‖(∑ j, g j n) - f n‖ ≤ 1 / (2 * T) / 2 := by
    by_cases hn : n ∈ Ico a b
    · simp only [g, hf n, ite_eq_left hn, ← mul_sum, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (herr _)
    · simp only [g, hf n, ite_eq_right hn, sum_const_zero, sub_zero, norm_zero]
      positivity
  obtain ⟨j, hj'⟩ := large_component hd h.one hm hj hu hl g he hs hunit
  exact ⟨j, mem_univ _, g j, ⟨V j, ⟨(hV j).1, (hV j).2.1, a, b, m, ha, hab, hb, hm₀,
    hmp.trans (exp_le_exp.mpr hpq), ψ, hψ, hψ', fun _ => rfl⟩, (hV j).2.2⟩, hj'⟩

end Chowla.Vertical

end

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

open NilpotentLieBCHGroup

variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

/-- The character coordinates refer to actual periods of rational central
lines. They need not be primitive periods. -/
def Mode (G : Geometry s d) (v : Fin r → G.L) (k : Fin r → ℤ) (T : Nil G) : Prop :=
  ∀ i (t : ℝ) y,
    T.observable (realBCHLine
      (hnil := G.model.filtration.realification.lowerCentralSeries_eq_bot)
      (Central.direction G.model (v i)) t • y) =
        character (k i • (t : Angle)) * T.observable y

/-- Logarithmic complexity allowance for a single vertical Fourier mode. -/
def modeCost (p : ℝ) : ℝ :=
  let b := p ^ 2 + 3 * p + 4
  p + 1 + 2 * b * (2 * b + 2) ^ 4 + (2 * b + 2) ^ 4

theorem modeCost_ge (hp : 0 ≤ p) : p ≤ modeCost p := by
  unfold modeCost
  exact ((le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))

theorem modeCost_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → modeCost p ≤ (p + C) ^ C := by
  let b : Polynomial ℕ := Polynomial.X ^ 2 + 3 * Polynomial.X + 4
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + 2 * b * (2 * b + 2) ^ 4 + (2 * b + 2) ^ 4)
  exact ⟨C, hC, fun p hp => by simpa [modeCost, b, Polynomial.eval₂_pow] using h p hp⟩

theorem many_mono (h : D.Many (exp p) (NativeTest G D.h p)) (hpq : p ≤ q) :
    D.Many (exp q) (NativeTest G D.h q) := by
  refine (h.mono (exp_le_exp.mpr hpq)).map ?_
  rintro u f _ ⟨T, hT⟩
  exact ⟨T, hT.mono hpq⟩

/-- Every retained block uses the original geometry. All blocks use one
frequency, and the cutoff and periodic multiplier on each are untouched. -/
theorem many_modes (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p)
    (hr : r ≤ d) (v : Fin r → G.L) (hz : ∀ i (w : G.L), ⁅v i, w⁆ = 0)
    (hv : ∀ i a, rationalLogHeight (G.model.basis.repr (v i) a) ≤ p)
    (hq : modeCost p ≤ q) :
    ∃ k : Fin r → ℤ, (∀ i, |(k i : ℝ)| ≤ exp q) ∧ D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v k t) := by
  classical
  let := G.model.metricSpace
  let A i := Central.action G.model (v i) (hz i)
  let b := p ^ 2 + 3 * p + 4
  let B : ℝ≥0 := ⟨exp (p ^ 2 + 3 * p), exp_nonneg _⟩
  have hp₀ := zero_le_one.trans hp
  have hpb : p + 3 ≤ b := by dsimp [b]; nlinarith [sq_nonneg p]
  have hb : 0 ≤ b := by linarith
  have hr' : (Fintype.card (Fin r) : ℝ) ≤ b := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hr).trans (hG.1.trans (by linarith))
  have hδ : (1 / (2 * exp p) / 2)⁻¹ ≤ exp b := by
    rw [inv_div, div_div_eq_mul_div, div_one]
    refine le_trans ?_ (exp_le_exp.mpr hpb)
    rw [exp_add, show 2 * (2 * exp p) = exp p * 4 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (exp_nonneg _)
  have hB : (B : ℝ) ≤ exp b := exp_le_exp.mpr (by dsimp [b]; linarith)
  obtain ⟨J, inst, ν, V, hcard, hheight, _, hops⟩ :=
    exists_uniform_controlled_commuting_circle_operators
    A (fun i j => Central.commutes G.model (v i) (hz i) (v j) (hz j)) B
      (fun i => Central.displacement G.model (v i) (hz i) hG (hv i))
    _ b (by positivity) hb hr' hB hδ
  have hpq := (modeCost_ge hp₀).trans hq
  have hcost : p + 1 + 2 * b * (2 * b + 2) ^ 4 + (2 * b + 2) ^ 4 ≤ q := hq
  have hbig : 2 * exp p * exp (2 * b * (2 * b + 2) ^ 4) ≤ exp q := by
    refine le_trans ?_ (exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (2 * b + 2) ^ 4)).trans hcost))
    rw [exp_add, exp_add, mul_comm (2 : ℝ) (exp p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 1]) (exp_nonneg _)) (exp_nonneg _)
  suffices h' : ∃ j, D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v (ν j) t) by
    obtain ⟨j, hj⟩ := h'
    refine ⟨ν j, fun i => (hheight j i).trans (exp_le_exp.mpr ?_), hj⟩
    exact (le_add_of_nonneg_left (by positivity)).trans hcost
  apply many_component hd hy h (exp_le_exp.mpr hpq) hpq (exp_pos _) hcard hbig
    (fun j => Mode G v (ν j))
  intro t ht ht₁
  have hlip : (t.lipBound : ℝ) ≤ exp b := by
    refine le_trans ?_ (exp_le_exp.mpr (show p ≤ b by linarith))
    exact (le_add_of_nonneg_left (by positivity)).trans
      (RationalFilteredNilmanifold.Niltest.observable_budget ht)
  obtain ⟨hU, hchar, _, herr⟩ := hops t.observable t.lipBound t.normBound t.lipschitz t.norm_le hlip
  let U (j : J) : Nil G := {t with
    observable := V j t.observable
    lipschitz := (hU j).1
    norm_le := (hU j).2}
  refine ⟨U, fun j => ⟨ht.mono hpq, ht₁, ?_⟩, fun x => herr (QuotientGroup.mk
    (G.model.filtration.realification.polynomialOrbitEval _ x t.orbit))⟩
  intro i a y
  have h₁ := hchar j i (a : Angle) y
  unfold A at h₁
  rw [Central.action_coe] at h₁
  exact h₁

end Chowla.Vertical
