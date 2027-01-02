/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Formula

/-!
Arbitrary radial polynomials in a finite Fourier expansion. Vanishing of
the entire polar Laplacian forces each polynomial, individually, to be a
multiple of the normalized one. No orthogonality or degree assumptions on
the input radial polynomials are needed for this implication.
-/

@[expose] public section
noncomputable section
open Real Polynomial Finset
namespace ForgetDB.Harmonics.Angular

/-- After removing the order-m radial power and the homogeneous scaling,
the spherical Laplace equation has this polynomial residual. -/
def residual (d m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  step m p.derivative + C (eigen d m) * p

theorem residual_base (d m : ℕ) : residual d m (base d m) = 0 := by
  rw [residual, base_ode, map_neg, neg_mul, neg_add_cancel]

theorem residual_sub (d m : ℕ) (p r : ℝ[X]) :
    residual d m (p - r) = residual d m p - residual d m r := by
  unfold residual step
  rw [derivative_sub, derivative_sub]
  ring

theorem residual_linear (d m : ℕ) (p : ℝ[X]) (a : ℝ) :
    residual d m (C a * p) = C a * residual d m p := by
  unfold residual
  rw [derivative_mul, derivative_C, zero_mul, zero_add, step_linear]
  ring

theorem residual_coeff (d m j : ℕ) (p : ℝ[X]) :
    (residual d m p).coeff j =
      p.derivative.derivative.coeff j + (eigen d m - eigen j m) * p.coeff j := by
  have he : step m p.derivative = p.derivative.derivative -
      euler (euler p) - C (2 * (m : ℝ) + 1) * euler p := by
    unfold step euler v
    rw [derivative_mul, derivative_X]
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring
  rw [residual, he, coeff_add, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
    coeff_euler, coeff_euler]
  unfold eigen
  ring

theorem eigen_injective (m : ℕ) : Function.Injective (fun d => eigen d m) := by
  have mono : StrictMono (fun d => eigen d m) := by
    intro i j hij
    have hl : (i : ℝ) < j := by exact_mod_cast hij
    unfold eigen
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hl (by linarith)
      (by positivity) (by positivity)
  exact mono.injective

theorem residual_degree {p : ℝ[X]} {d m : ℕ} (h : residual d m p = 0) (hn : p ≠ 0) :
    p.natDegree = d := by
  have hd : Below (p.natDegree + 1) p := fun _ hj => coeff_eq_zero_of_natDegree_lt hj
  have he := residual_coeff d m p.natDegree p
  rw [h, coeff_zero, below_second hd _ le_rfl, zero_add] at he
  have hl : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
  exact ((eigen_injective m) (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hl))).symm

/-- Subtract the matching leading coefficient. A nonzero remainder would
have the same degree d despite its vanishing d-th coefficient. -/
theorem residual_span {p : ℝ[X]} {d m : ℕ} (h : residual d m p = 0) :
    ∃ a : ℝ, p = C a * base d m := by
  have hn : base d m ≠ 0 := fun h => base_endpoint d m (by rw [h, eval_zero])
  have hl : (base d m).coeff d ≠ 0 := by
    simpa only [leadingCoeff, base_degree] using leadingCoeff_ne_zero.mpr hn
  let a := p.coeff d / (base d m).coeff d
  let r := p - C a * base d m
  have hr : residual d m r = 0 := by
    unfold r
    rw [residual_sub, h, residual_linear, residual_base, mul_zero, sub_zero]
  have hc : r.coeff d = 0 := by
    unfold r a
    rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hl, sub_self]
  refine ⟨a, sub_eq_zero.mp ?_⟩
  change r = 0
  by_contra ht
  exact (leadingCoeff_ne_zero.mpr ht) (by rw [leadingCoeff, residual_degree hr ht, hc])

/-- A finite Fourier expansion with polynomial height factors and angular orders up to `n`. -/
structure Polar (n : ℕ) where
  /-- The height polynomial of the azimuth-independent term. -/
  zonal : ℝ[X]
  /-- Height polynomials of the cosine terms, with the radial powers removed. -/
  co : Fin n → ℝ[X]
  /-- Height polynomials of the sine terms, with the radial powers removed. -/
  si : Fin n → ℝ[X]

namespace Polar
variable {n : ℕ}

/-- Evaluate both height polynomials for the mode of order `i + 1`. -/
def coeff (P : Polar n) (z : ℝ) (i : Fin n) : Coeff := ⟨(P.co i).eval z, (P.si i).eval z⟩

/-- The power of the latitude circle radius associated with the mode of order `i + 1`. -/
def amp (z : ℝ) (i : Fin n) : ℝ := radius z ^ (i.val + 1)

/-- Evaluate the polar expansion at height `z` and azimuth `t`. -/
def value (P : Polar n) (z t : ℝ) : ℝ := P.zonal.eval z + wave (P.coeff z) 1 (amp z) t

/-- Apply the radial residual of the degree-n spherical harmonic equation to each mode. -/
def lap (P : Polar n) : Polar n :=
  ⟨residual n 0 P.zonal, fun i => residual (n - (i.val + 1)) (i.val + 1) (P.co i),
   fun i => residual (n - (i.val + 1)) (i.val + 1) (P.si i)⟩

/-- The polar Laplacian residual vanishes at every point away from the poles. -/
def Harmonic (P : Polar n) : Prop :=
  ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ t, P.lap.value z t = 0

theorem unique_at (P : Polar n) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1)
    (h : ∀ t, P.value z t = 0) :
    P.zonal.eval z = 0 ∧ ∀ i, (P.co i).eval z = 0 ∧ (P.si i).eval z = 0 := by
  have he := congrArg average (show P.value z = fun _ => 0 from funext h)
  unfold value at he
  rw [average_add continuous_const (continuous_wave _ _ _), average_const, average_wave,
    add_zero, average_const] at he
  refine ⟨he, fun i => ?_⟩
  have hz' : 0 < radius z := by
    apply Real.sqrt_pos.mpr
    nlinarith [hz.1, hz.2]
  have hw (t : ℝ) : wave (P.coeff z) 1 (amp z) t = 0 := by
    simpa only [value, he, zero_add] using h t
  let g := fun j => amp z j * amp z j * diagonal (P.coeff z j) (P.coeff z j) (j.val + 1)
  have hg (j : Fin n) : 0 ≤ g j := by
    unfold g
    rw [diagonal, ite_eq_right (by omega)]
    exact mul_nonneg (mul_self_nonneg _) (div_nonneg
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num))
  have hs : ∑ j : Fin n, g j = 0 := by
    unfold g
    rw [← wave_product]
    simp only [hw, zero_mul, average_const]
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => hg j)).mp hs i (mem_univ i)
  have hp : 0 < amp z i := pow_pos hz' _
  have hd := (mul_eq_zero.mp hi).resolve_left (mul_pos hp hp).ne'
  rw [diagonal, ite_eq_right (by omega)] at hd
  simp only [coeff] at hd
  constructor <;> nlinarith [sq_nonneg ((P.si i).eval z), sq_nonneg ((P.co i).eval z)]

theorem unique (P : Polar n) (h : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ t, P.value z t = 0) :
    P.zonal = 0 ∧ (∀ i, P.co i = 0) ∧ (∀ i, P.si i = 0) := by
  have inf := Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)
  exact ⟨P.zonal.eq_zero_of_infinite_isRoot
      (inf.mono fun z hz => (P.unique_at hz (h z hz)).1),
    fun i => (P.co i).eq_zero_of_infinite_isRoot
      (inf.mono fun z hz => ((P.unique_at hz (h z hz)).2 i).1),
    fun i => (P.si i).eq_zero_of_infinite_isRoot
      (inf.mono fun z hz => ((P.unique_at hz (h z hz)).2 i).2)⟩

/-- All solutions, including the zonal mode, have a normalized expansion. -/
theorem Harmonic.expand {P : Polar n} (hp : P.Harmonic) :
    ∃ F : Expansion n, P.value = F.value := by
  obtain ⟨hz, hc, hs⟩ := P.lap.unique hp
  obtain ⟨a, ha⟩ := residual_span hz
  let b := fun i => Classical.choose (residual_span (hc i))
  let c := fun i => Classical.choose (residual_span (hs i))
  have hb (i : Fin n) : P.co i = C (b i) * q i :=
    Classical.choose_spec (residual_span (hc i))
  have hd (i : Fin n) : P.si i = C (c i) * q i :=
    Classical.choose_spec (residual_span (hs i))
  refine ⟨⟨a, fun i => ⟨b i, c i⟩⟩, ?_⟩
  funext z t
  unfold value Expansion.value harmonic wave
  rw [ha, eval_mul, eval_C]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff, mode, amp, amplitude, radialPart, hb, hd, eval_mul, eval_C]
  ring

theorem angular [NeZero n] {P Q : Polar n} (hp : P.Harmonic) (hq : Q.Harmonic)
    (hf : P.value 1 0 = 0) (hg : Q.value 1 0 = 0) :
    ∃ A B : Fin n → Coeff, Formula P.value Q.value A B := by
  obtain ⟨F, hF⟩ := hp.expand
  obtain ⟨G, hG⟩ := hq.expand
  rw [hF] at hf ⊢
  rw [hG] at hg ⊢
  exact ⟨F.modes, G.modes, Angular.angular F G hf hg⟩

end Polar
end ForgetDB.Harmonics.Angular
