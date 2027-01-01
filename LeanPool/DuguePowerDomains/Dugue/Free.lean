/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Classification

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! Positive normalized generators need not be characteristic.
The basis hypothesis in signed_realization enters only after Packing.pack. -/
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Dugue.Free
variable {d : ℕ}
local notation "E" => Fin d → ℝ

/-- Internal component of the Dugué power-domain formalization. -/
def power (L : Fin d → ℝ → ℝ) (t : E) (u : ℝ) : ℂ :=
  Complex.exp (∑ i, (t i : ℂ) * L i u)

/-- Internal component of the Dugué power-domain formalization. -/
def domain (L : Fin d → ℝ → ℝ) : Set E :=
  {t | IsCharacteristic (power L t)}

/-- Internal component of the Dugué power-domain formalization. -/
structure Conditions (S : Set E) : Prop where
  closed : IsClosed S
  add : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S
  zero : 0 ∈ S
  lines : lineality S ⊆ S

theorem necessary (L : Fin d → ℝ → ℝ) (hc : ∀ i, Continuous (L i)) :
    Conditions (domain L) := by
  have sign (u : ℝ) {t : E} (ht : t ∈ closedCone (domain L)) :
      ∑ i, t i * L i u ≤ 0 := by
    have hcont : Continuous (fun s : E => ∑ i, s i * L i u) := by fun_prop
    refine closure_minimal ?_ (isClosed_le hcont continuous_const) ht
    intro s hs
    change s ∈ Submodule.span ℝ≥0 (domain L) at hs
    change ∑ i, s i * L i u ≤ 0
    induction hs using Submodule.span_induction with
    | mem s hs =>
      have h := IsCharacteristic.norm_le_one (f := power L s) hs u
      simpa [power, Complex.norm_exp, Real.exp_le_one_iff, Complex.re_sum] using h
    | zero => simp
    | add a b _ _ ha hb =>
      simpa [add_mul, Finset.sum_add_distrib] using add_nonpos ha hb
    | smul a b _ hb =>
      simpa [NNReal.smul_def, Finset.mul_sum, mul_assoc] using
        mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg hb
  constructor
  · apply IsSeqClosed.isClosed
    intro t s ht hs
    refine characteristic_limit (f := fun n => power L (t n)) (g := power L s) ht ?_ ?_
    · unfold power
      exact Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (hc i)))
    · intro u
      have h : Continuous (fun v : E => power L v u) := by unfold power; fun_prop
      exact (h.tendsto _).comp hs
  · intro x y hx hy
    change IsCharacteristic (power L (x+y))
    rw [show power L (x+y) = fun u => power L x u * power L y u by
      funext u; simp [power, add_mul, Finset.sum_add_distrib, Complex.exp_add]]
    exact IsCharacteristic.mul hx hy
  · change IsCharacteristic (power L 0)
    rw [show power L 0 = fun _ => 1 by funext; simp [power]]
    exact characteristic_one
  · intro t ht
    have h : power L t = fun _ => 1 := by
      funext u
      have hz : ∑ i, t i * L i u = 0 := le_antisymm (sign u ht.1)
        (by simpa [Finset.sum_neg_distrib] using sign u ht.2)
      unfold power
      rw [show (∑ i, (t i : ℂ) * L i u) = 0 by
        exact_mod_cast hz, Complex.exp_zero]
    change IsCharacteristic (power L t)
    rw [h]
    exact characteristic_one

theorem realize {S : Set E} (hs : Conditions S) {ε : ℝ} (he : 0 < ε) :
    ∃ L : Fin d → ℝ → ℝ, (∀ i, Continuous (L i)) ∧ (∀ i, L i 0 = 0) ∧
      (∀ i u, |L i u| < ε) ∧ domain L = S := by
  obtain ⟨K, hk, hu, hc⟩ := compact_rejections (finitePass_family Poisson.halfspace)
    local_step hs.closed hs.zero (fun {_ _} hx hy => hs.add hx hy) hs.lines
  have hb (n : ℕ) : Packing.SmallBlock S (K n) := by
    obtain ⟨U, hU, hsu, hd⟩ := hu n
    intro r hr
    obtain ⟨A, ha, hn, hx⟩ := small_block_of_finite hU (hk n) hd r hr
    exact ⟨A, ⟨ha.1, fun q hq => ha.2 q (hsu hq)⟩, hn, hx⟩
  obtain ⟨A, ha, hn, hx⟩ := Packing.pack hk hb hc ε he
  refine ⟨fun i u => A i u, fun i => (A i).continuous, ha.1, fun i u => ?_, ?_⟩
  · exact ((A i).norm_coe_le_norm u).trans_lt ((norm_le_pi_norm A i).trans_lt hn)
  · ext t
    exact ⟨fun h => by by_contra hn'; exact hx t hn' h, ha.2 t⟩

/-- Full signed domain, with positive normalized bases and arbitrary uniform log budget. -/
theorem classification (S : Set E) {ε : ℝ} (he : 0 < ε) :
    (∃ g : Fin d → ℝ → ℝ, (∀ i, Continuous (g i)) ∧ (∀ i, g i 0 = 1) ∧
      (∀ i u, 0 < g i u) ∧ (∀ i u, |Real.log (g i u)| < ε) ∧
      domain (fun i u => Real.log (g i u)) = S) ↔ Conditions S := by
  constructor
  · rintro ⟨g, hc, _, hp, _, rfl⟩
    exact necessary _ (fun i => (hc i).log (fun u => (hp i u).ne'))
  · intro h
    obtain ⟨L, hc, hz, hb, hd⟩ := realize h he
    exact ⟨fun i u => Real.exp (L i u), fun i => (hc i).rexp,
      fun i => by simp [hz], fun _ _ => Real.exp_pos _, by simpa using hb, by simpa using hd⟩

theorem orthant {S : Set E} (hc : IsClosed S) (hz : (0 : E) ∈ S)
    (ha : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S) (ho : S ⊆ Ici 0) :
    Conditions S := ⟨hc, ha, hz, lineality_subset_of_orthant hz ho⟩

end Dugue.Free
