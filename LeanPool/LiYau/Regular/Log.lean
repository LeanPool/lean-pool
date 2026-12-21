/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Test
public import LeanPool.LiYau.Form.LocalLipschitz

/-! # Logarithmic energy and reciprocal test functions for measurable domain elements -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
namespace Regularity
variable {f g v w χ : X → ℝ} {U : Set X} {α β : ℝ}


variable {ε : ℝ}

theorem log_lip (l : D.LocalDomain univ g) (b : Bdd g) (p : 0 < ε) (q : ∀ x, ε ≤ g x) :
    D.LocalDomain univ (log ∘ g) ∧ Bdd (log ∘ g) ∧
    ∀ᵐ x ∂μ, h.localGamma d (log ∘ g) x ≤ (ε⁻¹)^2*h.localGamma d g x := by
  let k : NNReal := ⟨ε⁻¹,by positivity⟩
  have t : LipschitzOnWith k log (Ici ε) := by
    apply (convex_Ici ε).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z hz => (hasDerivAt_log (p.trans_le hz).ne').hasDerivWithinAt)
    intro z hz
    change |z⁻¹| ≤ ε⁻¹
    rw [abs_of_pos (inv_pos.mpr (p.trans_le hz))]
    exact (inv_le_inv₀ (p.trans_le hz) p).mpr hz
  obtain ⟨B,hB⟩ := b
  obtain ⟨u,i⟩ := h.localGamma_lipschitz d isOpen_univ l (fun x _ => hB x) t
    (show 0 < ε⁻¹ by positivity) (fun x _ => q x)
  rw [Measure.restrict_univ] at i
  refine ⟨u,⟨|log ε|+|log B|,fun x => ?_⟩,i⟩
  have z := (le_abs_self _).trans (hB x)
  rw [Function.comp_apply,abs_le]
  constructor <;> linarith [log_le_log p (q x),log_le_log (p.trans_le (q x)) z,
    neg_le_abs (log ε),le_abs_self (log B),abs_nonneg (log B),abs_nonneg (log ε)]

theorem log_bound (l : D.LocalDomain univ g) (b : Bdd g) (p : 0 < ε) (q : ∀ x, ε ≤ g x) :
    D.LocalDomain univ (log ∘ g) ∧ Bdd (log ∘ g) ∧
    ∀ᵐ x ∂μ, h.localGamma d (log ∘ g) x ≤ 4*((g x)⁻¹)^2*h.localGamma d g x := by
  obtain ⟨u,B,_⟩ := log_lip h d l b p q
  refine ⟨u,B,?_⟩
  have t (r : ℚ) : ∀ᵐ x ∂μ, 0 < (r:ℝ) → (r:ℝ) ≤ g x →
      h.localGamma d (log ∘ g) x ≤ ((r:ℝ)⁻¹)^2*h.localGamma d g x := by
    by_cases hr : 0 < (r:ℝ)
    · let v := fun x => max (g x) (r:ℝ)
      have a : D.LocalDomain univ v := h.local_max l (h.local_const _ _)
      obtain ⟨M,hM⟩ := b
      have c : Bdd v := ⟨max M r,fun x => by
        rw [abs_of_pos (hr.trans_le (le_max_right (g x) (r:ℝ)))]
        exact max_le_max ((le_abs_self _).trans (hM x)) le_rfl⟩
      obtain ⟨i,_,j⟩ := log_lip h d a c hr (fun _ => le_max_right _ _)
      filter_upwards [j,h.localGamma_values d u i,h.localGamma_values d l a] with x hx hy hz _ he
      have E : g x = v x := (max_eq_left he).symm
      rw [hy (congrArg log E),hz E]
      exact hx
    exact Eventually.of_forall fun _ h₀ => (hr h₀).elim
  filter_upwards [ae_all_iff.mpr t] with x hx
  have i := p.trans_le (q x)
  obtain ⟨r,j,k⟩ := exists_rat_btwn (half_lt_self i)
  have w := (half_pos i).trans j
  refine (hx r w k.le).trans (mul_le_mul_of_nonneg_right ?_ (h.localGamma_nonneg d g x))
  have L : (r:ℝ)⁻¹ ≤ 2*(g x)⁻¹ := by
    field_simp
    linarith
  nlinarith [pow_le_pow_left₀ (inv_pos.mpr w).le L 2]

include d in
theorem reciprocal (l : D.LocalDomain univ g) (b : Bdd g) (p : 0 < ε) (q : ∀ x, ε ≤ g x) :
    D.LocalDomain univ (fun x => (g x)⁻¹) ∧ Bdd (fun x => (g x)⁻¹) := by
  let k : NNReal := ⟨(ε^2)⁻¹,by positivity⟩
  have t : LipschitzOnWith k (fun y : ℝ => y⁻¹) (Ici ε) := by
    apply (convex_Ici ε).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z hz => (hasDerivAt_inv (p.trans_le hz).ne').hasDerivWithinAt)
    intro z hz
    change |-(z^2)⁻¹| ≤ (ε^2)⁻¹
    rw [abs_neg,abs_of_pos (inv_pos.mpr (pow_pos (p.trans_le hz) _))]
    exact (inv_le_inv₀ (pow_pos (p.trans_le hz) 2) (pow_pos p 2)).mpr
      (pow_le_pow_left₀ p.le hz _)
  obtain ⟨B,hB⟩ := b
  exact ⟨(h.localGamma_lipschitz d isOpen_univ l (fun x _ => hB x) t
    (show 0 < (ε^2)⁻¹ by positivity) (fun x _ => q x)).1,ε⁻¹,fun x =>
    (abs_of_pos (inv_pos.mpr (p.trans_le (q x)))).trans_le
      ((inv_le_inv₀ (p.trans_le (q x)) p).mpr (q x))⟩


theorem reciprocal_rule (l : D.LocalDomain univ f) (b : Bdd f) (p : 0 < ε)
    (n : ∀ x, 0 ≤ f x) :
    let v := fun x => (f x + ε)⁻¹
    let w := fun x => log (f x + ε)
    D.LocalDomain univ v ∧ Bdd v ∧ D.LocalDomain univ w ∧ Bdd w ∧
    ∀ᵐ x ∂μ, h.localBilin d f v x = -(v x)^2 * h.localGamma d f x ∧
      h.localGamma d w x ≤ 4*(v x)^2*h.localGamma d f x := by
  let g := fun x => f x + ε
  have lg : D.LocalDomain univ g := by simpa [g] using affine h l 1 ε
  have bg : Bdd g := by
    obtain ⟨B,hB⟩ := b
    exact ⟨B+|ε|,fun x => (abs_add_le _ _).trans (add_le_add_left (hB x) _)⟩
  have q (x : X) : ε ≤ g x := le_add_of_nonneg_left (n x)
  obtain ⟨i,B⟩ := reciprocal h d lg bg p q
  obtain ⟨j,A,L⟩ := log_bound h d lg bg p q
  have E : (fun x => g x * (g x)⁻¹) = fun _ => 1 :=
    funext fun x => mul_inv_cancel₀ (p.trans_le (q x)).ne'
  have u := h.bounded_leibniz d l lg i bg B
  rw [E] at u
  have r : ∀ᵐ x ∂μ, h.localBilin d f g x = h.localGamma d f x := by
    filter_upwards [bilin_affine h d l l 1 ε,h.localBilin_self d l] with x hx hy
    simpa [g,hy] using hx
  refine ⟨i,B,j,A,?_⟩
  filter_upwards [L,u,r,bilin_const h d f 1] with x hx hy hz ht
  rw [hz,ht] at hy
  rw [show h.localGamma d g = h.localGamma d f from h.localGamma_add_const d f ε] at hx
  refine ⟨?_,hx⟩
  change h.localBilin d f (fun y => (g y)⁻¹) x = -((g x)⁻¹)^2*h.localGamma d f x
  have z := p.trans_le (q x)
  field_simp at hy ⊢
  linarith

end Regularity
end
end LiYau.FormData.IsDirichlet
