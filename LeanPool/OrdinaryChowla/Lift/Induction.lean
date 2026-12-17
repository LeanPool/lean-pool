/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Correction
public import LeanPool.OrdinaryChowla.Lift.Output
public import LeanPool.OrdinaryChowla.Lift.Reduce
public import LeanPool.OrdinaryChowla.Lift.Scalar

/-! # Fixed-parameter induction from scalar comparisons to polynomial comparisons -/

@[expose] public section

/-! ## Transferring edge hypotheses to one lower degree -/

section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

/-- Degree-dependent cost of one lifting step before scaling by the input bound. -/
def expense (d : ℕ) : ℝ :=
  10 + d + localCost d + 2 * interpolation d * localCost d

/-- Cost of one lifting step at input bound `M`. -/
def price (d : ℕ) (M : ℝ) := expense d * M ^ 2

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L T M : ℝ}

theorem expense_lb (d : ℕ) :
    10 ≤ expense d ∧ (d : ℝ) ≤ expense d ∧ localCost d ≤ expense d ∧
      1 + 2 * interpolation d * localCost d ≤ expense d := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hi) hf
  have hd := Nat.cast_nonneg (α := ℝ) d
  unfold expense
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem price_ge (k : ℕ) (hm : 1 ≤ M) : 10 * M ≤ price k M := by
  have hm0 := zero_le_one.trans hm
  exact (mul_le_mul (expense_lb k).1 (by nlinarith : M ≤ M ^ 2) hm0
    ((by norm_num : (0 : ℝ) ≤ 10).trans (expense_lb k).1))

theorem price_le (d : ℕ) (hm : 1 ≤ M) : M ≤ price d M :=
  (le_mul_of_one_le_left (zero_le_one.trans hm) (by norm_num : (1 : ℝ) ≤ 10)).trans
    (price_ge _ hm)

theorem price_scale (d : ℕ) (hm : 1 ≤ M) :
    (d : ℝ) * M ≤ price d M ∧ localCost d * M ≤ price d M := by
  have hle : M ≤ M ^ 2 := by nlinarith
  have h0 := zero_le_one.trans hm
  have he := (by norm_num : (0 : ℝ) ≤ 10).trans (expense_lb d).1
  exact ⟨mul_le_mul (expense_lb d).2.1 hle h0 he, mul_le_mul (expense_lb d).2.2.1 hle h0 he⟩

theorem price_bound (d : ℕ) (hm : 1 ≤ M) (hb : (b : ℝ) ≤ M) (hL : 0 < L) :
    (b : ℝ) * (L + interpolation d * (2 * (localCost d * M * L))) ≤ price d M * L := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hm0 := zero_lt_one.trans_le hm
  calc
    _ ≤ M * (M * L + interpolation d * (2 * (localCost d * M * L))) :=
      mul_le_mul hb (add_le_add (le_mul_of_one_le_left hL.le hm) le_rfl)
        (by positivity) hm0.le
    _ = (1 + 2 * interpolation d * localCost d) * M ^ 2 * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (expense_lb d).2.2.2 (sq_nonneg _)) hL.le

theorem compatible_reduced (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M) (hb : (b : ℝ) ≤ M)
    (hc : Compatible E x f (k + 1) 1 Q h L)
    (hg : ∀ r, (g r).natDegree ≤ k + 1)
    (he : ∀ r ∈ S, ∀ t : ℝ, |t - h * x r| ≤ 6 * h →
      |(g r).eval t - T * Real.log (t / (h * x r))| ≤ localCost (k + 1) * M * L)
    (a : α → ℤ) :
    Compatible (induced E S) x (reduced S (k + 1) b f g a) k 1 Q h (price (k + 1) M * L) := by
  intro u v p q huv
  obtain ⟨hu, hv, hpq⟩ := mem_induced.mp huv
  obtain ⟨m, h1, h2⟩ := hc hpq
  refine ⟨m, h1, ?_⟩
  intro i hi hik
  have hik' := hik.trans (Nat.le_succ k)
  have h₁ := h2 i hi hik'
  have h₂ := error_edge hp hpq hy hh hg (he u hu) (he v hv) h1 hi hik'
  rw [Nat.cast_one, one_mul] at h₁ ⊢
  apply (reduced_near hu hv (k + 1) b a h₁ h₂).mono
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price_bound _ hm hb hL)
    (pow_nonneg (div_pos hp.qpos hh).le _)

/-- All algebraic and metric data for one step of degree descent. -/
structure Descends (S : Finset α) (E : Edges α) (x : α → ℝ) (f g : α → ℝ[X]) (a : α → ℤ)
    (k b : ℕ) (Y Q h L M T : ℝ) : Prop where
  bpos : 0 < b
  ble : (b : ℝ) ≤ M
  size : |T| ≤ price (k + 1) M * L * Y ^ ((k + 1) + 1)
  degree : ∀ r, (reduced S (k + 1) b f g a r).natDegree ≤ k
  comparison : Compatible (induced E S) x (reduced S (k + 1) b f g a) k 1 Q h (price (k + 1) M * L)
  correction : ∀ r ∈ S, ∀ t : ℝ, |t - h * x r| ≤ 6 * h →
    |(g r).eval t - T * Real.log (t / (h * x r))| ≤ price (k + 1) M * L

end Poly
end
end Chowla.Lift

end

/-! ## From a synchronized leading frequency to one lower degree -/

section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L τ M : ℝ}

theorem descend_of_scalar (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M)
    (hf : ∀ r, (f r).natDegree ≤ k + 1)
    (hc : Compatible E x f (k + 1) 1 Q h L)
    (hb : 0 < b) (hle : (b : ℝ) ≤ M)
    (hτ : |τ| ≤ M * Y ^ ((k + 1) + 1) * (L / h ^ (k + 1)))
    (hs : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k + 1) - ((a : ℝ) / b + τ / (x r) ^ (k + 1))| ≤ M * (L / h ^ (k + 1))) :
    ∃ g a T, Descends S E x f g a k b Y Q h L M T := by
  classical
  have aux (r) : ∃ a : ℤ, r ∈ S →
      |(f r).coeff (k + 1) - ((a : ℝ) / b + τ / (x r) ^ (k + 1))| ≤ M * (L / h ^ (k + 1)) := by
    by_cases h : r ∈ S
    · obtain ⟨a, ha⟩ := hs r h
      exact ⟨a, fun _ => ha⟩
    exact ⟨0, fun hr => (h hr).elim⟩
  choose a ha using aux
  let T := drift k τ h
  let e := fun r => (f r).coeff (k + 1) - ((a r : ℝ) / b + τ / (x r) ^ (k + 1))
  let g := fun r => correction (k + 1) (h * x r) T (e r)
  have hg (r) : (g r).natDegree ≤ k + 1 := correction_degree _ _ _ _
  have hT : |T| ≤ ((k + 1 : ℕ) : ℝ) * M * L * Y ^ ((k + 1) + 1) := by
    rw [Nat.cast_succ]
    exact drift_bound hh hτ
  have he (r) (hr : r ∈ S) (t : ℝ) (ht : |t - h * x r| ≤ 6 * h) :
      |(g r).eval t - T * Real.log (t / (h * x r))| ≤ localCost (k + 1) * M * L :=
    correction_bound hh hy (hp.scale _).1 (zero_lt_one.trans_le hm) hL hT (ha r hr) ht
  obtain ⟨h1, h2⟩ := price_scale (k + 1) hm
  refine ⟨g, a, T, hb, hle, hT.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hL.le) (pow_nonneg hp.ypos.le _)), ?_,
    compatible_reduced hp hy hh hL hm hle hc hg he a, ?_⟩
  · apply reduced_degree hf hg
    intro r _
    unfold g T e
    rw [correction_top _ _ _ hh (hp.xpos r)]
    field_simp
    ring
  exact fun r hr t ht => (he r hr t ht).trans (mul_le_mul_of_nonneg_right h2 hL.le)

end Poly
end
end Chowla.Lift

end

/-! ## Rescaling the top comparison to the scalar theorem -/

section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist

/-- Scale of the leading coefficient used in the induction. -/
def height (k : ℕ) (h Q L : ℝ) := (h / Q) ^ k / (10 * L)

variable {Y Q h L M δ : ℝ} {k : ℕ}

theorem height_ge (hk : 0 < k) (hQ : 0 < Q) (hL : 1 ≤ L) (hh : Q ^ 4 * (10 * L) ≤ h) :
    Q ^ (3 * k) ≤ height k h Q L := by
  have hL0 := zero_lt_one.trans_le hL
  have h1 : 10 * L ≤ (10 * L) ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 10 * L) (show 1 ≤ k from hk)
  have h2 : Q ^ 3 * (10 * L) ≤ h / Q := (le_div_iff₀ hQ).mpr
    ((le_of_eq (by ring : Q ^ 3 * (10 * L) * Q = Q ^ 4 * (10 * L))).trans hh)
  rw [height, le_div_iff₀ (by positivity), pow_mul]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Q ^ 3) ^ k)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 _)

theorem precision_eq (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) = L * (Q / h) ^ k := by
  rw [height, div_pow, div_pow]
  field_simp

theorem precision_top (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) / Q ^ k = L / h ^ k := by
  rw [precision_eq _ hQ hh hL, div_pow]
  field_simp

/-- A single application of scalar synchronization with all losses denoted by M. -/
def Top (Y Q δ M : ℝ) (k : ℕ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α} {x φ : α → ℝ}
    {H : ℝ}, Positions E x P Y Q → Balanced E → Q ^ (3 * k) ≤ H →
    δ * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
    Phase E φ k (1 / (10 * H)) →
    Synchronized E univ x φ P k Y Q (1 / (10 * H)) M M (1 / M)

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
  {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {P : Finset ℕ}

theorem Top.step (hs : Top.{u} Y Q δ M (k + 1))
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hsym : Balanced E)
    (hy : 12 ≤ Y) (hL : 1 ≤ L) (hh : Q ^ 4 * (10 * L) ≤ h) (hm : 1 ≤ M)
    (he : δ * (Fintype.card α : ℝ) * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ countEdges E univ univ)
    (hf : ∀ r, (f r).natDegree ≤ k + 1) (hc : Compatible E x f (k + 1) 1 Q h L) :
    ∃ S b g a T, Y * ((dyadicPrimes Q).card : ℝ) ^ 2 / M ≤ countEdges E S S ∧
      Descends S E x f g a k b Y Q h L M T := by
  have hq := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hh' := (by positivity : 0 < Q ^ 4 * (10 * L)).trans_le hh
  have ht := top_phase (Nat.succ_pos k) hf hc
  rw [← precision_eq _ hq hh' hl] at ht
  obtain ⟨S, b, τ, hb, hb', _, hc', hτ, hS⟩ := hs hp hsym
    (height_ge (Nat.succ_pos k) hq hL hh) he ht
  rw [precision_top _ hq hh' hl] at hτ
  have hS' : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k + 1) - ((a : ℝ) / b + τ / (x r) ^ (k + 1))| ≤ M * (L / h ^ (k + 1)) := by
    intro r hr
    rw [← precision_top _ hq hh' hl]
    exact hS r hr
  obtain ⟨g, a, T, hdesc⟩ := descend_of_scalar hp hy hh' hl hm hf hc hb hb' hτ hS'
  refine ⟨S, b, g, a, T, ?_, hdesc⟩
  exact le_trans (le_of_eq (by ring)) hc'

end Poly
end
end Chowla.Lift

end

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {a : α → ℤ} {k b b' : ℕ}
  {Y Q h L T M T' M' : ℝ}

/-- Append the next monomial after clearing its denominator. -/
def join (k b' : ℕ) (a : ℤ) (R : ℤ[X]) := R + C (b' : ℤ) * mono (k + 1) a

theorem join_degree {R : ℤ[X]} (hR : R.natDegree ≤ k) (b' : ℕ) (z : ℤ) :
    (join k b' z R).natDegree ≤ k + 1 :=
  (natDegree_add_le _ _).trans (max_le (hR.trans (Nat.le_succ k))
    ((natDegree_C_mul_le _ _).trans (mono_degree _ _)))

theorem join_eval (k b' : ℕ) (z : ℤ) (R : ℤ[X]) (t : ℝ) :
    (integerPart (join k b' z R)).eval t = (integerPart R).eval t + b' * (z * t ^ (k + 1)) := by
  simp [integerPart, join, mono]

/-- Total bound combining the current step with the inductive estimate. -/
def accumulated (k : ℕ) (M M' : ℝ) := 2 * price (k + 1) M * M'

theorem pair_bound {v w B : ℝ} (hb : 0 < b) (hm : 1 ≤ M') (hB : 0 ≤ B)
    (hv : |v| ≤ M' * B) (hw : |w| ≤ B) :
    |v / b + w| ≤ 2 * B * M' := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : |v / b| ≤ |v| := by
    have hnn : |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
    rw [abs_div, hnn]
    exact div_le_self (abs_nonneg _) hb1
  exact (abs_add_le _ _).trans ((add_le_add (h1.trans hv)
    (hw.trans (le_mul_of_one_le_left hB hm))).trans (le_of_eq (by ring)))

theorem Descends.reconstruct (hs : Descends S E x f g a k b Y Q h L M T)
    (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M') (hb' : 0 < b')
    {u : α} (hu : u ∈ S)
    (hr : Approx (reduced S (k + 1) b f g a u) k b' (h * x u) h T' (M' * (price (k + 1) M * L))) :
    Approx (f u) (k + 1) (b * b') (h * x u) h (T' / b + T) (accumulated k M M' * L) := by
  obtain ⟨c, R, hdeg, herr⟩ := hr
  have hb := hs.bpos
  have hcost := zero_lt_one.trans_le (hm.trans (price_le (k + 1) hm))
  refine ⟨c / b, join k b' (a u) R, join_degree hdeg _ _, ?_⟩
  intro t ht
  have h1 := herr t ht
  rw [reduced_eval hu] at h1
  have h2 := hs.correction u hu t (by linarith)
  have h3 := pair_bound hb hm' (mul_pos hcost hl).le h1 h2
  rw [join_eval, Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by unfold accumulated; ring)))
  congr 1
  field_simp
  ring

theorem accumulated_ge (k : ℕ) (hm : 1 ≤ M) (hm' : 1 ≤ M') :
    M' ≤ accumulated k M M' := by
  have h := hm.trans (price_le (k + 1) hm)
  exact le_mul_of_one_le_left (zero_le_one.trans hm') (by linarith)

theorem Descends.combine (hs : Descends S E x f g a k b Y Q h L M T)
    (hy : 1 ≤ Y) (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (P : Finset ℕ) (hr : Result (induced E S) x (reduced S (k + 1) b f g a) P
      k Y h (price (k + 1) M * L) M') :
    Result E x f P (k + 1) Y h L (accumulated k M M') := by
  obtain ⟨V, b', T', hv, hb', hb'', ht', hf⟩ := hr
  rw [count_induced] at hv
  have hp := zero_lt_one.trans_le (hm.trans (price_le (k + 1) hm))
  have hY := zero_lt_one.trans_le hy
  have hM := zero_lt_one.trans_le hm'
  refine ⟨V ∩ S, b * b', T' / b + T, ?_, Nat.mul_pos hs.bpos hb', ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hM (accumulated_ge k hm hm')).trans hv
  · rw [Nat.cast_mul]
    apply mul_le_mul _ hb'' (Nat.cast_nonneg _) (by positivity)
    linarith [hs.ble, price_le (k + 1) hm]
  · have h1 : |T'| ≤ M' * (price (k + 1) M * L * Y ^ ((k + 1) + 1)) := by
      rw [← mul_assoc M']
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.le_succ _))
        (by positivity))
    exact (pair_bound hs.bpos hm' (by positivity) h1 hs.size).trans
      (le_of_eq (by unfold accumulated; ring))
  intro u hu
  obtain ⟨hu', hu⟩ := mem_inter.mp hu
  exact hs.reconstruct hh hl hm hm' hb' hu (hf u hu')

end

open Chowla.PrimeTwist
universe u

variable {Y Q δ M M' : ℝ} {k : ℕ}

/-- The extra factor M in the lower bound on h pays for all future scale changes.
A single spare power of Q will absorb it uniformly. -/
def Works (k : ℕ) (Y Q δ M : ℝ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α}
    {x : α → ℝ} {f : α → ℝ[X]} {h L : ℝ}, Positions E x P Y Q → Balanced E →
    δ * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
    1 ≤ L → Q ^ 4 * (M * L) ≤ h → (∀ r, (f r).natDegree ≤ k) → Compatible E x f k 1 Q h L →
    Result E x f P k Y h L M

theorem work_zero (ht : Top.{u} Y Q δ M 1) (hm : 1 ≤ M) : Works.{u} 0 Y Q δ M := by
  intro α inst dec ne E x f h L hp hsym hc hL _ hf _
  have hq := hp.qpos
  have hphi : Phase E (fun _ => 0) 1 (1 / (10 * Q ^ (3 * 1))) := by
    intro a l p q _
    apply Near.of_abs
    simp only [mul_zero, sub_zero, abs_zero]
    positivity
  obtain ⟨S, _, _, _, _, _, hedge, _, _⟩ := ht hp hsym le_rfl hc hphi
  have hY := hp.ypos
  have hM := zero_lt_one.trans_le hm
  have hl := zero_lt_one.trans_le hL
  refine ⟨S, 1, 0, le_trans (le_of_eq (by ring)) hedge, by decide, by simpa using hm, ?_, ?_⟩
  · rw [abs_zero]; positivity
  intro r _
  refine ⟨(f r).coeff 0, 0, by simp, ?_⟩
  intro t _
  have he : (f r).eval t = (f r).coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_le_zero (hf r), eval_C]
  simp [integerPart, he, mul_nonneg hM.le hl.le]

theorem work_step (hy : 12 ≤ Y) (ht : Top.{u} Y Q δ M (k + 1))
    (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (ih : Works.{u} k Y Q (1 / (2 * M)) M') :
    Works.{u} (k + 1) Y Q δ (accumulated k M M') := by
  intro α inst dec ne E x f h L hp hsym he hL hh hf hc
  have hY := hp.ypos
  have hQ := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hM := zero_lt_one.trans_le hm
  have hprice := hm.trans (price_le (k + 1) hm)
  have hprice0 := zero_lt_one.trans_le hprice
  have hp' : price (k + 1) M * M' ≤ accumulated k M M' := by
    unfold accumulated
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hm')
  have hn : 10 ≤ accumulated k M M' := by
    have hn' := (le_mul_of_one_le_right hprice0.le hm').trans hp'
    linarith [price_ge (k + 1) hm]
  have hh' : Q ^ 4 * (10 * L) ≤ h := by
    apply le_trans _ hh
    gcongr
  obtain ⟨S, b, g, a, T, hs, hd⟩ := ht.step hp hsym hy hL hh' hm he hf hc
  have hsize : (Fintype.card α : ℝ) ≤ 2 * Y := by simpa using hp.card_bound univ
  have hnext := next_density hsize hM hs
  have hscale : Q ^ 4 * (M' * (price (k + 1) M * L)) ≤ h := by
    apply le_trans _ hh
    rw [← mul_assoc M', mul_comm M']
    gcongr
  have hout := ih (hp.sub (induced_le E S)) (hsym.induced S) hnext
    (one_le_mul_of_one_le_of_one_le hprice hL) hscale hd.degree hd.comparison
  exact hd.combine hp.hY (lt_of_lt_of_le (by positivity) hh') hl hm hm' (dyadicPrimes Q) hout

end Poly
end
end Chowla.Lift
