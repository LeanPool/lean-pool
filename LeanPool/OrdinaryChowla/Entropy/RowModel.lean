/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.RowMean

/-! # Conditioning a finite family of rows

A model records the messages, residue readouts and the overlap kernel. The
overlap kernel has zero diagonal and is symmetric. Its mean in one uniform
residue is at most three. These are the only geometric hypotheses.
-/

@[expose] public section
noncomputable section

/-! ## Second moment of the total overlap incident to a fixed row

Under the independent uniform law, one coordinate can be resampled without
changing the expectation. This proves the pair and triple estimates for
different residue moduli by a finite permutation.
-/

section

open Finset

namespace Chowla.Entropy.Row

section Means

variable {I J : Type*} [Fintype I] [Fintype J]

lemma avg_square_expand (w : I → ℝ) (p : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => (avg p (F i)) ^ 2) =
      avg p (fun j => avg p (fun k => avg w (fun i => F i j * F i k))) := by
  simp_rw [avg_swap p w]
  apply avg_congr
  intro i
  simp only [mul_avg, avg_mul, sq]

lemma avg_density_le [DecidableEq J] {p : I → ℝ} {X : I → J} {c : ℝ}
    (hc : ∀ t, atom p X t ≤ c / Fintype.card J) {f : J → ℝ} (hf : ∀ t, 0 ≤ f t) :
    avg p (fun i => f (X i)) ≤ c * avg (uniformLaw J) f := by
  rw [← avg_atom]
  unfold avg
  rw [mul_sum]
  exact sum_le_sum fun t _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [uniformLaw, div_eq_mul_inv] using hc t) (hf t)

end Means

section Overlap

variable {I : Type*} [Fintype I] {B : I → Type*} {w : I → ℝ}
  {L : ∀ i j, B i → B j → ℝ} {R A W : ℝ}

/-- Total normalized overlap of row `i` with all others. The diagonal is
encoded as zero. -/
def degree (w : I → ℝ) (L : ∀ i j, B i → B j → ℝ) (i : I) (x : ∀ j, B j) : ℝ :=
  avg w fun j => L i j (x i) (x j)

variable [DecidableEq I] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

lemma resample_coord (j : I) (f : (∀ i, B i) → ℝ) :
    avg (uniformLaw _) f =
      avg (uniformLaw _) (fun x => avg (uniformLaw (B j)) (fun t =>
        f (Function.update x j t))) := by
  let σ : ((∀ i, B i) × B j) → ((∀ i, B i) × B j) := fun z =>
    (Function.update z.1 j z.2, z.1 j)
  have hσ : Function.Involutive σ := by
    intro z
    simp [σ, Function.update_idem]
  let e : ((∀ i, B i) × B j) ≃ ((∀ i, B i) × B j) := ⟨σ, σ, hσ, hσ⟩
  let u := uniformLaw (∀ i, B i)
  let v := uniformLaw (B j)
  calc
    _ = avg (productLaw u v) (fun z => f z.1) := by
      rw [avg_productLaw]
      exact avg_congr fun x => (avg_const (sum_uniformLaw (B j)) _).symm
    _ = avg (productLaw u v) (fun z => f (e z).1) :=
      (Equiv.sum_comp e (fun z => productLaw u v z * f z.1)).symm
    _ = _ := avg_productLaw _ _ _

lemma uniform_edge (hdiag : ∀ i a b, L i i a b = 0)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i j : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => L i j (x i) (x j)) ≤ R := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, avg_const (sum_uniformLaw _), hR]
  rw [resample_coord j]
  apply avg_le uniformLaw_nonneg (sum_uniformLaw _)
  intro x
  simp only [Function.update_of_ne hij, Function.update_self]
  exact hmean i j _

lemma uniform_cross (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hR : 0 ≤ R)
    (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (i j k : I) (hjk : j ≠ k) :
    avg (uniformLaw (∀ l, B l)) (fun x => L i j (x i) (x j) * L i k (x i) (x k)) ≤ R ^ 2 := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, zero_mul, avg_const (sum_uniformLaw _)]
    exact sq_nonneg _
  rw [resample_coord j]
  calc
    _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => R * L i k (x i) (x k)) := by
      refine avg_mono uniformLaw_nonneg fun x => ?_
      simp only [Function.update_of_ne hij, Function.update_of_ne hjk.symm, Function.update_self,
        avg_mul]
      exact mul_le_mul_of_nonneg_right (hmean i j _) (hL i k _ _)
    _ ≤ R ^ 2 := by
      rw [mul_avg, sq]
      exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i k) hR

lemma uniform_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => degree w L i x ^ 2) ≤ R ^ 2 + W * (A * R) := by
  unfold degree
  rw [avg_square_expand]
  refine avg_le hw hw1 fun j => ?_
  calc
    _ ≤ avg w (fun k => R ^ 2 + if k = j then A * R else 0) := by
      refine avg_mono hw fun k => ?_
      by_cases hjk : j = k
      · subst k
        rw [ite_eq_left rfl]
        refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
        calc
          _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => A * L i j (x i) (x j)) :=
            avg_mono uniformLaw_nonneg fun x =>
              mul_le_mul_of_nonneg_right (hLA i j _ _) (hL i j _ _)
          _ ≤ A * R := by
            rw [mul_avg]
            exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i j) hA
      · rw [ite_eq_right (Ne.symm hjk), add_zero]
        exact uniform_cross hdiag hL hR hmean i j k hjk
    _ ≤ _ := by
      rw [avg_add, avg_const hw1]
      apply add_le_add le_rfl
      simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (hwW j) (mul_nonneg hA hR)

variable {Ω : Type*} [Fintype Ω] [∀ i, DecidableEq (B i)]
  {p : Ω → ℝ} {X : ∀ i, Ω → B i} {c : ℝ}

/-- Transfer the second moment from the independent model to the given law. -/
theorem degree_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (hc : 0 ≤ c) (hd : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    avg w (fun i => avg p (fun x => degree w L i (fun j => X j x) ^ 2)) ≤
      c * (R ^ 2 + W * (A * R)) := by
  refine avg_le hw hw1 fun i => ?_
  refine (avg_density_le hd (f := fun t => degree w L i t ^ 2) (fun _ => sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (uniform_second hw hw1 hwW hdiag hL hA hLA hR hmean i) hc

end Overlap

/-- A constant independent of the overlap cap when the row error is small. -/
lemma second_constant {m A D χ C : ℝ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hχ : 0 ≤ χ) (hC : 0 ≤ C) (he : rowError m A D χ ≤ 1) :
    (1 + χ) * (3 ^ 2 + (C / m) * (A * 3)) ≤ 2 * (9 + C * 3) := by
  unfold rowError at he
  have h0 := Real.sqrt_nonneg (A / m)
  have h1 := le_mul_of_one_le_left h0 hD
  have h2 : A / m ≤ 1 := by
    have h : Real.sqrt (A / m) ≤ 1 := by linarith
    simpa using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mp h
  have h3 : 1 + χ ≤ 2 := by linarith
  refine mul_le_mul h3 ?_ (by positivity) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 hC
  rw [show C / m * (A * 3) = C * (A / m) * 3 by ring]
  linarith

end Chowla.Entropy.Row

end

open Finset

namespace Chowla.Entropy.Row

/-- Data of a row experiment. The message alphabets can differ between rows. -/
structure Model (Ω I : Type*) (M B : I → Type*) where
  /-- Probability law of the experiment. -/
  p : Ω → ℝ
  /-- Distribution used to average the rows. -/
  w : I → ℝ
  /-- Message sent by each row on a given sample. -/
  Y : ∀ i, Ω → M i
  /-- Map reading a residue from a message. -/
  b : ∀ i, M i → B i
  /-- Fallback message with the prescribed residue. -/
  d : ∀ i, B i → M i
  /-- Overlap between rows as a function of their two residues. -/
  L : ∀ i j, B i → B j → ℝ
  /-- Scale for the number of rows in the weight bound. -/
  m : ℝ
  /-- Upper bound on the overlap of two rows. -/
  A : ℝ
  /-- Upper bound on individual message entropy. -/
  D : ℝ
  /-- Allowed excess in the density of the joint residue law. -/
  χ : ℝ
  /-- Upper bound on a row weight multiplied by `m`. -/
  C : ℝ

variable {Ω I R : Type*} {M B : I → Type*}

namespace Model

variable (F : Model Ω I M B)

/-- Residue coordinate observed at row `i`. -/
def X (i : I) : Ω → B i := F.b i ∘ F.Y i

/-- The error parameter and the second moment bound used below. -/
def ε : ℝ := rowError F.m F.A F.D F.χ

/-- Second moment bound for the incident overlap. -/
def H : ℝ := 2 * (9 + F.C * 3)

/-- Overlap as a function of a pair of messages. -/
def K (i j : I) (z : M i × M j) : ℝ := F.L i j (F.b i z.1) (F.b j z.2)

variable [Fintype I]

/-- Total incident overlap evaluated at the original sample. -/
def incident (i : I) (x : Ω) : ℝ := degree F.w F.L i (fun j => F.X j x)

variable [Fintype Ω] [DecidableEq R] [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]

/-- The entropy minimizer is fixed before any test is chosen. -/
abbrev Min (G : Ω → R) : Prop := IsMinLabel F.p F.Y F.w (rowPenalty F.m F.A) G

/-- The actual conditional law of a row message. -/
def law (G : Ω → R) (i : I) (x : Ω) : M i → ℝ := prob F.p G (F.Y i) x

/-- The actual conditional law of a residue. -/
def residue (G : Ω → R) (i : I) (x : Ω) : B i → ℝ := prob F.p G (F.X i) x

/-- Resample a uniform residue, then the actual conditional word. -/
def aux (G : Ω → R) (i : I) (x : Ω) : M i → ℝ :=
  replaceLaw (F.law G i x) (F.b i) (F.d i) (uniformLaw (B i))

/-- The conditional joint law for two rows. -/
def actual (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  prob F.p G (joint (F.Y i) (F.Y j)) x

/-- The product of two independently resampled row laws. -/
def independent (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  productLaw (F.aux G i x) (F.aux G j x)

/-- Unhalved ℓ¹ cost of the residue replacement. -/
def resCost (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  ∑ t, |F.residue G i x t - uniformLaw (B i) t|

/-- Fractional loss at the sampled residue. -/
def removed (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  loss (F.residue G i x (F.X i x)) (uniformLaw (B i) (F.X i x))

/-- The discrepancy up to the intermediate product of conditional marginals. -/
def delta (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j)

/-- Weighted discrepancy between the original pair law and the auxiliary law. -/
def pairCost (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => avg F.p fun x =>
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)

variable [DecidableEq I]

/-- Assumptions on probabilities, entropy, and overlap in Appendix A.4. -/
structure Hyp : Prop where
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwC : ∀ i, F.w i ≤ F.C / F.m
  hm : 1 ≤ F.m
  hA : 1 ≤ F.A
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hC : 0 ≤ F.C
  he : F.ε ≤ 1
  hY : ∀ i, entropy F.p (F.Y i) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.X i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, B i)
  hd : ∀ i t, F.b i (F.d i t) = t
  hdiag : ∀ i a b, F.L i i a b = 0
  hsymm : ∀ i j a b, F.L i j a b = F.L j i b a
  hL : ∀ i j a b, 0 ≤ F.L i j a b
  hLA : ∀ i j a b, F.L i j a b ≤ F.A
  hmean : ∀ i j a, avg (uniformLaw (B j)) (F.L i j a) ≤ 3

variable {F} {G : Ω → R}

omit [∀ i, Fintype (M i)]

namespace Hyp

lemma nonempty (h : F.Hyp) (i : I) : Nonempty (B i) := by
  by_contra! h₀
  have : IsEmpty Ω := ⟨fun x => h₀.false (F.X i x)⟩
  have h₁ := h.hp1
  simp [sum_of_isEmpty] at h₁

lemma ε_nonneg (h : F.Hyp) : 0 ≤ F.ε :=
  add_nonneg (mul_nonneg (zero_le_one.trans h.hD) (Real.sqrt_nonneg _)) h.hχ

lemma H_nonneg (h : F.Hyp) : 0 ≤ F.H := by
  have := h.hC
  unfold H
  positivity

lemma incident_nonneg (h : F.Hyp) (i : I) (x : Ω) : 0 ≤ F.incident i x :=
  avg_nonneg h.hw fun j => h.hL i j _ _

lemma second (h : F.Hyp) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x ^ 2)) ≤ F.H := by
  let : ∀ i, Nonempty (B i) := h.nonempty
  exact (degree_second h.hw h.hw1 h.hwC h.hdiag h.hL (zero_le_one.trans h.hA)
    h.hLA (by norm_num : (0 : ℝ) ≤ 3) h.hmean (by linarith [h.hχ]) h.hc).trans
      (second_constant h.hm h.hA h.hD h.hχ h.hC h.he)

lemma first (h : F.Hyp) :
    avg F.w (fun i => avg F.p (F.incident i)) ≤ Real.sqrt F.H :=
  Real.le_sqrt_of_sq_le ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 F.incident).trans h.second)

lemma resCost_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.resCost G i x ^ 2)) ≤ 2 * (F.C * F.ε) :=
  hG.row_uniform_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc

lemma resCost_mean (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (F.resCost G i)) ≤ Real.sqrt (2 * (F.C * F.ε)) :=
  Real.le_sqrt_of_sq_le
    ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 (F.resCost G)).trans (h.resCost_sq hG))

lemma removed_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.removed G i x ^ 2)) ≤ 2 * (F.C * F.ε) := by
  have hb := hG.row_deficit_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
  change _ ≤ 2 * avg F.w (fun i => deficit F.p G (F.X i))
  rw [← mul_avg]
  refine avg_mono h.hw fun i => ?_
  let := h.nonempty i
  let f := fun x t => loss (F.residue G i x t) (uniformLaw (B i) t) ^ 2
  have hf : ∀ x y, G x = G y → f x = f y := by
    intro x y hxy
    unfold f residue
    rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]
  change avg F.p (fun x => f x (F.X i x)) ≤ _
  rw [← avg_prob h.hp hf, deficit_eq_sum_kl h.hp, mul_sum]
  unfold avg
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (loss_sq_le_kl (prob_nonneg h.hp x) uniformLaw_nonneg
    (sum_prob_eq_one h.hp hx) (sum_uniformLaw _) (fun i _ => uniformLaw_pos i)) hx.le

lemma incident_removed (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) ≤
      Real.sqrt (F.H * (2 * (F.C * F.ε))) := by
  apply Real.le_sqrt_of_sq_le
  refine (avg_avg_mul_le h.hw h.hp F.incident (F.removed G)).trans ?_
  exact mul_le_mul h.second (h.removed_sq hG)
    (avg_nonneg h.hw fun _ => avg_nonneg h.hp fun _ => sq_nonneg _) h.H_nonneg

end Hyp
end Model
end Chowla.Entropy.Row
