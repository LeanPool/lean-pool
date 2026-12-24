/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Compare

/-! # Applying the row estimates at uniform block weights -/

@[expose] public section
noncomputable section

/-! ## Approximation of the conditional row mean

The conditional kernel gives a convex combination separately for each
residue progression. The same approximation is reused whenever the
conditioning label is the same.
-/

section

open Finset

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

lemma scaled_conditional {Ω : Type*} [Fintype Ω] {W : Waves} {K : ℝ}
    {w : Ω → ℝ} {u : Ω → Word} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hu : ∀ x, W.Scaled K (u x)) :
    W.Scaled K (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) := by
  have h : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  have h₁ : ∑ x, w x / ∑ y, w y ≤ 1 := by
    rw [← sum_div]
    rcases h.eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact zero_le_one
    exact (div_self hz.ne').le
  have he : (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) =
      (fun n => cav (fun x => w x / ∑ y, w y) (fun x => u x n)) := by
    funext n
    rw [cav, cav, Finset.sum_div]
    exact sum_congr rfl fun x _ => by rw [Complex.ofReal_div]; ring
  rw [he]
  exact scaled_average hK (fun x => div_nonneg (hw x) h) h₁ hu

namespace Stage.Rounded

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} (R : Rounded f W a K δ D)
  {J : Type*} [DecidableEq J] (G : S.Sample r → J)

lemma local_rows (hK : 0 ≤ K) (x : S.Sample r) :
    LocalRows W S.P S.N (2 * K) (fun i => R.experiment.CRow G i x) := by
  intro i b
  let w := fun y => if G y = G x ∧ (f.residue i y).val = b.val then S.prob r y else 0
  have hw (y) : 0 ≤ w y := ite_nonneg (f.prob_nonneg y) le_rfl
  refine ⟨_, scaled_conditional (by positivity : 0 ≤ 2 * K) hw (R.cost i), ?_⟩
  intro n hn
  change conditionalWord (S.prob r) G (f.residue i) (R.words i) x n = _
  have he : conditionalWeights (S.prob r) G (f.residue i) x n = w := by
    funext y
    simp only [conditionalWeights, hn, w]
  rw [conditionalWord, he]

/-- A word for each sample chosen as a function of the label. -/
structure Choice (e : ℝ) where
  /-- Word chosen for each sample. -/
  u : S.Sample r → Word
  cost : ∀ x, W.Scaled (2 * K) (u x)
  determined : ∀ x y, G x = G y → u x = u y
  error : ∀ x, energy ((fun n : Fin S.N => u x n.val) - R.experiment.C G x) ≤ (2 * K * e) ^ 2

lemma choose (hK : 0 < K) (happ : Approximation W S.P S.N e) :
    Nonempty (R.Choice G e) := by
  have h₁ (x : S.Sample r) :
      ∃ c : Word, W.Scaled (2 * K) c ∧
        energy ((fun n : Fin S.N => c n.val) - R.experiment.C G x) ≤ (2 * K * e) ^ 2 :=
    happ (by positivity : 0 < 2 * K) _ (R.local_rows G hK.le x)
  choose c hc he using h₁
  let rep := fun x => Set.rangeSplitting G (Set.rangeFactorization G x)
  have hrep (x) : G (rep x) = G x := Set.apply_rangeSplitting G _
  refine ⟨⟨fun x => c (rep x), fun _ => hc _, ?_, ?_⟩⟩
  · intro x y hxy
    exact congrArg c (congrArg (Set.rangeSplitting G)
      ((Set.rangeFactorization_eq_rangeFactorization_iff x y).mpr hxy))
  · intro x
    rw [← R.experiment.C_eq_of_eq (hrep x)]
    exact he _

variable {R G}

namespace Choice

variable (T : R.Choice G e)

/-- The assembled upper test. -/
def result : Word := S.assemble T.u

/-- The local test and its square in block coordinates. -/
def Z (x : S.Sample r) (v : Fin S.N) : ℂ := T.u x v.val

/-- Squared norm of the selected value viewed as a complex number. -/
def Zsq (x : S.Sample r) (v : Fin S.N) : ℂ := ((‖T.Z x v‖ ^ 2 : ℝ) : ℂ)

lemma tile_result (x : S.Sample r) : S.tile T.result x = T.Z x := tile_assemble T.u x

lemma tile_squares (x : S.Sample r) : S.tile (squares T.result) x = T.Zsq x := by
  funext n
  change ((‖S.tile T.result x n‖ ^ 2 : ℝ) : ℂ) = _
  rw [T.tile_result]
  rfl

lemma window : InWindow S.Y (r + 2 * S.ξ) T.result := f.assemble_window T.u

lemma aligned (hW : Relative W) (hK : 0 ≤ K) : W.Aligned S.N (2 * K) T.result :=
  assemble_aligned hW (by positivity) T.cost

lemma covered : S.Covered r T.result := assemble_covered T.u

lemma Z_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Z x v‖ ≤ 2 * K := (T.cost x).bound (by positivity) v.val

lemma Zsq_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Zsq x v‖ ≤ (2 * K) ^ 2 := by
  rw [Zsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) _

lemma Z_eq {x y : S.Sample r} (hxy : G x = G y) : T.Z x = T.Z y := by
  funext n
  exact congrFun (T.determined x y hxy) n.val

lemma Zsq_eq {x y : S.Sample r} (hxy : G x = G y) : T.Zsq x = T.Zsq y := by
  funext n
  rw [Zsq, Zsq, T.Z_eq hxy]

end Choice
end Stage.Rounded
end Chowla.Raise

end

open Finset

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

/-- A common bound for the three normalized block errors. -/
def localError (K δ e ε : ℝ) : ℝ := 256 * (K * δ + K ^ 2 * (e + Real.sqrt ε))

lemma testFactor_two : testFactor 2 ≤ 4 := by
  have h₁ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (2 * 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold testFactor
  linarith

lemma pairFactor_two : pairFactor 2 + 2 ≤ 50 := by
  have h₁ : Real.sqrt (2 * (9 + 2 * 3)) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (Real.sqrt (2 * (9 + 2 * 3))) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h₃ : Real.sqrt (2 * (9 + 2 * 3) * (2 * 2)) ≤ 11 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₄ : Real.sqrt (2 * 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold pairFactor
  linarith

lemma cav_distance {I : Type*} [Fintype I] {w : I → ℝ} {a b : I → ℂ} {T : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ∀ i, ‖a i - b i‖ ≤ T) :
    ‖cav w a - cav w b‖ ≤ T := by
  rw [← cav_sub]
  exact norm_cav_le hw hw1 h

lemma three_errors {a b c d : ℂ} {E F G : ℝ}
    (h₁ : ‖a - b‖ ≤ E) (h₂ : ‖b - c‖ ≤ F) (h₃ : ‖c - d‖ ≤ G) :
    ‖a - d‖ ≤ E + F + G :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add h₁ h₂)) h₃)

namespace Stage.Rounded.Choice

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} {R : Rounded f W a K δ D}
  {J : Type*} [DecidableEq J] {G : S.Sample r → J}

lemma mean_bound (hc : R.experiment.Conditioned G) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.C G x v‖ ≤ 2 * K :=
  norm_cav_le S.w_nonneg f.weight_sum (fun i => hc.row_bound i x v)

variable (T : R.Choice G e)

/-- Three averages before the common harmonic mass is restored. -/
def power : ℂ := cav (S.prob r) fun x => (energy (T.Z x) : ℂ)

/-- Average pairing of the transported word on a sampled tile with the chosen test. -/
def adj : ℂ := cav (S.prob r) fun x => pair (S.tile (transport S.P a) x) (T.Z x)

/-- Mean pairing of the centered residue count with the squared test norm. -/
def marked : ℂ := cav (S.prob r) fun x => pair (R.experiment.ν x - 1) (T.Zsq x)

lemma local_power (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖T.power - S.localOff r a‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.power - (avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ)‖ ≤
      2 * (2 * K * e * (2 * K)) := by
    rw [← cav_ofReal]
    exact cav_distance f.prob_nonneg f.prob_sum fun x =>
      energy_distance f.Npos (by positivity : 0 ≤ 2 * K * e) (by positivity : 0 ≤ 2 * K)
        (T.error x) (T.Z_bound hK x) (mean_bound hc x)
  have h₂ := hc.energy_bound
  rw [R.epsilon] at h₂
  change ‖(avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ) - R.experiment.off‖ ≤
    (2 * K) ^ 2 * ((pairFactor 2 + 2) * Real.sqrt (S.infoError D)) at h₂
  refine (three_errors h₁ h₂ (R.pair_round hF hδ hK ha)).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pairFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg (2 * K))
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_adj (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.adj - T.power‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.adj - cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x))‖ ≤
      3 * (δ * (2 * K)) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_sub]
    exact R.test_round hδ (by positivity : 0 ≤ 2 * K) x (T.Z_bound hK x)
  have h₂ := hc.test T.Z (2 * K) (by positivity) (T.Z_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Z_eq))
  simp only [pair_sub, cav_sub, R.epsilon] at h₂
  change ‖cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x)) -
    cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x))‖ ≤
      3 * (2 * K * (2 * K)) * (testFactor 2 * Real.sqrt (S.infoError D)) at h₂
  have h₃ : ‖cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x)) - T.power‖ ≤
      2 * K * e * (2 * K) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_self]
    exact pair_distance_left f.Npos (by positivity : 0 ≤ 2 * K * e) (by positivity : 0 ≤ 2 * K)
      (T.error x) (T.Z_bound hK x)
  refine (three_errors h₁ h₂ h₃).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_mark (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.marked‖ ≤ localError K δ e (S.infoError D) := by
  have hm := hc.mark T.Zsq ((2 * K) ^ 2) (sq_nonneg _) (T.Zsq_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Zsq_eq))
  rw [R.epsilon] at hm
  change ‖T.marked‖ ≤ 3 * (2 * K) ^ 2 * (testFactor 2 * Real.sqrt (S.infoError D)) at hm
  refine hm.trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

end Stage.Rounded.Choice
end Chowla.Raise
