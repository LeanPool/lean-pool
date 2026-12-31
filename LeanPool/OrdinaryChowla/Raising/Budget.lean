/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Raise
public import LeanPool.OrdinaryChowla.Raising.Local
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit numerical conditions sufficient for raising -/

@[expose] public section
noncomputable section

/-! ## Restoring the harmonic mass in the four block calculations -/

section

open Finset

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

variable {S : Stage} {W : Waves} {a : Word} {r K δ D e : ℝ} {f : S.Frame r}

/-- Uniform bound for the reciprocal-weight error per unit of sampled mass. -/
def gridError (S : Stage) (K : ℝ) : ℝ := S.drift * (16 * (S.B : ℝ) ^ 2 * K ^ 2)

lemma Valid.grid_nonneg (h : S.Valid) (K : ℝ) : 0 ≤ S.gridError K :=
  mul_nonneg h.drift_pos.le (by positivity)

lemma Frame.restore_off (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - (S.total r : ℂ) * S.localOff r a‖ ≤ S.total r * S.gridError K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  rw [off, localOff, ← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun j => ?_
  rw [← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun i => ?_
  by_cases hij : i = j
  · simp only [hij, ite_true, cav_const f.prob_sum, mul_zero, sub_zero, norm_zero]
    exact mul_nonneg f.total_pos.le (f.grid_nonneg _)
  simp only [ite_eq_right hij]
  refine f.freeze_ip (a := lifted i.val a) (b := lifted j.val a)
    (T := 16 * (S.B : ℝ) ^ 2 * K ^ 2) ?_ ?_
  · exact fun n hn _ => f.covers_window (f.lifted_cover ha i) n hn
  intro x v
  refine (mul_le_mul (f.lifted_bound hb i _) (f.lifted_bound hb j _)
    (norm_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg (sq_nonneg (S.B : ℝ)) (sq_nonneg K)]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

lemma restore_power (hK : 0 ≤ K) :
    ‖((size T.result ^ 2 : ℝ) : ℂ) - (S.total r : ℂ) * T.power‖ ≤
      S.total r * S.gridError K := by
  have hB : (1 : ℝ) ≤ S.B := by exact_mod_cast f.base
  have hb (x : S.Sample r) (v : Fin S.N) :
      ‖T.result (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤ 16 * (S.B : ℝ) ^ 2 * K ^ 2 := by
    change ‖S.tile T.result x v‖ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result, ← sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) 2).trans ?_
    have ht := le_mul_of_one_le_left (sq_nonneg K) (one_le_pow₀ hB (n := 2))
    linarith only [ht, sq_nonneg K]
  have hp := f.freeze_ip (a := T.result) (b := T.result) (fun n hn _ => T.covered n hn) hb
  change ‖ip T.result T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile T.result x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_self, blockIntegral, T.tile_result, pair_self, power, gridError] using hp

lemma restore_adj (hK : 0 ≤ K) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip a (U S.P T.result) - (S.total r : ℂ) * T.adj‖ ≤ S.total r * S.gridError K := by
  have hB : (1 : ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖transport S.P a (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤
        16 * (S.B : ℝ) ^ 2 * K ^ 2 := by
    change _ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result]
    refine (mul_le_mul (f.transport_bound hb _) (T.Z_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0 : ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0 : ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := transport S.P a) (b := T.result)
    (fun n _ hn => T.covered n hn) ht
  change ‖ip (transport S.P a) T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile (transport S.P a) x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_transport f.prime T.window.finite, blockIntegral, T.tile_result, adj,
    gridError] using hp

lemma restore_mark (hK : 0 ≤ K) :
    ‖ip (fun n => (mark S.P n : ℂ) - 1) (squares T.result) - (S.total r : ℂ) * T.marked‖ ≤
      S.total r * S.gridError K := by
  let m : Word := fun n => (mark S.P n : ℂ) - 1
  have hm (x : S.Sample r) : S.tile m x = R.experiment.ν x - 1 := by
    funext v
    rw [Pi.sub_apply, R.mark_eq]
    rfl
  have hB : (1 : ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖m (S.point x v)‖ * ‖squares T.result (S.point x v)‖ ≤ 16 * (S.B : ℝ) ^ 2 * K ^ 2 := by
    change _ * ‖S.tile (squares T.result) x v‖ ≤ _
    rw [T.tile_squares]
    refine (mul_le_mul (f.mark_bound _) (T.Zsq_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0 : ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0 : ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := m) (b := squares T.result)
    (fun n _ hn => T.covered n (fun hz => hn (by simp [squares, hz]))) ht
  change ‖ip m (squares T.result) - S.blockIntegral (fun x : S.Sample r =>
      pair (S.tile m x) (S.tile (squares T.result) x))‖ ≤ _ at hp
  simp only [blockIntegral, hm, T.tile_squares] at hp
  exact hp

end Rounded.Choice
end Chowla.Raise.Stage

end

/-! ## Combining the three errors in the raising estimate -/

section

open Finset

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

private lemma restore_two {M G L : ℝ} {a b u v : ℂ} (hM : 0 ≤ M)
    (ha : ‖a - M * u‖ ≤ M * G) (hb : ‖b - M * v‖ ≤ M * G) (h : ‖u - v‖ ≤ L) :
    ‖a - b‖ ≤ M * (2 * G + L) := by
  have h' : ‖M * u - M * v‖ ≤ M * L := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left h hM
  rw [norm_sub_rev] at hb
  exact (three_errors ha h' hb).trans_eq (by ring)

namespace Stage

variable {S : Stage} {W : Waves} {a c : Word} {r K δ D e E : ℝ} {f : S.Frame r}

/-- Price of one comparison after restoring the harmonic mass, including
the omitted lower diagonal. -/
def price (S : Stage) (K δ D e : ℝ) : ℝ :=
  512 * (2 * S.gridError K + localError K δ e (S.infoError D)) + 2 / S.P.card * (64 * K ^ 2)

/-- Bounds relative to the norm of the constructed word. -/
structure Comparison (S : Stage) (a c : Word) (E : ℝ) : Prop where
  power : |size c ^ 2 - size (U S.P a) ^ 2| ≤ E
  adj : ‖ip a (U S.P c) - ((size c ^ 2 : ℝ) : ℂ)‖ ≤ E
  lower : size (U S.P c) ^ 2 ≤ size c ^ 2 + E

lemma Comparison.combined (h : S.Comparison a c E) :
    |size c ^ 2 - size (U S.P a) ^ 2| +
    ‖ip a (U S.P c) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ +
    max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 5 * E := by
  have hp : ‖((size c ^ 2 : ℝ) : ℂ) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h.power
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h.adj hp)
  have he : 0 ≤ E := (abs_nonneg _).trans h.power
  have hm : max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 2 * E := by
    refine max_le (by positivity) ?_
    linarith [h.lower, (abs_le.mp h.power).2]
  linarith only [ha, hm, h.power]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

/-- The price is uniform in the support radius and the selected words. -/
lemma comparison (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    S.Comparison a T.result (S.price K δ D e) := by
  let L := localError K δ e (S.infoError D)
  have hl : 0 ≤ L := by unfold L localError; positivity
  have hg := f.grid_nonneg K
  have hm : S.total r * (2 * S.gridError K + L) ≤ 512 * (2 * S.gridError K + L) :=
    mul_le_mul_of_nonneg_right f.total_le (by positivity)
  have hd : 512 * (2 * S.gridError K + L) ≤ S.price K δ D e :=
    le_add_of_nonneg_right (by positivity)
  constructor
  · have hn := restore_two f.total_pos.le (T.restore_power hK) (f.restore_off ha hb)
      (T.local_power hF hc hK hδ he hb)
    have hq := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hn.trans hm) (f.off_error ha hb))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hq
    exact hq
  · exact (restore_two f.total_pos.le (T.restore_adj hK hb) (T.restore_power hK)
      (T.local_adj hF hc hK hδ he)).trans (hm.trans hd)
  · have h₀ : ‖(0 : ℂ) - S.total r * (0 : ℂ)‖ ≤ S.total r * S.gridError K := by
      rw [mul_zero, sub_zero, norm_zero]
      exact mul_nonneg f.total_pos.le hg
    have hn := restore_two f.total_pos.le (T.restore_mark hK) h₀
      (show ‖T.marked - 0‖ ≤ L by rw [sub_zero]; exact T.local_mark hF hc hK hδ he)
    rw [sub_zero] at hn
    exact (f.lower_size_bound T.window.finite).trans (add_le_add le_rfl (hn.trans (hm.trans hd)))

end Rounded.Choice

/-- Finite raising with a given dictionary of rounded lower rows. -/
theorem Frame.raise_from_dictionary (f : S.Frame r) (hW : Relative W)
    (hK : 0 < K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (hD : 1 ≤ S.messageCap D)
    (hi : S.infoError (S.messageCap D) ≤ 1)
    (hnet : HullNet W S.h (2 * K) δ D) (happ : Approximation W S.P S.N e)
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    ∃ c : Word, InWindow S.Y (r + 2 * S.ξ) c ∧ W.Aligned S.N (2 * K) c ∧
      S.Comparison a c (S.price K δ (S.messageCap D) e) := by
  obtain ⟨R⟩ := f.rounded hW hcost hnet
  have hF := R.hypotheses hK.le hD hi
  obtain ⟨G, hG⟩ := hF.exists_conditioned
  obtain ⟨T⟩ := R.choose G hK happ
  exact ⟨T.result, T.window, T.aligned hW hK.le,
    T.comparison hF hG hK.le hδ he ha (hcost.bound f.length)⟩

end Stage
end Chowla.Raise

end

/-! ## A single raising step in harmonic measure (Appendix A.5)

`Stage.Valid.raised` has the exact conclusion used by the walk and the
two-band ladder. Its remaining numerical conditions, collected in
`Stage.Budget`, are independent of the word and the support radius.
-/

section

open Real (exp log)

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band

namespace Stage

variable {S : Stage} {W : Waves} {K K' δ δ' D e η L t z : ℝ} {n : ℕ}

/-- Scalar conditions for net size, entropy, and the final error at the
largest cost permitted in the raising step. -/
structure Budget (S : Stage) (z : ℝ) (n : ℕ) (η L t : ℝ) : Prop where
  samples : 0 < n
  mesh : 0 ≤ η
  parameter : 0 < t
  small : t ≤ 1 / 3
  entropy : 1 ≤ S.messageCap (n * L)
  information : S.infoError (S.messageCap (n * L)) ≤ 1
  price : 5 * S.price (exp (Real.sqrt z)) (netError S.h n (2 * exp (Real.sqrt z)) η t)
      (S.messageCap (n * L)) (exp (-z)) ≤ exp (-z / 2)

lemma Valid.price_mono (h : S.Valid) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (he : 0 ≤ e) :
    S.price K δ D e ≤ S.price K' δ' D e := by
  have := h.drift_pos
  have hk := hK.trans hKK
  unfold price gridError localError
  gcongr

lemma Valid.net_mono (h : S.Valid) (hη : 0 ≤ η) (ht : 0 ≤ t) (hK : 0 ≤ K) (hKK : K ≤ K') :
    0 ≤ netError S.h n (2 * K) η t ∧
    netError S.h n (2 * K) η t ≤ netError S.h n (2 * K') η t := by
  have hh : (1 : ℝ) ≤ S.h := by exact_mod_cast h.length
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ 4 * S.h by linarith)
  unfold netError
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩

/-- The finite form of the raising lemma. The mesh and the approximation
input refer only to the fixed wave class. -/
theorem Valid.raised (h : S.Valid) (hW : Relative W) (hb : S.Budget z n η L t)
    (hnet : AtomNet W S.h η L) (happ : Approximation W S.P S.N (exp (-z))) :
    Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z := by
  intro r K a hr hr' hk hk' ha hcost
  have f : S.Frame r := ⟨h, hr, hr'⟩
  have hK : 0 < K := zero_lt_one.trans_le hk
  obtain ⟨hδ, hδδ⟩ := h.net_mono (n := n) hb.mesh hb.parameter.le hK.le hk'
  have ht := hnet.hull h.length hb.samples (by positivity : 0 ≤ 2 * K) hb.parameter hb.small
  obtain ⟨c, hw, hc, hcomp⟩ := f.raise_from_dictionary hW hK hδ (Real.exp_pos _).le hb.entropy
    hb.information ht happ ha hcost
  refine ⟨c, hw, hc, hcomp.combined.trans (le_trans ?_ hb.price)⟩
  exact mul_le_mul_of_nonneg_left (h.price_mono hK.le hk' hδ hδδ (Real.exp_pos _).le)
    (by norm_num)

end Stage

/-- The norm consequence of raising follows from positivity of the squared
distance from the lowered upper test. -/
theorem size_lower_bound {S : Stage} {W : Waves} {a : Word} {K r z : ℝ}
    (h : S.Valid) (hraise : Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hk : 1 ≤ K) (hk' : K ≤ exp (Real.sqrt z))
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    size (U S.P a) ≤ size a + 2 * exp (-z / 4) := by
  obtain ⟨c, hc, _, he⟩ := hraise hr hr' hk hk' ha hcost
  have hfin := finite_U h.prime hc.finite
  have h₁ := cross_diff_le a hfin (size (U S.P a) ^ 2)
  have h₂ := size_sub ha.finite hfin 1
  rw [one_smul, one_pow, one_mul, mul_one] at h₂
  have h₃ := sq_nonneg (size (a - U S.P c))
  have h₄ := le_max_right (0 : ℝ) (size (U S.P c) ^ 2 - size (U S.P a) ^ 2)
  have h₅ : size (U S.P a) ^ 2 ≤ size a ^ 2 + 2 * exp (-z / 2) := by
    have h₆ := (abs_le.mp h₁).1
    linarith only [he, h₂, h₃, h₄, h₆, abs_nonneg (size c ^ 2 - size (U S.P a) ^ 2),
      le_max_left (0 : ℝ) (size (U S.P c) ^ 2 - size (U S.P a) ^ 2)]
  have h₆ : exp (-z / 2) = exp (-z / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h₆] at h₅
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg _) (by positivity))
  nlinarith only [h₅, mul_nonneg (size_nonneg a) (Real.exp_pos (-z / 4)).le,
    sq_nonneg (exp (-z / 4))]

end Chowla.Raise

end

open Real (exp log)

namespace Chowla.Raise
open Entropy Entropy.Row

lemma absorb_constant {z : ℝ} (hz : 100 ≤ z) :
    40000000 * (exp (Real.sqrt z)) ^ 2 * exp (-z) ≤ exp (-z / 2) := by
  have hc : 40000000 ≤ exp 30 := by
    calc
      _ ≤ (2 : ℝ) ^ 30 := by norm_num
      _ ≤ (exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have hs : 2 * Real.sqrt z ≤ z / 2 - 30 := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ z), sq_nonneg (Real.sqrt z - 10)]
  calc
    _ ≤ exp 30 * (exp (Real.sqrt z)) ^ 2 * exp (-z) := by gcongr
    _ ≤ _ := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

namespace Stage

variable {S : Stage} {z η L t K D : ℝ} {n : ℕ}

lemma netError_le (hK : 0 ≤ K) (ht : 0 < t) (hn : 0 < n)
    (hη : η ≤ t) (hln : log (4 * S.h) ≤ n * t ^ 2) :
    netError S.h n (2 * K) η t ≤ 44 * K * t := by
  have hs : log (4 * S.h) / (n * t) ≤ t := (div_le_iff₀ (by positivity)).mpr
    (hln.trans_eq (by ring))
  unfold netError
  linarith only [mul_le_mul_of_nonneg_left hη hK, mul_le_mul_of_nonneg_left hs hK]

lemma price_le (hK : 0 ≤ K) (ht : 0 ≤ t) {δ : ℝ} (hδ : δ ≤ 44 * K * t)
    (hi : S.infoError D ≤ t ^ 2) (hg : S.drift * (S.B : ℝ) ^ 2 ≤ t)
    (hm : (S.P.card : ℝ)⁻¹ ≤ t) :
    5 * S.price K δ D t ≤ 40000000 * K ^ 2 * t := by
  have h₁ : Real.sqrt (S.infoError D) ≤ t := (Real.sqrt_le_left ht).mpr hi
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg K)
  have h₃ := mul_le_mul_of_nonneg_right hg (sq_nonneg K)
  have h₄ := mul_le_mul_of_nonneg_right hm (sq_nonneg K)
  have h₅ := mul_le_mul_of_nonneg_left hδ hK
  unfold price gridError localError
  rw [div_eq_mul_inv]
  linarith only [h₂, h₃, h₄, h₅, mul_nonneg (sq_nonneg K) ht]

/-- All the approximation, sampling and grid errors may be compared
directly to `exp (-z)` before accounting for the cost allowance. -/
theorem Budget.of_bounds (hz : 100 ≤ z) (hn : 0 < n) (hη : 0 ≤ η) (hmesh : η ≤ exp (-z))
    (hln : log (4 * S.h) ≤ n * exp (-z) ^ 2)
    (hD : 1 ≤ S.messageCap (n * L))
    (hi : S.infoError (S.messageCap (n * L)) ≤ exp (-z) ^ 2)
    (hg : S.drift * (S.B : ℝ) ^ 2 ≤ exp (-z))
    (hm : (S.P.card : ℝ)⁻¹ ≤ exp (-z)) :
    S.Budget z n η L (exp (-z)) := by
  have ht := Real.exp_pos (-z)
  have hs : exp (-z) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp z])
  refine ⟨hn, hη, ht, hs, hD, hi.trans (by nlinarith), ?_⟩
  exact (price_le (Real.exp_pos _).le ht.le
    (netError_le (Real.exp_pos _).le ht hn hmesh hln) hi hg hm).trans (absorb_constant hz)

end Stage
end Chowla.Raise
