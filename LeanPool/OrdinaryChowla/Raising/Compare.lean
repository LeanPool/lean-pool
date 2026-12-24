/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Empirical
public import LeanPool.OrdinaryChowla.Raising.Jensen

/-! # Error of the local row rounding after averaging the divisibility weights -/

@[expose] public section
noncomputable section

/-! ## Uniform approximation of a block by a finite dictionary of scaled words -/

section

open Finset
open Real (exp log)

namespace Chowla.Raise

open Levels Empirical

/-- The mesh obtained by averaging `n` waves approximated with tolerance `η`.
The parameter `t` is the exponential moment parameter. -/
def netError (h n : ℕ) (K η t : ℝ) : ℝ :=
  2 * K * (η + 9 * t + log (4 * h) / (n * t))

variable {h n : ℕ} {W : Waves} {K η t L : ℝ}

namespace Empirical

variable {D : Finset Word} {a : Word}

/-- Scaled sum of the sampled words. -/
def sample (K : ℝ) (f : Fin n → D) : Word :=
  (K / n) • ∑ i, (f i).val

lemma sample_scaled (hn : 0 < n) (hmem : ∀ d ∈ D, d ∈ W.atoms) (K : ℝ) (f : Fin n → D) :
    W.Scaled K (sample K f) := by
  have hs := scaled_sum (W := W) (k := fun _ => (1 : ℝ)) (f := fun i => (f i).val)
    univ (fun _ _ => zero_le_one) (fun i _ => Waves.Scaled.atom (hmem _ (f i).property))
  have ht := hs.scale (K / n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ hn', sample] using ht

lemma sample_sub (hn : 0 < n) (K : ℝ) (f : Fin n → D) (a : Word) :
    sample K f - K • a = (K / n : ℝ) • ∑ i, ((f i).val - a) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, div_mul_cancel₀ _ hn']
  rfl

lemma sample_error (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K) (ht : 0 < t)
    (f : Fin n → D) (hf : potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t * η + 9 * t ^ 2))) (i : ℕ) (hi : i < h) :
    ‖sample K f i - (K • a) i‖ ≤ netError h n K η t := by
  let v := ∑ i, ((f i).val - a)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < 4 * h := by positivity
  have hb (j : Axis h) :
      axis j v ≤ n * (η + 9 * t + log (4 * h) / (n * t)) := by
    have hj : exp (t * axis j v) ≤ (4 * (h : ℝ)) * exp (n * (t * η + 9 * t ^ 2)) :=
      (single_le_sum (f := fun k : Axis h => exp (t * axis k v))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hf
    have hz := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp, Real.log_mul hh'.ne' (Real.exp_pos _).ne', Real.log_exp] at hz
    apply le_of_mul_le_mul_left _ ht
    refine hz.trans_eq ?_
    field_simp
    ring
  have hi' := norm_le_of_axes hb (⟨i, hi⟩ : Fin h)
  change ‖(sample K f - K • a) i‖ ≤ _
  rw [sample_sub hn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi' (div_nonneg hK hn'.le)).trans_eq ?_
  unfold netError
  calc
    _ = (K / n * n) * (2 * (η + 9 * t + log (4 * h) / (n * t))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn'.ne']; ring

end Empirical

/-- The logarithmic dictionary size grows by just the sample count. -/
theorem AtomNet.hull (hnet : AtomNet W h η L) (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    HullNet W h K (netError h n K η t) (n * L) := by
  classical
  obtain ⟨D, hD, hcard, hmem, hclose⟩ := hnet
  let : Nonempty D := hD.coe_sort
  let T := (univ : Finset (Fin n → D)).image (sample K)
  have hT : T.Nonempty := univ_nonempty.image _
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · have hc : T.card ≤ D.card ^ n := by
      simpa [Fintype.card_fun] using
        (card_image_le (s := (univ : Finset (Fin n → D))) (f := sample K))
    have ht : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
    have hl : log T.card ≤ log ((D.card : ℝ) ^ n) :=
      Real.log_le_log ht (by exact_mod_cast hc)
    rw [Real.log_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  · intro d hd
    obtain ⟨f, _, rfl⟩ := mem_image.mp hd
    exact sample_scaled hn hmem K f
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨f, hf⟩ := empirical hD hmem hclose ha ht.le ht' n
    exact ⟨_, mem_image_of_mem (sample K) (mem_univ f), sample_error hh hn hK ht f hf⟩

end Chowla.Raise

end

/-! ## Rounding the sampled lower rows

Each individual row reads at most two consecutive aligned lower blocks.
Rounding these rows in their local coordinates gives a uniform finite
dictionary. The error will be charged only after averaging the row weights.
-/

section

open Finset

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

open scoped Classical in
lemma dictionary_entropy {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {q : ℕ} (hq : 0 < q) (b : Ω → Fin q) {D : Finset Word} (hD : D.Nonempty)
    (v : Ω → Word) (hv : ∀ x, v x ∈ D) :
    entropy p (joint b v) ≤ Real.log q + Real.log D.card := by
  let d := fun x => (⟨v x, hv x⟩ : D)
  have he : entropy p (joint b v) = entropy p (joint b d) :=
    entropy_congr (fun i j => by simp [d])
  rw [he]
  refine (ent_le_card hp).trans_eq ?_
  rw [hp1, one_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast (card_pos.mpr hD).ne')

namespace Stage

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D L : ℝ}

/-- Common entropy limit for residue and dictionary word. -/
def messageCap (S : Stage) (L : ℝ) : ℝ := Real.log (2 * (S.B : ℝ)) + L

/-- Error parameter in the finite conditioning lemma, with exact uniform
initial residues. -/
def infoError (S : Stage) (D : ℝ) : ℝ :=
  rowError S.P.card (overlapCap S.N S.B) D 0

open scoped Classical in
/-- A table of approximations of the lower rows on the sampled grid. -/
structure Rounded (f : S.Frame r) (W : Waves) (a : Word) (K δ D : ℝ) where
  /-- Rounded approximation to each raw word for each prime and sample. -/
  words : S.P → S.Sample r → Word
  cost : ∀ i x, W.Scaled (2 * K) (words i x)
  close : ∀ i x t, t < S.h → ‖words i x t - f.raw a i x t‖ ≤ δ
  entropy : ∀ i, Entropy.entropy (S.prob r) (joint (f.residue i) (words i)) ≤ D

lemma Frame.rounded (f : S.Frame r) (hW : Relative W)
    (ha : W.Aligned S.h K a) (hnet : HullNet W S.h (2 * K) δ L) :
    Nonempty (Rounded f W a K δ (S.messageCap L)) := by
  classical
  obtain ⟨T, hT, hlog, hcost, hcover⟩ := hnet
  have hs (i : S.P) (x : S.Sample r) :
      ∃ d ∈ T, ∀ t < S.h, ‖d t - f.raw a i x t‖ ≤ δ := by
    obtain ⟨v, hv, he⟩ := hW.segment (f.offset_pos i x) f.length ha
    obtain ⟨d, hd, hh⟩ := hcover v hv
    refine ⟨d, hd, fun t ht => ?_⟩
    simpa only [Valid.raw, he t ht] using hh t ht
  choose u hu hclose using hs
  refine ⟨⟨u, fun i x => hcost _ (hu i x), hclose, ?_⟩⟩
  intro i
  have hp := (f.prime _ i.property).pos
  refine (dictionary_entropy f.prob_nonneg f.prob_sum hp _ hT _ (hu i)).trans ?_
  exact add_le_add (Real.log_le_log (Nat.cast_pos.mpr hp)
    (by exact_mod_cast f.prime_le i.property)) hlog

namespace Rounded

variable {f : S.Frame r} (R : Rounded f W a K δ D)

/-- The finite row experiment for this table. -/
abbrev experiment : Family (S.Sample r) S.P where
  N := S.N
  P := S.B
  q := fun i => i.val
  p := S.prob r
  w := S.w
  b := f.residue
  a := R.words
  K := 2 * K
  D := D
  W := 2
  χ := 0

lemma epsilon : R.experiment.ε = S.infoError D := by
  simp only [Family.ε, infoError, Fintype.card_coe]

lemma word_bound (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (t : ℕ) :
    ‖R.words i x t‖ ≤ 2 * K := (R.cost i x).bound (by positivity) t

lemma hypotheses (hK : 0 ≤ K) (hD : 1 ≤ D) (he : S.infoError D ≤ 1) :
    R.experiment.Hyp := by
  refine ⟨f.geo, f.prob_nonneg, f.prob_sum, S.w_nonneg, f.weight_sum, f.weight_max,
    hD, le_rfl, by norm_num [experiment], ?_, R.epsilon.trans_le he,
    R.word_bound hK, R.entropy, ?_⟩
  · change 0 ≤ 2 * K
    positivity
  · change ∀ b : ∀ i : S.P, Fin i.val, atom (S.prob r) (fun x i => f.residue i x) b ≤
      (1 + 0) / Fintype.card (∀ i : S.P, Fin i.val)
    intro b
    rw [f.residue_atom, add_zero]

lemma row_distance (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v - lifted i.val a (S.point x v)‖ ≤ spike (f.residue i x) v * δ := by
  rw [← f.response_raw]
  change ‖response (f.residue i) (R.words i) x v - response (f.residue i) (f.raw a i) x v‖ ≤ _
  rw [response, response, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (R.close i x _ (f.index_lt i v)) (spike_nonneg ..)

lemma mark_eq (x : S.Sample r) (v : Fin S.N) :
    R.experiment.ν x v = (Band.mark S.P (S.point x v) : ℂ) := by
  change cav S.w (fun i => (spike (f.residue i x) v : ℂ)) = _
  rw [cav_ofReal, f.mark_eq]
  congr 1
  exact avg_congr fun i => by simp only [spike, f.residue_iff]

end Rounded
end Stage
end Chowla.Raise

end

/-! ## Local block error estimates for rounding and approximation -/

section

open Finset
open scoped ComplexConjugate

namespace Chowla.Raise
open Entropy Entropy.Row

variable {N : ℕ} {K T δ E : ℝ} {a b c d z : Fin N → ℂ}

lemma pair_sub_right (a b c : Fin N → ℂ) : pair a (b - c) = pair a b - pair a c := by
  simp only [pair, Pi.sub_apply, map_sub, mul_sub, cav_sub]

lemma row_test_change {p : ℕ} {s : Fin p} (hN : 0 < N) (hp : p ≤ 2 * N)
    (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (h : ∀ n, ‖a n - b n‖ ≤ spike s n * δ) (hz : ∀ n, ‖z n‖ ≤ T) :
    ‖pair (a - b) z‖ ≤ 3 * (δ * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw (Fin N)) (fun v => spike s v * (δ * T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun v => ?_
    rw [← mul_assoc]
    exact mul_le_mul (h v) (hz v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hp s) (mul_nonneg hδ hT)

lemma product_change (a b c d : ℂ) :
    ‖a * conj b - c * conj d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a * conj b - c * conj d = (a - c) * conj b + c * conj (b - d) by
    rw [map_sub]; ring]
  exact (norm_add_le _ _).trans_eq
    (by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj])

lemma row_pair_change {p q : ℕ} {s : Fin p} {t : Fin q} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (ha : ∀ n, ‖a n - c n‖ ≤ spike s n * δ) (hb : ∀ n, ‖b n - d n‖ ≤ spike t n * δ)
    (hc : ∀ n, ‖c n‖ ≤ spike s n * K) (hb' : ∀ n, ‖b n‖ ≤ spike t n * (2 * K)) :
    ‖pair a b - pair c d‖ ≤ (3 * K * δ) * overlap N s t := by
  rw [pair, pair, ← cav_sub, overlap, ← mul_avg]
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans (avg_mono uniformLaw_nonneg fun v => ?_)
  refine (product_change ..).trans ?_
  have h₁ := mul_le_mul (ha v) (hb' v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  have h₂ := mul_le_mul (hc v) (hb v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hK)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma avg_distance (hN : 0 < N) (hE : 0 ≤ E) (he : energy (a - b) ≤ E ^ 2) :
    avg (uniformLaw _) (fun v => ‖(a - b) v‖) ≤ E := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h := Real.le_sqrt_of_sq_le
    ((sq_mean_le_mean_sq uniformLaw_nonneg (sum_uniformLaw (Fin N))
      (fun v => ‖(a - b) v‖)).trans he)
  rwa [Real.sqrt_sq hE] at h

lemma pair_distance_left (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a - b) ≤ E ^ 2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair a z - pair b z‖ ≤ E * K := by
  rw [← pair_sub]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  exact avg_mono uniformLaw_nonneg fun v => mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma pair_distance_right (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a - b) ≤ E ^ 2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair z a - pair z b‖ ≤ E * K := by
  rw [← pair_sub_right]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  refine avg_mono uniformLaw_nonneg fun v => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma energy_distance (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a - b) ≤ E ^ 2) (ha : ∀ v, ‖a v‖ ≤ K) (hb : ∀ v, ‖b v‖ ≤ K) :
    ‖(energy a : ℂ) - (energy b : ℂ)‖ ≤ 2 * (E * K) := by
  rw [← pair_self, ← pair_self, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pair b a) _).trans
    (add_le_add (pair_distance_left hN hE hK he ha) (pair_distance_right hN hE hK he hb))

end Chowla.Raise

end

open Finset

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic Entropy Entropy.Row

variable (S : Stage) {r : ℝ}

/-- Restrict a sequence to a sampled block, in local zero-based coordinates. -/
def tile (a : Word) (x : S.Sample r) : Fin S.N → ℂ := fun v => a (S.point x v)

/-- Raw off-diagonal average with the reciprocal weights frozen. -/
def localOff (r : ℝ) (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i => cav (S.prob r) fun x =>
    if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x)

variable {S} {W : Waves} {a : Word} {K δ D : ℝ} {f : S.Frame r}

lemma tile_assemble (u : S.Sample r → Word) (x : S.Sample r) :
    S.tile (S.assemble u) x = (fun n => u x n.val) := funext (S.assemble_point u x)

lemma Valid.tile_transport (h : S.Valid) (a : Word) (x : S.Sample r) :
    S.tile (transport S.P a) x = fun v => cav S.w (fun i => S.tile (lifted i.val a) x v) :=
  funext (fun _ => h.transport_eq _ _)

namespace Rounded

variable (R : Rounded f W a K δ D)

lemma test_round {T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (x : S.Sample r)
    {Z : Fin S.N → ℂ} (hZ : ∀ v, ‖Z v‖ ≤ T) :
    ‖pair (R.experiment.B x - S.tile (transport S.P a) x) Z‖ ≤ 3 * (δ * T) := by
  rw [pair_sub, f.tile_transport]
  change ‖pair (fun v => cav S.w (fun i => R.experiment.row i x v)) Z - _‖ ≤ _
  rw [pair_cav_left, pair_cav_left, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun i => ?_
  rw [← pair_sub]
  exact row_test_change f.Npos (f.geo.small i) hδ hT (R.row_distance i x) hZ

lemma row_norm (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v‖ ≤ spike (f.residue i x) v * (2 * K) :=
  norm_response_le (b := f.residue i) (R.word_bound hK i) x v

lemma pair_round_point (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K)
    (i j : S.P) (x : S.Sample r) :
    ‖(if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)) -
      (if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x))‖ ≤
        3 * K * δ * rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x) := by
  by_cases hij : i = j
  · simp [hij, rowOverlap]
  simp only [rowOverlap, ite_eq_right hij]
  refine row_pair_change hδ hK (R.row_distance i x) (R.row_distance j x) ?_ (R.row_norm hK j x)
  intro v
  rw [tile, ← f.response_raw]
  exact norm_response_le (b := f.residue i) (a := f.raw a i)
    (fun y t => by rw [Valid.raw, norm_neg]; exact ha _) x v

lemma overlap_average (hF : R.experiment.Hyp) :
    avg S.w (fun j => avg S.w (fun i => avg (S.prob r) (fun x =>
      rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x)))) ≤ 6 := by
  classical
  refine le_trans (le_trans (le_of_eq ?_) hF.model_hyp.first) ?_
  · refine avg_congr fun j => ?_
    rw [avg_swap]
    exact avg_congr fun x => avg_congr fun i => rowOverlap_symm S.N _ i j _ _
  · change Real.sqrt (2 * (9 + 2 * 3)) ≤ 6
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

/-- The overlap average is bounded even when individual overlaps are large. -/
lemma pair_round (hF : R.experiment.Hyp) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖R.experiment.off - S.localOff r a‖ ≤ 18 * K * δ := by
  have hb := mul_le_mul_of_nonneg_left (R.overlap_average hF)
    (by positivity : 0 ≤ 3 * K * δ)
  refine le_trans ?_ (hb.trans_eq (by ring))
  change ‖cav S.w (fun j => cav S.w (fun i => cav (S.prob r) (fun x =>
    if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)))) - _‖ ≤ _
  rw [localOff, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun i => ?_)
  rw [← cav_sub, ← mul_avg]
  exact (norm_cav_le_avg f.prob_nonneg _).trans (avg_mono f.prob_nonneg
    (R.pair_round_point hδ hK ha i j))

end Rounded
end Chowla.Raise.Stage
