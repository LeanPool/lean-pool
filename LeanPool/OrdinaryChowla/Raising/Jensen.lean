/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Grid
public import LeanPool.OrdinaryChowla.Raising.Residue

/-! # The marked upper bound for the norm of the lowered word -/

@[expose] public section
noncomputable section

/-! ## Restoring harmonic weights from a uniform block average -/

section

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

/-- Harmonic integral with the conventional zero term at the origin. -/
def harmonic (a : Word) : ℂ := ∑' n : ℕ, a n / (n : ℂ)

namespace Stage

variable (S : Stage) {r : ℝ}

/-- Correction from the reciprocal weight at the cell boundary to the true weight. -/
def ratio (x : S.Sample r) (v : Fin S.N) : ℝ :=
  (x.1.val : ℝ) * S.span / S.point x v

/-- Product expectation over the cells, blocks and sites, with the total
reciprocal mass put back. -/
def integral (g : S.Sample r → Fin S.N → ℂ) : ℂ :=
  (S.total r : ℂ) * cav (S.prob r) (fun x => cav (uniformLaw _) (g x))

/-- Expectation over blocks only. -/
def blockIntegral (g : S.Sample r → ℂ) : ℂ := (S.total r : ℂ) * cav (S.prob r) g

variable {S}

namespace Frame

lemma ratio_error (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    |S.ratio x v - 1| ≤ S.drift := by
  have h₁ : (x.1.val : ℝ) * S.span < S.point x v := by
    exact_mod_cast (S.cell_interval_point x v).1
  have h₂ : (S.point x v : ℝ) ≤ (x.1.val : ℝ) * S.span + S.span := by
    exact_mod_cast (S.cell_interval_point x v).2
  have hp : 0 < (S.point x v : ℝ) := lt_of_le_of_lt (by positivity) h₁
  rw [ratio, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr h₁.le))]
  rw [sub_le_comm, le_div_iff₀ hp]
  have hl := (f.span_relative x.1.property).trans (mul_le_mul_of_nonneg_left h₁.le f.drift_pos.le)
  linarith

lemma coefficient (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    S.total r * S.prob r x * uniformLaw (Fin S.N) v * S.ratio x v =
      1 / (S.point x v : ℝ) := by
  have hi : (0 : ℝ) < x.1.val := Nat.cast_pos.mpr (f.cell_pos x.1.property)
  have ht := f.total_pos
  have hQ : (0 : ℝ) < S.Q := Nat.cast_pos.mpr f.Qpos
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.mpr f.Npos
  have hp : (0 : ℝ) < S.point x v :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (S.point_bounds x v).1)
  simp only [prob, uniformLaw, ratio, Fintype.card_fin, span, Nat.cast_mul]
  field_simp

lemma harmonic_eq (f : S.Frame r) {a : Word} (ha : S.Covered r a) :
    harmonic a = S.integral (fun x : S.Sample r => fun v =>
      (S.ratio x v : ℂ) * a (S.point x v)) := by
  let g := fun n : ℕ => a n / (n : ℂ)
  have hs : support g ⊆ Set.range (fun z : S.Sample r × Fin S.N => S.coord z) := by
    intro n hn
    exact ha n fun h => hn (by simp [g, h])
  change (∑' n, g n) = _
  rw [← (S.coord_injective r).tsum_eq hs, tsum_fintype, Fintype.sum_prod_type]
  simp only [integral, cav, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  have he := congrArg Complex.ofReal (f.coefficient x v)
  push_cast at he
  change a (S.point x v) / (S.point x v : ℂ) = _
  rw [div_eq_mul_inv, mul_comm, ← one_div, ← he]
  ring

lemma blockIntegral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → ℂ}
    (hg : ‖cav (S.prob r) g‖ ≤ T) : ‖S.blockIntegral g‖ ≤ S.total r * T := by
  rw [blockIntegral, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos f.total_pos]
  exact mul_le_mul_of_nonneg_left hg f.total_pos.le

lemma integral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → Fin S.N → ℂ}
    (hg : ∀ x v, ‖g x v‖ ≤ T) : ‖S.integral g‖ ≤ S.total r * T := by
  let : Nonempty (Fin S.N) := ⟨⟨0, f.Npos⟩⟩
  refine f.blockIntegral_norm (norm_cav_le f.prob_nonneg f.prob_sum fun x => ?_)
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) (hg x)

/-- Uniform bounded-integrand error when the reciprocal weight is frozen. -/
lemma freeze {T : ℝ} (f : S.Frame r) {a : Word} (ha : S.Covered r a)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ ≤ T) :
    ‖harmonic a - S.integral (fun x : S.Sample r => fun v => a (S.point x v))‖ ≤
      S.total r * (S.drift * T) := by
  rw [f.harmonic_eq ha]
  simp only [integral, ← mul_sub, ← cav_sub]
  refine f.integral_norm (g := fun x : S.Sample r => fun v =>
    (S.ratio x v : ℂ) * a (S.point x v) - a (S.point x v)) ?_
  intro x v
  rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (f.ratio_error x v) (hT x v) (norm_nonneg _) f.drift_pos.le

/-- Pairing version, allowing the first argument to be an unbounded
divisibility multiplier. -/
lemma freeze_ip {T : ℝ} (f : S.Frame r) {a b : Word}
    (hab : ∀ n, a n ≠ 0 → b n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ * ‖b (S.point x v)‖ ≤ T) :
    ‖ip a b - S.blockIntegral (fun x : S.Sample r =>
      pair (fun v => a (S.point x v)) (fun v => b (S.point x v)))‖ ≤
      S.total r * (S.drift * T) := by
  have hc : S.Covered r (fun n => a n * conj (b n)) := by
    intro n hn
    exact hab n (fun ha => hn (by simp [ha])) (fun hb => hn (by simp [hb]))
  exact f.freeze hc (fun x v => by simpa only [norm_mul, Complex.norm_conj] using hT x v)

end Frame
end Stage
end Chowla.Raise

end

/-! ## Exact harmonic identities for single prime rows -/

section

open Function Finset
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma ip_self (a : Word) : ip a a = ((size a ^ 2 : ℝ) : ℂ) := by
  rw [ip, size_sq, cross, Complex.ofReal_tsum]
  exact tsum_congr fun n => by
    rw [term, ← Complex.normSq_apply, Complex.mul_conj, Complex.ofReal_div, Complex.ofReal_natCast]

lemma ip_cav_left {I : Type*} [Fintype I] (w : I → ℝ) (a : I → Word)
    {b : Word} (hb : HasFiniteSupport b) :
    ip (fun n => cav w (fun i => a i n)) b = cav w (fun i => ip (a i) b) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a i n * conj (b n) / (n : ℂ)) :=
    fun i _ => (ip_summable (a i) hb).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact tsum_congr fun n => by simp only [sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]

lemma ip_cav_right {I : Type*} [Fintype I] (w : I → ℝ) (a : Word)
    {b : I → Word} (hb : ∀ i, HasFiniteSupport (b i)) :
    ip a (fun n => cav w (fun i => b i n)) = cav w (fun i => ip a (b i)) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a n * conj (b i n) / (n : ℂ)) :=
    fun i _ => (ip_summable a (hb i)).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  simp only [map_sum, map_mul, Complex.conj_ofReal, mul_sum, Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Substitution along the common multiple of two distinct prime rows. -/
lemma ip_lifted {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (a : Word) :
    ip (lifted p a) (lifted q a) = ip (dilate q a) (dilate p a) := by
  let g := fun n : ℕ => lifted p a n * conj (lifted q a n) / (n : ℂ)
  have hi : Injective (fun m : ℕ => p * q * m) :=
    fun _ _ h => Nat.mul_left_cancel (Nat.mul_pos hp hq) h
  have hs : support g ⊆ Set.range (fun m : ℕ => p * q * m) := by
    intro n hn
    have hd₁ : p ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    have hd₂ : q ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    exact ⟨m, hm.symm⟩
  change (∑' n, g n) = _
  rw [← hi.tsum_eq hs, ip]
  refine tsum_congr fun n => ?_
  have h₁ : p ∣ p * q * n := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₂ : q ∣ p * q * n := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₃ : p * q * n / p = q * n := by rw [mul_assoc, Nat.mul_div_cancel_left _ hp]
  have h₄ : p * q * n / q = p * n := by rw [mul_comm p, mul_assoc, Nat.mul_div_cancel_left _ hq]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [g, lifted, h₁, h₂, ite_true, h₃, h₄, map_mul, map_neg, map_natCast,
    Nat.cast_mul, dilate]
  field_simp

lemma lifted_window {X Y r ξ : ℝ} {p : ℕ} {a : Word}
    (hξ : 0 ≤ ξ) (hl : Y ≤ (p : ℝ) * X)
    (hu : (p : ℝ) * X ≤ Y * 2 ^ ξ) (ha : InWindow X r a) :
    InWindow Y (r + ξ) (lifted p a) := by
  intro n hn
  have hd : p ∣ n := by
    by_contra h
    exact hn (by simp [lifted, h])
  have hv : a (n / p) ≠ 0 := fun h => hn (by simp [lifted, h])
  obtain ⟨h₁, h₂⟩ := ha _ hv
  have he : (p : ℝ) * ((n / p : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  constructor
  · calc
      _ ≤ p * X := hl
      _ ≤ (p : ℝ) * (((n / p : ℕ) : ℝ) * 2 ^ r) := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
      _ = (n : ℝ) * 2 ^ r := by rw [← mul_assoc, he]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
  · calc
      _ = (p : ℝ) * ((n / p : ℕ) : ℝ) := he.symm
      _ ≤ p * (X * 2 ^ r) := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
      _ ≤ Y * 2 ^ ξ * 2 ^ r := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring

lemma dilate_window {X r : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (ha : InWindow X r a) : InWindow (X / p) r (dilate p a) := by
  intro n hn
  obtain ⟨hl, hu⟩ := ha (p * n) hn
  rw [Nat.cast_mul] at hl hu
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · rw [div_le_iff₀ hp']
    exact hl.trans_eq (by ring)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp', mul_comm]
    exact hu

lemma diagonal_bound {X r K : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (hX : 0 < X) (hr : r ≤ 3) (ha : InWindow X r a)
    (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip (dilate p a) (dilate p a)‖ ≤ 64 * K ^ 2 := by
  have hX' : 0 < X / p := div_pos hX (Nat.cast_pos.mpr hp)
  obtain ⟨T, hT, ht⟩ := (dilate_window hp ha).supported64 hX' hr
  rw [ip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), size_eq_sum ht]
  calc
    _ ≤ ∑ n ∈ T, (1 / (n : ℝ)) * K ^ 2 := by
      refine sum_le_sum fun n _ => ?_
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) _)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hT.harmonic) (sq_nonneg _)

end Chowla.Raise

end

/-! ## Prime sums, the harmonic off-diagonal identity, and its diagonal error -/

section

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma dilate_finite {p : ℕ} (hp : 0 < p) {a : Word} (ha : HasFiniteSupport a) :
    HasFiniteSupport (dilate p a) := by
  have hh := ha.fun_comp_of_injective (show Injective (fun n => p * n) from
    fun _ _ he => Nat.mul_left_cancel hp he)
  exact hh

lemma ip_neg_neg (a b : Word) : ip (-a) (-b) = ip a b := by
  simp [ip]

namespace Stage

variable (S : Stage)

/-- The negative prime restriction written as a finite mixture. -/
lemma lower_cav (a : Word) :
    U S.P a = fun n => cav S.w (fun p => (-dilate p.val a) n) := by
  funext n
  rw [U_eq, cav, ← sum_coe_sort S.P (fun p => weight S.P p • a (p * n))]
  simp only [w, Complex.real_smul, Pi.neg_apply, dilate, mul_neg, sum_neg_distrib]

lemma lower_point (a : Word) (n : ℕ) :
    U S.P a n = -cav S.w (fun p => a (p.val * n)) := by
  simp only [S.lower_cav, cav, Pi.neg_apply, dilate, mul_neg, sum_neg_distrib]

/-- Sum of the actual off-diagonal row pairings in harmonic weights. -/
def off (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i =>
    if i = j then 0 else ip (lifted i.val a) (lifted j.val a)

variable {S} {a : Word} {K r : ℝ}

namespace Valid

lemma weight_mul (h : S.Valid) (p : S.P) :
    S.w p * p.val = (mass S.P)⁻¹ := by
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (h.prime _ p.property).ne_zero
  rw [w, weight, one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp, mul_one]

lemma transport_eq (h : S.Valid) (a : Word) (n : ℕ) :
    transport S.P a n = cav S.w (fun p => lifted p.val a n) := by
  rw [transport, ← sum_coe_sort S.P (fun p =>
    if p ∣ n then -(mass S.P : ℂ)⁻¹ * a (n / p) else 0)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n
  · have he := congrArg Complex.ofReal (h.weight_mul p)
    push_cast at he
    simp only [lifted, ite_eq_left hd, ← mul_assoc, mul_neg, he]
  simp [lifted, hd]

lemma mark_eq (h : S.Valid) (n : ℕ) :
    mark S.P n = avg S.w (fun p => if p.val ∣ n then (p.val : ℝ) else 0) := by
  rw [mark, ← sum_coe_sort S.P (fun p => if p ∣ n then (1 : ℝ) else 0), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n <;> simp [hd, h.weight_mul]

lemma lifted_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (p : S.P) (n : ℕ) :
    ‖lifted p.val a n‖ ≤ 2 * S.B * K := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (hb n)
  by_cases hd : p.val ∣ n
  · rw [lifted, ite_eq_left hd, norm_mul, norm_neg, Complex.norm_natCast]
    exact mul_le_mul
      (by exact_mod_cast h.prime_le p.property) (hb _) (norm_nonneg _) (by positivity)
  rw [lifted, ite_eq_right hd, norm_zero]
  positivity

lemma transport_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (n : ℕ) :
    ‖transport S.P a n‖ ≤ 2 * S.B * K := by
  rw [h.transport_eq]
  exact norm_cav_le S.w_nonneg h.weight_sum (fun p => h.lifted_bound hb p n)

lemma mark_bound (h : S.Valid) (n : ℕ) : ‖(mark S.P n : ℂ) - 1‖ ≤ 3 * S.B := by
  have hm : mark S.P n ≤ 2 * S.B := by
    rw [h.mark_eq]
    refine avg_le S.w_nonneg h.weight_sum fun p => ?_
    split
    · exact_mod_cast h.prime_le p.property
    positivity
  have hm₀ : 0 ≤ mark S.P n := by
    rw [h.mark_eq]
    exact avg_nonneg S.w_nonneg fun p => ite_nonneg (Nat.cast_nonneg _) le_rfl
  have hB : (1 : ℝ) ≤ S.B := by exact_mod_cast h.base
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm₀]
  linarith

lemma size_lower (h : S.Valid) (ha : HasFiniteSupport a) :
    ((size (U S.P a) ^ 2 : ℝ) : ℂ) =
      cav S.w fun j => cav S.w fun i => ip (dilate j.val a) (dilate i.val a) := by
  have hf (i : S.P) : HasFiniteSupport (-dilate i.val a) :=
    (dilate_finite (h.prime _ i.property).pos ha).neg
  calc
    _ = ip (U S.P a) (U S.P a) := (ip_self _).symm
    _ = cav S.w fun j => ip (-dilate j.val a) (U S.P a) := by
      rw [← ip_cav_left S.w (fun j => -dilate j.val a) (finite_U h.prime ha), S.lower_cav]
    _ = _ := by
      refine cav_congr fun j => ?_
      rw [S.lower_cav, ip_cav_right (b := fun i : S.P => -dilate i.val a) S.w _ hf]
      exact cav_congr fun _ => ip_neg_neg _ _

lemma lifted_cover (h : S.Valid) (ha : InWindow S.X r a) (i : S.P) :
    InWindow S.Y (r + S.ξ) (lifted i.val a) :=
  lifted_window h.width (h.edge.range _ i.property).1 (h.edge.range _ i.property).2 ha

end Valid

lemma Frame.off_error (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ 2 / S.P.card * (64 * K ^ 2) := by
  rw [f.size_lower ha.finite, off, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg S.w_nonneg _).trans ?_
  refine le_trans (b := avg S.w (fun i => if i = j then 64 * K ^ 2 else 0)) ?_ ?_
  · refine avg_mono S.w_nonneg fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, zero_sub, norm_neg]
      exact diagonal_bound (f.prime _ j.property).pos f.center f.hi ha hb
    · have hc := f.geo.hcop i j hij
      simp only [ite_eq_right hij,
        ip_lifted (f.prime _ i.property).pos (f.prime _ j.property).pos hc, sub_self, norm_zero,
        le_refl]
  · simpa [avg, mul_ite] using
      mul_le_mul_of_nonneg_right (f.weight_max j) (by positivity : 0 ≤ 64 * K ^ 2)

end Stage
end Chowla.Raise

end

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

/-- Pointwise squared modulus regarded as a complex test. -/
def squares (c : Word) : Word := fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ)

lemma squares_finite {c : Word} (hc : HasFiniteSupport c) : HasFiniteSupport (squares c) :=
  Set.Finite.subset hc (fun n hn h => hn (by simp [squares, h]))

lemma ip_squares (c : Word) : ip 1 (squares c) = ((size c ^ 2 : ℝ) : ℂ) := by
  rw [← ip_self]
  exact tsum_congr fun n => by simp [squares, Complex.mul_conj']

lemma term_sq (a : Word) (n : ℕ) : term a a n = ‖a n‖ ^ 2 / n := by
  rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

namespace Stage.Valid

variable {S : Stage} {c : Word}

lemma lower_jensen_point (h : S.Valid) (c : Word) (n : ℕ) :
    term (U S.P c) (U S.P c) n ≤
    ∑ p : S.P, S.w p * term (dilate p.val c) (dilate p.val c) n := by
  simp only [term_sq, S.lower_point, norm_neg, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hv := norm_cav_le_avg S.w_nonneg (fun p => c (p.val * n))
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
    (sq_mean_le_mean_sq S.w_nonneg h.weight_sum (fun p => ‖c (p.val * n)‖))

lemma lower_jensen (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ avg S.w (fun p => size (dilate p.val c) ^ 2) := by
  have hs : ∀ p ∈ (univ : Finset S.P), Summable (fun n =>
      S.w p * term (dilate p.val c) (dilate p.val c) n) :=
    fun p _ => (summable_term (dilate_finite (h.prime _ p.property).pos hc) _).mul_left _
  simp only [size_sq, cross, avg, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact (summable_term (finite_U h.prime hc) _).tsum_le_tsum
    (h.lower_jensen_point c) (summable_sum hs)

lemma marked_squares (h : S.Valid) (hc : HasFiniteSupport c) :
    ip (fun n => (mark S.P n : ℂ)) (squares c) =
      (avg S.w (fun p => size (dilate p.val c) ^ 2) : ℂ) := by
  have he : (fun n => (mark S.P n : ℂ)) = transport S.P (-1) := by
    funext n
    rw [mark, transport, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hd : p ∣ n <;> simp [hd]
  have hfin (i : S.P) : HasFiniteSupport (-dilate i.val (squares c)) :=
    (dilate_finite (h.prime _ i.property).pos (squares_finite hc)).neg
  rw [he, ip_transport h.prime (squares_finite hc), S.lower_cav,
    ip_cav_right (b := fun i : S.P => -dilate i.val (squares c)) S.w _ hfin, ← cav_ofReal]
  refine cav_congr fun i => ?_
  rw [ip_neg_neg]
  exact ip_squares (dilate i.val c)

/-- Jensen followed by substitution. The extra term is a single pairing of
the centered mark against the squared word. -/
lemma lower_size_bound (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ size c ^ 2 +
      ‖ip (fun n => (mark S.P n : ℂ) - 1) (squares c)‖ := by
  have he := ip_mark_diff (f := (1 : Word)) S.P (squares_finite hc)
  simp only [Pi.one_apply, one_mul] at he
  rw [he, h.marked_squares hc, ip_squares, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact (h.lower_jensen hc).trans (sub_le_iff_le_add'.mp (le_abs_self _))

end Stage.Valid
end Chowla.Raise
