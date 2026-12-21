/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Rows.Moment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted block errors and dictionary changes of measure -/

@[expose] public section
noncomputable section

/-! ## Separating public row data from auxiliary flags -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- The old weight may have arbitrary dependence within its residue modulus. -/
structure Geometry (M N H e m : ℕ) [NeZero M] (W : ℕ → ℝ) (B : ℝ) : Prop where
  positive : 0 < N
  divisor : 0 < e
  length : 0 < H
  short : N ≤ e * H
  long : e * H ≤ 3 * N
  base : m ∣ M
  step : e ∣ M
  coprime : e.Coprime m
  depends : Depends m W
  nonneg : ∀ x, 0 ≤ W x
  bound : ∀ x, W x ≤ B
  average : Haar.mean M W ≤ 1

/-- The auxiliary measure need only involve primes strictly above H and at least 8. -/
structure Auxiliary (M H e m : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop
    extends Marginal M Z R δ where
  support : ∃ S : Finset ℕ, Flags S Z ∧
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, H < p) ∧ (∀ p ∈ S, 8 ≤ p) ∧
    (∀ p ∈ S, e.Coprime p) ∧ (∀ p ∈ S, m.Coprime p) ∧ (∀ p ∈ S, p ∣ M)

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}

omit [NeZero M] in
theorem modulus_dvd {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, p ∣ M) : Erase.modulus S ∣ M := by
  unfold Erase.modulus
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    rw [prod_insert hps]
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih (fun _ h => hp _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h)))

theorem Auxiliary.depends (hz : Auxiliary M H e m Z R δ) : Depends M Z := by
  obtain ⟨_, hf, _, _, _, _, _, hd⟩ := hz.support
  exact hf.depends hd

theorem Geometry.period (g : Geometry M N H e m W B) : e * m ∣ M :=
  g.coprime.mul_dvd_of_dvd_of_dvd g.step g.base

theorem Geometry.marked (g : Geometry M N H e m W B) :
    Depends (e * m) (fun n => Erase.mark e n * W n) :=
  ((Depends.mark e).of_dvd (dvd_mul_right _ _)).mul (g.depends.of_dvd (dvd_mul_left _ _))

theorem Geometry.mass (g : Geometry M N H e m W B) :
    Haar.mean M (fun n => Erase.mark e n * W n) ≤ 1 := by
  rw [mean_mul M g.step g.base g.coprime (Depends.mark e) g.depends, mean_mark M g.step, one_mul]
  exact g.average

theorem Geometry.tail (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Erase.mark e n * W n * (Z n - clip D Z n)) ≤ δ := by
  obtain ⟨S, hf, hp, _, _, he, hm, hd⟩ := hz.support
  have hc : (e * m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  have hh : Depends (Erase.modulus S) (fun n => Z n - clip D Z n) :=
    hf.modulus.map (fun z => z - min z D)
  rw [mean_mul M g.period (modulus_dvd hp hd) hc g.marked hh]
  have hr' := hz.toMarginal.clip_tail hr
  exact (mul_le_mul g.mass hr' (mean_nonneg M (fun _ => sub_nonneg.mpr (min_le_left _ _)))
    zero_le_one).trans_eq (one_mul δ)

private theorem active_sum (L : ℕ) (hL : 0 < L) (F : ℕ → ℕ → ℝ)
    (hx : ∀ z, Depends L (fun x => F x z)) (n : ℕ) :
    F n n = ∑ c ∈ range L, (if n % L = c then 1 else 0) * F c n := by
  rw [sum_eq_single_of_mem (n%L) (mem_range.mpr (Nat.mod_lt _ hL))]
  · simp only [ite_true, one_mul]
    exact hx n _ _ (by simp [Nat.ModEq])
  intro c _ hc
  simp [Ne.symm hc]

/-- Complete-residue conditioning. -/
theorem separate_mean {L Q : ℕ} (hL : L ∣ M) (hQ : Q ∣ M) (hc : L.Coprime Q)
    (F : ℕ → ℕ → ℝ) (hx : ∀ z, Depends L (fun x => F x z))
    (hz : ∀ x, Depends Q (F x)) {C : ℝ} (h : ∀ x, Haar.mean M (F x) ≤ C) :
    Haar.mean M (fun n => F n n) ≤ C := by
  have hl := Nat.pos_of_dvd_of_pos hL (NeZero.pos _)
  let I (c n : ℕ) := if n%L = c then (1 : ℝ) else 0
  have hi (c) : Depends L (I c) := by
    intro x y he
    simp only [I, show x%L = y%L from he]
  have hsum (n) : ∑ c ∈ range L, I c n = 1 := by
    simp [I, Nat.mod_lt n hl]
  have hs : ∑ c ∈ range L, Haar.mean M (I c) = 1 := by
    rw [← mean_sum M _ I]
    simp only [hsum, mean_const]
  let G (c n : ℕ) := I c n * F c n
  have he (n) : F n n = ∑ c ∈ range L, G c n := active_sum L hl F hx n
  simp only [he]
  rw [mean_sum M _ G]
  calc
    _ = ∑ c ∈ range L, Haar.mean M (I c) * Haar.mean M (F c) :=
      sum_congr rfl fun c _ => mean_mul M hL hQ hc (hi c) (hz c)
    _ ≤ ∑ c ∈ range L, Haar.mean M (I c) * C := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (mean_nonneg M ?_)
      intro n; unfold I; split <;> simp
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Sum of the compensated payoffs on the actual hits. -/
def score (e : ℕ) (W Z : ℕ → ℝ) (δ D t : ℝ) (f : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ sites N e n, payoff δ t (W (n + i.val)) (f i) (clip D Z (n + i.val))

theorem Geometry.score_period (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (D t : ℝ) (f : Fin N → ℝ) :
    Depends M (score e W Z δ D t f) := by
  intro x y h
  unfold score
  refine sum_congr (sites_congr (h.of_dvd g.step)) fun i _ => ?_
  unfold clip
  rw [g.depends _ _ ((h.of_dvd g.base).add_right i.val), hz.depends _ _ (h.add_right i.val)]

theorem Geometry.score_moment (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    Haar.mean M (fun n => exp (score e W Z δ D t f n)) ≤ exp 18 := by
  obtain ⟨S, hflags, hp, hH, h8, he, hm, hd⟩ := hz.support
  have hc : (e * m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  let G (x) (i : Fin N) (z) := exp (payoff δ t (W (x + i.val)) (f i) (clip D Z z))
  have hg (x i) : Flags S (G x i) :=
    hflags.map (fun z => exp (payoff δ t (W (x + i.val)) (f i) (min z D)))
  let F (x z : ℕ) := ∏ i ∈ sites N e x, G x i (z + i.val)
  have hf' (n) : exp (score e W Z δ D t f n) = F n n := by unfold score F G; rw [exp_sum]
  simp only [hf']
  apply separate_mean g.period (modulus_dvd hp hd) hc F
  · intro z x y h
    unfold F
    refine prod_congr (sites_congr (h.of_dvd (dvd_mul_right e m))) fun i _ => ?_
    unfold G
    rw [g.depends _ _ ((h.of_dvd (dvd_mul_left m e)).add_right i.val)]
  · exact fun x a b h => prod_congr rfl fun i _ =>
      (hg x i).modulus _ _ (h.add_right i.val)
  intro x
  have hprod := product_moment M (sites N e x) Fin.val S hp h8 hd
    (fun p h => distinct_sites g.short (hH p h).le (he p h) x) (G x)
    (fun i _ => hg x i) (fun i _ =>
      hz.toMarginal.exp_bounds hr (g.nonneg _) (g.bound _) (hf i))
  refine hprod.trans ?_
  have hcost := exp_le_exp.mpr (cost_sites g.length g.divisor g.short hH x)
  have hle : (∏ i ∈ sites N e x, Haar.mean M (G x i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => mean_nonneg M fun _ => (exp_pos _).le)
      (fun i _ => hz.toMarginal.exp_mean hr (g.nonneg _) (g.bound _) (hf i))
  exact (mul_le_of_le_one_right (exp_pos _).le hle).trans hcost

end Chowla.Rows

end

/-! ## Simultaneous discrepancy for a finite family of row tests -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Deterministic majorant for all adaptive choices of a finite index. -/
theorem exp_envelope (F : ι → ℕ → ℝ)
    (hf : ∀ a, Depends M (F a))
    (hm : ∀ a, Haar.mean M (fun n => exp (F a n)) ≤ exp 18) :
    ∃ G, Depends M G ∧ Haar.mean M G ≤ log (Fintype.card ι) + 18 ∧
      ∀ a n, F a n ≤ G n := by
  let C := log (Fintype.card ι) + 18
  let S (n) := ∑ a, exp (F a n)
  have hs : Depends M S :=
    fun x y h => sum_congr rfl fun a _ => congrArg exp (hf a x y h)
  refine ⟨fun n => S n / exp C + (C - 1), hs.map (fun x => x / exp C + (C - 1)), ?_, ?_⟩
  · have hc : Haar.mean M S ≤ exp C := by
      unfold S C
      rw [mean_sum M _ (fun a n => exp (F a n)), exp_add, exp_log (by positivity)]
      exact (sum_le_sum (fun a (_ : a ∈ univ) => hm a)).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul])
    simp only [div_eq_mul_inv]
    rw [mean_add, mean_mul_const, mean_const, ← div_eq_mul_inv]
    have he := (div_le_one (exp_pos C)).mpr hc
    change _ ≤ C
    linarith only [he]
  intro a n
  have hs' : exp (F a n) ≤ S n := single_le_sum
    (f := fun b => exp (F b n)) (fun _ _ => (exp_pos _).le) (mem_univ _)
  have he := add_one_le_exp (F a n - C)
  rw [exp_sub] at he
  linarith only [he, div_le_div_of_nonneg_right hs' (exp_pos C).le]

omit [Nonempty ι] [Fintype ι] in
theorem mean_slide (N : ℕ) (hn : 0 < N) {f : ℕ → ℝ} (hf : Depends M f) :
    Haar.mean M (fun n => 𝔼 i : Fin N, f (n + i.val)) = Haar.mean M f := by
  have : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  rw [show Haar.mean M (fun n => 𝔼 i : Fin N, f (n + i.val)) =
      𝔼 i : Fin N, Haar.mean M (fun n => f (n + i.val)) from
      expect_comm univ univ (fun z : ZMod M => fun i : Fin N => f (z.val + i.val))]
  simp only [mean_shift M hf, Fintype.expect_const]

private theorem payoff_compare {w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    {f : ℝ} (hf : |f| ≤ 4) (z : ℝ) :
    w * (z - 1) * f ≤ (1 / t) * payoff δ t w f (min z D) +
      16 * δ * w + 4 * (w * (z - min z D)) := by
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf)
    (mul_nonneg hw (sub_nonneg.mpr (min_le_left z D)))
  unfold payoff
  rw [← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ ht.ne', one_mul]
  linarith only [hh]

/-- Weighted average of the row entries at the marked positions. -/
def rowSum (e : ℕ) (W : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, Erase.mark e (n + i.val) * W (n + i.val) * f i

private theorem pointwise (g : Geometry M N H e m W B) (hr : Rate B R δ D t)
    (Z : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    rowSum e W n (fun i => (Z (n + i.val) - 1) * f i) ≤
      ((e : ℝ) / N * (1 / t)) * score e W Z δ D t f n +
      16 * δ * (𝔼 i : Fin N, Erase.mark e (n + i.val) * W (n + i.val)) +
      4 * (𝔼 i : Fin N, Erase.mark e (n + i.val) * W (n + i.val) *
        (Z (n + i.val) - clip D Z (n + i.val))) := by
  let F (i : Fin N) := payoff δ t (W (n + i.val)) (f i) (clip D Z (n + i.val))
  have he : (𝔼 i : Fin N, Erase.mark e (n + i.val) * F i) =
      ((e : ℝ) / N) * score e W Z δ D t f n := expect_mark e n F
  rw [show ((e : ℝ) / N * (1 / t)) * score e W Z δ D t f n =
      (1 / t) * (((e : ℝ) / N) * score e W Z δ D t f n) by ring, ← he,
      mul_expect, mul_expect, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  unfold rowSum
  refine expect_le_expect fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left
    (payoff_compare (D := D) (δ := δ) hr.pos (g.nonneg (n + i.val)) (hf i) (Z (n + i.val)))
    (Erase.mark_nonneg e (n + i.val))
  dsimp only
  unfold F clip
  linarith only [hh]

theorem Geometry.envelope (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card ι) + 18 ≤ t * H * δ)
    (f : ι → Fin N → ℝ) (hf : ∀ a i, |f a i| ≤ 4) :
    ∃ G : ℕ → ℝ, Depends M G ∧ Haar.mean M G ≤ 23 * δ ∧
      ∀ a n, rowSum e W n (fun i => (Z (n + i.val) - 1) * f a i) ≤ G n := by
  obtain ⟨A, ha, hma, hle⟩ := exp_envelope (fun a => score e W Z δ D t (f a))
    (fun a => g.score_period hz D t (f a)) (fun a => g.score_moment hz hr (f a) (hf a))
  let U (n : ℕ) := Erase.mark e n * W n
  let V (n : ℕ) := U n * (Z n - clip D Z n)
  let slide (F : ℕ → ℝ) (n : ℕ) := 𝔼 i : Fin N, F (n + i.val)
  have hs {F} (h : Depends M F) : Depends M (slide F) :=
    fun x y he => expect_congr rfl fun i _ => h _ _ (he.add_right i.val)
  have hu : Depends M U := g.marked.of_dvd g.period
  have hv : Depends M V := hu.mul (hz.depends.map fun z => z - min z D)
  let c := (e : ℝ) / N * (1 / t)
  have ht := hr.pos
  have hδ := hr.small
  have cp : 0 ≤ c := by unfold c; positivity
  refine ⟨fun n => c * A n + 16 * δ * slide U n + 4 * slide V n, ?_, ?_, ?_⟩
  · intro x y he
    dsimp only
    rw [ha _ _ he, hs hu _ _ he, hs hv _ _ he]
  · have hc' : c * Haar.mean M A ≤ 3 * δ := by
      refine (mul_le_mul_of_nonneg_left (hma.trans hc) cp).trans ?_
      have hn := g.positive
      have hl : (e : ℝ) * H ≤ 3 * N := by exact_mod_cast g.long
      unfold c
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl hδ.le]
    unfold slide
    rw [mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const_mul,
      mean_slide N g.positive hu, mean_slide N g.positive hv]
    have hu' : Haar.mean M U ≤ 1 := g.mass
    have hv' : Haar.mean M V ≤ δ := g.tail hz hr
    linarith only [hc', mul_le_mul_of_nonneg_left hu' hδ.le, hv']
  intro a n
  exact (pointwise g hr Z n (f a) (hf a)).trans <| add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hle a n) cp) le_rfl) le_rfl

end Chowla.Rows

end

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

/-- Real word of length `N` depending on a cutoff and a starting point. -/
abbrev Block (N : ℕ) := ℕ → ℕ → Fin N → ℝ

variable {N M H e m : ℕ} {u : Cut} {k : ℕ} {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {a b c : Block N}

/-- All entries of every block have absolute value at most one. -/
def One (a : Block N) : Prop := ∀ X n i, |a X n i| ≤ 1

/-- Weighted mean square distance between two words at a given starting point. -/
def distance (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, W (n + i.val) * (a i - b i) ^ 2

/-- Limiting mean of the weighted distances between the blocks. -/
def err (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) : ℝ :=
  I u k (fun X n => distance W n (a X n) (b X n))

/-- Weight restricted and scaled by the divisibility mark of `e`. -/
def rowWeight (e : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := Erase.mark e n * W n

/-- Row weight further multiplied by the auxiliary observation `Z`. -/
def tilt (e : ℕ) (W Z : ℕ → ℝ) (n : ℕ) : ℝ := rowWeight e W n * Z n

/-- Read consecutive entries of the observation as a block. -/
def view (N : ℕ) (Y : Obs) : Block N := fun X n i => Y X (n + i.val)

/-- Observation obtained by decoding the selected letter. -/
def select {ι : Type*} (A : ι → Fin N → ℝ) (a : ℕ → ℕ → ι) : Block N :=
  fun X n => A (a X n)

theorem one_view {Y : Obs} (h : UnitBound Y) (N : ℕ) : One (view N Y) :=
  fun _ _ _ => h _ _

theorem one_select {ι : Type*} {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a : ℕ → ℕ → ι) : One (select A a) := fun _ _ _ => h _ _

theorem One.bdd (ha : One a) (i : Fin N) : Bdd fun X n => a X n i :=
  ⟨1, fun X n => ha X n _⟩

theorem bdd_distance (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    Bdd fun X n => distance W n (a X n) (b X n) :=
  bdd_expect univ (fun i : Fin N => fun X n => W (n + i.val) * (a X n i - b X n i) ^ 2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem err_expect (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k W a b =
      𝔼 i : Fin N, I u k (fun X n => W (n + i.val) * (a X n i - b X n i) ^ 2) :=
  I_expect u k univ (fun i : Fin N => fun X n => W (n + i.val) * (a X n i - b X n i) ^ 2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem distance_nonneg (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b : Fin N → ℝ) :
    0 ≤ distance W n a b :=
  expect_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

theorem distance_comm (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance W n a b = distance W n b a :=
  expect_congr rfl fun _ _ => congrArg (_ * ·) (sub_sq_comm _ _)

theorem distance_triangle (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b c : Fin N → ℝ) :
    distance W n a b ≤ 2 * distance W n a c + 2 * distance W n c b := by
  unfold distance
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have he : (a i - b i) ^ 2 ≤ 2 * (a i - c i) ^ 2 + 2 * (c i - b i) ^ 2 := by
    nlinarith [sq_nonneg (a i + b i - 2 * c i)]
  linarith only [mul_le_mul_of_nonneg_left he (hw (n + i.val))]

theorem err_nonneg (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) : 0 ≤ err u k W a b :=
  I_nonneg u k (bdd_distance hw ha hb) fun _ _ => distance_nonneg h0 _ _ _

theorem err_comm (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) :
    err u k W a b = err u k W b a :=
  I_congr u k fun _ _ _ _ => distance_comm _ _ _ _

theorem err_triangle (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) (hc : One c) :
    err u k W a b ≤ 2 * err u k W a c + 2 * err u k W c b := by
  have hx := (bdd_const 2).mul (bdd_distance hw ha hc)
  have hy := (bdd_const 2).mul (bdd_distance hw hc hb)
  refine (I_mono u k (bdd_distance hw ha hb) (hx.add hy)
    (fun _ _ => distance_triangle h0 _ _ _ _)).trans_eq ?_
  rw [I_add u k hx hy, I_const_mul u k _ (bdd_distance hw ha hc),
    I_const_mul u k _ (bdd_distance hw hc hb)]
  rfl

theorem err_add (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) :
    err u k (fun n => W n + Z n) a b = err u k W a b + err u k Z a b := by
  unfold err distance
  simp only [add_mul, expect_add_distrib]
  exact I_add u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)

theorem err_mono (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) (hle : ∀ n, W n ≤ Z n) :
    err u k W a b ≤ err u k Z a b :=
  I_mono u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)
    fun _ _ => expect_le_expect fun _ _ =>
      mul_le_mul_of_nonneg_right (hle _) (sq_nonneg _)

theorem sq_test {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(x - y) ^ 2| ≤ 4 := by
  rw [abs_pow]
  have he : |x - y| ≤ 2 := (abs_sub _ _).trans (by linarith)
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (by norm_num : (2 : ℝ) ^ 2 ≤ 4)

variable [NeZero M]

theorem Geometry.mark_bdd (g : Geometry M N H e m W B) :
    Bdd fun _ n => rowWeight e W n := (g.marked.of_dvd g.period).bdd

theorem Geometry.mark_nonneg (g : Geometry M N H e m W B) (n) :
    0 ≤ rowWeight e W n := mul_nonneg (Erase.mark_nonneg _ _) (g.nonneg _)

theorem Geometry.tilt_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) :
    Bdd fun _ n => tilt e W Z n := g.mark_bdd.mul hz.depends.bdd

theorem Geometry.tilt_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) (n) :
    0 ≤ tilt e W Z n := mul_nonneg (g.mark_nonneg _) (hz.nonneg _)

theorem Geometry.change (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (hc : log (Fintype.card (ι × ι)) + 18 ≤ t * H * δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) :
    |err u k (tilt e W Z) (select A a) (select A b) -
      err u k (rowWeight e W) (select A a) (select A b)| ≤ k * (23 * δ) := by
  let f (p : ι × ι) (i : Fin N) := (A p.1 i - A p.2 i) ^ 2
  have hf (p i) : |f p i| ≤ 4 := sq_test (h _ _) (h _ _)
  have h1 := bdd_distance (g.tilt_bdd hz) (one_select h a) (one_select h b)
  have h0 := bdd_distance g.mark_bdd (one_select h a) (one_select h b)
  let D₁ (X n) := distance (tilt e W Z) n (select A a X n) (select A b X n)
  let D₀ (X n) := distance (rowWeight e W) n (select A a X n) (select A b X n)
  change |I u k D₁ - I u k D₀| ≤ _
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc f hf
    rw [← I_sub u k h1 h0]
    refine (I_mono u k (h1.sub h0) hG.bdd ?_).trans ?_
    · intro X n
      refine le_trans (le_of_eq ?_) (he (a X n, b X n) n)
      unfold distance rowSum
      rw [← expect_sub_distrib]
      exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
    rw [I_eq_mean u k M hG]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc (fun p i => -f p i)
    (fun p i => by rw [abs_neg]; exact hf p i)
  rw [← I_sub u k h0 h1]
  refine (I_mono u k (h0.sub h1) hG.bdd ?_).trans ?_
  · intro X n
    refine le_trans (le_of_eq ?_) (he (a X n, b X n) n)
    unfold distance rowSum
    rw [← expect_sub_distrib]
    exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
  rw [I_eq_mean u k M hG]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Chowla.Rows
