/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Abelian.Edge
public import LeanPool.OrdinaryChowla.Abelian.Local
public import LeanPool.OrdinaryChowla.MarkedGraph.Abelian
public import LeanPool.OrdinaryChowla.Terminal.Bands
public import LeanPool.OrdinaryChowla.Terminal.Twist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the scalar graph comparison with the twist estimate

The order used for the eventual estimates is fixed before the scene is
chosen. The graph and the whole collection of tests can then depend on
that scene.
-/

@[expose] public section
noncomputable section

/-! ## Rate bookkeeping for the scalar terminal estimate

The inverse bias T absorbs both period bounds. The polynomial graph
comparison is used at inverse density R = T^K, with losses A R^L.
One more rate exponent dominates all these fixed powers.
-/

section

open Filter

namespace Chowla.Abelian
open Terminal MarkedGraph

variable {a b B C A T t : ℝ} {j r k K L : ℕ}

/-- Loss from applying the scalar graph comparison at density `1/R`. -/
def price (A R : ℝ) (L : ℕ) := A / (1 / R) ^ L

lemma price_eq (A R : ℝ) (L : ℕ) : price A R L = A * R ^ L := by
  rw [price, one_div, inv_pow, div_inv_eq_mul]

lemma price_large {R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R) :
    1 ≤ price A R L := by
  rw [price_eq]
  exact one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hr)

lemma price_bound (hT : 900 < T) (ha : 1 ≤ A) (ha' : A ≤ T) (K L : ℕ) :
    let M := price A (T ^ K) L
    100 * T * M * (1 + 8 * (M * T ^ K)) < T ^ (2 + 2 * (1 + K * L) + K) := by
  let M := price A (T ^ K) L
  have ht : 1 ≤ T := by linarith
  have hm : 1 ≤ M := price_large ha (one_le_pow₀ ht)
  have h₁ : M ≤ T ^ (1 + K * L) := by
    rw [show M = _ from price_eq A (T ^ K) L, ← pow_mul, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  have h₂ := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ ht (n := K))
  calc
    _ ≤ 100 * T * M * (9 * (M * T ^ K)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 900 * T * M ^ 2 * T ^ K := by ring
    _ < T * T * M ^ 2 * T ^ K := by gcongr
    _ ≤ T * T * (T ^ (1 + K * L)) ^ 2 * T ^ K := by gcongr
    _ = _ := by
      conv_rhs => rw [pow_add, pow_add, mul_comm 2 (1 + K * L), pow_mul]
      rw [sq T]

/-- All scalar hypotheses used after extracting the graph. -/
structure Room (D : Scene) (k s : ℕ) (T R M t : ℝ) : Prop where
  two : 2 ≤ T
  one : 1 ≤ R
  loss : 1 ≤ M
  card : 0 < D.U.card
  density : (D.U.card : ℝ) ^ (-t) ≤ 1 / R
  scale : Scale D.X D.h D.Q
  enough : R ≤ width D.h D.Q
  long : (D.Q : ℝ) ^ 5 * R ≤ 100 * D.h
  freq : 8 * (M * R * D.Y ^ (k + 1)) ≤ (D.X : ℝ) ^ s
  saving : 100 * T * M * (1 + 8 * (M * R)) < rate D.x s

theorem room_eventually (hb : 0 < b) (ht : 0 < t) (ha : 1 ≤ A)
    (hr : 0 < r) (k K L : ℕ) :
    ∀ᶠ D in scenes a b B C j,
      Room D k (max (r + 1) (k + 2)) (rate D.x r) ((rate D.x r) ^ K)
        (price A ((rate D.x r) ^ K) L) t := by
  let J := 2 + 2 * (1 + K * L) + K
  filter_upwards [scene_scale, (rate_tendsto hr).eventually_gt_atTop 900,
    (rate_tendsto hr).eventually_ge_atTop A,
    log_rad_tendsto.eventually_ge_atTop (J : ℝ), log_rad_tendsto.eventually_ge_atTop (K : ℝ),
    log_rad_tendsto.eventually_ge_atTop 1, rate_lt_Q hb (r + 1),
    rate_card hb (r + 1) ht, Q_five_rate hb (r + 1)] with D hs hT₁ hT₂ hl hk hlog hq hc hlong
  let T := rate D.x r
  let R := T ^ K
  let M := price A R L
  have hT : 2 ≤ T := by change 900 < T at hT₁;linarith
  have hp : 1 ≤ T := by linarith
  have hR : 1 ≤ R := one_le_pow₀ hp
  have hM : 1 ≤ M := price_large ha hR
  have hR' : R ≤ rate D.x (r + 1) := rate_nat_pow hk (zero_le_one.trans hlog) r
  have hu : 0 < D.U.card := by
    by_contra! hu'
    have hzero : D.U.card = 0 := Nat.eq_zero_of_le_zero hu'
    rw [hzero, Nat.cast_zero, Real.zero_rpow ht.ne'] at hc
    exact (rate_pos ..).not_ge hc
  have he : (D.U.card : ℝ) ^ (-t) ≤ 1 / R := by
    rw [Real.rpow_neg (by positivity), one_div]
    exact inv_anti₀ (zero_lt_one.trans_le hR) (hR'.trans hc)
  have hh : (D.Q : ℝ) ^ 5 * R ≤ D.h :=
    (mul_le_mul_of_nonneg_left hR' (by positivity)).trans hlong
  have hw : R ≤ width D.h D.Q := by
    rw [width, le_div_iff₀ hs.qpos, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hs.one (by decide : 5 ≠ 0))
      (zero_le_one.trans hR)).trans hh
  have hsmall : 100 * T * M * (1 + 8 * (M * R)) < rate D.x (r + 1) :=
    (price_bound hT₁ ha hT₂ K L).trans_le (rate_nat_pow hl (zero_le_one.trans hlog) r)
  refine ⟨hT, hR, hM, hu, he, hs, hw, hh.trans ?_, ?_, hsmall.trans_le
    (rate_mono hlog (le_max_left _ _))⟩
  · linarith [Nat.cast_nonneg (α := ℝ) D.h]
  · have hm : 8 * (M * R) ≤ (D.X : ℝ) := by
      have hm₁ : 1 ≤ 100 * T * M := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hM
      have hm₂ : 8 * (M * R) ≤ 100 * T * M * (1 + 8 * (M * R)) := by
        exact (le_add_of_nonneg_left zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) hm₁)
      exact hm₂.trans ((hsmall.trans hq).le.trans hs.qx)
    have hx : 1 ≤ (D.X : ℝ) := by exact_mod_cast hs.xpos
    have hy : D.Y ≤ (D.X : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le (by norm_num)
        (by exact_mod_cast hs.pos : (1 : ℝ) ≤ D.h))
    have hy' : 0 < D.Y := hs.ypos
    rw [← mul_assoc]
    refine (mul_le_mul hm (pow_le_pow_left₀ hy'.le hy (k + 1)) (by positivity)
      (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx (le_max_right _ _)

end Chowla.Abelian

end

/-! ## Retaining a common denominator on a balanced family of edges

Each label pair can have more than one certificate. Counting a cover
permits a symmetric choice of subgraph without any tie-breaking rule.
-/

section

open Finset Polynomial

namespace Chowla.Abelian
open Lift

variable {α : Type*} [Fintype α] {E : Edges α} {D : ℝ}

theorem exists_dense_part (hs : Balanced E) (hd : 1 ≤ D)
    (G : ℕ → α → α → ℕ → ℕ → Prop)
    (hflip : ∀ ⦃b i j p q⦄, G b i j p q → G b j i q p)
    (hc : ∀ ⦃i j p q⦄, (p, q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ D ∧ G b i j p q) :
    ∃ (b : ℕ) (F : Edges α), 0 < b ∧ (b : ℝ) ≤ D ∧ F ≤ E ∧ Balanced F ∧
      (∀ ⦃i j p q⦄, (p, q) ∈ F i j → G b i j p q) ∧
      countEdges E univ univ ≤ D * countEdges F univ univ := by
  classical
  let S := Icc 1 ⌊D⌋₊
  let F (b : ℕ) : Edges α := fun i j => (E i j).filter fun t => G b i j t.1 t.2
  have hn : S.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hd)⟩⟩
  have hu : (S.card : ℝ) ≤ D := by
    simpa [S] using Nat.floor_le (zero_le_one.trans hd)
  have hcard (i j : α) : (E i j).card ≤ ∑ b ∈ S, (F b i j).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := S) (t := fun b => F b i j))
    rintro ⟨p, q⟩ he
    obtain ⟨b, hb, hb', hg⟩ := hc he
    exact mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨hb, Nat.le_floor hb'⟩, mem_filter.mpr ⟨he, hg⟩⟩
  have hsum : countEdges E univ univ ≤ ∑ b ∈ S, countEdges (F b) univ univ := by
    unfold countEdges
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [sum_comm (s := S)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s := S)]
    exact sum_le_sum fun j _ => hcard i j
  obtain ⟨b, hb, hm⟩ := exists_max_image S (fun b => countEdges (F b) univ univ) hn
  obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
  refine ⟨b, F b, hb₁, (Nat.cast_le.mpr hb₂).trans (Nat.floor_le (zero_le_one.trans hd)),
    fun _ _ => filter_subset .., ?_, fun _ _ _ _ h => (mem_filter.mp h).2, ?_⟩
  · intro i j p q he
    obtain ⟨ht, hg⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs ht, hflip hg⟩
  calc
    _ ≤ ∑ _t ∈ S, countEdges (F b) univ univ :=
      hsum.trans (sum_le_sum fun t ht => hm t ht)
    _ = (S.card : ℝ) * countEdges (F b) univ univ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

lemma keep_density {K : ℕ} {Q Y B : ℝ} {x : α → ℝ} {U : Finset ℕ}
    {F : Edges α} (hs : Positions E x U Y Q) (hB : 2 ≤ B)
    (hd : (1 / B) * Y * (U.card : ℝ) ^ 2 ≤ countEdges E univ univ)
    (hf : countEdges E univ univ ≤ B ^ K * countEdges F univ univ) :
    (1 / B ^ (K + 2)) * Fintype.card α * (U.card : ℝ) ^ 2 ≤ countEdges F univ univ := by
  have hb : 0 < B := by linarith
  have hcard : (Fintype.card α : ℝ) ≤ 2 * Y := by simpa using hs.card_bound univ
  have hc : (Fintype.card α : ℝ) ≤ B * Y := hcard.trans (mul_le_mul_of_nonneg_right hB hs.ypos.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B ^ K)
  calc
    _ ≤ B ^ K * (1 / B ^ (K + 2) * (B * Y) * (U.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)) (by positivity)
    _ = 1 / B * Y * (U.card : ℝ) ^ 2 := by rw [pow_add];field_simp
    _ ≤ _ := hd.trans hf

/-- The graph hypotheses consumed by the polynomial comparison theorem.
The same quantity R bounds the denominator and the approximation error,
and gives an inverse density bound. -/
def Certified (P : α → ℝ[X]) (k h : ℕ) (z : α → ℕ) (U : Finset ℕ)
    (Y Q R : ℝ) : Prop :=
  ∃ (F : Edges α) (b : ℕ),
    Positions F (fun i => MarkedGraph.position h (z i)) U Y Q ∧ Balanced F ∧
    1 / R * Fintype.card α * (U.card : ℝ) ^ 2 ≤ countEdges F univ univ ∧
    0 < b ∧ (b : ℝ) ≤ R ∧
    Poly.Compatible F (fun i => MarkedGraph.position h (z i)) P k b Q (100 * h) R

/-- The power loss is uniform over all label sets and vertex systems. -/
theorem common (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} [Fintype α] {X h : ℕ}
      {Q B : ℝ} {U : Finset ℕ} {E : Edges α} {P : α → ℝ[X]}
      {z : α → ℕ} {f : α → ℕ → ℂ},
      MarkedGraph.Scale X h Q → 2 ≤ B → B ^ K ≤ MarkedGraph.width h Q →
      MarkedGraph.Graph E z f U X h Q (1 / B) →
      (∀ i, Test k h (z i) B (P i) (f i)) →
      Certified P k h z U (MarkedGraph.height X h) Q (B ^ K) := by
  obtain ⟨K, hK, he⟩ := edge_estimate k
  refine ⟨K + 2, by omega, ?_⟩
  intro α _ X h Q B U E P z f a hB hR g ht
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hw : B ^ K ≤ B ^ (K + 2) := pow_le_pow_right₀ hb' (by omega)
  let G := fun b => Edge k h b Q (B ^ K) P z
  have hc : ∀ ⦃i j p q⦄, (p, q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ^ K ∧
      G b i j p q := by
    intro i j p q hij
    obtain ⟨hp, hq⟩ := g.positions.labels hij
    have hl := g.large hij
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀' hb] at hl
    exact he (P := P) (z := z) (f := f) (ht i) (ht j) hB a.hpos a.qpos
      (g.positions.band p hp).1 (g.positions.band q hq).1 (hw.trans hR) hl
  obtain ⟨b, F, hb₁, hb₂, hF, hbal, hgood, hd⟩ :=
    exists_dense_part g.balanced (one_le_pow₀ hb') G (fun _ _ _ _ _ e => Edge.symm e) hc
  refine ⟨F, b, g.positions.sub hF, hbal, keep_density g.positions hB g.dense hd,
    hb₁, hb₂.trans hw, ?_⟩
  intro i j p q hij
  obtain ⟨m, hm, _, hall⟩ := hgood hij
  exact ⟨m, hm, fun s hs hs' => (hall s hs hs').mono
    (mul_le_mul_of_nonneg_right hw (by have := a.qpos; positivity))⟩

end Chowla.Abelian

end

open Filter Finset

namespace Chowla.Terminal

open Lift.Poly (LipschitzTheorem)

variable {a b B C : ℝ}

/-- The terminal obstruction for a polynomial phase on every retained
block, assuming the comparison theorem for the increased degree. -/
theorem abelian_of_comparison
    (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k : ℕ) (hcomp : LipschitzTheorem.{0} (d + 1) 1) :
    ∀ᶠ D in scenes a b B C j, ¬ D.Many (rate D.x k)
      (fun u f => ∃ P, Abelian.Test d D.h u (rate D.x k) P f) := by
  obtain ⟨A, L, t, hA, ht, hcomp⟩ := hcomp
  obtain ⟨K, _, hselect⟩ := Abelian.common.{0} (d + 1)
  let r := k + 1 + 2
  let s := max (r + 1) (d + 1 + 2)
  have hb' : 0 < b := by linarith
  have hroom := Abelian.room_eventually (a := a) (B := B) (C := C) (j := j)
    hb' ht hA (by unfold r; omega : 0 < r) (d + 1) K L
  filter_upwards [hroom, abelian_graph ha hb hB hC j (d + 1) (k + 1) r (by omega) (by omega),
    log_rad_tendsto.eventually_ge_atTop 1, logY_power_Q 1000000 (by simpa using hb),
    Q_power 3, (Y_tendsto hb').eventually hcomp,
    archimedean hGRH ha (by linarith : 100 ≤ b) s] with D H hg hr hlog hq hc har
  intro hmany
  let T := rate D.x r
  let R := T ^ K
  have h₁ := rate_mono hr (show k ≤ k + 1 by omega)
  have h₂ : rate D.x (k + 1) ≤ T := rate_mono hr (by unfold r;omega)
  have hnew : D.Many (rate D.x (k + 1))
      (fun u f => ∃ P, Abelian.Test (d + 1) D.h u T P f) := by
    apply hmany.transfer h₁
    rintro u f hl ⟨P, hp⟩
    exact ⟨f, ⟨P, hp.degree.trans (Nat.le_succ _), (hp.mono (h₁.trans h₂)).data⟩, hl.mono h₁⟩
  obtain ⟨V, f, E, hf, hv, hcnt, he⟩ := hnew.graphical hg
  have : Nonempty V := by
    have hc' : 0 < V.card := by
      by_contra! hm
      rw [Nat.eq_zero_of_le_zero hm, Nat.cast_zero, mul_zero] at hcnt
      exact H.scale.ypos.not_ge hcnt
    exact (card_pos.mp hc').to_subtype
  choose P hP using fun i => (hf i).1
  obtain ⟨F, b₀, hpos, hbal, hden, hb₀, hb₀', hco⟩ :=
    hselect H.scale H.two H.enough he hP
  have hb₀'' : (b₀ : ℝ) ≤ 1 / (1 / R) ^ 1 := by
    rw [pow_one, one_div, one_div, inv_inv]
    exact hb₀'
  have hden' := H.density
  have hpr := hpos
  rw [D.dyadic] at hpr hden hden'
  have hsmall : 1 / R ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ H.one
  have hsync := hc D.Q hlog hq (f := P) (h := (100 * D.h : ℝ)) (δ := 1 / R) (E₀ := R)
    (b₀ := b₀) hpr hbal H.one H.long hden' hsmall hden hb₀ hb₀''
    (fun i => (hP i).degree) hco
  rw [← D.dyadic] at hsync
  exact Abelian.synchronized_impossible H.scale har H.card hv hP
    (fun i => (hf i).2.mono h₂) hpos (by linarith [H.two]) H.loss H.one
    H.freq H.saving hsync

end Chowla.Terminal
