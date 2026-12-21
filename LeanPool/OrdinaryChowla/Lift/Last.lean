/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Denominator
public import LeanPool.OrdinaryChowla.Lift.Transport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

/-! # Return from the terminal graph to the original lift scale -/

@[expose] public section

/-! ## Reciprocal positions from a large real residual -/

section

namespace Chowla.Lift

noncomputable section
variable {α : Type*} {Y Q u ε D A : ℝ} {d : ℕ} {X ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {x y : α}

/-- Inverting a positive power when one argument is bounded away from zero. -/
theorem inverse_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hd : 0 < d) :
    |a - b| ≤ |a ^ d - b ^ d| := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hb0 := zero_le_one.trans hb
  rw [pow_succ, pow_succ]
  have h1 := one_le_pow₀ hb (n := d)
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine le_trans ?_ (neg_le_abs _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]

theorem inverse_pow_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 1 / 4 ≤ b) (hd : 0 < d) :
    |a - b| ≤ 4 ^ d * |a ^ d - b ^ d| := by
  have h := inverse_pow (by positivity : 0 ≤ 4 * a) (by linarith : 1 ≤ 4 * b) hd
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    mul_pow, mul_pow, ← mul_sub, abs_mul (4 ^ d : ℝ), abs_of_pos (by positivity : 0 <
      (4 : ℝ) ^ d)] at h
  linarith [abs_nonneg (a - b)]

/-- Width allowance for the last lifting step. -/
def width (d : ℕ) : ℝ := 2 * (2 * cost d) ^ 5

theorem width_pos (d : ℕ) : 0 < width d := by unfold width cost; positivity

/-- At large center, the relative error of the weighted residual
is on the scale of one unit of vertex separation. -/
theorem relative_error (hY : 0 < Y) (hu : Y * D < |u|) (hD : 0 ≤ D)
    {z : ℝ} (he : |z - u| ≤ radius d Y D u 5) :
    |z / u - 1| ≤ width d / Y := by
  have hu0 := (mul_nonneg hY.le hD).trans_lt hu
  have hune := abs_pos.mp hu0
  have hh : D ≤ |u|/Y := (le_div_iff₀' hY).mpr hu.le
  rw [div_sub_one hune, abs_div, div_le_iff₀ hu0]
  apply he.trans
  unfold radius width
  calc
    _ ≤ (2 * cost d) ^ 5 * (|u|/Y + |u|/Y) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by unfold cost; positivity)
    _ = _ := by ring

/-- The d-th root is taken after dividing by the center. The two signs
of the center are treated identically. -/
def normalized (X ρ : α → ℝ) (Y u : ℝ) (d : ℕ) (x : α) : ℝ :=
  (Y / X x) * ((weight X ρ Y d x / u) ^ ((d : ℝ)⁻¹))

theorem Positions.normalized_facts (h : Positions E X P Y Q) (hd : 0 < d)
    (hlarge : 2 * width d ≤ Y)
    (herr : |weight X ρ Y d x / u - 1| ≤ width d / Y) :
    (normalized X ρ Y u d x) ^ d = ρ x / u ∧
    1 / 4 ≤ normalized X ρ Y u d x ∧ normalized X ρ Y u d x ≤ 2 ∧
    |Y * normalized X ρ Y u d x - Y ^ 2 / X x| ≤ width d := by
  let a := weight X ρ Y d x / u
  let w := a ^ ((d : ℝ)⁻¹)
  have hY := h.ypos
  have hx := h.xpos x
  have hh : width d / Y ≤ 1 / 2 := (div_le_iff₀ hY).mpr (by linarith)
  have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp herr).1]
  have hw : 0 ≤ w := Real.rpow_nonneg ha _
  have hp : w ^ d = a := Real.rpow_inv_natCast_pow ha hd.ne'
  have hdist : |w - 1| ≤ width d / Y := by
    have h1 := inverse_pow hw (le_refl 1) hd
    rw [hp, one_pow] at h1
    exact h1.trans herr
  have hw1 : 1 / 2 ≤ w := by linarith [(abs_le.mp hdist).1]
  have hw2 : w ≤ 2 := by linarith [(abs_le.mp hdist).2]
  have hr1 : 1 / 2 ≤ Y / X x := (le_div_iff₀ hx).mpr (by linarith [(h.scale x).2])
  have hr2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  change (Y / X x * w) ^ d = _ ∧ 1 / 4 ≤ Y / X x * w ∧ Y / X x * w ≤ 2 ∧
      |Y * (Y / X x * w) - Y ^ 2 / X x| ≤ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hp]
    dsimp [a, weight]
    rw [div_pow, div_pow]
    field_simp
  · exact (by norm_num : (1 : ℝ) / 4 = 1 / 2 * (1 / 2)).le.trans
      (mul_le_mul hr1 hw1 (by norm_num) (by positivity))
  · exact (mul_le_of_le_one_left hw hr2).trans hw2
  · rw [show Y * (Y / X x * w) - Y ^ 2 / X x = Y * (Y / X x * (w - 1)) by ring,
      abs_mul, abs_mul, abs_of_pos hY, abs_of_pos (by positivity : 0 < Y / X x)]
    exact (le_div_iff₀' hY).mp
      ((mul_le_of_le_one_left (abs_nonneg _) hr2).trans hdist)

/-- The edge is now read with the primes interchanged. -/
theorem Positions.normalized_edge (h : Positions E X P Y Q)
    {p q : ℕ} (he : (p, q) ∈ E x y) (hd : 0 < d)
    (hx : (normalized X ρ Y u d x) ^ d = ρ x / u)
    (hy : (normalized X ρ Y u d y) ^ d = ρ y / u)
    (hx1 : 1 / 4 ≤ normalized X ρ Y u d x) (hy1 : 1 / 4 ≤ normalized X ρ Y u d y)
    (hρ : |(q : ℝ) ^ d * ρ x - (p : ℝ) ^ d * ρ y| ≤ ε) :
    |q * (Y * normalized X ρ Y u d x) - p * (Y * normalized X ρ Y u d y)| ≤
      (4 ^ d * Y * (ε / Q ^ d) / |u|) * Q := by
  let a := normalized X ρ Y u d x
  let b := normalized X ρ Y u d y
  have hY := h.ypos
  have hQ := h.qpos
  have hp := (h.band _ (h.labels he).1).1
  have hp1 := (one_le_div hQ).mpr hp
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb' : 1 / 4 ≤ p / Q * b := hy1.trans (le_mul_of_one_le_left hb hp1)
  have h1 := inverse_pow_quarter (by positivity : 0 ≤ q / Q * a) hb' hd
  have heq : (q / Q * a) ^ d - (p / Q * b) ^ d =
      ((q : ℝ) ^ d * ρ x - (p : ℝ) ^ d * ρ y) / Q ^ d / u := by
    rw [mul_pow, mul_pow, div_pow, div_pow, hx, hy]
    ring
  rw [heq, abs_div, abs_div, abs_of_pos (pow_pos hQ d)] at h1
  change |q * (Y * a) - p * (Y * b)| ≤ _
  rw [show q * (Y * a) - p * (Y * b) = Y * Q * (q / Q * a - p / Q * b) by
    field_simp, abs_mul, abs_of_pos (by positivity : 0 < Y * Q)]
  calc
    _ ≤ Y * Q * (4 ^ d * (ε / Q ^ d/|u|)) := by
      exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
    _ = _ := by ring

end
end Chowla.Lift

end

/-! ## A single denominator and a common residual on many edges -/

section

namespace Chowla.Lift

open Finset
noncomputable section
variable {α : Type*} {d : ℕ} {Y Q ε τ B t : ℝ} {X ρ : α → ℝ}
  {a : α → ℚ} {E : Edges α} {P : Finset ℕ} {V U : Finset α}

theorem popular_denominator (a : α → ℚ) (S : Finset α) (hS : S.Nonempty)
    (hB : ∀ x ∈ S, ((a x).den : ℝ) ≤ B) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ∧ (S.card : ℝ) ≤
      B * ((S.filter fun x => (a x).den = b).card : ℝ) := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image S (fun x => (a x).den) hS
  let D := Icc 1 (a x).den
  let f := fun x => (a x).den
  have hmap : Set.MapsTo f (S : Set α) (D : Set ℕ) :=
    fun y hy => mem_Icc.mpr ⟨(a y).den_pos, hmax y hy⟩
  obtain ⟨b, hb, hm⟩ := exists_max_image D (fun k => (S.filter fun y => f y = k).card)
    ⟨f x, hmap hx⟩
  have hcard : D.card = (a x).den := by simp [D, Nat.card_Icc]
  have hcount : S.card ≤ D.card * (S.filter fun y => f y = b).card := by
    rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hm
  rw [hcard] at hcount
  refine ⟨b, (mem_Icc.mp hb).1, (Nat.cast_le.mpr (mem_Icc.mp hb).2).trans (hB _ hx), ?_⟩
  exact (Nat.cast_le.mpr hcount).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hB _ hx) (by positivity))

theorem abs_propagate {f : α → ℝ} {u : ℝ} {r : ℕ → ℝ} {x y : α} {i : ℕ}
    (hp : Propagates E V f u r) (he : Link E V x y)
    (hx : |f x - u| ≤ r i) : |f y - u| ≤ r (i + 1) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h3 := hp he 1 (by norm_num) i (by simpa using h2)
  have h4 := hp he (-1) (by norm_num) i (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An induced subgraph with many labelled edges, one denominator and one
residual center. The fifth step includes the neighbors of the selected vertices. -/
theorem common_core [DecidableEq α]
    (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε)
    (ha : ExactEdges E V a d) (hB : ∀ x ∈ V, ((a x).den : ℝ) ≤ B)
    (hb0 : 0 < B) (hbq : B < Q) (ht : 0 < t) (hτ : 0 < τ)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card)
    (hdeg : ∀ x ∈ V, t * (P.card : ℝ) ^ 2 ≤ (row E V x).card) :
    ∃ (u : ℝ) (b : ℕ) (T : Finset α), 0 < b ∧ (b : ℝ) ≤ B ∧ T ⊆ V ∧
      (∀ x ∈ T, (a x).den = b ∧
        |weight X ρ Y d x - u| ≤ radius d Y (ε / Q ^ d) u 5) ∧
      (t ^ 2 / B) * Y * (P.card : ℝ) ^ 2 ≤ countEdges E T T := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q ^ d := by positivity
  obtain ⟨u, hcount⟩ := hreach.concentrate (h.propagates hρ hε)
    (fun u => radius_nonneg hY hD d u 0) hτ (by linarith [mul_pos ht hY])
  let S := U.filter fun x => |weight X ρ Y d x - u| ≤ radius d Y (ε / Q ^ d) u 4
  have hS : t * Y ≤ (S.card : ℝ) := (by linarith : t * Y ≤ (U.card : ℝ) - 2 * τ).trans hcount
  have hsV : S ⊆ V := (filter_subset _ _).trans hu
  have hs0 : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos ht hY).trans_le hS)
  obtain ⟨b, hb1, hb2, hb⟩ := popular_denominator a S hs0 (fun x hx => hB x (hsV hx))
  let R := S.filter fun x => (a x).den = b
  let T := V.filter fun x => (a x).den = b ∧
    |weight X ρ Y d x - u| ≤ radius d Y (ε / Q ^ d) u 5
  have hR : t * Y / B ≤ (R.card : ℝ) := (div_le_iff₀' hb0).mpr (hS.trans hb)
  have hrT : R ⊆ T := by
    intro x hx
    obtain ⟨hx, hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hsV hx, hb, (mem_filter.mp hx).2.trans
      (radius_mono hY hD _ _ (show 4 ≤ 5 by decide))⟩
  have hrow : ∀ x ∈ R, row E V x ⊆ row E T x := by
    intro x hx
    obtain ⟨hx, hb⟩ := mem_filter.mp hx
    rintro ⟨y, p, q⟩ hy
    obtain ⟨hy, he⟩ := mem_row.mp hy
    have hden := ha.equal_den h.labelling (fun p hp => (h.band p hp).1)
      (fun z hz => (hB z hz).trans_lt hbq) (hsV hx) hy he
    have hl : Link E V x y := ⟨hsV hx, hy, ⟨(p, q), he⟩⟩
    exact mem_row.mpr ⟨mem_filter.mpr ⟨hy, hden.symm.trans hb,
      abs_propagate (h.propagates hρ hε u) hl (mem_filter.mp hx).2⟩, he⟩
  refine ⟨u, b, T, hb1, hb2, filter_subset _ _, fun _ hx => (mem_filter.mp hx).2, ?_⟩
  calc
    _ = (t * Y / B) * (t * (P.card : ℝ) ^ 2) := by ring
    _ ≤ R.card * (t * (P.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ countEdges E T T := by
      rw [count_rows, ← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum (s := R) (g := fun x => ((row E T x).card : ℝ)) fun x hx =>
        (hdeg x (hsV (mem_filter.mp hx).1)).trans (Nat.cast_le.mpr
          (card_le_card (hrow x hx)))).trans
          (sum_le_sum_of_subset_of_nonneg hrT (fun _ _ _ => by positivity))

end
end Chowla.Lift

end

/-! ## The coefficient bound by reversed location mixing -/

section

namespace Chowla.Lift

open Finset
noncomputable section

variable {α : Type*} {X ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S : Finset α} {Y Q u μ D η A ε : ℝ} {d : ℕ}

/-- Location mixing applied to a bounded perturbation of the reciprocal
configuration, with the prime labels reversed. -/
def SpatialMix (E : Edges α) (V : Finset α) (X : α → ℝ) (P : Finset ℕ)
    (Y Q D η A : ℝ) : Prop :=
  ∀ S ⊆ V, ∀ (v : α → ℝ) (s : ℝ), Y⁻¹ ≤ s → s ≤ 1 →
    (∀ x ∈ S, Y / 10 ≤ v x ∧ v x ≤ 10 * Y ∧ |v x - Y ^ 2 / X x| ≤ D) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ ⦃p q : ℕ⦄, (p, q) ∈ E x y → |q * v x - p * v y| ≤ s * Q) →
    countEdges E S S ≤ (η + A * s) * Y * (P.card : ℝ) ^ 2

/-- Amplification factor for the terminal error estimate. -/
def gain (d : ℕ) (A μ : ℝ) : ℝ := (1 + 2 * A / μ) * 4 ^ d

theorem gain_ge (hA : 0 ≤ A) (hμ : 0 < μ) (d : ℕ) : 1 ≤ gain d A μ := by
  unfold gain
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [show 0 ≤ 2 * A / μ by positivity])
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))

theorem Positions.magnitude (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) (hd : 0 < d) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ / 2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card) (hS : S ⊆ V)
    (hedges : μ * Y * (P.card : ℝ) ^ 2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, |weight X ρ Y d x - u| ≤ radius d Y (ε / Q ^ d) u 5) :
    |u| ≤ gain d A μ * Y * (ε / Q ^ d) := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q ^ d := by positivity
  have hbase : Y * (ε / Q ^ d) ≤ gain d A μ * Y * (ε / Q ^ d) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hY.le (gain_ge hA hμ _)) hD
  by_cases hub : |u| ≤ Y * (ε / Q ^ d)
  · exact hub.trans hbase
  have hbig := lt_of_not_ge hub
  have hup := (mul_nonneg hY.le hD).trans_lt hbig
  let f := normalized X ρ Y u d
  let v := fun x => Y * f x
  let k := (4 : ℝ) ^ d * Y * (ε / Q ^ d)
  let s := max Y⁻¹ (k/|u|)
  have hk : 0 ≤ k := by unfold k; positivity
  have hfinal : gain d A μ * Y * (ε / Q ^ d) = (1 + 2 * A / μ) * k := by
    unfold gain k; ring
  have hlow : 1 ≤ 1 + 2 * A / μ := by linarith [show 0 ≤ 2 * A / μ by positivity]
  by_cases hs : 1 < k/|u|
  · rw [hfinal]
    have hlt : |u| < k := by simpa using (lt_div_iff₀ hup).mp hs
    exact hlt.le.trans (le_mul_of_one_le_left hk hlow)
  have hle : s ≤ 1 := max_le (inv_le_one_of_one_le₀ h.hY) (le_of_not_gt hs)
  have facts : ∀ x ∈ S, (f x) ^ d = ρ x / u ∧ 1 / 4 ≤ f x ∧ f x ≤ 2 ∧
      |v x - Y ^ 2 / X x| ≤ width d :=
    fun x hx => h.normalized_facts hd hlarge (relative_error hY hbig hD (hu x hx))
  have hm := hmix S hS v s (le_max_left _ _) hle
    (fun x hx => by
      obtain ⟨_, h1, h2, h3⟩ := facts x hx
      refine ⟨?_, ?_, h3⟩
      · unfold v; nlinarith
      · unfold v; nlinarith)
    (by
      intro x hx y hy p q he
      obtain ⟨h1, h2, _⟩ := facts x hx
      obtain ⟨h3, h4, _⟩ := facts y hy
      exact (h.normalized_edge he hd h1 h3 h2 h4 (hρ (hS hx) (hS hy) he)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le))
  have hmin : μ ≤ η + A * s :=
    le_of_mul_le_mul_right (le_of_mul_le_mul_right (hedges.trans hm) (by positivity)) hY
  have hsum : A * s ≤ A / Y + A * (k/|u|) := by
    rw [div_eq_mul_inv A Y, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hA
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))
  have hlast : μ / 2 ≤ A * k / |u| := by rw [mul_div_assoc]; linarith
  rw [hfinal, add_mul, one_mul]
  apply le_add_of_nonneg_of_le hk
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ).mpr (by linarith [(le_div_iff₀ hup).mp hlast])

end
end Chowla.Lift

end

namespace Chowla.Lift

open Finset
noncomputable section

variable {α : Type*} {d l : ℕ} {X φ ψ ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S U : Finset α} {Y Q u μ D η A B C ε t R M τ : ℝ}

/-- A common small denominator and a common real phase on an induced subgraph.
The scale parameter ε is the upper bound on the original edge error. -/
def Synchronized (E : Edges α) (V : Finset α) (X φ : α → ℝ) (P : Finset ℕ)
    (d : ℕ) (Y Q ε B C μ : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (z : ℝ), 0 < b ∧ (b : ℝ) ≤ B ∧ S ⊆ V ∧
    μ * Y * (P.card : ℝ) ^ 2 ≤ countEdges E S S ∧
    |z| ≤ C * Y ^ (d + 1) * (ε / Q ^ d) ∧
    ∀ x ∈ S, ∃ a : ℤ,
      |φ x - ((a : ℝ) / b + z / (X x) ^ d)| ≤ C * (ε / Q ^ d)

/-- An integer change of scale multiplies both the phase error and the real
coefficient by the same factor, and preserves the denominator. -/
theorem Synchronized.return_scale {m : ℕ}
    (h : Synchronized E V X φ P d Y Q ε B C μ)
    (hψ : ∀ x ∈ V, Near (m * φ x - ψ x) 0) :
    Synchronized E V X ψ P d Y Q (m * ε) B C μ := by
  obtain ⟨S, b, z, hb, hB, hS, hedge, hz, hφ⟩ := h
  refine ⟨S, b, m * z, hb, hB, hS, hedge, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  intro x hx
  obtain ⟨a, ha⟩ := hφ x hx
  obtain ⟨k, hk⟩ := Near.exact_iff.mp (hψ x (hS hx))
  refine ⟨m * a - k * b, ?_⟩
  have eq : ψ x - (((m * a - k * b : ℤ) : ℝ) / b + m * z / (X x) ^ d) =
      m * (φ x - (a / (b : ℝ) + z / (X x) ^ d)) := by
    push_cast
    rw [← hk, sub_div, mul_div_cancel_right₀ _ (by positivity : (b : ℝ) ≠ 0)]
    ring
  rw [eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

/-- Combined error allowance at the last lifting step. -/
def errorCost (d : ℕ) (A μ : ℝ) : ℝ := (2 * cost d) ^ 5 * (1 + gain d A μ)

theorem Positions.weight_error (h : Positions E X P Y Q)
    {x : α}
    (hu : |u| ≤ gain d A μ * Y * D)
    (he : |weight X ρ Y d x - u| ≤ radius d Y D u 5) :
    |ρ x - u * Y ^ d / (X x) ^ d| ≤ errorCost d A μ * D := by
  have hY := h.ypos
  have hx := h.xpos x
  have h1 : |u|/Y ≤ gain d A μ * D := (div_le_iff₀ hY).mpr
    (hu.trans (le_of_eq (by ring)))
  have h2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  have eq : ρ x - u * Y ^ d / (X x) ^ d = (Y / X x) ^ d * (weight X ρ Y d x - u) := by
    unfold weight
    rw [div_pow, div_pow]
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < (Y / X x) ^ d)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) h2)).trans
    (he.trans ?_)
  unfold radius errorCost
  calc
    _ ≤ (2 * cost d) ^ 5 * (D + gain d A μ * D) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h1 _) (by unfold cost; positivity)
    _ = _ := by ring

theorem Positions.synchronize (h : Positions E X P Y Q) (hd : 0 < d)
    {a : α → ℚ} {b : ℕ} (hb : 0 < b) (hbB : (b : ℝ) ≤ B) (hS : S ⊆ V)
    (hφ : ∀ x, φ x = (a x : ℝ) + ρ x)
    (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ / 2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card)
    (hedges : μ * Y * (P.card : ℝ) ^ 2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, (a x).den = b ∧
      |weight X ρ Y d x - u| ≤ radius d Y (ε / Q ^ d) u 5) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A μ) μ := by
  have hY := h.ypos
  have hQ := h.qpos
  have hbound := h.magnitude hρ hε hd hlarge hμ hA hη hmix hP hS hedges
    (fun x hx => (hu x hx).2)
  refine ⟨S, b, u * Y ^ d, hb, hbB, hS, hedges, ?_, ?_⟩
  · have hgain : gain d A μ ≤ errorCost d A μ := by
      have hg := gain_ge hA hμ d
      have hc : 1 ≤ (2 * cost d) ^ 5 := one_le_pow₀ (by linarith [cost_pos d])
      exact (by linarith : gain d A μ ≤ 1 + gain d A μ).trans
        (le_mul_of_one_le_left (by linarith) hc)
    rw [abs_mul, abs_of_pos (pow_pos hY d), pow_succ]
    exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans
      ((le_of_eq (by ring : gain d A μ * Y * (ε / Q ^ d) * Y ^ d =
        gain d A μ * (Y ^ d * Y) * (ε / Q ^ d))).trans (by gcongr))
  intro x hx
  obtain ⟨hden, hx'⟩ := hu x hx
  refine ⟨(a x).num, ?_⟩
  rw [hφ, Rat.cast_def, hden, add_sub_add_left_eq_sub]
  exact h.weight_error hbound hx'

/-- Finitary last-scale theorem. Mixing is used twice, once on the cleaned maximal
denominator graph and once on the reversed reciprocal locations. -/
theorem Positions.high_lift [DecidableEq α] {η₁ η₂ A₁ A₂ : ℝ}
    (h : Positions E X P Y Q) (hd : 0 < d) (hP : 0 < P.card)
    (hphase : Phase E φ d ε) (hε : 0 ≤ ε)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card ^ l)
    (hR : (((2 * Q) ^ d) ^ l) ^ 2 ≤ R)
    (hsmall : R ^ 2 * (ε + 2 * (2 * Q) ^ d * (2 * l * R * ε)) < 1)
    (ht : 0 < t) (hmin : ∀ x ∈ V, t * (P.card : ℝ) ^ 2 ≤ (row E V x).card)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card) (hτ : 0 < τ)
    (hfac : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R →
      2 * (b.primeFactors.card : ℝ) ≤ (t / 4) * P.card)
    (htwist : TwistedMix E V P d R η₁ A₁) (hη₁ : η₁ ≤ t / 4)
    (hb0 : 0 < B) (hb : (2 * A₁ / t) ^ 2 ≤ B) (hbq : B < Q)
    (hlarge : 2 * width d ≤ Y) (hA : 0 ≤ A₂)
    (hη₂ : η₂ + A₂ / Y ≤ (t ^ 2 / B) / 2)
    (hspace : SpatialMix E V X P Y Q (width d) η₂ A₂) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A₂ (t ^ 2 / B)) (t ^ 2 / B) := by
  have hM : 1 ≤ (2 * Q) ^ d := one_le_pow₀ (by linarith [h.hQ])
  have hp : ∀ p ∈ P, (p : ℝ) ^ d ≤ (2 * Q) ^ d :=
    fun p h' => pow_le_pow_left₀ (Nat.cast_nonneg _) (h.band _ h').2 _
  obtain ⟨a, ρ, hφ, ha, he, hρ⟩ := decompose h.labelling hphase hd hε hM hp hdeg hsize hR hsmall
  have hU0 : (0 : ℝ) < U.card := by linarith [mul_pos ht h.ypos]
  have hv : V.Nonempty := (card_pos.mp (by exact_mod_cast hU0 : 0 < U.card)).mono hu
  have hB := he.max_bound h.labelling hv hP ht hmin ha hfac htwist hη₁
  obtain ⟨u, b, S, hb1, hb2, hS, hc, hcount⟩ :=
    common_core h hρ hε he (fun x hx => (hB x hx).trans hb) hb0 hbq ht hτ hreach hu hU hmin
  exact h.synchronize hd hb1 hb2 hS hφ hρ hε hlarge (by positivity) hA hη₂ hspace hP
    hcount hc

end
end Chowla.Lift
