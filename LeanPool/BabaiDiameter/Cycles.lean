/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.OrderAndGeneration
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # The second range of Proposition 6

Only the original accuracy extension and centralizer bound are needed.
We retain a single word with many fixed points throughout this range.
-/

@[expose] public section

namespace BabaiDiameter

-- HexLastMiddle.lean
section

namespace Hexagon.Middle
open Equiv Real WordBall Sixteen BoundaryDecay
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {f : Perm V} {W D : ℕ} {H : ℝ}

/-- The target given by `exp (log n / log (log n))`. -/
noncomputable def target (n : ℕ) := exp (log n / log (log n))

end Hexagon.Middle

end

-- HexLastOrbits.lean
section

/-! # The centralizer injection of Lemma 11

We use the orbit equivalence of `Twelve.orbits`. Its equivalence with
orbits of the generated subgroup is `Thirteen.orbit_iff_generated`.
-/
namespace Hexagon.Last
open Equiv WordBall Finset LowDegree Twelve
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R b q k : ℕ}

/-- The orbit input needed in Lemma 11. Coverage of 49 percent of all points
already suffices, with no condition on the remaining orbits. -/
def OrbitCover (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) (q b : ℕ) : Prop :=
  ∃ H : List (Perm V), H.length = q ∧
    (∀ h ∈ H, h ∈ ball S (4 * R) ∧ ∀ i, h (P i) = P i) ∧
    ∃ (r : Fin b → V) (Y : Finset V), 49 * Fintype.card V ≤ 100 * Y.card ∧
      ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y

theorem determined (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : ¬ Small S (12 * R))
    {H : List (Perm V)} {r : Fin b → V} {Y : Finset V}
    (hy : 49 * Fintype.card V ≤ 100 * Y.card)
    (hcover : ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y)
    {a d : Perm V} (ha : a ∈ ball S (6 * R)) (hd : d ∈ ball S (6 * R))
    (hr : ∀ i, a (r i) = d (r i))
    (he : ∀ h ∈ H, a * h * a⁻¹ = d * h * d⁻¹) : a = d := by
  let v := d⁻¹ * a
  have hv : v ∈ ball S (12 * R) :=
    ball_mono (by omega : 2 * (6 * R) ≤ 12 * R) (quotient_mem hs ha hd)
  have hc (h : Perm V) (hh : h ∈ H) : v * h = h * v := by
    have hh' := congrArg (fun g : Perm V => d⁻¹ * g * a) (he h hh)
    simpa only [v, mul_assoc, inv_mul_cancel, inv_mul_cancel_left,
      mul_one] using hh'
  let P (z : V) := v z = z
  have hstep (h : Perm V) (hh : h ∈ H) (z : V) : P z ↔ P (h z) := by
    have hcomm : v (h z) = h (v z) := congrArg (fun g : Perm V => g z) (hc h hh)
    unfold P
    rw [hcomm, h.injective.eq_iff]
  have hfix (y : V) (h : y ∈ Y) : v y = y := by
    obtain ⟨i, hi⟩ := hcover y h
    apply (hi P hstep).mp
    change d.symm (a (r i)) = r i
    rw [hr, d.symm_apply_apply]
  by_contra hne
  apply hn
  refine ⟨v, hv, fun h => hne (inv_mul_eq_one.mp h).symm,?_⟩
  have hu : v.supportFinset ⊆ univ \ Y := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (Perm.mem_supportFinset_iff.mp hz) (hfix z h)⟩
  have hb := card_le_card hu
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hb
  omega

end Hexagon.Last

end

-- HexLastRadius.lean
section

/-! # Word-length cost in the last range

We charge the `19`-fold increases, the last search up to radius `12 W`,
and the previously verified small-support bound `n^400` separately.
-/
namespace Hexagon.Last
open Real

/-- The cost given by `822 + 18 * ((2 + c) / c)`. -/
noncomputable def cost (c : ℝ) : ℝ := 822 + 18 * ((2 + c) / c)

variable {c δ : ℝ} {j n : ℕ}

theorem radius (W : ℕ) (hL : 1 ≤ log n)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hj : (j : ℝ) ≤ ((2 + c) / c) * log n * log (1 / δ)) :
    12 * (19 ^ j * W) * n ^ 400 ≤ ⌊(W : ℝ) * exp (cost c * log n * log (1 / δ))⌋₊ := by
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), log_zero] at hL
    norm_num at hL
  have hl : 0 < log n := zero_lt_one.trans_le hL
  have hδ : 1 / 2 ≤ log (1 / δ) := by
    rw [one_div δ, log_inv]
    linarith only [hd', log_le_sub_one_of_pos hd]
  have h₁ : (12 : ℝ) * 19 ^ j * (n : ℝ) ^ 400 ≤ exp (cost c * log n * log (1 / δ)) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow, log_pow]
    push_cast
    have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 19))
      (Nat.cast_nonneg j)
    have h₃ := mul_le_mul_of_nonneg_left hδ hl.le
    have h₄ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
    unfold cost
    linarith only [h₄, h₂, h₃, hL, hj]
  apply Nat.le_floor
  push_cast
  exact (show (12 : ℝ) * (19 ^ j * W) * (n : ℝ) ^ 400 = W * (12 * 19 ^ j * (n : ℝ) ^ 400) by
    ring).trans_le
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))

end Hexagon.Last

end

-- HexLastScale.lean
section

/-! # Uniform numerical estimates for the prefix length in Proposition 5

For the large degree range the bound below absorbs a loss of `L²` in the
base-`n` logarithm, so in particular any fixed multiple of `L` once `L`
exceeds that multiple.
-/
namespace Hexagon.Last
open Real
variable {L T x : ℝ} {k : ℕ}

theorem threshold (hL : 100000000 ≤ L) (hT : exp (L / log L) ≤ T) :
    6 ≤ log T ∧ L ^ 4 ≤ T := by
  have hl : 0 < L := by linarith only [hL]
  have ht := (exp_pos _).trans_le hT
  have ha : 2 ≤ log L := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4)
      (by linarith only [hL] : (2 : ℝ) ^ 4 ≤ L)
    rw [log_pow] at h
    push_cast at h
    linarith only [h, one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ := log_le_sub_one_of_pos (show 0 < √(√L) by positivity)
  rw [log_sqrt (sqrt_nonneg L), log_sqrt hl.le] at h₁
  have h₂ : (log L) ^ 2 ≤ 16*√L := by
    have hb := pow_le_pow_left₀ (by linarith only [ha] : 0 ≤ log L)
      (by linarith only [h₁] : log L ≤ 4*√(√L)) 2
    rw [mul_pow, sq_sqrt (sqrt_nonneg L)] at hb
    linarith only [hb]
  have h₃ : 64 ≤ √L := by
    nlinarith only [hL, sqrt_nonneg L, sq_sqrt hl.le]
  have h₄ : 4 * log L ≤ L / log L := by
    apply (le_div_iff₀ (by linarith only [ha])).mpr
    nlinarith only [h₂, h₃, sq_sqrt hl.le]
  have hu := h₄.trans ((le_log_iff_exp_le ht).mpr hT)
  refine ⟨by linarith only [ha, hu], (log_le_log_iff (by positivity) ht).mp ?_⟩
  rw [log_pow]
  norm_num
  exact hu

/-- Rounding the prefix length loses at most another `η T`.
This includes both the cost of discarding orbit representatives and the
final passage from the gain on the prefix to the gain on the whole ball. -/
theorem prefix_bounds (hL : 100000000 ≤ L) (hT : exp (L / log L) ≤ T)
    (hu : T ≤ exp L) (hx : x * L = log T)
    (hk : k = ⌊(1 - x / 100000000) * T⌋₊) :
    6 ≤ log T ∧ T / 2 ≤ k ∧ (k : ℝ) ≤ T ∧ L ^ 2 ≤ x * k / 6 ∧
      T * (1 + x / 400000) ≤ (1-x / 100000000) * k + x * k / 300000 := by
  obtain ⟨hlog, hpow⟩ := threshold hL hT
  have ht := (exp_pos _).trans_le hT
  have hl : 0 < L := by linarith only [hL]
  have hx' : 0 < x := pos_of_mul_pos_left (by linarith only [hx, hlog] : 0 < x * L) hl.le
  have hx₁ : x ≤ 1 := (mul_le_mul_iff_left₀ hl).mp
    (by linarith only [hx, (log_le_iff_le_exp ht).mpr hu])
  have hsize : 12 * L ^ 2 ≤ x * T := by
    calc
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)
      _ ≤ (x * L) * L ^ 3 := by
        have he := mul_le_mul_of_nonneg_right
          (by linarith only [hlog, hx] : 1 ≤ x * L) (by positivity : 0 ≤ L ^ 3)
        linarith only [he]
      _ = x * L ^ 4 := by ring
      _ ≤ x * T := mul_le_mul_of_nonneg_left hpow hx'.le
  have hbig : 100000000 ≤ x * T := by nlinarith only [hsize, hL]
  have hfloor : (1-x / 100000000) * T < (k : ℝ) + 1 := hk ▸ Nat.lt_floor_add_one _
  have hi : (k : ℝ) ≤ (1-x / 100000000) * T := by
    rw [hk]
    exact Nat.floor_le (mul_nonneg (by linarith only [hx₁]) ht.le)
  have hj : (k : ℝ) ≤ T := by linarith only [hi, hbig]
  have hlow : T / 2 ≤ k := by
    linarith only [hfloor, hbig, mul_le_of_le_one_left ht.le hx₁]
  refine ⟨hlog, hlow, hj,?_,?_⟩
  · linarith only [hsize, mul_le_mul_of_nonneg_left hlow hx'.le]
  · have hdiff := mul_le_of_le_one_left (sub_nonneg.mpr hj) hx₁
    linarith only [hfloor, hbig, hdiff]

end Hexagon.Last

end

-- HexMain.lean
section

/-! # Reducing the new diameter bound to three estimates

Put all polynomial losses into a single constant, chosen before the
degree or the generators. Thus only one tuple length and one ball are
needed in the large-order case.
-/

namespace Hexagon
open Real Diameter WordBall Equiv Sixteen Seventeen
open scoped Pointwise

/-- The existence condition on alternating bound used in the hexagon argument. -/
def AlternatingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      Covers (S ∪ S⁻¹) ⌊budget (Fintype.card V) C⌋₊

end Hexagon

end

-- HexObserveDecode.lean
section

/-! # Decoding a point from approximate real-valued predictions

Choose any point whose profile lies within the specified distance of
the given profile. Pair separation gives uniqueness. This avoids taking
a second sample from a conditional permutation law.
-/
namespace Hexagon.Observe
open Finset Five Law Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s C : ℕ} {ν : Prob V} {r : ℝ}

/-- The sum over `i` of `(p i - q i) ^ 2`. -/
def loss (p q : Fin s → ℝ) := ∑ i, (p i - q i) ^ 2

lemma loss_nn (p q : Fin s → ℝ) : 0 ≤ loss p q :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma loss_triangle (p q u : Fin s → ℝ) :
    loss p q ≤ 2 * loss p u + 2 * loss q u := by
  unfold loss
  rw [mul_sum, mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (p i + q i - 2 * u i)]

theorem decode (P : Fin m → V) (F : V → Fin s → ℝ)
    (A : (Fin m → V) → V → Fin s → ℝ) (U : Finset V) (hr : 0 < r)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 4 * r ≤ loss (F x) (F y)) :
    ∃ d : (Fin m → V) → V → V, ∀ g : Perm V,
      r * (mistakes g (d (g ∘ P)) : ℝ) ≤
        r * (Uᶜ.card : ℝ) + ∑ x, loss (F x) (A (g ∘ P) (g x)) := by
  classical
  let D (y : V) (q : Fin s → ℝ) :=
    if h : ∃ x ∈ U, loss (F x) q < r then h.choose else y
  have hd (y x : V) (q : Fin s → ℝ) (hx : x ∈ U) (hq : loss (F x) q < r) :
      D y q = x := by
    have h : ∃ z ∈ U, loss (F z) q < r := ⟨x, hx, hq⟩
    unfold D
    rw [dite_eq_left h]
    by_contra hn
    linarith only [hsep _ h.choose_spec.1 _ hx hn, hq, h.choose_spec.2,
      loss_triangle (F h.choose) (F x) q]
  refine ⟨fun Q y => D y (A Q y),?_⟩
  intro g
  let e x := loss (F x) (A (g ∘ P) (g x))
  let B := univ.filter fun x => r ≤ e x
  have he : mistakes g (fun y => D y (A (g ∘ P) y)) ≤ Uᶜ.card + B.card := by
    unfold mistakes
    refine le_trans ?_ (card_union_le Uᶜ B)
    refine card_le_card_of_injOn g.symm ?_ g.symm.injective.injOn
    intro y hy
    apply mem_union.mpr
    by_cases hx : g.symm y ∈ U
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun h => ?_⟩)
      unfold e at h
      rw [g.apply_symm_apply] at h
      exact (mem_filter.mp hy).2 (hd y _ _ hx h)
    exact Or.inl (mem_compl.mpr hx)
  have hb : r * (B.card : ℝ) ≤ ∑ x, e x := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => loss_nn _ _)
  have hc := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr he) hr.le
  rw [Nat.cast_add, mul_add] at hc
  exact hc.trans (add_le_add le_rfl hb)

theorem atom (hn : 2 ≤ Fintype.card V) (hs : Separated ν) (hr : 0 < r)
    (P : Fin m → V) (F : V → Fin s → ℝ)
    (A : (Fin m → V) → V → Fin s → ℝ) (U : Finset V)
    (hm : (m : ℝ) + 1 ≤ (C : ℝ) * Real.log (Fintype.card V))
    (hu : 100 * (Uᶜ.card : ℝ) ≤ 8 * Fintype.card V)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 4 * r ≤ loss (F x) (F y))
    (he : ν.E (fun g => ∑ x, loss (F x) (A (g ∘ P) (g x))) ≤ r * Fintype.card V / 100) :
    ∃ g, Real.exp (-(C : ℝ) * (Real.log (Fintype.card V)) ^ 2) ≤ ν.w g := by
  obtain ⟨d, hd⟩ := decode P F A U hr hsep
  have hh := sum_le_sum (s := univ) fun g _ => mul_le_mul_of_nonneg_left (hd g) (ν.nonneg g)
  change ν.E _ ≤ ν.E _ at hh
  rw [ν.E_mul] at hh
  have hsum (c : ℝ) (f : Perm V → ℝ) :
      ν.E (fun g => c + f g) = c + ν.E f := by
    unfold Prob.E
    simp_rw [mul_add]
    rw [sum_add_distrib,← sum_mul, ν.total, one_mul]
  rw [hsum] at hh
  have he' : ν.E (fun g => (mistakes g (d (g ∘ P)) : ℝ)) ≤ (Fintype.card V : ℝ) / 10 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh, he, mul_le_mul_of_nonneg_left hu hr.le,
      mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  obtain ⟨g, hg⟩ := Five.large_atom hn hm hs P d he'
  refine ⟨g, le_trans ?_ hg⟩
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)), sq]
  exact le_of_eq (congrArg Real.exp (by ring))

end
end Hexagon.Observe

end

-- HexObserveExchange.lean
section

/-! # Fourth moments via a transposition

For a sum F over the sample write D for the corresponding sum of
squares. Bound the drift of F⁴ + 100 D² under exchange of a sampled
and an unsampled point. No equality patterns of four indices enter.
-/
namespace Hexagon.Observe
open Finset Equiv
noncomputable section

/-- The potential given by `F ^ 4 + 100 * D ^ 2`. -/
def potential (F D : ℝ) := F ^ 4 + 100 * D ^ 2

lemma exchange_step (F D u v : ℝ) (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    potential (F + (v-u)) (D + (v ^ 2-u ^ 2)) - potential F D ≤
      4 * F ^ 3 * (v-u) + 200 * D * (v ^ 2-u ^ 2) + (16 * F ^ 2 + 896) * (u ^ 2 + v ^ 2) := by
  have hu' : u ^ 2 ≤ 4 := by nlinarith only [abs_le.mp hu]
  have hv' : v ^ 2 ≤ 4 := by nlinarith only [abs_le.mp hv]
  have hd : (v-u) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by linarith only [sq_nonneg (v + u)]
  have hL : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hd' : (v-u) ^ 4 ≤ 32 * (u ^ 2 + v ^ 2) := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hd 2,
      mul_le_mul_of_nonneg_right (add_le_add hu' hv') hL]
  have he : (v ^ 2-u ^ 2) ^ 2 ≤ 8 * (u ^ 2 + v ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hu' hv') hL,
      mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  unfold potential
  linarith only [he, hd', mul_le_mul_of_nonneg_left hd (sq_nonneg F),
    sq_nonneg (F * (v-u)-(v-u) ^ 2)]

lemma absorb_drift (F D Z : ℝ) (hz : 1 / 10 ^ 12 ≤ Z) :
    -4 * F ^ 3 * F + 200 * D * (20 * Z-D) + (16 * F ^ 2 + 896) * (D + 20 * Z) ≤
      10 ^ 35 * Z ^ 2-F ^ 4 := by
  have hh : 1 ≤ 10 ^ 24 * Z ^ 2 := by linarith only [pow_le_pow_left₀ (by norm_num) hz 2]
  linarith only [sq_nonneg (F ^ 2-8 * D), sq_nonneg (F ^ 2-160 * Z),
    sq_nonneg (10 * D-200 * Z), sq_nonneg (D-448), sq_nonneg (Z-8960),
    sq_nonneg (F ^ 2), sq_nonneg D, hh, sq_nonneg Z]

variable {V : Type} [Fintype V] [DecidableEq V]

lemma swap_sum (U : Finset V) (f : V → ℝ) {i j : V} (hi : i ∈ U) (hj : j ∈ Uᶜ) :
    ∑ k ∈ U, f (swap i j k) = (∑ k ∈ U, f k) + (f j - f i) := by
  have h : ∑ k ∈ U.erase i, f (swap i j k) = ∑ k ∈ U.erase i, f k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h₂⟩ := mem_erase.mp hk
    rw [swap_apply_of_ne_of_ne h₁ (fun he : k = j => mem_compl.mp hj (he ▸ h₂))]
  rw [← add_sum_erase U _ hi, swap_apply_left, h,← add_sum_erase U f hi]
  ring

lemma across_diff (U : Finset V) (f : V → ℝ) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (f j - f i) =
      U.card * (∑ j, f j) - (Fintype.card V : ℝ) * (∑ i ∈ U, f i) := by
  have he : (U.card : ℝ) + ((Uᶜ).card : ℝ) = Fintype.card V := by
    exact_mod_cast (show U.card + (Uᶜ).card = Fintype.card V by
      rw [card_compl]; have := card_le_univ U; omega)
  simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul,← mul_sum]
  rw [← sum_add_sum_compl U f,← he]
  ring

lemma across_add (U : Finset V) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (f i + f j) ≤
      (Fintype.card V : ℝ) * (∑ i ∈ U, f i) + U.card * (∑ j, f j) := by
  simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (sum_nonneg fun i _ => hf i)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i

end
end Hexagon.Observe

end

-- HexObserveExponential.lean
section

/-! # Direct exponential estimate for separation

The second and fourth moments control the Laplace transform of the
square. Multiplying this bound over independent tests gives separation
in squared distance without counting successful coordinates.
-/
namespace Hexagon.Observe
open Finset Real
noncomputable section
variable {J : Type} [Fintype J] {Z : ℝ}

/-- The gap given by `1 / 10 ^ 64`. -/
def gap : ℝ := 1 / 10 ^ 64

lemma gap_pos : 0 < gap := by unfold gap; positivity
lemma gap_le : gap ≤ 1 := by unfold gap; norm_num

lemma negative_exp (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 := by
  rw [exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity : 0 < x + 1) (add_one_le_exp x)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_nonneg hx 3]

lemma fourth_diff (x y : ℝ) : (x-y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h : (x-y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by linarith only [sq_nonneg (x + y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (x ^ 2-y ^ 2)]

theorem laplace (w f g : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hz : 0 < Z)
    (hd : Z / 100 ≤ ∑ j, w j * (f j - g j) ^ 2)
    (hf : ∑ j, w j * f j ^ 4 ≤ 10 ^ 50 * Z ^ 2)
    (hg : ∑ j, w j * g j ^ 4 ≤ 10 ^ 50 * Z ^ 2) :
    (∑ j, w j * exp (gap - (f j - g j) ^ 2 / (10 ^ 60 * Z))) ≤ 1-gap := by
  let a := 10 ^ 60 * Z
  have ha : 0 < a := by unfold a; positivity
  let u (j : J) := (f j - g j) ^ 2 / a
  have hu (j : J) : 0 ≤ u j := by unfold u; positivity
  have hl : 100 * gap ≤ ∑ j, w j * u j := by
    unfold u
    simp_rw [← mul_div_assoc]
    rw [← sum_div, le_div_iff₀ ha]
    unfold a gap
    linarith only [hd]
  have hh : ∑ j, w j * u j ^ 2 ≤ gap := by
    have h := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (fourth_diff (f j) (g j)) (hw j)
    simp_rw [← mul_assoc, mul_comm _ (8 : ℝ), mul_assoc, mul_add] at h
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h
    unfold u
    simp_rw [div_pow,← pow_mul,← mul_div_assoc]
    rw [← sum_div, div_le_iff₀ (by positivity)]
    unfold a gap
    linarith only [h, hf, hg, sq_nonneg Z]
  have hu' : (∑ j, w j * exp (-u j)) ≤ 1 - 2 * gap := by
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (negative_exp _ (hu j)) (hw j)).trans ?_
    simp_rw [mul_add, mul_sub, mul_one]
    rw [sum_add_distrib, sum_sub_distrib, ht]
    linarith only [hl, hh, gap_pos]
  have h₁ : 1-2 * gap ≤ exp (-gap) * (1-gap) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-gap)) (sub_nonneg.mpr gap_le)
    linarith only [h, sq_nonneg gap]
  apply le_of_mul_le_mul_left _ (exp_pos (-gap))
  rw [mul_sum]
  refine le_trans ?_ (hu'.trans h₁)
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [mul_left_comm,← exp_add]
  unfold u a
  ring_nf

end
end Hexagon.Observe

end

-- HexObserveSecond.lean
section

/-! # The sampled second moment for arbitrary coefficients

Rescale by the Euclidean norm before using the almost uniform sampling
estimate. This gives a relative bound even for very small discrepancies.
-/
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ξ : Prob V}

/-- Equation (10), tested on a vector of sum zero. -/
theorem second (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (f : V → ℝ) (hf : ∑ z, f z = 0) :
    ξ.E (fun g => (∑ z ∈ U, f (g z)) ^ 2) ≤
      (2 * U.card / (Fintype.card V : ℝ)) * (∑ z, f z ^ 2) := by
  let n := (Fintype.card V : ℝ)
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hp := zero_lt_one.trans_le hn'
  have hclose : Five.Close ξ 6 (n ^ (-50 : ℝ)) := fun x y =>
    (hξ 6 le_rfl x y).trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
  let d := √(∑ z, f z ^ 2)
  have hd : d ^ 2 = ∑ z, f z ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hd' : 0 ≤ d := sqrt_nonneg _
  have hle (z : V) : |f z| ≤ d := by
    apply le_of_sq_le_sq _ hd'
    rw [sq_abs, hd]
    exact single_le_sum (f := fun z => f z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)
  by_cases h₀ : U = ∅
  · simp [h₀, Prob.E_const]
  by_cases h : d = 0
  · have hzero (z : V) : f z = 0 := abs_nonpos_iff.mp ((hle z).trans_eq h)
    simp [hzero, Prob.E_const]
  have hpos := hd'.lt_of_ne (Ne.symm h)
  let a z := f z / d
  have ha (z : V) : |a z| ≤ 1 := by
    unfold a
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact hle z
  have h₁ := sample_transfer hn hclose U a ha (r := 2) le_rfl
  have he (p : Prob V) : p.E (fun g => (∑ z ∈ U, f (g z)) ^ 2) =
      d ^ 2 * p.E (fun g => (∑ z ∈ U, a (g z)) ^ 2) := by
    rw [← p.E_mul]
    refine congrArg p.E (funext fun g => ?_)
    unfold a
    rw [← sum_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 h)]
  have h₂ := sample_variance U f 0 (by rw [hf, mul_zero])
  simp only [mul_zero, sub_zero] at h₂
  have hs : (1 : ℝ) ≤ U.card := by
    exact_mod_cast (show 1 ≤ U.card from card_pos.mpr (ne_empty_iff_nonempty.mp h₀))
  have h₃ : 1 / n ^ 2 ≤ U.card / n := by
    rw [div_le_div_iff₀ (by positivity) hp, sq, one_mul,← mul_assoc]
    exact le_mul_of_one_le_left hp.le (one_le_mul_of_one_le_of_one_le hs hn')
  have hu := mul_le_mul_of_nonneg_left ((abs_le.mp h₁).2.trans h₃) (sq_nonneg d)
  rw [mul_sub,← he,← he] at hu
  rw [← hd] at h₂ ⊢
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [h₂, hu]

end
end Hexagon.Observe

end

-- HexObserveSignal.lean
section

/-! # Labels, real-valued profiles, and mean prediction error -/
namespace Hexagon.Observe
open Finset Equiv Law Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s : ℕ}

/-- The test type represented by `Fin 3 → V`. -/
abbrev Test (V : Type) := Fin 3 → V
/-- The predictor functions of type `(Fin m → V) → V → Test V → ℝ`. -/
abbrev Predictor (V : Type) (m : ℕ) := (Fin m → V) → V → Test V → ℝ
/-- The profile functions of type `V → Test V → ℝ`. -/
abbrev Profile (V : Type) := V → Test V → ℝ

/-- The uniform given by `(Fintype.card (Test V) : ℝ)⁻¹`. -/
def uniform (V : Type) [Fintype V] (_ : Test V) := (Fintype.card (Test V) : ℝ)⁻¹

omit [DecidableEq V] in
lemma uniform_nn (b : Test V) : 0 ≤ uniform V b := by unfold uniform; positivity

omit [DecidableEq V] in
lemma uniform_total (hn : 0 < Fintype.card V) : ∑ b, uniform V b = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  unfold uniform
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- The error given by `ν.E fun g => ∑ x, (F x b - A (g ∘ P) (g x) (g ∘ b)) ^ 2`. -/
def error (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) (b : Test V) :=
  ν.E fun g => ∑ x, (F x b - A (g ∘ P) (g x) (g ∘ b)) ^ 2

lemma error_nn (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) (b : Test V) :
    0 ≤ error ν P A F b :=
  sum_nonneg fun g _ => mul_nonneg (ν.nonneg g) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The sum over `b` of `uniform V b * error ν P A F b`. -/
def price (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) :=
  ∑ b, uniform V b * error ν P A F b

lemma price_nn (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) :
    0 ≤ price ν P A F :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b) (error_nn _ _ _ _ _)

/-- The label type represented by `Fin m ⊕ (Fin s × Fin 3)`. -/
abbrev Label (m s : ℕ) := Fin m ⊕ (Fin s × Fin 3)

/--
The list given by `(Sum.elim P (fun a : Fin s × Fin 3 => q a.1 a.2)) ∘ (Fintype.equivFin
(Label m s)).symm`.
-/
def list (P : Fin m → V) (q : Fin s → Test V) :
    Fin (Fintype.card (Label m s)) → V :=
  (Sum.elim P (fun a : Fin s × Fin 3 => q a.1 a.2)) ∘
    (Fintype.equivFin (Label m s)).symm

/-- The recover data in the observe construction. -/
def recover (A : Predictor V m)
    (Q : Fin (Fintype.card (Label m s)) → V) (x : V) (i : Fin s) : ℝ :=
  let L := Q ∘ Fintype.equivFin (Label m s)
  A (fun j => L (.inl j)) x (fun k => L (.inr (i, k)))

omit [Fintype V] [DecidableEq V] in
lemma recover_image (A : Predictor V m) (P : Fin m → V) (q : Fin s → Test V)
    (g : Perm V) (x : V) (i : Fin s) :
    recover (s := s) A (g ∘ list P q) x i = A (g ∘ P) x (g ∘ q i) := by
  simp [recover, list, Function.comp_def]

lemma joint_error (ν : Prob V) (P : Fin m → V) (A : Predictor V m)
    (F : Profile V) (q : Fin s → Test V) :
    ν.E (fun g => ∑ x, loss (F x ∘ q) (recover (s := s) A (g ∘ list P q) (g x))) =
      ∑ i, error ν P A F (q i) := by
  unfold loss error Prob.E
  simp_rw [recover_image, Function.comp_apply]
  rw [sum_comm (s := univ) (t := univ) (f := fun i g =>
    ν.w g * ∑ x, (F x (q i) - A (g ∘ P) (g x) (g ∘ q i)) ^ 2)]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum, sum_comm]

/-- The signal given by `fun x b => ∑ z ∈ U, c x b (h z)`. -/
def signal (U : Finset V) (c : V → Test V → V → ℝ) (h : Perm V) : Profile V :=
  fun x b => ∑ z ∈ U, c x b (h z)

/-- Pairwise mean-square separation on a subset of density at least 0.95. -/
def Spread (Z : ℝ) (F : Profile V) : Prop :=
  ∃ D : Finset V, 95 * Fintype.card V ≤ 100 * D.card ∧
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      Z / 100 ≤ ∑ b, uniform V b * (F x b - F y b) ^ 2

/-- The sum over `b` of `uniform V b * F x b ^ 4`. -/
def moment (F : Profile V) (x : V) := ∑ b, uniform V b * F x b ^ 4

omit [DecidableEq V] in
lemma moment_nn (F : Profile V) (x : V) : 0 ≤ moment F x :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b) (by positivity)

end
end Hexagon.Observe

end

-- HexObserveTrials.lean
section

/-! # A logarithmic list of triples suffices for all pairs

The weight attached to a bad pair is bounded by a product. Hence the
sum of its weights over lists is a power of a one-test average.
-/
namespace Hexagon.Observe
open Finset Real Five
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] {s : ℕ} {Z : ℝ}

open scoped Classical in
/--
The uniform condition `∀ x ∈ U, ∀ y ∈ U, x ≠ y → (s : ℝ) * Z / 10 ^ 4 ≤ loss (F x ∘ q) (F y ∘
q)`.
-/
def distinguish (U : Finset V) (F : V → J → ℝ) (Z : ℝ) (q : Fin s → J) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (s : ℝ) * Z / 10 ^ 4 ≤ loss (F x ∘ q) (F y ∘ q)

open scoped Classical in
lemma weight_power (w a : J → ℝ) :
    ∑ q : Fin s → J, trials w q * exp (∑ i, a (q i)) =
      (∑ j, w j * exp (a j)) ^ s := by
  let b (j : J) := w j * exp (a j)
  have h : (∑ j, w j * exp (a j)) ^ s = ∏ _i : Fin s, ∑ j, b j := by
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [h, Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => b)]
  refine sum_congr rfl fun q _ => ?_
  unfold trials b
  rw [exp_sum, prod_mul_distrib]

omit [Fintype J] in
open scoped Classical in
lemma small_loss (f g : J → ℝ) (q : Fin s → J) (hz : 0 < Z)
    (h : loss (f ∘ q) (g ∘ q) < (s : ℝ) * Z / 10 ^ 4) :
    1 ≤ exp (∑ i, (gap - (f (q i) - g (q i)) ^ 2 / (10 ^ 60 * Z))) := by
  rw [one_le_exp_iff, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_div, sub_nonneg, div_le_iff₀ (by positivity)]
  simp only [loss, Function.comp_apply] at h
  unfold gap
  linarith only [h]

omit [DecidableEq V] in
open scoped Classical in
theorem select_tests (U : Finset V) (w : J → ℝ) (F : V → J → ℝ) (cost : J → ℝ)
    {B : ℝ} (hb : 0 < B) (hc : ∀ j, 0 ≤ cost j)
    (hn : 2 ≤ Fintype.card V) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hz : 0 < Z) (hs : 4 * log (Fintype.card V) ≤ gap * (s : ℝ))
    (hfour : ∀ x ∈ U, ∑ j, w j * (F x j) ^ 4 ≤ 10 ^ 50 * Z ^ 2)
    (hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Z / 100 ≤ ∑ j, w j * (F x j - F y j) ^ 2)
    (he : (s : ℝ) * ∑ j, w j * cost j ≤ B / 3) :
    ∃ q : Fin s → J, distinguish U F Z q ∧ ∑ i, cost (q i) ≤ B := by
  classical
  let a (z : V × V) (j : J) := gap - (F z.1 j - F z.2 j) ^ 2 / (10 ^ 60 * Z)
  let c (z : V × V) (q : Fin s → J) : ℝ :=
    if z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2 then
      trials w q * exp (∑ i, a z (q i)) else 0
  have hc' (z : V × V) (q : Fin s → J) : 0 ≤ c z q := by
    unfold c
    split
    · exact mul_nonneg (trials_nn w hw _) (exp_pos _).le
    exact le_rfl
  have hm (z : V × V) : ∑ q, c z q ≤ (1-gap) ^ s := by
    by_cases h : z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2
    · simp only [c, ite_eq_left h]
      rw [weight_power]
      exact pow_le_pow_left₀ (sum_nonneg fun j _ => mul_nonneg (hw j) (exp_pos _).le)
        (laplace w _ _ hw ht hz (hpair _ h.1 _ h.2.1 h.2.2)
          (hfour _ h.1) (hfour _ h.2.1)) _
    · simp only [c, h,↓reduceIte, sum_const_zero]
      exact pow_nonneg (sub_nonneg.mpr gap_le) _
  have hq (q : Fin s → J) :
      trials w q ≤ (if distinguish U F Z q then trials w q else 0) + ∑ z, c z q := by
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun z _ => hc' z q)
    rename_i h
    unfold distinguish at h
    push Not at h
    obtain ⟨x, hx, y, hy, hxy, h⟩ := h
    rw [zero_add]
    refine le_trans ?_ (single_le_sum (f := fun z => c z q) (fun z _ => hc' z q)
      (mem_univ (x, y)))
    unfold c
    rw [ite_eq_left (show x ∈ U ∧ y ∈ U ∧ x ≠ y from ⟨hx, hy, hxy⟩)]
    exact le_mul_of_one_le_right (trials_nn w hw q) (small_loss _ _ q hz h)
  have h := sum_le_sum (s := univ) fun q _ => hq q
  rw [trials_total w ht, sum_add_distrib,← sum_filter, sum_comm (f := fun q z => c z q)] at h
  have hu := sum_le_sum (s := univ) fun z _ => hm z
  rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,← sq] at hu
  have half : 1 / 2 ≤ ∑ q ∈ (univ : Finset (Fin s → J)).filter (distinguish U F Z), trials w q := by
    linarith only [h, hu, logarithmic_trials hn gap_le hs]
  obtain ⟨q, h₁, h₂⟩ := Four.choose_trial (trials w) (fun q => ∑ i, cost (q i)) _ hb
    (trials_nn w hw) (fun q => sum_nonneg fun _ _ => hc _) half
    ((Four.trials_cost w cost ht).trans_le he)
  exact ⟨q, (mem_filter.mp h₁).2, h₂⟩

end
end Hexagon.Observe

end

-- HexOrderDisplace.lean
section

/-! # Sharp displacement inside a pointwise stabilizer

Retain the exact incidence ratio in Lemma 14. The integer hypothesis
allows a forbidden set of size zero and avoids logarithmic rounding. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {W k : ℕ}

lemma degree_ratio (hm : ∀ x ∉ F, ∀ y ∉ F,
      ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hU : ∀ x ∈ U, x ∉ F)
    (hh : ∀ g ∈ ball A ((k + 1) * W), (∀ z ∈ F, g z = z) → ∃ x ∈ U, g x ∈ V)
    (hi : ∃ x ∉ F, (Fintype.card X - F.card) ^ k ≤
      (U.card * V.card) ^ k * degree U (configs A U F (k * W)) x) :
    ∃ y ∉ F, (Fintype.card X - F.card) ^ (k + 1) ≤
      (U.card * V.card) ^ (k + 1) * degree U (configs A U F ((k + 1) * W)) y := by
  obtain ⟨x, hx, hhx⟩ := hi
  let M := configs A U F ((k + 1) * W)
  let b := degree U (configs A U F (k * W)) x
  have hd (z : X) (hz : z ∈ Fᶜ) : b ≤ degree U M z := by
    obtain ⟨g, hg, hf, hxz⟩ := hm x hx z (mem_compl.mp hz)
    unfold M
    rw [show (k + 1) * W = W + k * W by ring]
    exact degree_step U _ hg hf hxz
  have h₁ := degree_lower U M Fᶜ hd
  rw [card_compl] at h₁
  have hv : (V \ F).Nonempty := by
    obtain ⟨a, ha, hv⟩ := hh 1 (one_mem _ _) (fun _ _ => rfl)
    exact ⟨a, mem_sdiff.mpr ⟨hv, hU a ha⟩⟩
  obtain ⟨y, hy, hmax⟩ := exists_max_image _ (degree U M) hv
  have h₂ := degree_upper U M _ (config_hits hU hh) hmax
  refine ⟨y, (mem_sdiff.mp hy).2,?_⟩
  calc
    _ = (Fintype.card X - F.card) ^ k * (Fintype.card X - F.card) := pow_succ _ _
    _ ≤ ((U.card * V.card) ^ k * b) * (Fintype.card X - F.card) :=
      Nat.mul_le_mul_right _ hhx
    _ = (U.card * V.card) ^ k * ((Fintype.card X - F.card) * b) := by ring
    _ ≤ (U.card * V.card) ^ k * (U.card * M.card) := Nat.mul_le_mul_left _ h₁
    _ ≤ (U.card * V.card) ^ k * (U.card * (V.card * degree U M y)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h₂.trans
        (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))))
    _ = _ := by rw [pow_succ]; ring

theorem displacement (hm : ∀ x ∉ F, ∀ y ∉ F,
      ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hU : ∀ x ∈ U, x ∉ F)
    (hk : (U.card * V.card) ^ k * (Fintype.card X) ^ U.card < (Fintype.card X - F.card) ^ k) :
    ∃ g ∈ ball A (k * W), (∀ z ∈ F, g z = z) ∧ ∀ x ∈ U, g x ∉ V := by
  by_cases hu : 0 < U.card
  swap
  · exact ⟨1, one_mem _ _, fun _ _ => rfl, by simp [card_eq_zero.mp (by omega : U.card = 0)]⟩
  by_contra! hf
  have hd (i : ℕ) (hi : i ≤ k) :
      ∃ x ∉ F, (Fintype.card X - F.card) ^ i ≤
        (U.card * V.card) ^ i * degree U (configs A U F (i * W)) x := by
    induction i with
    | zero =>
      simp only [pow_zero, one_mul, zero_mul]
      exact degree_start A hu hU
    | succ i ih =>
      refine degree_ratio hm hU ?_ (ih (by omega))
      exact fun g hg => hf g (ball_mono (Nat.mul_le_mul_right _ hi) hg)
  obtain ⟨x, _, hx⟩ := hd k le_rfl
  apply hk.not_ge
  refine hx.trans (Nat.mul_le_mul_left _ (le_trans (card_le_univ _) ?_))
  rw [Fintype.card_fun, Fintype.card_coe]

end HexOrder

end

-- HexOrderPosition.lean
section

/-! # A tuple step with a constant number of shorter tuple moves

Pin k-3 of the k points along with the two endpoints. One spare slot
suffices for a transitive action on the complement. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R d : ℕ} {x y x₀ y₀ : X}

theorem position (h : Routes A k W) (hk : 3 ≤ k)
    (h₀ : k ≤ Fintype.card X)
    (hs : (3 * V.card) ^ d * (Fintype.card X) ^ 3 < (Fintype.card X - k) ^ d) (hu : k ≤
      U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hf : F.card = k) (hx : x ∉ F) (hy : y ∉ F) (hxy : x ≠ y) :
    ∃ g ∈ ball A (((1 + d) * W)), g x = x₀ ∧ g y = y₀ ∧
      Disjoint (F.map g.toEmbedding) V ∧ (F.map g.toEmbedding \ U).card ≤ 3 := by
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq (by omega : k-3 ≤ F.card)
  obtain ⟨p, hpx, hpy, hp⟩ := pair_map (fun h => hx (ht h)) (fun h => hy (ht h))
    hxy (fun h => disjoint_left.mp hd h hx₀) (fun h => disjoint_left.mp hd h hy₀)
    hne (by omega)
  let P := insert x (insert y T)
  have hc : P.card < k := by
    have h₁ := card_insert_le x (insert y T)
    have h₂ := card_insert_le y T
    unfold P
    omega
  have hk' : k ≤ Fintype.card X := by omega
  obtain ⟨a, ha, hh⟩ := h.realize hk' hc.le p
  let H := P.map a.toEmbedding
  let B := (F \ T).map a.toEmbedding
  have hH : H.card < k := by simpa only [H, card_map] using hc
  have hb : B.card ≤ 3 := by
    unfold B
    rw [card_map, card_sdiff_of_subset ht]
    omega
  have hB (z : X) (hz : z ∈ B) : z ∉ H := by
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
    obtain ⟨hu, hut⟩ := mem_sdiff.mp hu
    change a.toEmbedding u ∉ P.map a.toEmbedding
    rw [mem_map']
    simp only [P, mem_insert]
    rintro (he|he|he)
    · exact hx (he ▸ hu)
    · exact hy (he ▸ hu)
    · exact hut he
  obtain ⟨b, hb', hfix, havoid⟩ :=
    displacement (V := V) (k := d) (h.pin hk' hH) hB
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right V.card hb) _)
        (Nat.pow_le_pow_right (by omega) hb)) (hs.trans_le
          (Nat.pow_le_pow_left (Nat.sub_le_sub_left hH.le _) _)))
  have he (z : X) (hz : z ∈ P) : (b * a) z = p z :=
    (hfix (a z) (mem_map.mpr ⟨z, hz, rfl⟩)).trans (hh z hz)
  have hg : b * a ∈ ball A (((1 + d) * W)) := by
    rw [Nat.add_mul, one_mul, Nat.add_comm]
    exact mul_mem hb' ha
  have htU (z : X) (hz : z ∈ T) : (b * a) z ∈ U := by
    rw [he z (by simp [P, hz])]
    exact hp z hz
  refine ⟨b * a, hg, (he x (by simp [P])).trans hpx, (he y (by simp [P])).trans hpy,?_,?_⟩
  · refine disjoint_left.mpr fun z hz => ?_
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
    by_cases hv' : v ∈ T
    · exact disjoint_left.mp hd (htU v hv')
    · exact havoid (a v) (mem_map.mpr ⟨v, mem_sdiff.mpr ⟨hv, hv'⟩, rfl⟩)
  · have hsub : F.map (b * a).toEmbedding \ U ⊆ (F \ T).map (b * a).toEmbedding := by
      intro z hz
      obtain ⟨hz, hu'⟩ := mem_sdiff.mp hz
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨v, mem_sdiff.mpr ⟨hv, fun h => hu' (htU v h)⟩, rfl⟩
    refine (card_le_card hsub).trans ?_
    simpa only [B, card_map] using hb

/-- The remaining input is a short move on the distinguished pair
fixing any set that avoids V and has at most three points outside U. -/
theorem succ_of_move (h : Routes A k W) (ha : ∀ g ∈ A, g⁻¹ ∈ A) (hk : 3 ≤ k)
    (h₀ : k ≤ Fintype.card X)
    (hs : (3 * V.card) ^ d * (Fintype.card X) ^ 3 < (Fintype.card X - k) ^ d) (hu : k ≤
      U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hmove : ∀ T : Finset X, T.card = k → Disjoint T V → (T \ U).card ≤ 3 →
      ∃ b ∈ ball A R, b x₀ = y₀ ∧ ∀ z ∈ T, b z = z) :
    Routes A (k + 1) (W + (2 * ((1 + d) * W) + R)) := by
  apply h.succ
  intro F hf x hx y hy hxy
  obtain ⟨g, hg, hx', hy', hv, hc⟩ := position h hk h₀ hs hu hd hx₀ hy₀ hne hf hx hy hxy
  obtain ⟨b, hb, hb', hfix⟩ := hmove (F.map g.toEmbedding) (by rwa [card_map]) hv hc
  refine ⟨g⁻¹ * b * g,?_,?_,?_⟩
  · rw [show 2 * ((1 + d) * W) + R =
      ((1 + d) * W) + R + ((1 + d) * W) by omega]
    exact mul_mem (mul_mem (inv_mem ha hg) hb) hg
  · intro z hz
    change g.symm (b (g z)) = z
    rw [hfix (g z) (mem_map.mpr ⟨z, hz, rfl⟩), g.symm_apply_apply]
  · change g.symm (b (g x)) = y
    rw [hx', hb',← hy', g.symm_apply_apply]

end HexOrder

end

-- HexOrderSampling.lean
section

/-! # A short family with two prescribed images

Scale the restricted law by n(n−1). All entries, including its total
mass, then have the same relative error. No normalizing denominator
enters the subsequent choice of a word.
-/
namespace HexOrder
open WordBall LowDegree Law Sixteen Equiv Finset Real
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
  {u v x y i j z t : X}

/-- The rest given by `({x, y} : Finset X)ᶜ`. -/
def rest (x y : X) := ({x, y} : Finset X)ᶜ

@[simp] lemma in_rest : z ∈ rest x y ↔ z ≠ x ∧ z ≠ y := by simp [rest]

lemma rest_card (h : x ≠ y) : (rest x y).card = Fintype.card X - 2 := by
  simp [rest, card_compl, h]
  omega

/-- The sample data used by `HexOrder`, carrying `nonneg`, `total`, `maps`, `one`, `two`. -/
structure Sample (U Y : Finset X) (ε : ℝ) (w : Perm X → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ w g
  total : |(∑ g, w g)-1| ≤ ε
  maps : ∀ g, w g ≠ 0 → ∀ i ∈ U, g i ∈ Y
  one : ∀ i ∈ U, ∀ z ∈ Y, |(Y.card : ℝ) * (∑ g : Perm X, if g i = z then w g else 0)-1| ≤ ε
  two : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ z ∈ Y, ∀ t ∈ Y, z ≠ t →
    |(Y.card : ℝ) * ((Y.card : ℝ)-1) * (∑ g : Perm X, if g i = z ∧ g j = t then w g else 0)-1| ≤ ε

theorem precise (h : Hexagon.Ready S) :
    ∃ p : Prob X, p.Supported S ((Fintype.card X) ^ 40) ∧
      ∀ k ≤ 4, Five.Close p k (1 / (Fintype.card X : ℝ)) := by
  let n := Fintype.card X
  have hn : 9 ≤ n := le_trans (by decide) h.degree
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 100000000 ≤ log n := h.large
  have hk : ((6 : ℕ) : ℝ) ≤ log n ^ 3 := by
    exact le_trans (by norm_num; linarith only [hl] : ((6 : ℕ) : ℝ) ≤ log n)
      (le_self_pow₀ (by linarith only [hl]) (by decide))
  obtain ⟨p, hp, hq⟩ := Five.amplify_five h.symm h.large hk (by omega : 6 ≤ n)
    (six_mix h.symm hn h.nine)
  refine ⟨p, fun g hg => ball_mono ?_ (hp g hg), fun k hk x y => (hq k (by omega) x y).trans ?_⟩
  · have hu : log n ≤ (n : ℝ) := (log_le_sub_one_of_pos (zero_lt_one.trans_le hn')).trans
      (sub_le_self _ zero_le_one)
    refine Nat.floor_le_of_le ?_
    rw [Nat.cast_pow, Nat.cast_pow, show (40 : ℕ) = 30 + 10 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hl]) hu 10) (by positivity)
  · rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

/--
The two given by `if j = 0 then a else b inj' := by intro i j he; fin_cases i <;> fin_cases j
<;> simp_all`.
-/
def two (a b : X) (h : a ≠ b) : Tuple X 2 where
  toFun j := if j = 0 then a else b
  inj' := by intro i j he; fin_cases i <;> fin_cases j <;> simp_all

/-- The three data in the hex order construction. -/
def three (a b c : X) (h : a ≠ b) (hc : c ∈ rest a b) : Tuple X 3 where
  toFun j := if j = 0 then a else if j = 1 then b else c
  inj' := by
    obtain ⟨h₁, h₂⟩ := in_rest.mp hc
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

/-- The four data in the hex order construction. -/
def four (a b c d : X) (h : a ≠ b) (hc : c ∈ rest a b)
    (hd : d ∈ rest a b) (hcd : c ≠ d) : Tuple X 4 where
  toFun j := if j = 0 then a else if j = 1 then b else if j = 2 then c else d
  inj' := by
    obtain ⟨h₁, h₂⟩ := in_rest.mp hc
    obtain ⟨h₃, h₄⟩ := in_rest.mp hd
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

/--
The restrict given by `if g u = x ∧ g v = y then (Fintype.card (Tuple X 2) : ℝ) * p.w g else
0`.
-/
def restrict (u v x y : X) (p : Prob X) (g : Perm X) : ℝ :=
  if g u = x ∧ g v = y then (Fintype.card (Tuple X 2) : ℝ) * p.w g else 0

lemma restrict_valid {p : Prob X} {g : Perm X} (h : restrict u v x y p g ≠ 0) :
    g u = x ∧ g v = y ∧ p.w g ≠ 0 := by
  unfold restrict at h
  split at h
  · rename_i he
    exact ⟨he.1, he.2, right_ne_zero_of_mul h⟩
  · exact (h rfl).elim

lemma restrict_total (p : Prob X) (hu : u ≠ v) (hx : x ≠ y) :
    ∑ g, restrict u v x y p g =
      (Fintype.card (Tuple X 2) : ℝ) * p.imageMass (two u v hu) (two x y hx) := by
  have eqn (g : Perm X) : onTuple 2 g (two u v hu) = two x y hx ↔ g u = x ∧ g v = y := by
    constructor
    · intro he
      exact ⟨congrArg (fun z : Tuple X 2 => z 0) he, congrArg (fun z : Tuple X 2 => z 1) he⟩
    · intro he
      refine Function.Embedding.ext fun j => ?_
      fin_cases j
      · exact he.1
      · exact he.2
  simp only [Prob.imageMass, eqn, mul_sum, mul_ite, mul_zero, restrict]

lemma restrict_one (p : Prob X) (hu : u ≠ v) (hx : x ≠ y)
    (hi : i ∈ rest u v) (hz : z ∈ rest x y) :
    (↑(rest x y).card : ℝ) * (∑ g : Perm X, if g i = z then restrict u v x y p g else 0) =
      (Fintype.card (Tuple X 3) : ℝ) * p.imageMass (three u v i hu hi) (three x y z hx hz) := by
  have eqn (g : Perm X) :
      onTuple 3 g (three u v i hu hi) = three x y z hx hz ↔ (g u = x ∧ g v = y) ∧ g i = z := by
    constructor
    · intro he
      exact ⟨⟨congrArg (fun t : Tuple X 3 => t 0) he, congrArg (fun t : Tuple X 3 => t 1) he⟩,
        congrArg (fun t : Tuple X 3 => t 2) he⟩
    · intro he
      refine Function.Embedding.ext fun j => ?_
      fin_cases j
      · exact he.1.1
      · exact he.1.2
      · exact he.2
  have hcard : (Fintype.card (Tuple X 3) : ℝ) =
      (↑(rest x y).card : ℝ) * Fintype.card (Tuple X 2) := by
    rw [rest_card hx, label_card, label_card, Nat.descFactorial_succ, Nat.cast_mul]
  rw [hcard, Prob.imageMass, mul_assoc]
  simp only [eqn, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases h₁ : g u = x ∧ g v = y <;> by_cases h₂ : g i = z <;> simp [h₁, h₂, restrict]

lemma restrict_two (p : Prob X) (hu : u ≠ v) (hx : x ≠ y)
    (hi : i ∈ rest u v) (hj : j ∈ rest u v) (hij : i ≠ j)
    (hz : z ∈ rest x y) (ht : t ∈ rest x y) (hzt : z ≠ t)
    (hn : 3 ≤ Fintype.card X) :
    (↑(rest x y).card : ℝ) * ((↑(rest x y).card : ℝ)-1) *
      (∑ g : Perm X, if g i = z ∧ g j = t then restrict u v x y p g else 0) =
      (Fintype.card (Tuple X 4) : ℝ) *
        p.imageMass (four u v i j hu hi hj hij) (four x y z t hx hz ht hzt) := by
  have eqn (g : Perm X) :
      onTuple 4 g (four u v i j hu hi hj hij) = four x y z t hx hz ht hzt ↔
        (g u = x ∧ g v = y) ∧ (g i = z ∧ g j = t) := by
    constructor
    · intro he
      exact ⟨⟨congrArg (fun r : Tuple X 4 => r 0) he, congrArg (fun r : Tuple X 4 => r 1) he⟩,
        congrArg (fun r : Tuple X 4 => r 2) he, congrArg (fun r : Tuple X 4 => r 3) he⟩
    · intro he
      refine Function.Embedding.ext fun l => ?_
      fin_cases l
      · exact he.1.1
      · exact he.1.2
      · exact he.2.1
      · exact he.2.2
  have hcard : (Fintype.card (Tuple X 4) : ℝ) =
      (↑(rest x y).card : ℝ) * ((↑(rest x y).card : ℝ)-1) * Fintype.card (Tuple X 2) := by
    rw [rest_card hx, label_card, label_card, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcard, Prob.imageMass, mul_assoc (_ * (_-1))]
  simp only [eqn, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases h₁ : g u = x ∧ g v = y <;> by_cases h₂ : g i = z ∧ g j = t <;>
    simp [h₁, h₂, restrict]

theorem sample (s : Hexagon.Ready S) (hu : u ≠ v) (hx : x ≠ y) :
    ∃ w : Perm X → ℝ, Sample (rest u v) (rest x y) (1 / (Fintype.card X : ℝ)) w ∧
      ∀ g, w g ≠ 0 → g ∈ ball S ((Fintype.card X) ^ 40) ∧ g u = x ∧ g v = y := by
  obtain ⟨p, hp, h⟩ := precise s
  have hn : 3 ≤ Fintype.card X := le_trans (by decide) s.degree
  refine ⟨restrict u v x y p, ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro g
    unfold restrict
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (p.nonneg g)
    · exact le_rfl
  · rw [restrict_total p hu hx]
    exact h _ (by decide) _ _
  · intro g hg i hi
    obtain ⟨rfl, rfl, _⟩ := restrict_valid hg
    simp only [in_rest] at hi ⊢
    exact ⟨g.injective.ne hi.1, g.injective.ne hi.2⟩
  · intro i hi z hz
    rw [restrict_one p hu hx hi hz]
    exact h _ (by decide) _ _
  · intro i hi j hj hij z hz t ht hzt
    rw [restrict_two p hu hx hi hj hij hz ht hzt hn]
    exact h _ (by decide) _ _
  · intro g hg
    obtain ⟨h₁, h₂, h₃⟩ := restrict_valid hg
    exact ⟨hp g h₃, h₁, h₂⟩

end
end HexOrder

end

-- HexOrderSieve.lean
section
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open Chebyshev

/-! # Counting a divisor-closed set from its reciprocal mass

For each m write log m as the sum of von Mangoldt weights on its divisors.
Sum first over the complementary divisor and apply Chebyshev's bound. -/
namespace HexOrder.Sieve
noncomputable section

/-- The sum over `m ∈ A` of `(m : ℝ)⁻¹`. -/
def H (A : Finset ℕ) : ℝ := ∑ m ∈ A, (m : ℝ)⁻¹

/-- The uniform condition `∀ m ∈ A, ∀ d, d ∣ m → d ∈ A`. -/
def Down (A : Finset ℕ) : Prop :=
  ∀ m ∈ A, ∀ d, d ∣ m → d ∈ A

variable {A : Finset ℕ} {X : ℕ}

lemma harmonic_real (n : ℕ) : H (Icc 1 n) = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp [H]

theorem log_sum (ha : A ⊆ Icc 1 X) (hd : Down A) :
    (∑ m ∈ A, log m) ≤ (log 4 + 4) * X * H A := by
  let P := A.sigma fun m => m.divisors
  let Q := A.sigma fun a => Icc 0 ⌊(X : ℝ) / a⌋₊
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
  have hmul (v : Σ _ : ℕ, ℕ) (hv : v ∈ P) : (f v).1 * (f v).2 = v.1 :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2)
  have hi : Set.InjOn f ↑P := by
    intro u hu v hv he
    have he₁ : u.1 = v.1 := by rw [← hmul u hu,← hmul v hv, he]
    have he₂ : u.2 = v.2 := congrArg Sigma.snd he
    exact Sigma.ext he₁ (heq_of_eq he₂)
  have hs : P.image f ⊆ Q := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    have h₁ := (mem_sigma.mp hv).1
    have h₂ : (f v).1 ∈ A := hd _ h₁ _
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2))
    have h₃ : (0 : ℝ) < (f v).1 := Nat.cast_pos.mpr (mem_Icc.mp (ha h₂)).1
    refine mem_sigma.mpr ⟨h₂, mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ?_⟩⟩
    rw [le_div_iff₀ h₃, mul_comm]
    exact_mod_cast (hmul v hv).le.trans (mem_Icc.mp (ha h₁)).2
  calc
    _ = ∑ p ∈ P, Λ p.2 := by
      unfold P
      rw [sum_sigma]
      simp only [vonMangoldt_sum]
    _ ≤ ∑ p ∈ Q, Λ p.2 :=
      sum_le_sum_of_injOn f hi hs (fun _ _ => le_rfl) (fun _ _ _ => vonMangoldt_nonneg)
    _ = ∑ a ∈ A, ψ ((X : ℝ) / a) := by
      unfold Q
      rw [sum_sigma]
      simp only [psi_eq_sum_Icc]
    _ ≤ ∑ a ∈ A, (log 4 + 4) * X * (a : ℝ)⁻¹ := by
      refine sum_le_sum fun a _ => ?_
      rw [mul_assoc,← div_eq_mul_inv]
      exact psi_le_const_mul_self (by positivity)
    _ = _ := (mul_sum _ _ _).symm

theorem count (ha : A ⊆ Icc 1 X) (hd : Down A) (hx : 0 < X) :
    (A.card : ℝ) * log X ≤ (log 4 + 5) * X * H A := by
  have hb (a : ℕ) (hh : a ∈ A) : log X ≤ log a + (X : ℝ) * (a : ℝ)⁻¹ := by
    have hp : (0 : ℝ) < a := Nat.cast_pos.mpr (mem_Icc.mp (ha hh)).1
    have hh' := Real.log_le_sub_one_of_pos (by positivity : 0 < (X : ℝ) / a)
    rw [log_div (by positivity) hp.ne', div_eq_mul_inv] at hh'
    linarith only [hh']
  calc
    _ = ∑ _a ∈ A, log X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ A, (log a + (X : ℝ) * (a : ℝ)⁻¹) := sum_le_sum hb
    _ = (∑ a ∈ A, log a) + X * H A := by rw [sum_add_distrib, H, mul_sum]
    _ ≤ (log 4 + 4) * X * H A + X * H A := add_le_add_left (log_sum ha hd) _
    _ = _ := by ring

end
end HexOrder.Sieve

end

-- HexOrderSievePrime.lean
section

/-! # Weighting prime divisors by the logarithm of a factorial -/
namespace HexOrder.Sieve
open Nat hiding log
open Finset Real

lemma log_factors {a : ℕ} (ha : 0 < a) :
    log a = ∑ p ∈ a.primeFactors, (a.factorization p : ℝ) * log p := by
  have he := congrArg (fun z : ℕ => (z : ℝ)) (Nat.prod_primeFactors_pow_factorization ha.ne')
  simp only [Nat.cast_prod, Nat.cast_pow] at he
  calc
    _ = log (∏ p ∈ a.primeFactors, (p : ℝ) ^ a.factorization p) := congrArg Real.log he
    _ = _ := by
      rw [log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)

lemma log_extended {a z : ℕ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ z) :
    log a = ∑ p ∈ z.primesLE, (a.factorization p : ℝ) * log p := by
  rw [log_factors ha]
  refine sum_subset ?_ ?_
  · intro p hp
    obtain ⟨hp, hpa, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_primesLE.mpr ⟨h p hp hpa, hp⟩
  · intro p hp ht
    have hpa : ¬p ∣ a :=
      fun h' => ht (mem_primeFactors.mpr ⟨(mem_primesLE.mp hp).2, h', ha.ne'⟩)
    rw [factorization_eq_zero_of_not_dvd hpa, Nat.cast_zero, zero_mul]

theorem factorial_weight {z p : ℕ} (hp : p.Prime) (h : p ≤ z) :
    (z : ℝ) ≤ 4 * ((p : ℝ)-1) * (z !).factorization p := by
  have hp' := hp.two_le
  have hp₁ := hp.pos
  let q := z / p
  have ht : p * q ≤ z := Nat.mul_div_le _ _
  have hq : 1 ≤ q := Nat.div_pos h hp₁
  have hc : (p * q)!.factorization p ≤ (z !).factorization p :=
    (factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
      (factorial_dvd_factorial ht) p
  rw [factorization_factorial_mul hp] at hc
  have hx : z ≤ 4 * (p-1) * (z !).factorization p := by
    have hres : z < p * q + p := by
      have he : p * q + z%p = z := Nat.div_add_mod z p
      have := Nat.mod_lt z hp₁
      omega
    have hpp : p ≤ p * q := le_mul_of_one_le_right (Nat.zero_le _) hq
    calc
      _ ≤ (2 * p) * q := by rw [Nat.mul_assoc]; omega
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hp.one_lt.le]
  exact_mod_cast hx

theorem factorial_logs (z : ℕ) :
    (∑ p ∈ z.primesLE, ((z !).factorization p : ℝ) * log p) ≤ (z : ℝ) * log z := by
  have he : ∑ p ∈ z.primesLE, ((z !).factorization p : ℝ) * log p =
      ∑ p ∈ (z !).primeFactors, ((z !).factorization p : ℝ) * log p := by
    refine sum_subset ?_ ?_
    · intro p hp
      obtain ⟨h, hp⟩ := mem_primesLE.mp hp
      exact mem_primeFactors.mpr ⟨hp, dvd_factorial hp.pos h, factorial_ne_zero _⟩
    · intro p hp hz
      have ht : z < p := lt_of_not_ge fun h =>
        hz (mem_primesLE.mpr ⟨h, (mem_primeFactors.mp hp).1⟩)
      rw [factorization_factorial_eq_zero_of_lt ht, Nat.cast_zero, zero_mul]
  rw [he,← log_factors (factorial_pos _),← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.factorial_le_pow z

end HexOrder.Sieve

end

-- HexOrderSieveSmooth.lean
section

/-! # Reciprocal mass of the smooth part without Euler products

The size-biased mean of log m under weights 1/m is at most 4 log z.
Indeed, deleting a prime p maps the multiples of p injectively back
into the set, which bounds the mean p-adic valuation by 1/(p-1). -/
namespace HexOrder.Sieve
open Finset Real
noncomputable section

variable {U : Finset ℕ} {z p : ℕ}

/-- The sum over `m ∈ U` of `(m.factorization p : ℝ) * (m : ℝ)⁻¹`. -/
def cost (U : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ m ∈ U, (m.factorization p : ℝ) * (m : ℝ)⁻¹

theorem H_nonneg (U : Finset ℕ) : 0 ≤ H U := sum_nonneg fun _ _ => by positivity

theorem cost_nonneg (U : Finset ℕ) (p : ℕ) : 0 ≤ cost U p :=
  sum_nonneg fun _ _ => by positivity

theorem cost_le (hp : p.Prime) (hu : ∀ m ∈ U, 0 < m) (hd : Down U) :
    ((p : ℝ)-1) * cost U p ≤ H U := by
  let T := U.filter (p ∣ ·)
  have hi : Set.InjOn (fun v => v / p) ↑T := by
    intro a ha b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  have ht : T.image (·/p) ⊆ U := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨h, h'⟩ := mem_filter.mp hm
    exact hd m h _ (Nat.div_dvd_of_dvd h')
  have hterm (m : ℕ) (hm : m ∈ T) :
      (p : ℝ) * ((m.factorization p : ℝ) * (m : ℝ)⁻¹) ≤
        (↑(m / p : ℕ) : ℝ)⁻¹ + ((m / p).factorization p : ℝ) * (↑(m / p : ℕ) : ℝ)⁻¹ := by
    obtain ⟨h, h'⟩ := mem_filter.mp hm
    have hm := hu m h
    have h₁ : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm h') hp.pos
    have hm' : p * (m / p) = m := Nat.mul_div_cancel' h'
    have hc : m.factorization p = 1 + (m / p).factorization p := by
      calc
        _ = (p * (m / p)).factorization p := congrArg (fun x : ℕ => x.factorization p) hm'.symm
        _ = _ := by
          rw [Nat.factorization_mul hp.ne_zero h₁.ne', FunLike.coe_add, Pi.add_apply,
            hp.factorization_self]
    have h₂ : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have he : (m : ℝ) = (p : ℝ) * (↑(m / p : ℕ) : ℝ) := by exact_mod_cast hm'.symm
    rw [hc, Nat.cast_add, Nat.cast_one, he, mul_inv]
    field_simp
    exact le_of_eq (by ring)
  have h : (p : ℝ) * cost U p ≤ H U + cost U p := by
    calc
      _ = ∑ m ∈ T, (p : ℝ) * ((m.factorization p : ℝ) * (m : ℝ)⁻¹) := by
        rw [cost, mul_sum]
        symm
        refine sum_subset (filter_subset _ _) fun m hm ht => ?_
        have hn : ¬ p ∣ m := fun h => ht (mem_filter.mpr ⟨hm, h⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hn]
      _ ≤ ∑ k ∈ U, ((k : ℝ)⁻¹ + (k.factorization p : ℝ) * (k : ℝ)⁻¹) :=
        sum_le_sum_of_injOn (·/p) hi ht hterm (fun _ _ _ => by positivity)
      _ = _ := sum_add_distrib
  linarith only [h]

theorem smooth_log (hz : 2 ≤ z) (hu : ∀ m ∈ U, 0 < m)
    (hd : Down U) (hs : ∀ m ∈ U, ∀ p : ℕ, p.Prime → p ∣ m → p ≤ z) :
    (∑ m ∈ U, log m * (m : ℝ)⁻¹) ≤ 4 * H U * log z := by
  have wz (p : ℕ) (hp : p ∈ z.primesLE) :
      (z : ℝ) * cost U p ≤ 4 * H U * (z.factorial.factorization p : ℝ) := by
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hp
    calc
      _ ≤ 4 * ((p : ℝ)-1) * (z.factorial.factorization p : ℝ) * cost U p :=
        mul_le_mul_of_nonneg_right (factorial_weight hp hle) (cost_nonneg _ _)
      _ = 4 * (((p : ℝ)-1) * cost U p) * (z.factorial.factorization p : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_le hp hu hd)
        (by norm_num)) (by positivity)
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr (by omega)
  have he : (∑ m ∈ U, log m * (m : ℝ)⁻¹) = ∑ p ∈ z.primesLE, cost U p * log p := by
    calc
      _ = ∑ m ∈ U, ∑ p ∈ z.primesLE, (m.factorization p : ℝ) * (m : ℝ)⁻¹ * log p := by
        refine sum_congr rfl fun m hm => ?_
        rw [log_extended (hu m hm) (hs m hm), sum_mul]
        exact sum_congr rfl fun p _ => by ring
      _ = _ := by rw [sum_comm]; simp only [cost, sum_mul]
  rw [he]
  apply le_of_mul_le_mul_left _ hz'
  calc
    _ = ∑ p ∈ z.primesLE, (z : ℝ) * cost U p * log p := by rw [mul_sum]; simp only [mul_assoc]
    _ ≤ ∑ p ∈ z.primesLE, 4 * H U * (z.factorial.factorization p : ℝ) * log p := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (wz p hp) (log_nonneg ?_)
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
    _ = 4 * H U * (∑ p ∈ z.primesLE, (z.factorial.factorization p : ℝ) * log p) := by
      rw [mul_sum]
      simp only [mul_assoc]
    _ ≤ 4 * H U * (z * log z) :=
      mul_le_mul_of_nonneg_left (factorial_logs z) (mul_nonneg (by norm_num) (H_nonneg _))
    _ = _ := by ring

end
end HexOrder.Sieve

end

end BabaiDiameter

namespace BabaiDiameter

-- HexOrderSieveSplit.lean
section

/-! # Transferring a harmonic estimate by splitting off forbidden primes

Writing m = uv with u free of the forbidden primes and v supported on them,
the map (a,m) ↦ (av,u) is injective for every permitted a. -/
namespace HexOrder.Sieve
open Finset Real
noncomputable section

open scoped Classical in
/-- The uniform condition `∀ p : ℕ, p.Prime → z ≤ p → p ≤ y → ¬p ∣ m`. -/
def Good (z y m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → z ≤ p → p ≤ y → ¬p ∣ m

open scoped Classical in
/-- The filtered set `(Icc 1 X).filter (Good z y)` used by `Sieve`. -/
def A (X z y : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (Good z y)

variable {X z y m : ℕ}

open scoped Classical in
theorem subset : A X z y ⊆ Icc 1 X := filter_subset _ _

open scoped Classical in
theorem down : Down (A X z y) := by
  intro a ha d hd
  obtain ⟨ha, hg⟩ := mem_filter.mp ha
  obtain ⟨hl, hu⟩ := mem_Icc.mp ha
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hl,
    (Nat.le_of_dvd hl hd).trans hu⟩, fun p hp hz hy h => hg p hp hz hy (h.trans hd)⟩

open scoped Classical in
theorem split_good (z : ℕ) (hm : m ∈ Icc 1 y) :
    ∃ u v : ℕ, u ∈ A y z y ∧ u * v = m ∧ ∀ a, Good z y a → Nat.Coprime a v := by
  obtain ⟨hm, hmy⟩ := mem_Icc.mp hm
  let S := m.divisors.filter (Good z y)
  have hs : 1 ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩,
    fun _ hp _ _ => hp.not_dvd_one⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image S id ⟨1, hs⟩
  obtain ⟨hd, hg⟩ := mem_filter.mp hu
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hup : 0 < u := Nat.pos_of_dvd_of_pos hdiv hm
  refine ⟨u, m / u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hup, (Nat.le_of_dvd hm hdiv).trans hmy⟩, hg⟩,
    Nat.mul_div_cancel' hdiv, fun a ha => Nat.coprime_of_dvd ?_⟩
  intro p hp hpa hpv
  have h₁ : u * p ∣ m := (Nat.mul_dvd_mul_left u hpv).trans
    (Nat.mul_div_cancel' hdiv).dvd
  have h₂ : Good z y (u * p) := by
    intro q hq hqz hqy hqu
    rcases hq.dvd_mul.mp hqu with h|h
    · exact hg q hq hqz hqy h
    · exact ha q hq hqz hqy (h.trans hpa)
  have h₃ : u * p ≤ u := hmax (u * p)
    (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₁, by omega⟩, h₂⟩)
  exact (lt_mul_of_one_lt_right hup hp.one_lt).not_ge h₃

open scoped Classical in
lemma H_mul (U V : Finset ℕ) :
    H U * H V = ∑ i ∈ U ×ˢ V, ((i.1 : ℝ) * (i.2 : ℝ))⁻¹ := by
  rw [sum_product]
  simp only [H, Finset.sum_mul, Finset.mul_sum, mul_inv]
  rw [sum_comm]

open scoped Classical in
theorem transfer (X z y : ℕ) :
    H (A X z y) * H (Icc 1 y) ≤ H (Icc 1 (X * y)) * H (A y z y) := by
  choose! u v hu hv hc using (fun m (hm : m ∈ Icc 1 y) => split_good z hm)
  let f : ℕ × ℕ → ℕ × ℕ := fun r => (r.1 * v r.2, u r.2)
  have hi : Set.InjOn f ↑(A X z y ×ˢ Icc 1 y) := by
    rintro ⟨a, m⟩ ha ⟨b, n⟩ hb he
    obtain ⟨ha, hm⟩ := mem_product.mp ha
    obtain ⟨hb, hn⟩ := mem_product.mp hb
    change (a * v m, u m) = (b * v n, u n) at he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have hab : a ∣ b := (hc _ hn a (mem_filter.mp ha).2).dvd_of_dvd_mul_right
      ((dvd_mul_right a (v m)).trans he₁.dvd)
    have hba : b ∣ a := (hc _ hm b (mem_filter.mp hb).2).dvd_of_dvd_mul_right
      ((dvd_mul_right b (v n)).trans he₁.symm.dvd)
    obtain rfl := Nat.dvd_antisymm hab hba
    have he' := Nat.eq_of_mul_eq_mul_left (mem_Icc.mp (subset ha)).1 he₁
    have he : m = n := by rw [← hv m hm,← hv n hn, he₂, he']
    rw [he]
  rw [H_mul, H_mul]
  refine sum_le_sum_of_injOn f hi ?_ ?_ (fun _ _ _ => by positivity)
  · intro r hr
    obtain ⟨⟨a, m⟩, h, rfl⟩ := mem_image.mp hr
    obtain ⟨ha, hm⟩ := mem_product.mp h
    obtain ⟨hap, hax⟩ := mem_Icc.mp (subset ha)
    have hvm : v m ∣ m := (dvd_mul_left _ _).trans (hv _ hm).dvd
    have hmp := (mem_Icc.mp hm).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hap (Nat.pos_of_dvd_of_pos hvm hmp),
      Nat.mul_le_mul hax ((Nat.le_of_dvd hmp hvm).trans (mem_Icc.mp hm).2)⟩, hu _ hm⟩
  · rintro ⟨a, m⟩ h
    have hm : m ∈ Icc 1 y := (mem_product.mp h).2
    have he : a * m = a * v m * u m := by
      calc
        _ = a * (u m * v m) := congrArg (a*·) (hv _ hm).symm
        _ = _ := by ring
    simp only [f,← Nat.cast_mul, he, le_refl]

end
end HexOrder.Sieve

end

-- HexOrderTests.lean
section

/-! # Testing the short family on two coordinates -/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The sum over `g` of `w g * f g`. -/
def avg (w : Perm X → ℝ) (f : Perm X → ℝ) := ∑ g, w g * f g

theorem avg_sum {I : Type*} (w : Perm X → ℝ) (s : Finset I) (f : I → Perm X → ℝ) :
    avg w (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, avg w (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_mul (w : Perm X → ℝ) (c : ℝ) (f : Perm X → ℝ) :
    avg w (fun g => c * f g) = c * avg w f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_add (w : Perm X → ℝ) (f h : Perm X → ℝ) :
    avg w (fun g => f g + h g) = avg w f + avg w h := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (w : Perm X → ℝ) (f h : Perm X → ℝ) :
    avg w (fun g => f g - h g) = avg w f - avg w h := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_const (w : Perm X → ℝ) (c : ℝ) :
    avg w (fun _ => c) = (∑ g, w g) * c := by rw [avg, sum_mul]

variable {U Y : Finset X} {ε : ℝ} {w : Perm X → ℝ} {i j : X}

namespace Sample
variable (s : Sample U Y ε w)
include s

theorem single (hi : i ∈ U) (f : X → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (1-ε) * (∑ z ∈ Y, f z) ≤ (Y.card : ℝ) * avg w (fun g => f (g i)) ∧
    (Y.card : ℝ) * avg w (fun g => f (g i)) ≤ (1 + ε) * (∑ z ∈ Y, f z) := by
  have he : avg w (fun g => f (g i)) =
      ∑ z ∈ Y, (∑ g : Perm X, if g i = z then w g else 0) * f z := by
    simp only [avg, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := Y)]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : w g = 0
    · simp [h]
    · simp [sum_ite_eq, s.maps g h _ hi]
  rw [he, mul_sum, mul_sum, mul_sum]
  simp only [← mul_assoc]
  constructor
  · exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (s.one i hi z hz)).1]) (hf z)
  · exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (s.one i hi z hz)).2]) (hf z)

theorem pair (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j)
    (f : X → X → ℝ) (hf : ∀ z t, 0 ≤ f z t) (hd : ∀ z, f z z = 0) :
    (1-ε) * (∑ z ∈ Y, ∑ t ∈ Y, f z t) ≤
      (Y.card : ℝ) * ((Y.card : ℝ)-1) * avg w (fun g => f (g i) (g j)) ∧
    (Y.card : ℝ) * ((Y.card : ℝ)-1) * avg w (fun g => f (g i) (g j)) ≤
      (1 + ε) * (∑ z ∈ Y, ∑ t ∈ Y, f z t) := by
  have he : avg w (fun g => f (g i) (g j)) =
      ∑ z ∈ Y, ∑ t ∈ Y, (∑ g : Perm X, if g i = z ∧ g j = t then w g else 0) * f z t := by
    simp only [avg, sum_mul, ite_mul, zero_mul, ite_and]
    have sw (F : X → X → Perm X → ℝ) :
        (∑ z ∈ Y, ∑ t ∈ Y, ∑ g, F z t g) = ∑ g, ∑ z ∈ Y, ∑ t ∈ Y, F z t g := by
      exact (sum_congr rfl fun z _ => sum_comm (f := F z)).trans sum_comm
    rw [sw]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : w g = 0
    · simp [h]
    rw [sum_eq_single_of_mem (g i) (s.maps g h _ hi)]
    · simp [sum_ite_eq, s.maps g h _ hj]
    · intro z _ hne
      simp [Ne.symm hne]
  rw [he]
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun z hz => sum_le_sum fun t ht => ?_
    by_cases h : z = t
    · subst t; simp [hd]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (s.two i hi j hj hij z hz t ht
      h)).1]) (hf _ _)
  · refine sum_le_sum fun z hz => sum_le_sum fun t ht => ?_
    by_cases h : z = t
    · subst t; simp [hd]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (s.two i hi j hj hij z hz t ht
      h)).2]) (hf _ _)

end Sample
end
end HexOrder

end

-- HexPolar.lean
section

/-! # An inverse-compatible choice of polar factors

Suppose two maps are transposes of each other. For any two singular
vectors, compare the corresponding two matrix coefficients and add.
The factor to be cancelled is the sum of the singular values, so
neither simplicity of the spectrum nor a choice of ordering is needed.
-/
namespace Hexagon.Polar
open RotationWord Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

/-- The existence condition on aligned used in the polar argument. -/
def Aligned (T : E →ₗ[ℝ] E) (R : Rot E) : Prop :=
  ∃ (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (s : Fin (finrank ℝ E) → ℝ), ∀ i, 0 < s i ∧
      T (e i) = s i • R (e i) ∧ ∀ y, ⟪R (e i), T y⟫ = s i * ⟪e i, y⟫

omit [FiniteDimensional ℝ E] in
lemma coordinates {I : Type*} [Fintype I] (f : OrthonormalBasis I ℝ E)
    {x y : E} (h : ∀ i, ⟪f i, x⟫ = ⟪f i, y⟫) : x = y :=
  calc
    _ = ∑ i, ⟪f i, x⟫ • f i := (f.sum_repr' x).symm
    _ = ∑ i, ⟪f i, y⟫ • f i := by simp only [h]
    _ = _ := f.sum_repr' y

theorem exists_factor (T : E →ₗ[ℝ] E) (he : 0 ≤ ε) (he' : ε < 1)
    (hl : ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖) (hu : ∀ x, ‖T x‖ ≤ ‖x‖) :
    ∃ R : Rot E, Aligned T R ∧ ∀ x, ‖R x - T x‖ ≤ ε * ‖x‖ := by
  obtain ⟨e, f, s, hs, h⟩ := _root_.BabaiDiameter.Polar.singular T he' hl hu
  let R := e.equiv f (Equiv.refl _)
  have hv (j) : R (e j) = f j := e.equiv_apply_basis f (Equiv.refl _) j
  refine ⟨R, ⟨e, s, fun i => ⟨lt_of_lt_of_le (sub_pos.mpr he') (hs i).1,?_,?_⟩⟩,?_⟩
  · refine coordinates f fun j => ?_
    rw [h, real_inner_smul_right, hv]
    by_cases hij : j = i
    · subst j
      simp only [real_inner_self_eq_norm_sq, e.norm_eq_one, f.norm_eq_one]
    · rw [e.inner_eq_zero hij, f.inner_eq_zero hij, mul_zero, mul_zero]
  · intro y
    rw [hv, h]
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
    rw [← f.sum_sq_inner_right, mul_pow,← e.sum_sq_inner_right, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hc : 1-s j ≤ ε := by linarith only [(hs j).1]
    rw [inner_sub_right, h,← hv, R.inner_map_map,
      show ⟪e j, x⟫ - s j * ⟪e j, x⟫ = (1-s j) * ⟪e j, x⟫ by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hs j).2) hc _) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem transpose {T U : E →ₗ[ℝ] E} {R S : Rot E}
    (h : ∀ x y, ⟪T x, y⟫ = ⟪x, U y⟫) (hR : Aligned T R) (hS : Aligned U S) :
    S = R⁻¹ := by
  obtain ⟨e, s, he⟩ := hR
  obtain ⟨f, t, hf⟩ := hS
  have ht (i j) : ⟪e i, S (f j)⟫ = ⟪R (e i), f j⟫ := by
    have ha := h (e i) (f j)
    rw [(he i).2.1, (hf j).2.1, real_inner_smul_left, real_inner_smul_right] at ha
    have hb := h (S (f j)) (R (e i))
    rw [real_inner_comm, (he i).2.2, (hf j).2.2,
      show ⟪f j, R (e i)⟫ = ⟪R (e i), f j⟫ from real_inner_comm _ _] at hb
    apply mul_left_cancel₀ (add_pos (he i).1 (hf j).1).ne'
    linarith only [ha, hb]
  have hj (j) : S (f j) = R⁻¹ (f j) := by
    refine coordinates e fun i => ?_
    rw [ht,← R.inner_map_map (e i) (R⁻¹ (f j)),← rot_mul, mul_inv_cancel, rot_one]
  ext x
  conv_lhs => rw [← f.sum_repr' x]
  conv_rhs => rw [← f.sum_repr' x]
  simp only [map_sum, map_smul, hj]

end
end Hexagon.Polar

end

-- HexRotationProjection.lean
section

/-! # Rounding a contraction to a projection in Lemma 16

A single bound on A* A − A suffices. Diagonalize A* A and retain
the right singular vectors with singular value at least 1/2. This
works for products as well as individual averages of rotations. -/
namespace HexRotation
open Finset Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ}

theorem round_projection (A : E →ₗ[ℝ] E) (he : 0 ≤ ε)
    (hc : ∀ x, ‖A x‖ ≤ ‖x‖)
    (ha : ∀ x, ‖A.adjoint (A x) - A x‖ ≤ ε * ‖x‖) :
    ∃ P : Submodule ℝ E, ∀ x, ‖A x - P.starProjection x‖ ≤ 5 * ε*‖x‖ := by
  let H := A.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖A (e j)‖
  have eig (j) : A.adjoint (A (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪e j, A.adjoint (A x)⟫ = θ j * ⟪e j, x⟫ := by
    rw [A.adjoint_inner_right,← A.adjoint_inner_left, eig, real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have h := gram j (e j)
    rw [A.adjoint_inner_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      e.norm_eq_one, one_pow, mul_one] at h
    exact h.symm
  have hs (j) : 0 ≤ s j ∧ s j ≤ 1 ∧ s j - s j ^ 2 ≤ ε := by
    refine ⟨norm_nonneg _, (hc _).trans_eq (e.norm_eq_one j),?_⟩
    have hh := ha (e j)
    rw [norm_sub_rev] at hh
    have h := (norm_sub_norm_le _ _).trans hh
    rw [eig, sqval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      e.norm_eq_one, mul_one, mul_one] at h
    exact h
  let S := univ.filter fun j => 1 / 2 ≤ s j
  let P := Gap.slice e S
  have hbound (x : E) : ‖A.adjoint (A x) - P.starProjection x‖ ≤ 4 * ε*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← e.sum_sq_inner_right, mul_pow,← e.sum_sq_inner_right, mul_sum]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨h₀, h₁, h₂⟩ := hs j
    rw [inner_sub_right, gram, sqval,← Submodule.inner_starProjection_left_eq_right]
    by_cases h : 1 / 2 ≤ s j
    · have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
      have hx : 1 - s j ^ 2 ≤ 4 * ε := by
        linarith only [h₂, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁),
          sq_nonneg (1-s j)]
      have ht : 0 ≤ 1 - s j ^ 2 := sub_nonneg.mpr (by
        simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2)
      rw [show P.starProjection (e j) = e j from Gap.slice_fixed e S hj,
        show s j ^ 2 * ⟪e j, x⟫ - ⟪e j, x⟫ = -((1-s j ^ 2)*⟪e j, x⟫) by ring,
        neg_sq, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hx _) (sq_nonneg _)
    · have hj : j ∉ S := fun hj => h (mem_filter.mp hj).2
      have hx : s j ^ 2 ≤ 4 * ε := by
        linarith only [h₂, mul_le_mul_of_nonneg_right (not_le.mp h).le h₀, he]
      rw [show P.starProjection (e j) = 0 from Gap.slice_zero e S hj, inner_zero_left,
        sub_zero, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hx _) (sq_nonneg _)
  refine ⟨P, fun x => ?_⟩
  have ha' := ha x
  rw [norm_sub_rev] at ha'
  exact (norm_sub_le_norm_sub_add_norm_sub (A x) (A.adjoint (A x)) (P.starProjection x)).trans
    (by linarith only [ha', hbound x])

end HexRotation

end

-- HexRotationSpan.lean
section

/-! # A subspace of operators containing all powers of one rotation

Cayley–Hamilton lets us replace every power by a polynomial of degree
strictly less than the dimension. We keep the ambient operator norm by
taking the range of the evaluation map in continuous endomorphisms. -/
namespace HexRotation
open Polynomial Module RotationWord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- This dimension bound works for every linear endomorphism. -/
theorem powers_subspace (A : E →ₗ[ℝ] E) :
    ∃ L : Submodule ℝ (E →L[ℝ] E), finrank ℝ L ≤ finrank ℝ E ∧
      ∀ k : ℕ, LinearMap.toContinuousLinearMap (A ^ k) ∈ L := by
  let d := finrank ℝ E
  let pol := degreeLTEquiv ℝ d
  let ev : (Fin d → ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((aeval A).toLinearMap.comp ((degreeLT ℝ d).subtype.comp pol.symm.toLinearMap))
  refine ⟨LinearMap.range ev, ev.finrank_range_le.trans_eq ?_,?_⟩
  · rw [Module.finrank_pi, Fintype.card_fin]
  · intro k
    have hm : (X ^ k %ₘ A.charpoly) ∈ degreeLT ℝ d := by
      rw [mem_degreeLT]
      have h := degree_modByMonic_lt (X ^ k) A.charpoly_monic
      rwa [degree_eq_natDegree A.charpoly_monic.ne_zero, A.charpoly_natDegree] at h
    let p : degreeLT ℝ d := ⟨X ^ k %ₘ A.charpoly, hm⟩
    refine ⟨pol p,?_⟩
    change LinearMap.toContinuousLinearMap (aeval A (pol.symm (pol p)).val) =
      LinearMap.toContinuousLinearMap (A ^ k)
    rw [pol.symm_apply_apply, A.pow_eq_aeval_mod_charpoly]

omit [FiniteDimensional ℝ E] in
lemma apply_power (U : Rot E) (k : ℕ) (x : E) :
    (U.toLinearEquiv.toLinearMap ^ k) x = (U ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, rot_mul, ih]
    rfl

theorem rotation_subspace (U : Rot E) :
    ∃ L : Submodule ℝ (E →L[ℝ] E), finrank ℝ L ≤ finrank ℝ E ∧
      ∀ k : ℕ, op (U ^ k) ∈ L := by
  obtain ⟨L, hd, h⟩ := powers_subspace U.toLinearEquiv.toLinearMap
  refine ⟨L, hd,?_⟩
  intro k
  have he : LinearMap.toContinuousLinearMap (U.toLinearEquiv.toLinearMap ^ k) = op (U ^ k) :=
    ContinuousLinearMap.ext (apply_power U k)
  rw [← he]
  exact h k

end HexRotation

end

end BabaiDiameter

namespace BabaiDiameter

-- HexLastBall.lean
section

/-! # Proposition 5, from one step of growth to a small-support word

The initial law can be kept at all radii `R ≥ W`. Its use, and the counting
argument giving growth, are isolated in the hypothesis `Gain`.
-/
namespace Hexagon.Last
open Real WordBall Equiv

variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {W : ℕ} {δ c : ℝ}

/-- The exact alternative in Proposition 5 in terms of the cardinality of a ball. -/
def Gain (S : Finset (Perm V)) (W : ℕ) (δ c : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n : ℝ) ^ δ ≤ exponent S R →
    Small S (12 * R) ∨
      ((ball S R).card : ℝ) ^ (1 + c * (log (exponent S R) / log n)) ≤ (ball S (19 * R)).card

/-- The same input after taking base-`n` logarithms. -/
def GainExp (S : Finset (Perm V)) (W : ℕ) (δ c : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n : ℝ) ^ δ ≤ exponent S R →
    Small S (12 * R) ∨
      exponent S R * (1 + c * (log (exponent S R) / log n)) ≤ exponent S (19 * R)

/-- Explicit number of steps to small support, for the actual sequence of
word balls. Neither transitivity nor the existence of a mixing law is used
again once the one-step alternative is available. -/
theorem find_small (hn : 9 ≤ Fintype.card V) (hc : 0 < c) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hT : (Fintype.card V : ℝ) ^ δ ≤ exponent S W)
    (hg : GainExp S W δ c) :
    ∃ j : ℕ, (j : ℝ) ≤ ((2 + c) / c) * log (Fintype.card V) * log (1 / δ) ∧
      Small S (12 * (19 ^ j * W)) := by
  let n := Fintype.card V
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith only [hn']
  have hL : 1 ≤ log n := (le_log_iff_exp_le hp).mpr
    (by linarith only [hn', exp_one_lt_three])
  have he : exp (δ * log n) = (n : ℝ) ^ δ := by rw [rpow_def_of_pos hp, mul_comm]
  refine stop hc hL hd hd' (fun j => exponent S (19 ^ j * W))
    (fun j => Small S (12 * (19 ^ j * W))) ?_ ?_ ?_
  · rwa [pow_zero, one_mul, he]
  · intro j
    rw [exp_log hp]
    exact Sixteen.exp_upper S _ hn
  · intro j ht hs
    rw [he] at ht
    have hw : W ≤ 19 ^ j * W := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ', mul_assoc]
    exact (hg _ hw ht).resolve_left hs

end Hexagon.Last

end

-- HexLastChoose.lean
section

/-! # Estimate for the number of underlying sets in (26)

A one-line difference inequality for `log (1 + 1/k)` suffices to prove
the requisite lower bound on the factorial by induction.
-/
namespace Hexagon.Last
open Real

theorem factorial_lower (k : ℕ) :
    (k : ℝ) * log k - k ≤ log k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have h := log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / k by positivity)
    rw [log_div (by positivity) hk'.ne'] at h
    have hu := mul_le_mul_of_nonneg_right h hk'.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hk'.ne'] at hu
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) hf.ne']
    linarith only [hu, ih]

theorem choose_upper {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    log (n.choose k) ≤ (k : ℝ) * log n - k * (log k - 1) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have h := log_le_log hp (Nat.choose_le_pow_div k n)
  rw [log_div (by positivity) hf.ne', log_pow] at h
  linarith only [h, factorial_lower k]

/-- `k ≥ T/2` leaves enough room in the binomial coefficient to gain
half of `x k` in the base-`n` logarithm of the setwise stabilizer. -/
theorem setwise_gain {k n : ℕ} {T x M : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (hT : 0 < T) (ht : 6 ≤ log T) (hx : x * log n = log T)
    (hk' : T / 2 ≤ k)
    (hM : (1 - x / 100000000) * k * log n ≤ log M) :
    x * k * log n / 2 ≤ log M - log (n.choose k) := by
  have h := log_le_log (by positivity) hk'
  rw [log_div hT.ne' (by norm_num)] at h
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h₃ : x * log n * (1 / 2 + 1 / 100000000) ≤ log k - 1 := by
    linarith only [hx, h, h₂, ht]
  linarith only [hM, choose_upper hn hk, mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg k)]

end Hexagon.Last

end

-- HexLastCount.lean
section

/-! # The volume gain from the prefix bound and equation (26)

The only inputs about the group are the lower bound on the number `M`
of tuple images and (26) with orbit-representative loss `b`.
-/
namespace Hexagon.Last
open Real

variable {n k : ℕ} {T x M B b : ℝ}

theorem centralizer_gain (hn : 0 < n) (hL : 100000000 ≤ log n)
    (hT : exp (log n / log (log n)) ≤ T) (hu : T ≤ n)
    (hx : x * log n = log T) (hk : k = ⌊(1 - x / 100000000) * T⌋₊)
    (hb : b ≤ (log n) ^ 2)
    (hm : (n : ℝ) ^ ((1 - x / 100000000) * k) ≤ M)
    (hg : M * (M / (n.choose k : ℝ) / (n : ℝ) ^ b) ^ ((1 : ℝ) / 100000) ≤ B) :
    T * (1 + x / 400000) ≤ log B / log n := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : 0 < log n := by linarith only [hL]
  have ht := (exp_pos _).trans_le hT
  obtain ⟨hlog, hk', hku, hb', hgain⟩ :=
    prefix_bounds hL hT (by rwa [exp_log hp]) hx hk
  have hkn : k ≤ n := Nat.cast_le.mp (hku.trans hu)
  have hch : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hm' := (rpow_pos_of_pos hp _).trans_le hm
  have hm₀ := log_le_log (rpow_pos_of_pos hp _) hm
  rw [log_rpow hp] at hm₀
  have hgap := setwise_gain hn hkn ht hlog hx hk' hm₀
  have hu' := log_le_log (by positivity) hg
  rw [log_mul hm'.ne' (by positivity), log_rpow (by positivity),
    log_div (by positivity) (by positivity), log_div hm'.ne' hch.ne', log_rpow hp] at hu'
  apply hgain.trans
  apply (le_div_iff₀ hl).mpr
  have hcost := mul_le_mul_of_nonneg_right (hb.trans hb') hl.le
  linarith only [hgap, hm₀, hu', hcost]

end Hexagon.Last

end

-- HexLastLemma.lean
section

/-! # Lemma 11. Growth from short orbits in the pointwise stabilizer

The code of each ordered image consists of its underlying set, the images
of the orbit representatives and the tuple of conjugates. Encoding these
simultaneously avoids rounding the sizes of either pigeonhole class.
-/
namespace Hexagon.Last
open Equiv WordBall Finset LowDegree Eleven Real
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R b q k : ℕ} {P : Tuple V k}

/-- The exact integer form, before taking a `q`-th root. -/
theorem image_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : ¬ Small S (12 * R))
    (hc : OrbitCover S R P q b) :
    (imagesOf S (3 * R) P).card ≤
      (Fintype.card V).choose k * (Fintype.card V ^ b * (stab S R P).card ^ q) := by
  obtain ⟨H, rfl, hh, r, Y, hy, hcover⟩ := hc
  obtain ⟨Q, v, hv, hi, hconj⟩ := representatives hs R P
  let code : ↥(imagesOf S (3 * R) P) →
      ↥((univ : Finset V).powersetCard k) × (Fin b → V) × (Fin H.length → ↥(stab S R P)) :=
    fun a => (Q a, fun i => v a (r i), fun j =>
      ⟨v a * (H.get j) * (v a)⁻¹,
        hconj a _ (hh _ (H.get_mem j)).1 (hh _ (H.get_mem j)).2⟩)
  have hinj : Function.Injective code := by
    intro a d h
    refine hi _ _ (congrArg Prod.fst h) (determined hs hn hy hcover (hv a) (hv d) ?_ ?_)
    · intro i
      exact congrArg (fun t => t.2.1 i) h
    · intro g hg
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
      exact congrArg (fun t => (t.2.2 i).val) h
  have hu := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    card_powersetCard, card_univ] using hu

/-- Equation (26), with `b` the number of orbit representatives. -/
theorem lemma_eleven (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : ¬ Small S (12 * R))
    (hv : 0 < Fintype.card V) (hq : 0 < q) (hc : OrbitCover S R P q b) :
    let M := (imagesOf S (3 * R) P).card
    let n := Fintype.card V
    (M : ℝ) * (M / (n.choose k : ℝ) / (n : ℝ) ^ (b : ℝ)) ^ ((1 : ℝ) / q) ≤
      (ball S (19 * R)).card := by
  intro M n
  let C := (stab S R P).card
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective P P.injective
  have hp : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hv
  have h₁ : (M : ℝ) ≤ (n.choose k : ℝ) * ((n : ℝ) ^ b * (C : ℝ) ^ q) := by
    exact_mod_cast image_count hs hn hc
  have h₂ : (M : ℝ) * C ≤ (ball S (19 * R)).card := by
    exact_mod_cast product_bound S R P
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)) h₂
  rw [one_div, rpow_natCast, rpow_inv_le_iff_of_pos (by positivity) (by positivity)
    (Nat.cast_pos.mpr hq), rpow_natCast]
  rw [div_le_iff₀ (by positivity), div_le_iff₀ hp, mul_comm _ (n.choose k : ℝ),
    mul_comm _ ((n : ℝ) ^ b)]
  exact h₁

end Hexagon.Last

end

-- HexLastLift.lean
section

/-! # One recursive call in the second range

We use the original integer factorial jump. Only the logarithmic budget
for the smaller action changes.
-/
namespace Hexagon.Middle
open Real Equiv WordBall Sixteen Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {C H : ℝ}

/-- The induction hypothesis is needed only on large subactions. -/
def Induction (V : Type) [Fintype V] [DecidableEq V] (H C : ℝ) : Prop :=
  ∀ (Y : Finset V) (P : Finset (Perm ↥Y)), 9 ≤ Y.card → Y.card < Fintype.card V →
    2 / 5 * log (Fintype.card V) ≤ log Y.card → log Y.card ≤ 999 / 1000 * log (Fintype.card V) →
    (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → H * log Y.card ≤ exponent P 1 →
    Covers P ⌊budget Y.card C⌋₊

end Hexagon.Middle

end

-- HexObserveChoice.lean
section

/-! # Choosing the original labels before sampling the test triples -/
namespace Hexagon.Observe
open Finset Equiv Five Law
noncomputable section

theorem combined_choice {J : Type} [Fintype J] (w T E : J → ℝ) (H : Finset J)
    {n Z : ℝ} (hn : 0 < n) (hz : 0 < Z) (hw : ∀ j, 0 ≤ w j)
    (ht : ∀ j, 0 ≤ T j) (he : ∀ j, 0 ≤ E j)
    (hh : 1 / 2 ≤ ∑ j ∈ H, w j)
    (ht' : ∑ j, w j * T j ≤ 10 ^ 36 * n * Z ^ 2)
    (he' : ∑ j, w j * E j ≤ n * Z / 10 ^ 20) :
    ∃ j ∈ H, T j ≤ 10 ^ 39 * n * Z ^ 2 ∧ E j ≤ n * Z / 10 ^ 9 := by
  let a := 10 ^ 48 * Z
  have ha : 0 < a := by unfold a; positivity
  have hbound : (∑ j, w j * (T j + a * E j)) ≤ 10 ^ 39 * n * Z ^ 2 / 3 := by
    simp_rw [mul_add, mul_left_comm _ a (E _)]
    rw [sum_add_distrib,← mul_sum]
    have h := mul_le_mul_of_nonneg_left he' ha.le
    unfold a at h
    linarith only [ht', h, mul_pos hn (sq_pos_of_pos hz)]
  obtain ⟨j, hj, h⟩ := Four.choose_trial w (fun j => T j + a * E j) H
    (by positivity : 0 < 10 ^ 39 * n * Z ^ 2) hw
    (fun j => add_nonneg (ht _) (mul_nonneg ha.le (he _))) hh hbound
  refine ⟨j, hj, (le_add_of_nonneg_right (mul_nonneg ha.le (he j))).trans h,?_⟩
  apply le_of_mul_le_mul_left _ ha
  unfold a at h ⊢
  linarith only [ht j, h]

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ}
    {U : I → Finset V} {c : I → V → Test V → V → ℝ}
    {P : I → Perm V → Fin m → V} {A : Predictor V m}

/-- The assumptions used in the final part of Lemma 2. The test is a
uniform triple, with repetitions allowed. No independence between
different points of the same test is assumed. -/
structure Input (ξ ν : Prob V) (t θ : ℝ) (w : I → ℝ)
    (U : I → Finset V) (c : I → V → Test V → V → ℝ)
    (P : I → Perm V → Fin m → V) (A : Predictor V m) : Prop where
  degree : 4 ≤ Fintype.card V
  large : 1 ≤ Real.log (Fintype.card V)
  strong : Strong ξ 6
  separated : Separated ν
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  scale : 1 ≤ t
  lower : 1 / 10 ^ 12 ≤ t * θ
  length : (m : ℝ) ≤ 10 ^ 30 * Real.log (Fintype.card V)
  zero : ∀ i x b, ∑ z, c i x b z = 0
  bound : ∀ i x b z, |c i x b z| ≤ 2
  squares : ∀ i x b, ∑ z, c i x b z ^ 2 ≤ 10 * (Fintype.card V : ℝ) * θ
  spread : ∃ H : Finset (I × Perm V),
    9 / 10 ≤ ∑ p ∈ H, w p.1 * ξ.w p.2 ∧
    ∀ p ∈ H, ((U p.1).card : ℝ) ≤ 2 * t ∧ Spread (t * θ) (signal (U p.1) (c p.1) p.2)
  prediction : (∑ i, w i * ξ.E (fun h => price ν (P i h) A (signal (U i) (c i) h))) ≤
    Fintype.card V * (t * θ) / 10 ^ 20

omit [DecidableEq V] in
lemma total_moment_nn (F : Profile V) : 0 ≤ ∑ x, moment F x :=
  sum_nonneg fun x _ => moment_nn F x

theorem Input.choose (D : Input ξ ν t θ w U c P A)
    (hfour : ∀ i, ((U i).card : ℝ) ≤ 2 * t →
      ξ.E (fun h => ∑ x, moment (signal (U i) (c i) h) x) ≤ 10 ^ 36 * Fintype.card V * (t * θ) ^
        2) :
    ∃ i h, let F := signal (U i) (c i) h
      Spread (t * θ) F ∧ (∑ x, moment F x) ≤ 10 ^ 39 * Fintype.card V * (t * θ) ^ 2 ∧
        price ν (P i h) A F ≤ Fintype.card V * (t * θ) / 10 ^ 9 := by
  let Z := t * θ
  let n := Fintype.card V
  let μ (p : I × Perm V) := w p.1 * ξ.w p.2
  let T (p : I × Perm V) := if ((U p.1).card : ℝ) ≤ 2 * t then
      ∑ x, moment (signal (U p.1) (c p.1) p.2) x else 0
  let E (p : I × Perm V) := price ν (P p.1 p.2) A (signal (U p.1) (c p.1) p.2)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) D.degree)
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) D.lower
  have hμ (p) : 0 ≤ μ p := mul_nonneg (D.nn _) (ξ.nonneg _)
  have ht (p) : 0 ≤ T p := by
    unfold T
    split
    · exact total_moment_nn _
    exact le_rfl
  have he (p) : 0 ≤ E p := price_nn _ _ _ _
  have hh : ∑ p, μ p * T p ≤ 10 ^ 36 * n * Z ^ 2 := by
    rw [Fintype.sum_prod_type]
    have heq : 10 ^ 36 * n * Z ^ 2 = ∑ i, w i * (10 ^ 36 * n * Z ^ 2) := by rw [← sum_mul,
      D.total, one_mul]
    rw [heq]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : ((U i).card : ℝ) ≤ 2 * t
    · simp only [μ, T, ite_eq_left hi, mul_assoc (w i) (ξ.w _),← mul_sum]
      exact mul_le_mul_of_nonneg_left (hfour i hi) (D.nn i)
    simp only [μ, T, hi,↓reduceIte, mul_zero, sum_const_zero]
    exact mul_nonneg (D.nn _) (by positivity)
  have hp : ∑ p, μ p * E p ≤ n * Z / 10 ^ 20 := by
    rw [Fintype.sum_prod_type]
    simp only [μ, E, mul_assoc,← mul_sum]
    exact D.prediction
  obtain ⟨H, hH, hgood⟩ := D.spread
  obtain ⟨⟨i, h⟩, hmem, h₁, h₂⟩ := combined_choice μ T E H hn hz hμ ht he
    ((by norm_num : (1 : ℝ) / 2 ≤ 9 / 10).trans hH) hh hp
  obtain ⟨hi, hs⟩ := hgood (i, h) hmem
  simp only [T, ite_eq_left hi] at h₁
  exact ⟨i, h, hs, h₁, h₂⟩

end
end Hexagon.Observe

end

-- HexObserveDrift.lean
section

/-! # Summed drift of the fourth-moment potential -/
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {Z : ℝ}

/-- The value given by `potential (∑ i ∈ U, f i) (∑ i ∈ U, f i ^ 2)`. -/
def value (U : Finset V) (f : V → ℝ) :=
  potential (∑ i ∈ U, f i) (∑ i ∈ U, f i ^ 2)

theorem drift (U : Finset V) (f : V → ℝ)
    (hz : 1 / 10 ^ 12 ≤ Z) (hf : ∑ i, f i = 0) (hb : ∀ i, |f i| ≤ 2)
    (hs : U.card * (∑ i, f i ^ 2) ≤ 20 * (Fintype.card V : ℝ) * Z) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (value U (f ∘ swap i j) - value U f) ≤
      (Fintype.card V : ℝ) * (10 ^ 35 * Z ^ 2 - (∑ i ∈ U, f i) ^ 4) := by
  let F := ∑ i ∈ U, f i
  let D := ∑ i ∈ U, f i ^ 2
  let n := (Fintype.card V : ℝ)
  have hd : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have h (i j : V) (hi : i ∈ U) (hj : j ∈ Uᶜ) :
      value U (f ∘ swap i j) - value U f ≤
        4 * F ^ 3 * (f j - f i) + 200 * D * (f j ^ 2 - f i ^ 2) +
          (16 * F ^ 2 + 896) * (f i ^ 2 + f j ^ 2) := by
    unfold value
    simp only [Function.comp_apply]
    rw [swap_sum U f hi hj, swap_sum U (fun z => f z ^ 2) hi hj]
    exact exchange_step F D _ _ (hb i) (hb j)
  have hall := sum_le_sum (s := U) fun i hi =>
    sum_le_sum (s := Uᶜ) fun j hj => h i j hi hj
  refine hall.trans ?_
  simp only [sum_add_distrib,← mul_sum]
  have h₁ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f j - f i)) = -n * F := by
    rw [across_diff, hf, mul_zero, zero_sub, neg_mul]
  have h₂ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f j ^ 2 - f i ^ 2)) ≤ n * (20 * Z-D) := by
    rw [across_diff U (fun i => f i ^ 2)]
    unfold n D
    linarith only [hs]
  have h₃ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f i ^ 2 + f j ^ 2)) ≤ n * (D + 20 * Z) := by
    apply (across_add U (fun i => f i ^ 2) (fun _ => sq_nonneg _)).trans
    unfold n D
    linarith only [hs]
  simp only [sum_add_distrib] at h₃
  rw [h₁]
  change _ ≤ n * (10 ^ 35 * Z ^ 2-F ^ 4)
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 200 * D by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 16 * F ^ 2 + 896 by positivity),
    mul_le_mul_of_nonneg_left (absorb_drift F D Z hz) (show 0 ≤ n by unfold n; positivity)]

lemma stationarity (U : Finset V) (c : V → ℝ) :
    (Prob.unif V).E (fun h =>
      ∑ i ∈ U, ∑ j ∈ Uᶜ, (value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h))) = 0 := by
  rw [e_sum _ U (fun i h => ∑ j ∈ Uᶜ,
    (value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h)))]
  refine sum_eq_zero fun i _ => ?_
  rw [e_sum _ Uᶜ (fun j h => value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h))]
  refine sum_eq_zero fun j _ => ?_
  rw [Prob.E_sub, sub_eq_zero]
  exact e_right (swap i j) (fun h => value U (c ∘ h))

theorem fourth_uniform (hn : 0 < Fintype.card V)
    (U : Finset V) (c : V → ℝ)
    (hz : 1 / 10 ^ 12 ≤ Z) (hf : ∑ i, c i = 0) (hb : ∀ i, |c i| ≤ 2)
    (hs : U.card * (∑ i, c i ^ 2) ≤ 20 * (Fintype.card V : ℝ) * Z) :
    (Prob.unif V).E (fun h => (∑ i ∈ U, c (h i)) ^ 4) ≤ 10 ^ 35 * Z ^ 2 := by
  have h (g : Perm V) := drift U (c ∘ g) hz ((Equiv.sum_comp g c).trans hf) (fun i => hb (g i))
    (by simp only [Function.comp_apply]; rw [Equiv.sum_comp g (fun i => c i ^ 2)]; exact hs)
  have h' := e_mono (Prob.unif V) h
  rw [stationarity, Prob.E_mul, Prob.E_sub, Prob.E_const] at h'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (Nat.cast_pos.mpr hn))

end
end Hexagon.Observe

end

-- HexObserveFourth.lean
section

/-! # Fourth moments of the sampled signal under a mixing law -/
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist Five Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ξ : Prob V} {t θ : ℝ}

lemma small_error {s n : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    (s : ℝ) ^ 4 * (n : ℝ) ^ (-100 : ℝ) ≤ 1 := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hp.le, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) 4).trans
    (pow_le_pow_right₀ (by exact_mod_cast hn) (by decide))

/-- Estimate (13). Only the transition estimate on four points is used. -/
theorem fourth (hn : 4 ≤ Fintype.card V) (hξ : Strong ξ 6)
    (ht : 1 ≤ t) (hz : 1 / 10 ^ 12 ≤ t * θ)
    (U : Finset V) (hu : (U.card : ℝ) ≤ 2 * t) (c : V → ℝ)
    (hf : ∑ i, c i = 0) (hb : ∀ i, |c i| ≤ 2)
    (hc : ∑ i, c i ^ 2 ≤ 10 * (Fintype.card V : ℝ) * θ) :
    ξ.E (fun h => (∑ i ∈ U, c (h i)) ^ 4) ≤ 10 ^ 36 * (t * θ) ^ 2 := by
  have hn' : 1 ≤ Fintype.card V := by omega
  have hs : U.card * (∑ i, c i ^ 2) ≤ 20 * (Fintype.card V : ℝ) * (t * θ) := by
    linarith only [mul_le_mul hu hc (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)]
  have h₀ := fourth_uniform hn' U c hz hf hb hs
  let f (i : V) (g : Perm V) := c (g i) / 2
  have h₁ (i : V) (g : Perm V) : |f i g| ≤ 1 := by
    unfold f
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hb (g i)]
  have h₂ (i : V) : LocalOn (insert i ∅) (f i) := by
    intro g h he
    unfold f
    rw [he i (mem_insert_self _ _)]
  have h := transfer_power (err_of_close (hξ 4 (by decide))) hn U f h₁ 4
    (S := ∅) (by simp) h₂
  have hh := (le_abs_self _).trans (h.trans (small_error hn' (card_le_univ _)))
  have he (p : Prob V) :
      p.E (fun g => (∑ i ∈ U, c (g i)) ^ 4) =
        16 * p.E (fun g => (∑ i ∈ U, f i g) ^ 4) := by
    rw [← p.E_mul]
    refine congrArg p.E (funext fun g => ?_)
    unfold f
    rw [← sum_div]
    ring
  rw [he] at h₀ ⊢
  linarith only [h₀, hh, pow_le_pow_left₀ (by norm_num) hz 2]

end
end Hexagon.Observe

end

-- HexObserveOperator.lean
section

/-! # Cost of replacing the sampled set in the prediction

Use the operator bound on the difference of the two indicator vectors.
Relabelling the points, triples and columns preserves the relevant sums.
-/
namespace Hexagon.Observe
open Finset Equiv Five Four
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {θ : ℝ}

/-- The kernel functions of type `V → Test V → V → ℝ`. -/
abbrev Kernel (V : Type) := V → Test V → V → ℝ

/-- The bound needed on the clipped matrix, on the subspace attached
to one point at a time, summed over the points. -/
def Control (K : Kernel V) (θ : ℝ) : Prop :=
  ∀ d : V → ℝ,
    (∑ b, uniform V b * ∑ x, (∑ z, d z * K x b z) ^ 2) ≤
      16 * Fintype.card V * θ * (∑ z, d z ^ 2)

omit [DecidableEq V] in
theorem Control.permute {K : Kernel V} (hk : Control K θ) (g e : Perm V) (d : V → ℝ) :
    (∑ b, uniform V b * ∑ x, (∑ z, d z * K (g x) (g ∘ b) (e z)) ^ 2) ≤
      16 * Fintype.card V * θ * (∑ z, d z ^ 2) := by
  let L (b : Test V) (x : V) := (∑ z, d (e.symm z) * K x b z) ^ 2
  let G : Test V ≃ Test V := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  have hl (b : Test V) (x : V) :
      L (G b) (g x) = (∑ z, d z * K (g x) (g ∘ b) (e z)) ^ 2 := by
    unfold L
    rw [← Equiv.sum_comp e (fun z => d (e.symm z) * K (g x) (G b) z)]
    simp only [e.symm_apply_apply]
    rfl
  have hs (b : Test V) : (∑ x, L (G b) (g x)) = ∑ x, L (G b) x := Equiv.sum_comp g _
  have he : (∑ z, d (e.symm z) ^ 2) = ∑ z, d z ^ 2 := Equiv.sum_comp e.symm (fun z => d z ^ 2)
  calc
    _ = ∑ b, uniform V (G b) * ∑ x, L (G b) (g x) := by simp_rw [hl]; rfl
    _ = ∑ b, uniform V b * ∑ x, L b x := by
      simp_rw [hs]
      exact Equiv.sum_comp G (fun b => uniform V b * ∑ x, L b x)
    _ ≤ _ := by rw [← he]; exact hk (fun z => d (e.symm z))

lemma sum_indicator (U : Finset V) (f : V → ℝ) :
    (∑ z ∈ U, f z) = ∑ z, bit U z * f z := by
  simp only [bit, ite_mul, one_mul, zero_mul,← sum_filter, filter_mem_eq_inter, univ_inter]

lemma indicator_change (U W : Finset V) (g : Perm V) :
    (∑ z, (bit U z - bit W (g z)) ^ 2) = setChange U W g := by
  refine sum_congr rfl fun z _ => ?_
  unfold bit
  split_ifs <;> norm_num

theorem Control.change {K : Kernel V} (hk : Control K θ) (g e : Perm V) (U W : Finset V) :
    (∑ b, uniform V b * ∑ x,
      ((∑ z ∈ U, K (g x) (g ∘ b) (e z)) - (∑ z ∈ W, K (g x) (g ∘ b) z)) ^ 2) ≤
      16 * Fintype.card V * θ * setChange U W e := by
  have h (f : V → ℝ) :
      ((∑ z ∈ U, f (e z)) - (∑ z ∈ W, f z)) =
        ∑ z, (bit U z - bit W (e z)) * f (e z) := by
    rw [sum_indicator U, sum_indicator W,← Equiv.sum_comp e (fun z => bit W z * f z),
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  have he (b : Test V) (x : V) := h (K (g x) (g ∘ b))
  simp_rw [he]
  rw [← indicator_change]
  exact hk.permute g e _

theorem change_triangle (U T W : Finset V) (h g : Perm V) :
    setChange U W (g * h) ≤ setChange U T h + setChange T W g := by
  unfold setChange
  rw [← Equiv.sum_comp h (fun z => |bit T z - bit W (g z)|),← sum_add_distrib]
  exact sum_le_sum fun z _ => abs_sub_le _ (bit T (h z)) _

end
end Hexagon.Observe

end

-- HexObserveRecover.lean
section

/-! # Recovering a point from a logarithmic number of tests -/
namespace Hexagon.Observe
open Finset Law Five Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {ν : Prob V} {Z : ℝ}

lemma trim (F : Profile V) (D : Finset V)
    (hz : 0 < Z) (hd : 95 * Fintype.card V ≤ 100 * D.card)
    (hfour : ∑ x, moment F x ≤ 10 ^ 39 * Fintype.card V * Z ^ 2) :
    ∃ U ⊆ D, 100 * (Uᶜ.card : ℝ) ≤ 8 * Fintype.card V ∧
      ∀ x ∈ U, moment F x ≤ 10 ^ 50 * Z ^ 2 := by
  let U := D.filter fun x => moment F x ≤ 10 ^ 50 * Z ^ 2
  let B := D.filter fun x => ¬ moment F x ≤ 10 ^ 50 * Z ^ 2
  have hb : B.card * (10 ^ 50 * Z ^ 2) ≤ 10 ^ 39 * Fintype.card V * Z ^ 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ hfour
    exact (sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => moment_nn F x)
  have hsmall : 100 * B.card ≤ Fintype.card V := by
    have h : 100 * (B.card : ℝ) ≤ Fintype.card V := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
      linarith only [hb, mul_nonneg (Nat.cast_nonneg B.card) (sq_nonneg Z)]
    exact_mod_cast h
  have he : U.card + B.card = D.card := card_filter_add_card_filter_not (s :=
    D) (fun x => moment F x ≤ 10 ^ 50 * Z ^ 2)
  refine ⟨U, filter_subset _ _,?_, fun _ hx => (mem_filter.mp hx).2⟩
  exact_mod_cast (show 100 * Uᶜ.card ≤ 8 * Fintype.card V by rw [card_compl]; omega)

/-- A single choice of all the original labels and their profile suffices. -/
theorem recover_atom (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hν : Separated ν) (hz : 0 < Z) (P : Fin m → V) (A : Predictor V m) (F : Profile V)
    (hm : (m : ℝ) ≤ 10 ^ 30 * log (Fintype.card V)) (hs : Spread Z F)
    (hfour : ∑ x, moment F x ≤ 10 ^ 39 * Fintype.card V * Z ^ 2)
    (hprice : price ν P A F ≤ Fintype.card V * Z / 10 ^ 9) :
    ∃ g, exp (-(10 : ℝ) ^ 66 * (log (Fintype.card V)) ^ 2) ≤ ν.w g := by
  let n := Fintype.card V
  let s := ⌈4 * 10 ^ 64 * log n⌉₊
  let r := (s : ℝ) * Z / 40000
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl' : 0 < log n := zero_lt_one.trans_le hl
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hr : 0 < r := by unfold r; positivity
  have hlower : 4 * log n ≤ gap * (s : ℝ) := by
    have hs₀ : 4 * 10 ^ 64 * log n ≤ (s : ℝ) := Nat.le_ceil _
    unfold gap
    linarith only [hs₀]
  have hupper : (Fintype.card (Label m s) : ℝ) + 1 ≤ ((10 ^ 66 : ℕ) : ℝ) * log n := by
    simp only [Label, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h : (s : ℝ) < 4 * 10 ^ 64 * log n + 1 := Nat.ceil_lt_add_one (by positivity)
    change (m : ℝ) ≤ 10 ^ 30 * log n at hm
    change 1 ≤ log n at hl
    linarith only [h, hm, hl]
  obtain ⟨D, hd, hsep⟩ := hs
  obtain ⟨U, hu, hsize, hf⟩ := trim F D hz hd hfour
  have he : (s : ℝ) * ∑ b, uniform V b * error ν P A F b ≤ r * n / 100 / 3 := by
    change (s : ℝ) * price ν P A F ≤ _
    unfold r
    change _ ≤ n * Z / 10 ^ 9 at hprice
    linarith only [mul_le_mul_of_nonneg_left hprice hs'.le,
      mul_pos hs' (mul_pos hn' hz)]
  obtain ⟨q, hq, hc⟩ := select_tests U (uniform V) F (error ν P A F)
    (show 0 < r * n / 100 by positivity) (error_nn _ _ _ _) hn uniform_nn
    (uniform_total (by omega)) hz hlower hf
    (fun x hx y hy => hsep x (hu hx) y (hu hy)) he
  have hsep' (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) (hxy : x ≠ y) :
      4 * r ≤ loss (F x ∘ q) (F y ∘ q) := by
    unfold r
    linarith only [hq x hx y hy hxy]
  have h := atom hn hν hr (list P q) (fun x => F x ∘ q) (recover (s := s) A) U
    hupper hsize hsep' ((joint_error ν P A F q).trans_le hc)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end
end Hexagon.Observe

end

-- HexObserveScheme.lean
section

/-! # Moving the labels of a sampled set

A label scheme promises that its moved set has the original law.
Use the labels of an index realizing that set. This avoids assuming
that the action on the indices composes or that it acts on the labels.
-/
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section

variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]

lemma avg_add (p : Prob V) (f h : Perm V → ℝ) :
    p.E (fun g => f g + h g) = p.E f + p.E h := by
  simp only [Prob.E, mul_add, sum_add_distrib]

lemma avg_weights (p : Prob V) (w : J → ℝ) (f : J → Perm V → ℝ) :
    p.E (fun g => ∑ j, w j * f j g) = ∑ j, w j * p.E (f j) := by
  rw [e_sum _ univ (fun j g => w j * f j g)]
  exact sum_congr rfl fun j _ => p.E_mul (w j) (f j)

lemma avg_swap (p q : Prob V) (f : Perm V → Perm V → ℝ) :
    p.E (fun g => q.E (fun h => f g h)) = q.E (fun h => p.E (fun g => f g h)) :=
  avg_weights p q.w (fun h g => f g h)

/-- The move given by `(S.action h).choose`. -/
def move (S : Scheme V) (h : Perm V) := (S.action h).choose

omit [Fintype V] [DecidableEq V] in
lemma move_spec (S : Scheme V) (h : Perm V) (i : S.I) :
    S.w (move S h i) = S.w i ∧ S.W i h = S.U (move S h i) :=
  (S.action h).choose_spec i

/--
The combined given by `ξ.E fun h => ν.E fun g => setChange (S.U i) (S.W (move S h i) g) (g *
h)`.
-/
def combined (S : Scheme V) (ξ ν : Prob V) (i : S.I) :=
  ξ.E fun h => ν.E fun g => setChange (S.U i) (S.W (move S h i) g) (g * h)

theorem combined_bound (S : Scheme V) (ξ ν : Prob V) :
    ∑ i, S.w i * combined S ξ ν i ≤ S.transport ξ + S.transport ν := by
  let d (i : S.I) := ν.E fun g => setChange (S.U i) (S.W i g) g
  have h (i : S.I) : combined S ξ ν i ≤
      ξ.E (fun h => setChange (S.U i) (S.W i h) h) + ξ.E (fun h => d (move S h i)) := by
    rw [← avg_add]
    refine e_mono ξ fun h => ?_
    have he := e_mono ν fun g =>
      change_triangle (S.U i) (S.W i h) (S.W (move S h i) g) h g
    rw [avg_add, Prob.E_const] at he
    refine he.trans_eq ?_
    exact congrArg (fun T => setChange (S.U i) (S.W i h) h +
      ν.E (fun g => setChange T (S.W (move S h i) g) g)) (move_spec S h i).2
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (S.nn i)).trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib,← avg_weights ξ S.w (fun i h => d (move S h i))]
  have hm (h : Perm V) : (∑ i, S.w i * d (move S h i)) = S.transport ν := by
    refine Fintype.sum_equiv (move S h) _ _ fun i => ?_
    rw [(move_spec S h i).1]
  simp_rw [hm, Prob.E_const]
  rfl

/-- The slots given by `S.K ⊕ R`. -/
abbrev Slots (S : Scheme V) (R : Type) := S.K ⊕ R

/-- The pack given by `Sum.elim (S.P (move S h i)) X ∘ (Fintype.equivFin (Slots S R)).symm`. -/
def pack (S : Scheme V) (X : R → V) (i : S.I) (h : Perm V) :
    Fin (Fintype.card (Slots S R)) → V :=
  Sum.elim (S.P (move S h i)) X ∘ (Fintype.equivFin (Slots S R)).symm

/-- The predict data in the observe construction. -/
def predict (S : Scheme V) (K : (R → V) → Kernel V) :
    Predictor V (Fintype.card (Slots S R)) :=
  fun Q x b =>
    let L := Q ∘ Fintype.equivFin (Slots S R)
    ∑ z ∈ S.R (fun j => L (.inl j)), K (fun j => L (.inr j)) x b z

omit [Fintype V] [DecidableEq V] in
lemma predict_image (S : Scheme V) (K : (R → V) → Kernel V) (X : R → V)
    (i : S.I) (h g : Perm V) (x : V) (b : Test V) :
    predict S K (g ∘ pack S X i h) x b =
      ∑ z ∈ S.W (move S h i) g, K (g ∘ X) x b z := by
  simp [predict, pack, S.decode, Function.comp_def]

end
end Hexagon.Observe

end

-- HexOrderCovariance.lean
section

/-! # A mean-zero row after relabelling

For distinct inputs, bound the product of their two values by subtracting
the expected squared difference. The latter is a nonnegative test,
so relative error suffices throughout.
-/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {ε : ℝ} {w : Perm X → ℝ} {i j : X} {f : X → ℝ}

/-- The sum over `z ∈ Y` of `(f z) ^ 2`. -/
def energy (Y : Finset X) (f : X → ℝ) := ∑ z ∈ Y, (f z) ^ 2

omit [Fintype X] [DecidableEq X] in
lemma energy_nn (Y : Finset X) (f : X → ℝ) : 0 ≤ energy Y f :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype X] [DecidableEq X] in
lemma diff_sum (hf : ∑ z ∈ Y, f z = 0) :
    (∑ z ∈ Y, ∑ t ∈ Y, (f z - f t) ^ 2) = 2 * Y.card * energy Y f := by
  have h (z : X) : (∑ t ∈ Y, (f z - f t) ^ 2) = Y.card * (f z) ^ 2 + energy Y f := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, hf, mul_zero, sub_zero, energy]
  simp only [h, sum_add_distrib,← mul_sum, sum_const, nsmul_eq_mul, energy]
  ring

theorem Sample.cov (s : Sample U Y ε w) (hn : 1 < (Y.card : ℝ)) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hf : ∑ z ∈ Y, f z = 0) (hi : i ∈ U) (hj : j ∈ U) :
    (Y.card : ℝ) * avg w (fun g => f (g i) * f (g j)) ≤
      ((if i = j then 1 else 0) + 2 * ε) * energy Y f := by
  have hc (x : X) (hx : x ∈ U) :
      (Y.card : ℝ) * avg w (fun g => (f (g x)) ^ 2) ≤ (1 + ε) * energy Y f :=
    (s.single hx (fun z => (f z) ^ 2) (fun _ => sq_nonneg _)).2
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte,← sq]
    exact (hc _ hi).trans (mul_le_mul_of_nonneg_right (by linarith only [he]) (energy_nn _ _))
  have hd := (s.pair hi hj h (fun z t => (f z - f t) ^ 2) (fun _ _ => sq_nonneg _)
    (fun z => by simp)).1
  rw [diff_sum hf] at hd
  have hx : 2 * (1-ε) * energy Y f ≤ (Y.card : ℝ) * avg w (fun g => (f (g i) - f (g j)) ^ 2) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith only [hd, mul_nonneg (sub_nonneg.mpr he') (energy_nn Y f)]
  have hk : (fun g : Perm X => (f (g i)-f (g j)) ^ 2) =
      fun g => (f (g i)) ^ 2 + (f (g j)) ^ 2 - 2 * (f (g i) * f (g j)) := by
    funext g
    ring
  rw [hk, avg_sub, avg_add, avg_mul] at hx
  rw [ite_eq_right h, zero_add]
  linarith only [hx, hc _ hi, hc _ hj]

end
end HexOrder

end

-- HexOrderCycleData.lean
section

/-! # A permutation whose short powers have few fixed points -/
namespace HexOrder
open Finset Equiv Real Seventeen
noncomputable section

/-- The limited data used by `HexOrder`, carrying `degree`, `scale`, `pos`, `bounded`, `weight`. -/
structure Limited (n R : ℕ) (W : ℝ) (D : Finset ℕ) (w : ℕ → ℕ) : Prop where
  degree : 2 ≤ n
  scale : 2 ≤ R
  pos : ∀ d ∈ D, 1 ≤ d
  bounded : ∀ d ∈ D, d ≤ n
  weight : ∀ d ∈ D, d ≤ w d
  total : (∑ d ∈ D, (w d : ℝ)) = n
  short : ∀ U ⊆ D, ∀ Q : ℕ, 1 ≤ Q → Q ≤ n ^ R → (∀ d ∈ U, d ∣ Q) →
    (∑ d ∈ U, (w d : ℝ)) < W

variable {n R : ℕ} {W : ℝ} {D : Finset ℕ} {w : ℕ → ℕ}

theorem limited {X : Type*} [Fintype X] [DecidableEq X] (h : Perm X)
    (hn : 2 ≤ Fintype.card X) (hr : 2 ≤ R)
    (hb : ∀ Q : ℕ, 1 ≤ Q → Q ≤ (Fintype.card X) ^ R →
      (((h ^ Q).supportFinsetᶜ).card : ℝ) < W) :
    ∃ D w, Limited (Fintype.card X) R W D w := by
  let f (x : X) := orderOf (h.cycleOf x)
  let D := univ.image f
  let w (d : ℕ) := (univ.filter fun x => f x = d).card
  have he (U : Finset ℕ) :
      (∑ d ∈ U, (w d : ℝ)) = ((univ.filter fun x => f x ∈ U).card : ℝ) := by
    unfold w
    exact_mod_cast sum_card_fiberwise_eq_card_filter univ U f
  refine ⟨D, w, hn, hr,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd
    exact orderOf_pos _
  · intro d hd
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd
    exact period_le _ _
  · intro d hd
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd
    have ht := period_class h 0 x (by simp)
    simpa [f, w] using ht
  · rw [he, filter_eq_self.mpr (fun x hx => mem_image_of_mem _ hx), card_univ]
  · intro U _ Q hp hq hd
    rw [he]
    refine lt_of_le_of_lt ?_ (hb Q hp hq)
    apply Nat.cast_le.mpr
    refine card_le_card fun x hx => mem_compl.mpr (Perm.notMem_supportFinset_iff.mpr ?_)
    exact (power_fixes h x Q).mpr (hd _ (mem_filter.mp hx).2)

namespace Limited
variable (H : Limited n R W D w)
include H

theorem light (d : ℕ) (hd : d ∈ D) : (w d : ℝ) < W := by
  have h := H.short {d} (singleton_subset_iff.mpr hd) d (H.pos d hd)
    ((H.bounded d hd).trans (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) H.degree)
      (by have := H.scale; omega))) (fun a ha => (mem_singleton.mp ha).dvd)
  simpa using h

omit H in
theorem choose {s : ℕ} (hs : 1 ≤ s) {U : Finset ℕ} (hw : ∀ d ∈ U, W ≤ (s : ℝ) * w d) (hc : s ≤
  U.card) :
    ∃ T ⊆ U, T.card = s ∧ W ≤ ∑ d ∈ T, (w d : ℝ) := by
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq hc
  refine ⟨T, ht, hc,?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs : (0 : ℝ) < s)
  rw [mul_sum]
  have h := sum_le_sum (s := T) fun d hd => hw d (ht hd)
  rwa [sum_const, nsmul_eq_mul, hc] at h

theorem heavy {U : Finset ℕ} (hU : U ⊆ D)
    (hw : ∀ d ∈ U, W ≤ (R : ℝ) * w d) :
    (∑ d ∈ U, (w d : ℝ)) ≤ R * W := by
  have hr : 1 ≤ R := (by decide : 1 ≤ 2).trans H.scale
  by_cases hc : R ≤ U.card
  · obtain ⟨T, ht, hc, hs⟩ := choose hr hw hc
    have hd := ht.trans hU
    have hu : ∏ d ∈ T, d ≤ n ^ R := by
      rw [← hc,← prod_const]
      exact prod_le_prod fun d h => H.bounded d (hd h)
    exact False.elim (hs.not_gt (H.short T hd (∏ d ∈ T, d)
      (show 0 < ∏ d ∈ T, d from prod_pos fun d h => H.pos d (hd h)) hu (fun d h =>
        dvd_prod_of_mem id h)))
  have hp : 0 ≤ W := by
    simpa using (H.short ∅ (empty_subset _) 1 le_rfl
      (one_le_pow₀ ((by decide : 1 ≤ 2).trans H.degree)) (by simp)).le
  calc
    _ ≤ ∑ _d ∈ U, W := sum_le_sum fun d hd => (H.light d (hU hd)).le
    _ = U.card * W := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lt_of_not_ge hc).le) hp

end Limited
end
end HexOrder

end

-- HexOrderCycleTail.lean
section

/-! # Sum the multiplicity groups by a telescoping bound -/
namespace HexOrder.Limited
open Finset Real
noncomputable section
variable {n R r : ℕ} {W : ℝ} {D : Finset ℕ} {w : ℕ → ℕ}

/-- The filtered set `D.filter fun d => (r : ℝ) * w d < W` used by `Limited`. -/
def tail (D : Finset ℕ) (w : ℕ → ℕ) (W : ℝ) (r : ℕ) :=
  D.filter fun d => (r : ℝ) * w d < W

lemma split_tail (D : Finset ℕ) (w : ℕ → ℕ) (W : ℝ) (r : ℕ) :
    tail D w W (2 * r) ⊆ tail D w W r := by
  intro d hd
  obtain ⟨h, h'⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨h, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega : r ≤ 2 * r)) (Nat.cast_nonneg _)) h'⟩

theorem sum_bound (H : Limited n R W D w) (hw : 0 < W)
    (hb : ∀ r : ℕ, 2 ≤ r → ∀ U ⊆ D, (∀ d ∈ U, (r : ℝ) * w d < W) →
      (∀ d ∈ U, W ≤ ((2 * r : ℕ) : ℝ) * w d) → (U.card : ℝ) * log n ≤ 46080 * W * log (4 * r)) :
    (n : ℝ) * log n ≤ R * W * log n + 184320 * W ^ 2 * log (4 * R) / R := by
  have hn := H.degree
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have aux (k r : ℕ) (hr : 2 ≤ r) (hk : W < (2 : ℝ) ^ k * r) :
      (∑ d ∈ tail D w W r, (w d : ℝ)) * log n ≤ 184320 * W ^ 2 * log (4 * r) / r := by
    induction k generalizing r with
    | zero =>
      rw [pow_zero, one_mul] at hk
      have he : tail D w W r = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
        obtain ⟨hd, h⟩ := mem_filter.mp hd
        have hd' : (1 : ℝ) ≤ w d := by exact_mod_cast (H.pos d hd).trans (H.weight d hd)
        exact h.not_ge (hk.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd'))
      rw [he, sum_empty, zero_mul]
      have ht : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have hlog : 0 ≤ log (4 * r) := log_nonneg (by linarith)
      positivity
    | succ k ih =>
      have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have hp : (0 : ℝ) < r := by linarith
      let U := tail D w W r \ tail D w W (2 * r)
      have hd : U ⊆ D := sdiff_subset.trans (filter_subset _ _)
      have hu (d : ℕ) (h : d ∈ U) : (r : ℝ) * w d < W :=
        (mem_filter.mp (mem_sdiff.mp h).1).2
      have hu' (d : ℕ) (h : d ∈ U) : W ≤ ((2 * r : ℕ) : ℝ) * w d :=
        le_of_not_gt fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hd h, h'⟩)
      have hcount := hb r hr U hd hu hu'
      have hband : (∑ d ∈ U, (w d : ℝ)) * log n ≤ 46080 * W ^ 2 * log (4 * r) / r := by
        have hsum : (∑ d ∈ U, (w d : ℝ)) ≤ U.card * (W / r) := by
          have h := sum_le_sum (s := U) fun d hd =>
            (le_div_iff₀ hp).mpr ((mul_comm (w d : ℝ) _).le.trans (hu d hd).le)
          rwa [sum_const, nsmul_eq_mul] at h
        refine (mul_le_mul_of_nonneg_right hsum hl).trans ?_
        rw [mul_right_comm]
        refine (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ W / r)).trans_eq ?_
        ring
      have hk' : W < (2 : ℝ) ^ k*↑(2 * r : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat,← mul_assoc,← pow_succ]
        exact hk
      have hh := ih (2 * r) (by omega) hk'
      rw [Nat.cast_mul, Nat.cast_ofNat] at hh
      have hlog : log (4 * (2 * r)) ≤ 3 / 2 * log (4 * r) := by
        have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
          (by linarith : (2 : ℝ) ^ 2 ≤ 4 * r)
        rw [log_pow] at h
        rw [show 4 * (2 * (r : ℝ)) = 2 * (4 * r) by ring, log_mul (by norm_num) (by positivity)]
        push_cast at h
        linarith only [h]
      have hh' := hh.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity))
      rw [← sum_sdiff (split_tail D w W r), add_mul]
      refine (add_le_add hband hh').trans_eq ?_
      ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt W (by norm_num : (1 : ℝ) < 2)
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by have := H.scale; omega)
  have ht := aux k R H.scale (hk.trans_le (le_mul_of_one_le_right (by positivity) hr))
  have hh := H.heavy (show D \ tail D w W R ⊆ D from sdiff_subset)
    (fun d h => le_of_not_gt fun h' => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨(mem_sdiff.mp h).1, h'⟩))
  have he : (∑ d ∈ D \ tail D w W R, (w d : ℝ)) + (∑ d ∈ tail D w W R, (w d : ℝ)) = n :=
    (sum_sdiff (show tail D w W R ⊆ D from filter_subset _ _)).trans H.total
  have hh' := add_le_add (mul_le_mul_of_nonneg_right hh hl) ht
  rwa [← add_mul, he] at hh'

end
end HexOrder.Limited

end

-- HexOrderIteration.lean
section

/-! # Constant cost per added coordinate -/
namespace HexOrder
open Finset WordBall LowDegree Sixteen Equiv Real Seventeen

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U V : Finset X} {k K d R : ℕ} {x₀ y₀ : X}

lemma initial (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hk : k ≤ 3) (hr : (Fintype.card X) ^ 3 ≤ R) :
    Routes A k R := by
  intro x y
  obtain ⟨g, hg, he⟩ := nine_reach ha hn h9 (by omega : k ≤ 9) x y
  refine ⟨g, ball_mono ?_ hg, he⟩
  have hc := Fintype.card_le_of_injective (fun u : Tuple X k => (u : Fin k → X))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun, Fintype.card_fin] at hc
  exact hc.trans ((pow_le_pow_right₀ (by omega : 1 ≤ Fintype.card X) (by omega : k ≤ 3)).trans hr)

lemma recurrence {b : ℕ} :
    b * (4 + 2 * d) ^ k + (2 * ((1 + d) * (b * (4 + 2 * d) ^ k)) + b) ≤
      b * (4 + 2 * d) ^ (k + 1) := by
  have h : b ≤ b * (4 + 2 * d) ^ k :=
    le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by omega))
  rw [pow_succ]
  calc
    _ ≤ b * (4 + 2 * d) ^ k + (2 * ((1 + d) * (b * (4 + 2 * d) ^ k)) + b * (4 + 2 * d) ^ k) :=
      by omega
    _ = _ := by ring

theorem iterate_moves (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hr : (Fintype.card X) ^ 3 ≤ R)
    (hs : (3 * V.card) ^ d * (Fintype.card X) ^ 3 < (Fintype.card X - K) ^ d) (hu : K ≤
      U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hmove : ∀ T : Finset X, T.card < K → Disjoint T V → (T \ U).card ≤ 3 →
      ∃ b ∈ ball A R, b x₀ = y₀ ∧ ∀ z ∈ T, b z = z) :
    Routes A K (R * (4 + 2 * d) ^ K) := by
  have init (j : ℕ) (hj : j ≤ 3) :
      Routes A j (R * (4 + 2 * d) ^ j) :=
    (initial ha h9 hn hj hr).mono
      (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by omega)))
  have aux (j : ℕ) (hj : j ≤ K) :
      Routes A j (R * (4 + 2 * d) ^ j) := by
    induction j with
    | zero => exact init 0 (by omega)
    | succ j ih =>
      by_cases h : j < 3
      · exact init _ (by omega)
      · have hnext := succ_of_move (ih (by omega)) ha (by omega)
          ((Nat.le_of_succ_le hj).trans (hu.trans (card_le_univ _))) (hs.trans_le
            (Nat.pow_le_pow_left (Nat.sub_le_sub_left (by omega : j ≤ K) _) _))
          (show j ≤ U.card by omega) hd hx₀ hy₀ hne (R := R)
          (fun T hT => hmove T (by omega))
        exact hnext.mono recurrence
  exact aux K le_rfl

theorem polynomial {n : ℕ} {C : ℝ} (hL : 1 ≤ log n) (hC : 0 < C) (d : ℕ) :
    (4 + 2 * d) ^ ⌈C * log n⌉₊ ≤ n ^ ((4 + 2 * d) * ⌈C + 1⌉₊) := by
  have hp : (0 : ℝ) < n := by
    have : n ≠ 0 := by intro h; rw [h, Nat.cast_zero, log_zero] at hL; norm_num at hL
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
  have hl : 0 < log n := by linarith only [hL]
  have h₁ : (⌈C * log n⌉₊:ℝ) ≤ ⌈C + 1⌉₊ * log n := by
    linarith only [hL, Nat.ceil_lt_add_one (by positivity : 0 ≤ C * log n),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (C + 1)) hl.le]
  let a : ℕ := 4 + 2 * d
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by unfold a; omega)
  have h₂ : log a ≤ (a : ℝ) := (Real.log_le_sub_one_of_pos
    (by linarith only [ha] : 0 < (a : ℝ))).trans (by linarith)
  suffices hh : (a : ℝ) ^ ⌈C * log n⌉₊ ≤ (n : ℝ) ^ (a * ⌈C + 1⌉₊) by exact_mod_cast hh
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow, Nat.cast_mul, mul_assoc, mul_comm (⌈C * log n⌉₊:ℝ)]
  exact mul_le_mul h₂ h₁ (by positivity) (by positivity)

end HexOrder

end

-- HexOrderOptimal.lean
section

/-! # A deterministic replacement for the growth loop on exponents

Maximize the number of fixed points f(Q) subject to Q ≤ n^R f(Q).
A further power j then has at most j f(Q) fixed points. This applies
at once to every difference between two exponents in the average.
-/
namespace HexOrder
open Finset Equiv
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {R : ℕ} {T : ℝ}

theorem optimal (h : Perm X) (ht : 0 < T)
    (hint : ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ (Fintype.card X) ^ R ∧ T ≤ (((h ^ Q).supportFinsetᶜ).card : ℝ)) :
    ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ (Fintype.card X) ^ (R + 1) ∧ T ≤ (((h ^ Q).supportFinsetᶜ).card : ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → (((h ^ Q) ^ j).supportFinsetᶜ).card ≤ j * ((h ^ Q).supportFinsetᶜ).card := by
  let n := Fintype.card X
  let f := fun Q : ℕ => ((h ^ Q).supportFinsetᶜ).card
  let D := (Icc 1 (n ^ (R + 1))).filter fun Q => Q ≤ n ^ R * f Q
  have good {Q : ℕ} (hp : 1 ≤ Q) (hq : Q ≤ n ^ R * f Q) : Q ∈ D := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩, hq⟩
    rw [pow_succ]
    exact hq.trans (Nat.mul_le_mul_left _ (card_le_univ _))
  obtain ⟨q, hq, hq', hf⟩ := hint
  have hf' : 1 ≤ f q := Nat.cast_pos.mp (ht.trans_le hf)
  have hqD := good hq (hq'.trans (le_mul_of_one_le_right (Nat.zero_le _) hf'))
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image D f ⟨q, hqD⟩
  obtain ⟨hQ, hQ'⟩ := mem_filter.mp hQ
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hQ
  refine ⟨Q, h₁, h₂, hf.trans (Nat.cast_le.mpr (hmax q hqD)),?_⟩
  intro j hj
  rw [← pow_mul]
  change f (Q * j) ≤ j * f Q
  by_contra! he
  have hmem : Q * j ∈ D := by
    apply good (Nat.mul_pos h₁ hj)
    refine (Nat.mul_le_mul_right j hQ').trans ?_
    rw [Nat.mul_assoc, Nat.mul_comm (f Q)]
    exact Nat.mul_le_mul_left _ he.le
  exact he.not_ge ((hmax _ hmem).trans (le_mul_of_one_le_left (Nat.zero_le _) hj))

/-- Choose the largest positive k for which k² f ≤ n. Use exponents
0 through k, so a difference of exponents costs at most k f points. -/
theorem window {n f : ℕ} (hf : 1 ≤ f) (hu : f ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ^ 2 * f ≤ n ∧ n < (k + 1) ^ 2 * f := by
  let D := (Icc 1 n).filter fun k => k ^ 2 * f ≤ n
  have hmem {k : ℕ} (hp : 1 ≤ k) (h : k ^ 2 * f ≤ n) : k ∈ D := by
    have ht := le_self_pow₀ hp (by decide : 2 ≠ 0)
    have ht' := le_mul_of_one_le_right (Nat.zero_le (k ^ 2)) hf
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, ht.trans (ht'.trans h)⟩, h⟩
  obtain ⟨k, hk, h⟩ := exists_max_image D id ⟨1, hmem le_rfl (by simpa using hu)⟩
  obtain ⟨hk, hk'⟩ := mem_filter.mp hk
  refine ⟨k, (mem_Icc.mp hk).1, hk', lt_of_not_ge ?_⟩
  exact fun hx => (Nat.not_succ_le_self k) (h _ (hmem (by omega) hx))

end
end HexOrder

end

-- HexOrderOverlap.lean
section

/-! # The overlap of two sets under a sampled permutation -/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {T C U Y : Finset X}
  {ε μ : ℝ} {w : Perm X → ℝ} {i j : X}

/-- The mark given by `if x ∈ C then 1 else 0`. -/
def mark (C : Finset X) (x : X) : ℝ := if x ∈ C then 1 else 0
/-- The sum over `i ∈ T` of `mark C (g i)`. -/
def hits (T C : Finset X) (g : Perm X) : ℝ := ∑ i ∈ T, mark C (g i)
/-- The filtered set `(T.filter fun i => g i ∈ C).image g` used by `HexOrder`. -/
def kept (T C : Finset X) (g : Perm X) := (T.filter fun i => g i ∈ C).image g

omit [Fintype X] in
lemma kept_card (T C : Finset X) (g : Perm X) : ((kept T C g).card : ℝ) = hits T C g := by
  simp only [kept, card_image_of_injective _ g.injective, hits, mark,← sum_filter,
    sum_const, nsmul_eq_mul, mul_one]

omit [Fintype X] in
lemma mark_sum (hc : C ⊆ Y) : (∑ z ∈ Y, mark C z) = (C.card : ℝ) := by
  simp only [mark,← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hc,
    sum_const, nsmul_eq_mul, mul_one]

omit [Fintype X] in
lemma mark_nn (C : Finset X) (z : X) : 0 ≤ mark C z := by unfold mark; split <;> norm_num

theorem Sample.first (s : Sample U Y ε w) (ht : T ⊆ U) (hc : C ⊆ Y) (hn : 0 < (Y.card : ℝ))
    (hm : Y.card * μ = (T.card : ℝ) * C.card) :
    (1-ε) * μ ≤ avg w (hits T C) ∧ avg w (hits T C) ≤ (1 + ε) * μ := by
  have h (i : X) (hi : i ∈ T) := s.single (ht hi) (mark C) (mark_nn C)
  simp only [mark_sum hc] at h
  have hsum := avg_sum w T (fun i g => mark C (g i))
  change avg w (hits T C) = _ at hsum
  rw [hsum]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_left_comm (Y.card : ℝ) (1-ε), hm, mul_sum]
    have he := sum_le_sum (s:=T) fun i hi => (h i hi).1
    rw [sum_const, nsmul_eq_mul] at he
    linarith only [he]
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_left_comm (Y.card : ℝ) (1 + ε), hm, mul_sum]
    have he := sum_le_sum (s:=T) fun i hi => (h i hi).2
    rw [sum_const, nsmul_eq_mul] at he
    linarith only [he]

lemma Sample.hit_pair (s : Sample U Y ε w) (he : 0 ≤ ε) (hn : 1 < (Y.card : ℝ))
    (hc : C ⊆ Y) (hi : i ∈ U) (hj : j ∈ U) :
    avg w (fun g => mark C (g i) * mark C (g j)) ≤
      (if i = j then avg w (fun g => mark C (g i)) else 0) +
      (1 + ε) * (C.card : ℝ) ^ 2 / (Y.card * ((Y.card : ℝ)-1)) := by
  have hn' := sub_pos.mpr hn
  have hN : 0 < (Y.card : ℝ) * ((Y.card : ℝ)-1) := mul_pos (zero_lt_one.trans hn) hn'
  by_cases h : i = j
  · subst j
    have hm (z : X) : mark C z * mark C z = mark C z := by unfold mark; split <;> simp
    simp only [hm,↓reduceIte]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right h, zero_add, le_div_iff₀ hN, mul_comm]
  let F := fun z t => if z = t then (0 : ℝ) else mark C z * mark C t
  have hf (z t) : 0 ≤ F z t := by
    unfold F
    split
    · exact le_rfl
    · exact mul_nonneg (mark_nn _ _) (mark_nn _ _)
  have hh := (s.pair hi hj h F hf (by intro z; simp [F])).2
  have heq (g : Perm X) : F (g i) (g j) = mark C (g i) * mark C (g j) :=
    ite_eq_right (g.injective.ne h)
  simp only [heq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ z ∈ Y, ∑ t ∈ Y, mark C z * mark C t := by
      refine sum_le_sum fun z _ => sum_le_sum fun t _ => ?_
      unfold F
      split
      · exact mul_nonneg (mark_nn _ _) (mark_nn _ _)
      · exact le_rfl
    _ = _ := by rw [← sum_mul_sum, mark_sum hc, sq]

theorem Sample.second (s : Sample U Y ε w) (he : 0 ≤ ε) (hn : 1 < (Y.card : ℝ))
    (ht : T ⊆ U) (hc : C ⊆ Y) (hm : Y.card * μ = (T.card : ℝ) * C.card) :
    avg w (fun g => hits T C g ^ 2) ≤ avg w (hits T C) +
      ((1 + ε) * (Y.card : ℝ) / ((Y.card : ℝ)-1)) * μ ^ 2 := by
  have h' := zero_lt_one.trans hn
  have hp := sub_pos.mpr hn
  have h := sum_le_sum (s:=T) fun i hi => sum_le_sum (s:=T) fun j hj =>
    s.hit_pair he hn hc (ht hi) (ht hj)
  simp only [sum_add_distrib, sum_ite_eq] at h
  rw [show (fun g => hits T C g ^ 2) = fun g => ∑ i ∈ T, ∑ j ∈ T,
        mark C (g i) * mark C (g j) by simp only [hits, sq, sum_mul_sum]]
  rw [show avg w (hits T C) = ∑ i ∈ T, avg w (fun g => mark C (g i)) from
    avg_sum w T (fun i g => mark C (g i))]
  simp only [avg_sum]
  refine h.trans_eq ?_
  rw [sum_congr rfl (show ∀ i ∈ T, (if i ∈ T then avg w (fun g => mark C (g i)) else 0) =
    avg w (fun g => mark C (g i)) from fun i hi => ite_eq_left hi)]
  simp only [sum_const, nsmul_eq_mul]
  congr 1
  field_simp
  linarith only [congrArg (fun x => x ^ 2) hm]

end
end HexOrder

end

-- HexOrderRatios.lean
section

/-! # A common numerical invariant for the fixed set and the variance -/
namespace HexOrder
open Real
noncomputable section

/-- The rate given by `min (19 / 20) (4 / ((k : ℝ) + 1))`. -/
def rate (k : ℕ) : ℝ := min (19 / 20) (4 / ((k : ℝ) + 1))

lemma rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

lemma rate_le (k : ℕ) : rate k ≤ 19 / 20 := min_le_left _ _

lemma rate_product (k : ℕ) : rate k * ((k : ℝ) + 1) ≤ 4 :=
  (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp (min_le_right _ _)

theorem rate_power {n k f : ℕ} (hu : n < (k + 1) ^ 2 * f) :
    (rate k) ^ 130 * (n : ℝ) ≤ (f : ℝ) / 8 := by
  have h₀ := rate_pos k
  have h₁ : rate k ^ 128 ≤ 1 / 128 :=
    (pow_le_pow_left₀ h₀.le (rate_le _) _).trans (by norm_num)
  have h₂ : rate k ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ 16 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (rate_product k) 2).trans (by norm_num)
  have h₃ : (n : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * f := by exact_mod_cast hu.le
  calc
    _ ≤ rate k ^ 130 * (((k : ℝ) + 1) ^ 2 * f) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = rate k ^ 128 * (rate k ^ 2 * ((k : ℝ) + 1) ^ 2) * f := by
      rw [show (130 : ℕ) = 128 + 2 from rfl, pow_add]
      ring
    _ ≤ 1 / 128 * 16 * (f : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The diagonal of the exponent average costs one term, and each
off-diagonal costs at most k f/N plus the two-coordinate error. -/
theorem rate_bound {n k f : ℕ} {N : ℝ} (hn : 100000000 ≤ n)
    (hN : N = (n : ℝ) - 2) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (h₁ : k ^ 2 * f ≤ n) (h₂ : 2 * f ≤ n) :
    1 + k * ((k : ℝ) * f / N) + ((k : ℝ) + 1) * (2 * (1 / (n : ℝ))) ≤
      ((k : ℝ) + 1) * (9 / 10 * rate k) := by
  have hn' : (100000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith only [hn']
  have hN' : 0 < N := by linarith only [hN, hn']
  have ht : (k : ℝ) ^ 2 * f ≤ n := by exact_mod_cast h₁
  have ht' : (k : ℝ) ^ 2 ≤ n := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.zero_le _) hf).trans h₁
  have hε : ((k : ℝ) + 1) * (2 * (1 / (n : ℝ))) ≤ 1 / 20 := by
    rw [← mul_div_assoc, mul_one,← mul_div_assoc, div_le_iff₀ hn₀]
    linarith only [ht', hn', sq_nonneg ((k : ℝ)-40)]
  have hb : (k : ℝ) * ((k : ℝ) * f / N) ≤ 11 / 10 := by
    rw [← mul_div_assoc, div_le_iff₀ hN']
    linarith only [hN, ht, hn']
  unfold rate
  rw [← mul_assoc ((k : ℝ) + 1) (9 / 10 : ℝ)]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · by_cases h : k = 1
    · subst k
      have h₂' : 2 * (f : ℝ) ≤ n := by exact_mod_cast h₂
      have hs : (f : ℝ) / N ≤ 3 / 5 := by
        rw [div_le_iff₀ hN']
        linarith only [hN, hn', h₂']
      norm_num at hε ⊢
      linarith only [hs, hε]
    have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    linarith only [hε, hb, hk₂]
  · rw [mul_right_comm _ (9 / 10 : ℝ), mul_div_cancel₀ _ (by positivity)]
    linarith only [hb, hε]

end
end HexOrder

end

-- HexOrderSelect.lean
section

/-! # Selecting a permutation with large overlap and small energy -/
namespace HexOrder
open Finset Equiv
noncomputable section

lemma scatter {ε N μ M A B : ℝ} (he : ε ≤ 1 / 100000) (hN : 100000 ≤ N)
    (hm : 1000 ≤ μ) (ht : |M - 1| ≤ ε)
    (h₁ : (1 - ε) * μ ≤ A ∧ A ≤ (1 + ε) * μ)
    (h₂ : B ≤ A + (1 + ε) * N / (N - 1) * μ ^ 2) :
    B - 2 * μ * A + M * μ ^ 2 ≤ μ ^ 2 / 200 := by
  have hp : 0 ≤ μ := by linarith only [hm]
  have h₃ : (1 + ε) * N / (N-1) ≤ 1001 / 1000 := by
    rw [div_le_iff₀ (by linarith only [hN])]
    linarith only [hN, mul_le_mul_of_nonneg_right he (by linarith only [hN] : 0 ≤ N)]
  have h₄ : M ≤ 1 + 1 / 100000 := by linarith only [he, (abs_le.mp ht).2]
  have h₅ : 99999 / 100000 * μ ≤ A := by
    linarith only [h₁.1, mul_le_mul_of_nonneg_right he hp]
  have h₆ : A ≤ 2 * μ := by
    linarith only [h₁.2, mul_le_mul_of_nonneg_right he hp, hp]
  linarith only [h₂, h₆, mul_le_mul_of_nonneg_right h₃ (sq_nonneg μ),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg μ), mul_le_mul_of_nonneg_right h₅ hp,
    mul_le_mul_of_nonneg_right hm hp, hp]

variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {ε μ H : ℝ} {w : Perm X → ℝ}

theorem Sample.select (s : Sample U Y ε w) (he : ε ≤ 1 / 100000)
    (hn : 100000 ≤ (Y.card : ℝ)) (hm : 1000 ≤ μ)
    (F G : Perm X → ℝ) (hg : ∀ g, 0 ≤ G g) (hH : 0 ≤ H)
    (h₁ : (1 - ε) * μ ≤ avg w F ∧ avg w F ≤ (1 + ε) * μ)
    (h₂ : avg w (fun g => (F g) ^ 2) ≤ avg w F +
      ((1 + ε) * (Y.card : ℝ) / ((Y.card : ℝ) - 1)) * μ ^ 2)
    (h₃ : avg w G ≤ 9 / 10 * H) :
    ∃ g, w g ≠ 0 ∧ μ / 2 ≤ F g ∧ G g ≤ H := by
  let A := univ.filter fun g => w g ≠ 0 ∧ μ / 2 ≤ F g
  have hp : 0 < μ := by linarith only [hm]
  have hd : avg w (fun g => (F g - μ) ^ 2) ≤ μ ^ 2 / 200 := by
    have hfun : (fun g => (F g - μ) ^ 2) =
        fun g => (F g) ^ 2 - 2 * μ * F g + μ ^ 2 := by funext g; ring
    rw [hfun, avg_add, avg_sub, avg_mul, avg_const]
    exact scatter he hn hm s.total h₁ h₂
  have hl : (∑ g, w g) * μ ^ 2 ≤ (∑ g ∈ A, w g) * μ ^ 2 +
      4 * avg w (fun g => (F g - μ) ^ 2) := by
    rw [show (∑ g ∈ A, w g) = ∑ g, if w g ≠ 0 ∧ μ / 2 ≤ F g then w g else 0 from sum_filter _ _]
    rw [sum_mul, sum_mul, avg, mul_sum,← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have hw := s.nonneg g
    by_cases h : w g = 0
    · simp [h]
    by_cases ha : μ / 2 ≤ F g
    · rw [ite_eq_left (And.intro h ha)]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right (fun hh => ha hh.2), zero_mul, zero_add]
    have hx := pow_le_pow_left₀ (by positivity : 0 ≤ μ / 2)
      (show μ / 2 ≤ μ-F g by linarith only [lt_of_not_ge ha]) 2
    linarith only [mul_le_mul_of_nonneg_left hx hw]
  have hmass : 9 / 10 ≤ ∑ g ∈ A, w g := by
    have htot : 99 / 100 ≤ ∑ g, w g := by linarith only [he, (abs_le.mp s.total).1]
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [hl, hd, mul_le_mul_of_nonneg_right htot (sq_nonneg μ), sq_nonneg μ]
  have hne : A.Nonempty := by
    by_contra! hh
    rw [hh, sum_empty] at hmass
    norm_num at hmass
  by_contra! hu
  have hs : (∑ g ∈ A, w g * H) < ∑ g ∈ A, w g * G g := by
    apply sum_lt_sum_of_nonempty hne
    intro g h
    obtain ⟨hw, hf⟩ := (mem_filter.mp h).2
    exact mul_lt_mul_of_pos_left (hu g hw hf) (lt_of_le_of_ne (s.nonneg g) hw.symm)
  rw [← sum_mul] at hs
  have ha : (∑ g ∈ A, w g * G g) ≤ avg w G :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => mul_nonneg (s.nonneg g) (hg g)
  exact hs.not_ge (ha.trans (h₃.trans (mul_le_mul_of_nonneg_right hmass hH)))

end
end HexOrder

end

-- HexOrderSieveBound.lean
section

/-! # The sieve estimate (30) on real intervals

The only restriction on the length of the interval is X ≥ y. -/
namespace HexOrder.Sieve
open Finset Real

open scoped Classical in
theorem half_log {z : ℕ} (hz : 2 ≤ z) : (1 : ℝ) / 2 ≤ log z := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [log_inv] at h
  have ht : (2 : ℝ) ≤ z := by exact_mod_cast hz
  norm_num at h
  linarith only [h, log_le_log (by norm_num) ht]

open scoped Classical in
theorem smooth_bound {z y : ℕ} (hz : 2 ≤ z) :
    H (A y z y) ≤ 20 * log z := by
  let U := A y z y
  have hu (a : ℕ) (ha : a ∈ U) : 0 < a := (mem_Icc.mp (subset ha)).1
  have hs (a : ℕ) (ha : a ∈ U) (p : ℕ) (hp : p.Prime) (hd : p ∣ a) : p ≤ z := by
    have hpy := (Nat.le_of_dvd (hu a ha) hd).trans (mem_Icc.mp (subset ha)).2
    exact le_of_not_gt fun h => (mem_filter.mp ha).2 p hp h.le hpy hd
  have h₁ := smooth_log hz hu down hs
  let T := U.filter fun a => z ^ 8 < a
  have h₂ : (8 * log z) * H T ≤ 4 * H U * log z := by
    calc
      _ = ∑ m ∈ T, 8 * log z * (m : ℝ)⁻¹ := by rw [H, mul_sum]
      _ ≤ ∑ m ∈ T, log m * (m : ℝ)⁻¹ := by
        refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr (by omega)
        have ht : z ^ 8 ≤ m := (mem_filter.mp hm).2.le
        have hl := Real.log_le_log (by positivity : (0 : ℝ) < (z : ℝ) ^ 8)
          (by exact_mod_cast ht : (z : ℝ) ^ 8 ≤ m)
        rw [Real.log_pow] at hl
        simpa using hl
      _ ≤ ∑ m ∈ U, log m * (m : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _ =>
          mul_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ m from hu m hm))) (by positivity)
      _ ≤ _ := h₁
  have hl := half_log hz
  have h₃ : 2 * H T ≤ H U := by
    apply le_of_mul_le_mul_right _ (by linarith only [hl] : 0 < 4 * log z)
    linarith only [h₂]
  have hsub : U \ T ⊆ Icc 1 (z ^ 8) := by
    intro a ha
    obtain ⟨ha, ht⟩ := mem_sdiff.mp ha
    exact mem_Icc.mpr ⟨hu a ha, le_of_not_gt fun h => ht (mem_filter.mpr ⟨ha, h⟩)⟩
  have h₄ : H (U \ T) ≤ 1 + 8 * log z := by
    calc
      _ ≤ H (Icc 1 (z ^ 8)) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (harmonic (z ^ 8) : ℝ) := harmonic_real _
      _ ≤ 1 + log ((z ^ 8 : ℕ) : ℝ) := harmonic_le_one_add_log _
      _ = _ := by rw [Nat.cast_pow, Real.log_pow]; norm_num
  have he : H (U \ T) + H T = H U :=
    sum_sdiff (show T ⊆ U by exact filter_subset _ _)
  change H U ≤ _
  linarith only [he, h₃, h₄, hl]

open scoped Classical in
theorem card_bound {X z y : ℕ} (hz : 2 ≤ z) (hy : 2 ≤ y) (hxy : y ≤ X) :
    ((A X z y).card : ℝ) * log ((y + 1 : ℕ) : ℝ) ≤ 640 * (X : ℝ) * log z := by
  have hx : 2 ≤ X := hy.trans hxy
  have hp : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hpy : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  have he := half_log hx
  have hl : 0 < log X := by linarith only [he]
  have hlow : log ((y + 1 : ℕ) : ℝ) ≤ H (Icc 1 y) := by
    rw [harmonic_real]
    exact log_add_one_le_harmonic _
  have hup : H (Icc 1 (X * y)) ≤ 4 * log X := by
    rw [harmonic_real]
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_mul, log_mul hp.ne' hpy.ne']
    linarith only [he, log_le_log hpy (show (y : ℝ) ≤ X by exact_mod_cast hxy)]
  have htr := transfer X z y
  have hsmall := smooth_bound (y := y) hz
  have hc : ((A X z y).card : ℝ) * log X ≤ 8 * (X : ℝ) * H (A X z y) := by
    refine (count subset down (by omega : 0 < X)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) hp.le) (H_nonneg _)
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ ((A X z y).card : ℝ) * H (Icc 1 y) * log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by positivity)) hl.le
    _ = ((A X z y).card : ℝ) * log X * H (Icc 1 y) := by ring
    _ ≤ 8 * X * H (A X z y) * H (Icc 1 y) :=
      mul_le_mul_of_nonneg_right hc (H_nonneg _)
    _ = 8 * X * (H (A X z y) * H (Icc 1 y)) := by ring
    _ ≤ 8 * X * (4 * log X * (20 * log z)) :=
      mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul hup hsmall (H_nonneg _) (by positivity)))
        (by positivity)
    _ = _ := by ring

open scoped Classical in
theorem sieve (x y z : ℝ) (hxy : y ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    (((Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p : ℝ) ≤ y →
      ¬ p ∣ m).card : ℝ) ≤ 640 * x * log (2 * z) / log y := by
  have he : ((Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p : ℝ) ≤ y →
      ¬ p ∣ m) = A ⌊x⌋₊ ⌈z⌉₊ ⌊y⌋₊ := by
    ext m
    simp only [A, Good, mem_filter, Nat.ceil_le, Nat.le_floor_iff (by linarith : 0 ≤ y)]
  have hl : 0 < log y := log_pos (by linarith)
  have hz' : 2 ≤ ⌈z⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ ⌈z⌉₊ from hz.trans (Nat.le_ceil _))
  have hy' : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  rw [he, le_div_iff₀ hl]
  have h := card_bound hz' hy' (Nat.floor_mono hxy)
  refine le_trans ?_ (h.trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le)) (by positivity)
  · have hc : (⌈z⌉₊:ℝ) ≤ 2 * z := by
      linarith only [hz, Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]
    have hc' : (1 : ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast (show 1 ≤ ⌈z⌉₊ by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
      (log_le_log (by linarith only [hc']) hc) (log_nonneg hc') (by linarith)

end HexOrder.Sieve

end

-- HexOrderSieveTop.lean
section

/-! # Counting entries with a specified large prime factor

Split at 2z and absorb the remaining geometric tail inductively. No
partition into dyadic intervals is needed by callers. -/
namespace HexOrder.Sieve
open Finset Real
noncomputable section

open scoped Classical in
/--
The filtered set `(Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p : ℝ) ≤ y → ¬p ∣
m` used by `Sieve`.
-/
def free (x y z : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p : ℝ) ≤ y → ¬p ∣ m

open scoped Classical in
theorem free_bound {x y z : ℝ} (hxy : y ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    ((free x y z).card : ℝ) * log y ≤ 640 * x * log (2 * z) :=
  (le_div_iff₀ (log_pos (by linarith : 1 < y))).mp (sieve x y z hxy hy hz)

variable {x y z : ℝ} {r : ℕ} {T : Finset ℕ} {a p : ℕ → ℕ}

open scoped Classical in
/-- Each d has a factorization a(d)p(d). The maximality condition
says a(d) has no factor in the interval strictly above p(d). -/
def TopFactor (x y z : ℝ) (a p : ℕ → ℕ) (d : ℕ) : Prop :=
  1 ≤ a d ∧ d = a d * p d ∧ (d : ℝ) ≤ x ∧ z ≤ p d ∧ (p d : ℝ) ≤ y ∧
    ∀ q : ℕ, q.Prime → (p d : ℝ) < q → (q : ℝ) ≤ y → ¬q ∣ a d

open scoped Classical in
theorem low_part (hy : 2 ≤ y) (hz : 2 ≤ z) (hzy : z ≤ y) (hx : y * y ≤ x)
    (hc : ∀ d ∈ T, TopFactor x y z a p d)
    (hr : ∀ b : ℕ, (T.filter fun d => a d = b).card ≤ r) :
    ((T.filter fun d => (p d : ℝ) < 2 * z).card : ℝ) * log y ≤
      (r : ℝ) * (640 * (x / z) * log (4 * z)) := by
  have hz' : 0 < z := by linarith
  let S := T.filter fun d => (p d : ℝ) < 2 * z
  have ha (d : ℕ) (hd : d ∈ S) : a d ∈ free (x / z) y (2 * z) := by
    obtain ⟨hd, hp⟩ := mem_filter.mp hd
    obtain ⟨h₁, h₂, h₃, h₄, _, h₆⟩ := hc d hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁, Nat.le_floor ((le_div_iff₀ hz').mpr ?_)⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul _ _).symm.le.trans ((congrArg Nat.cast h₂.symm).le.trans h₃))
    · exact fun q hq hqz hqy => h₆ q hq (hp.trans_le hqz) hqy
  have h₁ : S.card ≤ r * (free (x / z) y (2 * z)).card :=
    card_le_mul_card_image_of_maps_to ha r fun b _ =>
      le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hr b)
  have hy' : y ≤ x / z :=
    (le_div_iff₀ hz').mpr ((mul_le_mul_of_nonneg_left hzy (by linarith)).trans hx)
  have h₂ := free_bound hy' hy (by linarith : 2 ≤ 2 * z)
  rw [show 2 * (2 * z) = 4 * z by ring] at h₂
  refine le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast h₁ : (S.card : ℝ) ≤ (r : ℝ) * (free (x / z) y (2 * z)).card)
    (log_nonneg (by linarith : 1 ≤ y))) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r)

open scoped Classical in
theorem top_bound (hy : 2 ≤ y) (hz : 2 ≤ z) (hx : y * y ≤ x)
    (hc : ∀ d ∈ T, TopFactor x y z a p d)
    (hr : ∀ b : ℕ, (T.filter fun d => a d = b).card ≤ r) :
    (T.card : ℝ) * log y ≤ 2560 * r * (x / z) * log (4 * z) := by
  have hx' : 0 ≤ x := (mul_self_nonneg _).trans hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt y (by norm_num : (1 : ℝ) < 2)
  have hb : y < 2 ^ k * z := hk.trans_le (le_mul_of_one_le_right (by positivity) (by linarith))
  clear hk
  induction k generalizing z T with
  | zero =>
    have he : T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      obtain ⟨_, _, _, h₁, h₂, _⟩ := hc d hd
      rw [pow_zero, one_mul] at hb
      exact hb.not_ge (h₁.trans h₂)
    rw [he, card_empty, Nat.cast_zero, zero_mul]
    have : 0 < z := by linarith
    exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  | succ k ih =>
    have hz' : 0 < z := by linarith
    by_cases hzy : z ≤ y
    swap
    · have he : T = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
        obtain ⟨_, _, _, h₁, h₂, _⟩ := hc d hd
        exact hzy (h₁.trans h₂)
      rw [he, card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
    let U := T.filter fun d => ¬(p d : ℝ) < 2 * z
    have hu (d : ℕ) (hd : d ∈ U) : TopFactor x y (2 * z) a p d := by
      obtain ⟨hd, hd'⟩ := mem_filter.mp hd
      obtain ⟨h₁, h₂, h₃, _, h₅, h₆⟩ := hc d hd
      exact ⟨h₁, h₂, h₃, le_of_not_gt hd', h₅, h₆⟩
    have hv (b : ℕ) : (U.filter fun d => a d = b).card ≤ r :=
      le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hr b)
    rw [pow_succ, mul_assoc] at hb
    have hh := ih (by linarith : 2 ≤ 2 * z) hu hv hb
    have hl := low_part hy hz hzy hx hc hr
    have hlog : log (4 * (2 * z)) ≤ 3 / 2 * log (4 * z) := by
      have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
        (by linarith : (2 : ℝ) ^ 2 ≤ 4 * z)
      rw [log_pow] at ht
      rw [show 4 * (2 * z) = 2 * (4 * z) by ring, log_mul (by norm_num) (by positivity)]
      push_cast at ht
      linarith only [ht]
    have hc' := hh.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have hf := card_filter_add_card_filter_not (s := T) (fun d => (p d : ℝ) < 2 * z)
    rw [← hf, Nat.cast_add, add_mul]
    refine (add_le_add hl hc').trans_eq ?_
    field_simp
    ring

end
end HexOrder.Sieve

end

end BabaiDiameter

namespace BabaiDiameter

-- HexSymGenerators.lean
section

/-! # Generators for the even permutations

Maintain the product of the letters already read as a representative of
length at most one times a product of short even words. The representative
may vary at every step. This also works when no odd permutation exists. -/
namespace HexSym
open Equiv WordBall
open scoped Pointwise
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

/--
The filtered set `by classical exact (ball (S ∪ S⁻¹) 3).filter (fun g => g ∈ alternatingGroup
V)` used by `HexSym`.
-/
def evenLetters (S : Finset (Perm V)) : Finset (Perm V) := by
  classical
  exact (ball (S ∪ S⁻¹) 3).filter (fun g => g ∈ alternatingGroup V)

theorem mem_evenLetters {g : Perm V} :
    g ∈ evenLetters S ↔ g ∈ ball (S ∪ S⁻¹) 3 ∧ g ∈ alternatingGroup V :=
  by classical simp [evenLetters]

lemma pair_rep {a b : Perm V} (ha : a ∈ ball S 1) (hb : b ∈ ball S 1) :
    ∃ c ∈ ball S 1, Perm.sign c = Perm.sign (a * b) := by
  rw [map_mul]
  rcases Int.units_eq_one_or (Perm.sign a) with he|he
  · exact ⟨b, hb, by rw [he, one_mul]⟩
  rcases Int.units_eq_one_or (Perm.sign b) with hf|hf
  · exact ⟨a, ha, by rw [hf, mul_one]⟩
  exact ⟨1, one_mem _ _, by rw [map_one, he, hf, neg_mul_neg, one_mul]⟩

lemma split_word (l : List (Perm V)) (hl : ∀ a ∈ l, a ∈ S ∪ S⁻¹) :
    ∃ c ∈ ball (S ∪ S⁻¹) 1, c⁻¹ * l.prod ∈ Subgroup.closure (evenLetters S : Set (Perm V)) := by
  induction l with
  | nil => exact ⟨1, one_mem _ _, by simp⟩
  | cons a l ih =>
    obtain ⟨b, hb, hu⟩ := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha : a ∈ ball (S ∪ S⁻¹) 1 :=
      mem_ball.mpr ⟨[a], fun x hx => (List.mem_singleton.mp hx).symm ▸ hl a List.mem_cons_self,
        le_rfl, by simp⟩
    obtain ⟨c, hc, he⟩ := pair_rep ha hb
    have hm : c⁻¹ * (a * b) ∈ evenLetters S := by
      refine mem_evenLetters.mpr ⟨WordBall.mul_mem
        (WordBall.inv_mem (Diameter.symmetric S) hc) (WordBall.mul_mem ha hb),?_⟩
      rw [Perm.mem_alternatingGroup, map_mul, map_inv, he, inv_mul_cancel]
    refine ⟨c, hc,?_⟩
    have hh := (Subgroup.closure (evenLetters S : Set (Perm V))).mul_mem
      (Subgroup.subset_closure hm) hu
    rwa [List.prod_cons,← show c⁻¹ * (a * b) * (b⁻¹ * l.prod) = c⁻¹ * (a * l.prod) by
      rw [mul_assoc, mul_assoc, mul_inv_cancel_left]]

theorem representative (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) (g : Perm V) :
    ∃ c ∈ ball (S ∪ S⁻¹) 1, c⁻¹ * g ∈ Subgroup.closure (evenLetters S : Set (Perm V)) := by
  have hg := GroupGrowth.short (Diameter.symmetric S) ((Diameter.closure_symmetric S).trans hS) g
  obtain ⟨l, hl, _, rfl⟩ := GroupGrowth.mem_words.mp hg
  exact split_word l hl

theorem generate (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    Subgroup.closure (evenLetters S : Set (Perm V)) = alternatingGroup V := by
  have hle : Subgroup.closure (evenLetters S : Set (Perm V)) ≤ alternatingGroup V :=
    (Subgroup.closure_le _).mpr (fun _ hg => (mem_evenLetters.mp hg).2)
  refine le_antisymm hle ?_
  intro g hg
  obtain ⟨c, hc, hu⟩ := representative hS g
  have he : c ∈ alternatingGroup V := by
    have h := (alternatingGroup V).mul_mem hg ((alternatingGroup V).inv_mem (hle hu))
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h
  have hm := mem_evenLetters.mpr ⟨ball_mono (by decide : 1 ≤ 3) hc, he⟩
  have hh := (Subgroup.closure (evenLetters S : Set (Perm V))).mul_mem
    (Subgroup.subset_closure hm) hu
  rwa [mul_inv_cancel_left] at hh

end
end HexSym

end

-- HexSymWords.lean
section

/-! # The diameter reduction for words

A word of length W in the new generators and their inverses has length
at most 3W in the old ones. One extra generator handles the other coset. -/
namespace HexSym
open Equiv WordBall
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {W : ℕ} {g : Perm V}

lemma expand_letter (hg : g ∈ evenLetters S ∪ (evenLetters S)⁻¹) :
    g ∈ ball (S ∪ S⁻¹) 3 := by
  rcases Finset.mem_union.mp hg with h|h
  · exact (mem_evenLetters.mp h).1
  obtain ⟨a, ha, rfl⟩ := Finset.mem_inv.mp h
  exact WordBall.inv_mem (Diameter.symmetric S) (mem_evenLetters.mp ha).1

theorem expand_word (hg : g ∈ ball (evenLetters S ∪ (evenLetters S)⁻¹) W) :
    g ∈ ball (S ∪ S⁻¹) (3 * W) := by
  obtain ⟨l, hl, hk, rfl⟩ := mem_ball.mp hg
  apply WordBall.ball_mono (Nat.mul_le_mul_left 3 hk)
  clear hk hg
  induction l with
  | nil => exact one_mem _ _
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, Nat.mul_succ, add_comm]
    exact WordBall.mul_mem (expand_letter (hl a List.mem_cons_self))
      (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

/-- It suffices to know an upper bound for this particular generating set
of even permutations. -/
theorem reduce_words (hS : Subgroup.closure (S : Set (Perm V)) = ⊤)
    (hA : ∀ a ∈ alternatingGroup V, a ∈ ball (evenLetters S ∪ (evenLetters S)⁻¹) W)
    (g : Perm V) : g ∈ ball (S ∪ S⁻¹) (3 * W + 1) := by
  obtain ⟨c, hc, hu⟩ := representative hS g
  rw [generate hS] at hu
  have h := WordBall.mul_mem hc (expand_word (hA _ hu))
  rwa [mul_inv_cancel_left, add_comm] at h

end HexSym

end

-- HexTimes.lean
section

/-! # A quadratic comparison needs only doubly logarithmically many scales

Use a backwards list of block lengths. If the comparison fails, the
rescaled top variance 2 L a is at least squared at each step.
-/
namespace Hexagon
open Real
noncomputable section

/-- The stages given by `⌈4 * log (2 + log L)⌉₊`. -/
def stages (L : ℝ) := ⌈4 * log (2 + log L)⌉₊

end
end Hexagon

end

-- HexBatchAverage.lean
section

/-! # The size and transport cost of a union of sampled graphs -/
namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    {q : ℕ} {d a : ℝ} {p : Prob V}
    {G : Fin q → (J → V) → Edges V}

/-- The batch given by `join (fun i => G i P)`. -/
def batch (G : Fin q → (J → V) → Edges V) (P : J → V) : Edges V := join (fun i => G i P)

theorem batch_mass [Nonempty V]
    (hm : ∀ i, (1 - 10 * a) * Fintype.card V * d ≤ avg fun P => ((G i P).card : ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4 * d ^ 2) :
    (1-10 * a) * Fintype.card V * (q * d) - 4 * (q * d) ^ 2 ≤
      avg fun P => ((batch G P).card : ℝ) := by
  let c (P : J → V) (i j : Fin q) := if i = j then 0 else hit (G i P) (G j P)
  have h (P : J → V) :
      ∑ i, ((G i P).card : ℝ) ≤ (batch G P).card + ∑ i, ∑ j, c P i j :=
    join_lower (fun i => G i P)
  have hu := avg_mono h
  rw [avg_sum, avg_add, avg_sum] at hu
  have hi (i : Fin q) : avg (fun P => ∑ j, c P i j) ≤ (q : ℝ) * (4 * d ^ 2) := by
    rw [avg_sum]
    have ht (j : Fin q) : avg (fun P => c P i j) ≤ 4 * d ^ 2 := by
      by_cases he : i = j
      · simp only [c, he,↓reduceIte, avg_const]
        positivity
      · simpa only [c, he,↓reduceIte] using ho i j he
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => ht j)
  have h₁ := sum_le_sum (s:=univ) (fun i _ => hm i)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => hi i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁ h₂
  linarith only [hu, h₁, h₂]

theorem batch_error (he : ∀ i, disturbance (G i) p ≤ 1000 * a ^ 9 * Fintype.card V * d) :
    disturbance (batch G) p ≤ 1000 * a ^ 9 * Fintype.card V * (q * d) := by
  have h (P : J → V) :
      p.E (fun g => ∑ z, rowChange (batch G P) (batch G (g ∘ P)) g z) ≤
      ∑ i, p.E (fun g => ∑ z, rowChange (G i P) (G i (g ∘ P)) g z) := by
    unfold Prob.E
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    unfold rowChange
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun x _ => join_lipschitz (fun i => G i P)
      (fun i => G i (g ∘ P)) (z, x) (g z, g x)
  have hu := avg_mono h
  rw [avg_sum] at hu
  refine hu.trans ?_
  have hh := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  exact hh.trans_eq (by ring)

theorem assemble [Nonempty V] {ξ ν : Prob V}
    (hr : ∀ i P, rowBound (G i P) d) (hc : ∀ i P x, col (G i P) x ≤ d)
    (hm : ∀ i, (1 - 10 * a) * Fintype.card V * d ≤ avg fun P => ((G i P).card : ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4 * d ^ 2)
    (hξ : ∀ i, disturbance (G i) ξ ≤ 1000 * a ^ 9 * Fintype.card V * d)
    (hν : ∀ i, disturbance (G i) ν ≤ 1000 * a ^ 9 * Fintype.card V * d) :
    Quality (batch G) a (q * d) ξ ν := by
  have h (P : J → V) : rowBound (batch G P) (q * d) ∧ ∀ x, col (batch G P) x ≤ q * d := by
    simpa only [batch, Fintype.card_fin] using join_degrees (fun i => G i P)
      (fun i => hr i P) (fun i => hc i P)
  exact ⟨fun P => (h P).1, fun P => (h P).2, batch_mass hm ho, batch_error hξ, batch_error hν⟩

end
end Hexagon.Batch

end

-- HexBlockGain.lean
section

/-! # Expected size of a neighbourhood

Apply the earlier two-point occupancy bound to the union graph
and the empty graph. All collisions among the lists were already
paid for in the lower bound for the size of the union. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V}

/-- The bill given by `10 * a * t * d + 11 * (t * d) ^ 2 / n`. -/
def bill (n d t a : ℝ) := 10 * a * t * d + 11 * (t * d) ^ 2 / n

lemma bill_bound {n s : ℝ} (hn : 0 < n) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hs' : s ≤ t) :
    s * d-bill n d t a ≤
      s / n * ((1-10 * a) * n * d-4 * d ^ 2) - n * (2 * (s / n * d) ^ 2 + 5 * (1 / n ^ 2)) := by
  have hd' : 0 ≤ d := by linarith
  have ht' : 0 ≤ t := by linarith
  have h₁ : s * d ^ 2 ≤ (t * d) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h₂ : (s * d) ^ 2 ≤ (t * d) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by gcongr) _
  have h₃ : 1 ≤ (t * d) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ht hd)
  have h₄ := mul_le_mul_of_nonneg_left hs' (show 0 ≤ n * a * d by positivity)
  unfold bill
  field_simp
  linarith only [h₁, h₂, h₃, h₄]

lemma at_set [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ))) (U : Finset V) (hu : (U.card : ℝ) ≤ t) :
    U.card * d-bill (Fintype.card V) d t a ≤
      avg fun P => ξ.E fun g => ((nb (U.map g.toEmbedding) (A P)).card : ℝ) := by
  let n : ℝ := Fintype.card V
  let r := (U.card : ℝ) / n
  have hn' : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 ≤ r := by unfold r; positivity
  have hempty (x : V) : col ∅ x ≤ d := by simpa [col, bit] using (show 0 ≤ d by linarith)
  have hb (P : J → V) :
      r * ((A P).card : ℝ)-n * (2 * (r * d) ^ 2 + 5 * (1 / n ^ 2)) ≤
        ξ.E (fun g => ((nb (U.map g.toEmbedding) (A P)).card : ℝ)) := by
    simpa [overlap, bit, nb, r, n] using expected_size hn hξ U (h.col P) hempty
  have hh := avg_mono hb
  rw [avg_sub, avg_mul, avg_const] at hh
  exact (bill_bound hn' hd ht ha (Nat.cast_nonneg _) hu).trans
    ((sub_le_sub (mul_le_mul_of_nonneg_left h.mass hr) le_rfl).trans hh)

/-- The sum over `i` of `S.w i * ((S.U i).card : ℝ)`. -/
def amount (S : Scheme V) : ℝ := ∑ i, S.w i * ((S.U i).card : ℝ)

lemma nb_lipschitz {G : Finset (V × V)} (hr : rowBound G d)
    (U W : Finset V) (g : Perm V) (hd : 1 ≤ d) :
    ((nb (U.map g.toEmbedding) G).card : ℝ) ≤ (nb W G).card + 2 * d * setChange U W g := by
  have he : rowBound (∅ : Finset (V × V)) d :=
    fun _ => by simpa using (show (0 : ℝ) ≤ d by linarith)
  have h := expand_diff U W G ∅ g ((nb (U.map g.toEmbedding) G).card : ℝ) hr he
  change max (((nb (U.map g.toEmbedding) G).card : ℝ) - (nb W G).card) 0 ≤
    max (((nb (U.map g.toEmbedding) G).card : ℝ)-(nb (U.map g.toEmbedding) G).card) 0 + _ at h
  rw [sub_self, max_self, zero_add] at h
  linarith only [(le_max_left _ _).trans h]

theorem gain [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ)))
    (S : Scheme V) (hu : ∀ i, ((S.U i).card : ℝ) ≤ t) :
    amount S * d-bill (Fintype.card V) d t a ≤ amount (advance S A) + 2 * d * S.transport ξ := by
  let f (P : J → V) (U : Finset V) := ((nb U (A P)).card : ℝ)
  have h₁ (i : S.I) : (S.U i).card * d-bill (Fintype.card V) d t a ≤
      avg (fun P => ξ.E (fun g => f P (S.W i g))) +
        2 * d * ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
    have hf (P : J → V) :
        ξ.E (fun g => f P ((S.U i).map g.toEmbedding)) ≤
        ξ.E (fun g => f P (S.W i g)) + 2 * d * ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
      rw [← Prob.E_mul,← Scale.E_add]
      exact Scale.E_mono ξ (fun g => nb_lipschitz (h.row P) _ _ _ hd)
    have hh := avg_mono hf
    rw [avg_add, avg_const] at hh
    exact (at_set h hn hd ht ha hξ _ (hu i)).trans hh
  have h₂ (P : J → V) :
      ∑ i, S.w i * ξ.E (fun g => f P (S.W i g)) = ∑ i, S.w i * f P (S.U i) := by
    rw [Scale.mean_E S.w ξ (fun i g => f P (S.W i g))]
    simp_rw [S.distribution]
    exact ξ.E_const _
  have h₃ : ∑ i, S.w i * avg (fun P => ξ.E (fun g => f P (S.W i g))) = amount (advance S A) := by
    change _ = ∑ i : S.I × (J → V), Scale.drawOne S.w i * f i.2 (S.U i.1)
    simp_rw [← avg_mul]
    rw [← avg_sum]
    simp_rw [h₂]
    exact (Scale.drawOne_eq S.w (fun i P => f P (S.U i))).symm
  have hall := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)
  simp only [mul_sub, sum_sub_distrib, mul_add, sum_add_distrib,← mul_assoc,← sum_mul, S.total,
    one_mul] at hall
  rw [h₃] at hall
  refine hall.trans (add_le_add le_rfl (le_of_eq ?_))
  unfold Scheme.transport
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end
end Hexagon.Block

end

-- HexBlockMove.lean
section

/-! # Propagation of the upper bounds

One block costs exactly d times the preceding error, plus the cost
of changed edges at a point of the old set. Its inclusion probability
is bounded uniformly over points. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Four.Scale
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {G H : Finset (V × V)}

lemma occupied (U : Finset V) (G : Finset (V × V)) (x : V) :
    bit (nb U G) x ≤ ∑ z ∈ U, bit G (z, x) := by
  have h := expand_occupied x U G ∅
  rw [show incoming ∅ U 1 x = 0 by simp [incoming], Nat.cast_zero, add_zero] at h
  refine h.trans_eq ?_
  simp only [incoming, Perm.one_apply, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : (z, x) ∈ G <;> simp [bit, he]

lemma nb_size (U : Finset V) (h : rowBound G d) :
    ((nb U G).card : ℝ) ≤ (U.card : ℝ) * d := by
  rw [← bit_sum]
  refine (sum_le_sum (s:=univ) fun x _ => occupied U G x).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (s:=U) fun z _ => row_total h 1 z).trans_eq
    (by simp [sum_const])

lemma moved (U W : Finset V) (G : Finset (V × V)) (g : Perm V) (h : rowBound H d) :
    setChange (nb U G) (nb W H) g ≤
      (∑ z ∈ U, rowChange G H g z) + d * setChange U W g := by
  have hz (z : V) : rowChange G G 1 z = 0 := by simp [rowChange]
  refine le_trans ?_ (show (∑ x, |(incoming G U 1 x : ℝ)-incoming H W 1 (g x)|) ≤ _ by
    simpa only [hz, sum_const_zero, zero_add] using change_counts G G H U W 1 g h)
  refine sum_le_sum fun x _ => ?_
  have he (A : Finset (V × V)) (Y : Finset V) (v : V) :
      bit (nb Y A) v = if 0 < incoming A Y 1 v then 1 else 0 := by
    simp [bit, nb, mem_expandSet, show incoming ∅ Y 1 v = 0 by simp [incoming]]
  rw [he, he]
  generalize incoming G U 1 x = m
  generalize incoming H W 1 (g x) = n
  split_ifs with h₁ h₂ h₂
  · simpa only [sub_self, abs_zero] using abs_nonneg ((m : ℝ)-n)
  · rw [show n = 0 by omega]
    simpa using (show (1 : ℝ) ≤ m by exact_mod_cast h₁)
  · rw [show m = 0 by omega]
    simpa using (show (1 : ℝ) ≤ n by exact_mod_cast h₂)
  · simpa only [sub_self, abs_zero] using abs_nonneg ((m : ℝ)-n)

variable [Nonempty V]

theorem point (S : Scheme V) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ x, S.marginal x ≤ r) (hc : ∀ P x, col (A P) x ≤ d) (x : V) :
    (advance S A).marginal x ≤ r * d := by
  let f (i : S.I) (P : J → V) := bit (nb (S.U i) (A P)) x
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  change avg (fun P => ∑ i, S.w i * f i P) ≤ _
  refine avg_upper ?_
  rw [mul_comm]
  refine le_trans ?_ (show (∑ _P : J → V, r * d) ≤ _ by rw [sum_const, card_univ, nsmul_eq_mul])
  refine sum_le_sum fun P _ => ?_
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (occupied (S.U i) (A P) x) (S.nn i)) ?_
  exact (mean_mask S.w S.U hm (fun z => bit (A P) (z, x))
    (fun z => by unfold bit; split <;> norm_num)).trans (mul_le_mul_of_nonneg_left (hc P x) hr)

theorem transfer (S : Scheme V) {r : ℝ} (hm : ∀ x, S.marginal x ≤ r)
    (hc : ∀ P, rowBound (A P) d) (ρ : Prob V) :
    (advance S A).transport ρ ≤ r * disturbance A ρ + d * S.transport ρ := by
  let f (i : S.I) (P : J → V) := ρ.E (fun g =>
    setChange (nb (S.U i) (A P)) (nb (S.W i g) (A (g ∘ P))) g)
  let R (P : J → V) (g : Perm V) (z : V) := rowChange (A P) (A (g ∘ P)) g z
  have h (P : J → V) :
      ∑ i, S.w i * f i P ≤ r * ρ.E (fun g => ∑ z, R P g z) + d * S.transport ρ := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Scale.E_mono ρ (fun g => moved (S.U i) (S.W i g) (A P) g (hc (g ∘ P)))) (S.nn i)) ?_
    simp only [Scale.E_add, Prob.E_mul, mul_add, sum_add_distrib]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [mean_E S.w ρ (fun i g => ∑ z ∈ S.U i, R P g z),← Prob.E_mul]
      refine Scale.E_mono ρ fun g => ?_
      exact mean_mask S.w S.U hm _ (fun z => sum_nonneg fun _ _ => abs_nonneg _)
    · unfold Scheme.transport
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  have hh := avg_mono h
  rw [avg_add, avg_mul, avg_const] at hh
  exact hh

end
end Hexagon.Block

end

-- HexFactorBasic.lean
section

/-! # A rectangular polar factor with no rank hypothesis

The zero singular values can be retained. Using a contraction for
the polar part requires neither a choice of supplementary basis
nor an injectivity condition. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The index type represented by `Fin (finrank ℝ E)`. -/
abbrev Idx (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (finrank ℝ E)

/-- The diagonal given by `e.toBasis.constr ℝ (fun i => s i • e i)`. -/
def diag {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) : E →ₗ[ℝ] E :=
  e.toBasis.constr ℝ (fun i => s i • e i)

omit [FiniteDimensional ℝ E] in
lemma diag_val {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) :
    diag e s (e i) = s i • e i := by
  exact e.toBasis.constr_basis ℝ (fun j => s j • e j) i

omit [FiniteDimensional ℝ E] in
lemma diag_entry {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) (x : E) :
    ⟪e i, diag e s x⟫ = s i * ⟪e i, x⟫ := by
  have he : diag e s x = ∑ j, ⟪e j, x⟫ • (s j • e j) := by
    simpa only [map_sum, map_smul, diag_val] using congrArg (diag e s) (e.sum_repr' x).symm
  rw [he, inner_sum, sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one]
    ring
  · intro j _ hj
    rw [real_inner_smul_right, real_inner_smul_right, e.inner_eq_zero (Ne.symm hj)]
    ring
  · simp

/-- The data data used by `Factor`, carrying `e`, `s`, `pos`, `gram`. -/
structure Data (T : E →ₗ[ℝ] F) where
  /-- The `e` component of `Data`, of type `OrthonormalBasis (Idx E) ℝ E`. -/
  e : OrthonormalBasis (Idx E) ℝ E
  /-- The `s` component of `Data`, of type `Idx E → ℝ`. -/
  s : Idx E → ℝ
  pos : ∀ i, 0 ≤ s i
  gram : ∀ i x, ⟪T (e i), T x⟫ = s i ^ 2 * ⟪e i, x⟫

/-- The numerical make used in the factor estimate. -/
def make (T : E →ₗ[ℝ] F) : Data T := by
  let H := T.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖T (e j)‖
  have eig (j) : T.adjoint (T (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪T (e j), T x⟫ = θ j * ⟪e j, x⟫ := by
    rw [← T.adjoint_inner_left, eig, real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have hh := gram j (e j)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow,
      mul_one] at hh
    exact hh.symm
  exact ⟨e, s, fun j => norm_nonneg _, fun j x => (gram j x).trans (by rw [sqval])⟩

namespace Data
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {T : E →ₗ[ℝ] F} (D : Data T)

/-- The h given by `diag D.e D.s`. -/
def H : E →ₗ[ℝ] E := diag D.e D.s
/-- The lift given by `T.comp (diag D.e (fun i => (D.s i)⁻¹))`. -/
def lift : E →ₗ[ℝ] F := T.comp (diag D.e (fun i => (D.s i)⁻¹))

lemma represent (x : E) : ‖D.H x‖^2 = ‖T x‖^2 := by
  have hx : T x = ∑ j, ⟪D.e j, x⟫ • T (D.e j) := by
    simpa only [map_sum, map_smul] using congrArg T (D.e.sum_repr' x).symm
  rw [← D.e.sum_sq_inner_right,← real_inner_self_eq_norm_sq (T x)]
  conv_rhs => lhs; rw [hx]
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, D.gram, H, diag_entry]
  ring

lemma contract (x : E) : ‖D.lift x‖^2 ≤ ‖x‖^2 := by
  rw [lift, LinearMap.comp_apply,← D.represent,← D.e.sum_sq_inner_right,
    ← D.e.sum_sq_inner_right x]
  refine sum_le_sum fun i _ => ?_
  rw [H, diag_entry, diag_entry,← mul_assoc]
  by_cases h : D.s i = 0
  · simp [h, sq_nonneg]
  · rw [mul_inv_cancel₀ h, one_mul]

lemma preimage (x : E) : D.lift (D.H x) = T x := by
  let B := diag D.e (fun i => (D.s i)⁻¹)
  have hh : D.H (B (D.H x) - x) = 0 := by
    apply Polar.coordinates D.e
    intro i
    unfold B H
    rw [diag_entry, inner_sub_right, diag_entry, diag_entry, inner_zero_right]
    by_cases h : D.s i = 0
    · rw [h, zero_mul]
    · rw [← mul_assoc, inv_mul_cancel₀ h, one_mul, sub_self, mul_zero]
  have hz := D.represent (B (D.H x)-x)
  rw [hh, norm_zero, zero_pow (by decide : 2 ≠ 0), map_sub] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.symm))

lemma entry (i : Idx E) (x : E) :
    ⟪D.lift (D.e i), T x⟫ = D.s i * ⟪D.e i, x⟫ := by
  rw [lift, LinearMap.comp_apply, diag_val, map_smul, real_inner_smul_left, D.gram]
  by_cases h : D.s i = 0
  · simp [h]
  · field_simp

lemma eigen (i : Idx E) : D.H (D.e i) = D.s i • D.e i := diag_val _ _ _

lemma factor (i : Idx E) : T (D.e i) = D.s i • D.lift (D.e i) := by
  rw [← D.preimage, D.eigen, map_smul]

end Data

end
end Hexagon.Factor

end

-- HexFactorMass.lean
section

/-! # Squared Hilbert–Schmidt norms

All arguments use finite sums over arbitrary orthonormal bases. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {I J : Type} [Fintype I] [Fintype J]

/-- The sum over `i` of `‖T (e i)‖^2`. -/
def mass (e : OrthonormalBasis I ℝ E) (T : E →ₗ[ℝ] F) := ∑ i, ‖T (e i)‖^2

lemma adj_mass (e : OrthonormalBasis I ℝ E) (f : OrthonormalBasis J ℝ F)
    (T : E →ₗ[ℝ] F) : mass e T = mass f T.adjoint := by
  unfold mass
  have h (i : I) : ‖T (e i)‖^2 = ∑ j, ⟪T.adjoint (f j), e i⟫^2 := by
    simp_rw [T.adjoint_inner_left, f.sum_sq_inner_right]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => e.sum_sq_inner_left _

lemma same_mass (e : OrthonormalBasis I ℝ E) (b : OrthonormalBasis J ℝ E)
    (T : E →ₗ[ℝ] F) : mass e T = mass b T := by
  let f := stdOrthonormalBasis ℝ F
  exact (adj_mass e f T).trans (adj_mass b f T).symm

lemma contract_adj {L : E →ₗ[ℝ] F} (h : ∀ x, ‖L x‖ ^ 2 ≤ ‖x‖ ^ 2) (y : F) :
    ‖L.adjoint y‖^2 ≤ ‖y‖^2 := by
  let x := L.adjoint y
  have hx : ‖L x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h x)
  have he : ‖x‖^2 = ⟪y, L x⟫ := by
    rw [← L.adjoint_inner_left]
    exact (real_inner_self_eq_norm_sq x).symm
  have hu := (abs_le.mp (abs_real_inner_le_norm y (L x))).2.trans (mul_le_mul_of_nonneg_left hx
    (norm_nonneg _))
  change ‖x‖^2 ≤ ‖y‖^2
  linarith only [hu, he, sq_nonneg (‖x‖-‖y‖)]

lemma frame_bound (e : OrthonormalBasis I ℝ E) {L : E →ₗ[ℝ] F}
    (h : ∀ x, ‖L x‖ ^ 2 ≤ ‖x‖ ^ 2) (y : F) :
    ∑ i, ⟪L (e i), y⟫^2 ≤ ‖y‖^2 := by
  simp_rw [← L.adjoint_inner_right, e.sum_sq_inner_right]
  exact contract_adj h y

lemma scalar (s t a b : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s * a-t * a) ^ 2 ≤ (s * a-t * b) ^ 2 + (s * b-t * a) ^ 2 := by
  linarith only [sq_nonneg ((s-t) * b), mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a-b))]

end
end Hexagon.Factor

end

end BabaiDiameter
