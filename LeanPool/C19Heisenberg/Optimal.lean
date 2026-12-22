/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Heisenberg.Packets

/-! # C19 uncertainty · Optimal -/

@[expose] public section

noncomputable section

/- Exact binomial amplitudes and moments on the infinite lattice. -/
namespace C19Heisenberg
open LeanDirac

/-- Binomial coefficient extended by zero to negative indices. -/
def bin (n : ℕ) (i : ℤ) : ℝ := if 0 ≤ i then n.choose i.toNat else 0

theorem bin_step (n : ℕ) (i : ℤ) :
    ((i : ℝ) + 1) * bin n (i + 1) = (n - (i : ℝ)) * bin n i := by
  by_cases hi : i < 0
  · by_cases h : i = -1
    · subst i
      norm_num [bin]
    · simp [bin, show ¬0 ≤ i + 1 by omega, hi.not_ge]
  lift i to ℕ using le_of_not_gt hi
  simp only [bin, Int.natCast_nonneg, Int.toNat_natCast, ← Int.natCast_succ,
    ite_true, Int.cast_natCast]
  by_cases h : i ≤ n
  · have k := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq n i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at k
    nlinarith
  · simp [Nat.choose_eq_zero_of_lt (show n < i by omega),
      Nat.choose_eq_zero_of_lt (show n < i.succ by omega)]

/-- Product of three binomial rows before normalization. -/
def raw (n : ℕ) (x : Site) : ℝ := ∏ b, bin n (x b)

/-- Finite box containing the binomial envelope. -/
def support (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Axis => Finset.Icc (0 : ℤ) (n : ℤ)

theorem raw_off (n : ℕ) (x : Site) (hx : x ∉ support n) : raw n x = 0 := by
  simp only [support, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  obtain ⟨b, hb⟩ := not_forall.mp hx
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  by_cases h : 0 ≤ x b
  · simp [bin, h, Nat.choose_eq_zero_of_lt (show n < (x b).toNat by omega)]
  · simp [bin, h]

/-- Sum of squared amplitudes before normalization. -/
def total (n : ℕ) := ∑ x ∈ support n, raw n x ^ 2

theorem total_pos (n : ℕ) : 0 < total n := by
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  exact ⟨0, by simp [support], by simp [raw, bin]⟩

/-- Binomial envelope with unit squared norm. -/
def bell (n : ℕ) : Field := fun x => (↑(raw n x / Real.sqrt (total n)) : ℂ)

/-- Normalized packets built from successive binomial rows. -/
def bells (n : ℕ) : Packet := by
  refine packetOf (bell n) (support n) (fun x hx => by simp [bell, raw_off n x hx]) ?_
  have h := total_pos n
  simp only [bell, Complex.normSq_ofReal, ← sq, div_pow, Real.sq_sqrt h.le,
    ← Finset.sum_div]
  exact div_self h.ne'

/-- Positive face direction on each coordinate axis. -/
def forward : Axis → Dir := ![0, 2, 4]

theorem fwd_coord : ∀ a b, c19Coord b (forward a) = if b = a then 1 else 0 := by
  decide

theorem bell_step (n : ℕ) (a : Axis) (x : Site) :
    ((x a : ℂ) + 1) * (bells n).f (shift (forward a) x) =
      ((n : ℂ) - x a) * (bells n).f x := by
  have h : ((x a : ℝ) + 1) * raw n (shift (forward a) x) =
      ((n : ℝ) - x a) * raw n x := by
    unfold raw
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun b => bin n (x b)) (Finset.mem_univ a),
      ← mul_assoc, ← mul_assoc]
    congr 1
    · simpa [shift, infiniteC19Neighbor, fwd_coord] using bin_step n (x a)
    · refine Finset.prod_congr rfl fun b hb => ?_
      simp [shift, infiniteC19Neighbor, fwd_coord, (Finset.mem_erase.mp hb).1]
  change _ * bell n _ = _ * bell n _
  unfold bell
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_div_assoc, ← mul_div_assoc, h]

/-- Shift a weighted square without dropping a boundary contribution. -/
theorem translate_sq (p : Packet) (d : Dir) (g : Site → ℝ) :
    (∑ x ∈ p.s, g (shift d x) * Complex.normSq (p.f (shift d x))) =
      ∑ x ∈ p.s, g x * Complex.normSq (p.f x) := by
  have h := (shift d).tsum_eq (fun x => g x * Complex.normSq (p.f x))
  rw [tsum_eq_sum (s := p.s) (fun x hx => by simp [p.halo x hx d]),
    tsum_eq_sum (s := p.s) (fun x hx => by simp [p.off x hx])] at h
  exact h

theorem forward_value (a : Axis) (x : Site) :
    (shift (forward a) x a : ℝ) = x a + (1 : ℝ) := by
  simp [shift, infiniteC19Neighbor, fwd_coord]

theorem bell_norm (n : ℕ) (a : Axis) (x : Site) :
    ((x a : ℝ) + 1)^2 * Complex.normSq ((bells n).f (shift (forward a) x)) =
    (n - (x a : ℝ))^2 * Complex.normSq ((bells n).f x) := by
  have h := congrArg Complex.normSq (bell_step n a x)
  rw [map_mul, map_mul] at h
  simpa [Complex.normSq_apply, sq] using h

theorem bell_variance (n : ℕ) (a : Axis) :
    (4 * (n : ℝ) - 2) * ∑ x ∈ (bells n).s,
      ((x a : ℝ) - n / 2)^2 * Complex.normSq ((bells n).f x) = (n : ℝ)^2 / 2 := by
  let g : Site → ℝ := fun x => (2 * (x a : ℝ) - n - 1) * (x a : ℝ)^2
  have h := translate_sq (bells n) (forward a) g
  calc
    _ = (n : ℝ)^2 / 2 * (∑ x ∈ (bells n).s, Complex.normSq ((bells n).f x)) -
        ((∑ x ∈ (bells n).s, g (shift (forward a) x) *
          Complex.normSq ((bells n).f (shift (forward a) x))) -
         ∑ x ∈ (bells n).s, g x * Complex.normSq ((bells n).f x)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [g]
        rw [forward_value, mul_assoc (2 * ((x a : ℝ) + 1) - n - 1), bell_norm]
        ring
    _ = _ := by rw [h, sub_self, sub_zero, (bells n).unit, mul_one]

theorem bell_corr (n : ℕ) (a : Axis) :
    ((n : ℝ) + 1) * (bells n).correlation (forward a) = n := by
  have h := translate_sq (bells n) (forward a) (fun y => (y a : ℝ))
  calc
    _ = (n : ℝ) * (∑ x ∈ (bells n).s, Complex.normSq ((bells n).f x)) +
        ((∑ x ∈ (bells n).s, (shift (forward a) x a : ℝ) *
          Complex.normSq ((bells n).f (shift (forward a) x))) -
         ∑ x ∈ (bells n).s, (x a : ℝ) * Complex.normSq ((bells n).f x)) := by
        simp only [Packet.correlation, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [forward_value]
        have e := congrArg Complex.re (bell_step n a x)
        simp only [bells, packetOf, bell, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.sub_re, Complex.intCast_re, Complex.natCast_re, Complex.one_re,
          mul_zero, zero_mul, sub_zero] at e ⊢
        linear_combination (raw n x / Real.sqrt (total n) -
          raw n (shift (forward a) x) / Real.sqrt (total n)) * e
    _ = _ := by rw [h, sub_self, add_zero, (bells n).unit, mul_one]

theorem bell_diff (n : ℕ) (a : Axis) :
    (bells n).changeSq (forward a) = 2 / ((n : ℝ) + 1) := by
  rw [Packet.change_eq, eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)]
  linarith [bell_corr n a]

end C19Heisenberg

/- Split a translated difference into individual coordinate steps. -/
namespace C19Heisenberg
open LeanDirac Filter Topology
open Complex (I)

/-- Displacement with its selected component removed. -/
def strip (a : Axis) (v : Site) : Site := fun i => if i = a then 0 else v i

/-- Integer displacement of a C19 neighbor. -/
def offset (d : Dir) : Site := fun i => c19Coord i d

/-- Squared difference of two translated fields on the packet window. -/
def cost (p : Packet) (u v : Site) : ℝ :=
  ∑ x ∈ p.s, Complex.normSq (p.f (x + u) - p.f (x + v))

theorem translated_cost (p : Packet) (v : Site) (a : Axis) :
    cost p (v + offset (forward a)) v ≤ p.changeSq (forward a) := by
  classical
  let g := fun x => Complex.normSq (p.f (shift (forward a) x) - p.f x)
  let s := p.s.image (fun x => x + v)
  calc
    _ = ∑ y ∈ s, g y := by
      unfold s
      rw [Finset.sum_image (by
        intro x _ y _ h
        exact add_right_cancel h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← add_assoc]
      rfl
    _ ≤ ∑ y ∈ p.s ∪ s, g y := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_right (fun _ _ _ => Complex.normSq_nonneg _)
    _ = _ := by
      symm
      exact Finset.sum_subset Finset.subset_union_left (fun x _ hx => by
        simp [p.off x hx, p.halo x hx])

theorem strip_cost (p : Packet) (v : Site) (a : Axis) (hv : -1 ≤ v a ∧ v a ≤ 1) :
    cost p v (strip a v) ≤ p.changeSq (forward a) := by
  rcases (show v a = 0 ∨ v a = 1 ∨ v a = -1 by omega) with h | h | h
  · have he : strip a v = v := by
      funext i
      by_cases hi : i = a <;> simp [strip, hi, h]
    simpa [he, cost] using p.change_nonneg (forward a)
  · have he : strip a v + offset (forward a) = v := by
      funext i
      by_cases hi : i = a <;> simp [strip, offset, fwd_coord, hi, h]
    simpa only [he] using translated_cost p (strip a v) a
  · have he : strip a v = v + offset (forward a) := by
      funext i
      by_cases hi : i = a <;> simp [strip, offset, fwd_coord, hi, h]
    rw [he]
    convert translated_cost p v a using 1
    exact Finset.sum_congr rfl fun x _ => by rw [← Complex.sq_norm, ← Complex.sq_norm, norm_sub_rev]

theorem cost_triangle (p : Packet) (u v w : Site) :
    cost p u w ≤ 2 * cost p u v + 2 * cost p v w := by
  simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← Complex.sq_norm]
  have h := norm_sub_le_norm_sub_add_norm_sub (p.f (x + u)) (p.f (x + v)) (p.f (x + w))
  nlinarith [norm_nonneg (p.f (x + u) - p.f (x + w)),
    sq_nonneg (‖p.f (x + u) - p.f (x + v)‖ - ‖p.f (x + v) - p.f (x + w)‖)]

theorem bell_long : LongWave bells := by
  have h (d : Dir) : Tendsto (fun n => (bells n).changeSq d) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => 10 * (2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun _ => by linarith)
          tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht).const_mul 10
    refine squeeze_zero (fun n => (bells n).change_nonneg d) (fun n => ?_) hb
    let u := offset d
    let v := strip 0 u
    let w := strip 1 v
    have hz : strip 2 w = 0 := by funext i; fin_cases i <;> rfl
    have h0 := strip_cost (bells n) u 0 (coord_range 0 d)
    have h1 := strip_cost (bells n) v 1 (coord_range 1 d)
    have h2 := strip_cost (bells n) w 2 (coord_range 2 d)
    rw [bell_diff] at h0 h1 h2
    rw [hz] at h2
    have he : (bells n).changeSq d = cost (bells n) u 0 := by
      unfold cost
      simp only [add_zero]
      rfl
    rw [he]
    change cost (bells n) u v ≤ _ at h0
    change cost (bells n) v w ≤ _ at h1
    linarith [cost_triangle (bells n) u v 0, cost_triangle (bells n) v w 0]
  simpa only [LongWave, Packet.energy, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum (s := Finset.univ) (fun (d : Dir) _ => (h d).const_mul (c19Weight d))

/-- Permutation reflecting the selected coordinate of a direction. -/
def mirror (a : Axis) (d : Dir) : Dir :=
  (![![1,0,2,3,4,5,8,9,6,7,12,13,10,11,14,15,16,17],
     ![0,1,3,2,4,5,7,6,9,8,10,11,12,13,16,17,14,15],
     ![0,1,2,3,5,4,6,7,8,9,11,10,13,12,15,14,17,16]] : Axis → Dir → Dir) a d

theorem mirror_spec : ∀ a d, mirror a (mirror a d) = d ∧
    (mirror a d < 6 ↔ d < 6) ∧ c19Coord a (mirror a d) = -c19Coord a d ∧
    ∀ b, b ≠ a → c19Coord b (mirror a d) = c19Coord b d := by
  decide

theorem balanced (f : Field) (x : Site) (a : Axis) :
    (∑ d : Dir, (c19Weight d : ℂ) * (c19Coord a d : ℂ) *
      f (x + strip a (offset d))) = 0 := by
  let g (d : Dir) := (c19Weight d : ℂ) * (c19Coord a d : ℂ) * f (x + strip a (offset d))
  have hi : Function.Involutive (mirror a) := fun d => (mirror_spec a d).1
  have hg (d : Dir) : g (mirror a d) = -g d := by
    obtain ⟨_, hw, hc, hs⟩ := mirror_spec a d
    have he : strip a (offset (mirror a d)) = strip a (offset d) := by
      funext i
      by_cases h : i = a
      · simp [strip, h]
      · simp [strip, h, offset, hs i h]
    have hwt : c19Weight (mirror a d) = c19Weight d := by
      change ((if (mirror a d : Dir) < 6 then 2 else 1) : ℝ) =
        (if d < 6 then 2 else 1)
      simp only [hw]
    simp [g, hwt, hc, he]
  have hz : ∑ d, g (mirror a d) = ∑ d, g d := Equiv.sum_comp hi.toPerm g
  simp_rw [hg, Finset.sum_neg_distrib] at hz
  change ∑ d, g d = 0
  exact neg_eq_self.mp hz

/-- Signed axial difference based at the transverse offset. -/
def stepValue (f : Field) (x : Site) (a : Axis) (d : Dir) :=
  (c19Coord a d : ℂ) * (f (x + offset d) - f (x + strip a (offset d)))

theorem convex_response (f : Field) (x : Site) (a : Axis) :
    (∑ d, (weight a d : ℂ) * stepValue f x a d) = 12 * (I * momentum a f x) := by
  have hc : (∑ d, (weight a d : ℂ) * stepValue f x a d) = response a f x := by
    rw [response_formula]
    conv_rhs => rw [← sub_zero (∑ d : Dir, _), ← balanced f x a, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h := coord_range a d
    change _ = _ * f (x + offset d) - _
    rcases (show c19Coord a d = -1 ∨ c19Coord a d = 0 ∨ c19Coord a d = 1 by omega)
      with h | h | h <;> simp [weight, stepValue, h] <;> ring
  rw [hc, momentum]
  linear_combination response a f x * Complex.I_sq

theorem square_response (f : Field) (x : Site) (a : Axis) :
    12 * Complex.normSq (momentum a f x) ≤
      ∑ d, weight a d * Complex.normSq (stepValue f x a d) := by
  let m := I * momentum a f x
  let v := stepValue f x a
  have hh : (∑ d, weight a d * (v d * star m).re) = 12 * Complex.normSq m := by
    have e := congrArg (fun z => (z * star m).re) (convex_response f x a)
    change ((∑ d, (weight a d : ℂ) * v d) * star m).re = (12 * m * star m).re at e
    simp only [Finset.sum_mul, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul] at e
    simpa [Complex.mul_re, Complex.normSq_apply] using e
  have h : 0 ≤ ∑ d, weight a d * Complex.normSq (v d - m) :=
    Finset.sum_nonneg fun d _ => mul_nonneg (weight_bounds a d).1 (Complex.normSq_nonneg _)
  simp only [Complex.normSq_sub, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, weight_sum a] at h
  have hm : Complex.normSq m = Complex.normSq (momentum a f x) := by simp [m]
  change _ ≤ ∑ d, weight a d * Complex.normSq (v d)
  simp only [starRingEnd_apply] at h
  have e : (∑ d, weight a d * (2 * (v d * star m).re)) =
      2 * ∑ d, weight a d * (v d * star m).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  linarith

theorem axial_bound (p : Packet) (a : Axis) :
    p.spread (momentum a) ^ 2 ≤ p.changeSq (forward a) := by
  refine (p.min_moment (momentum a) 0).trans ?_
  simp only [Packet.moment, Complex.ofReal_zero, zero_mul, sub_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 12 by norm_num)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun x _ => square_response p.f x a).trans ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [← weight_sum a, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_bounds a d).1
  refine le_trans ?_ (strip_cost p (offset d) a (coord_range a d))
  refine Finset.sum_le_sum fun x _ => ?_
  rw [stepValue, map_mul]
  apply mul_le_of_le_one_left (Complex.normSq_nonneg _)
  have h := coord_range a d
  rcases (show c19Coord a d = -1 ∨ c19Coord a d = 0 ∨ c19Coord a d = 1 by omega)
    with h | h | h <;> simp [h]

end C19Heisenberg

/- The product itself approaches the limiting lower bound on every axis. -/
namespace C19Heisenberg
open LeanDirac Filter Topology

theorem bell_upper (n : ℕ) (hn : 1 ≤ n) (a : Axis) : (bells n).product a ≤ 1/2 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 4 * (n : ℝ) - 2 := by linarith
  have hx := (bells n).min_moment (position a) (n / 2)
  rw [Packet.bell_position] at hx
  have hs := (mul_le_mul_of_nonneg_left hx hpos.le).trans_eq (bell_variance n a)
  have hp := axial_bound (bells n) a
  rw [bell_diff] at hp
  have he := mul_le_mul hs hp (sq_nonneg _) (by positivity)
  have hb : ((bells n).product a)^2 ≤ (1/2:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hpos
    rw [Packet.product, mul_pow, ← mul_assoc]
    refine he.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < n + 1)]
    nlinarith
  nlinarith

theorem sharp (a : ℕ → Axis) :
    Tendsto (fun n => (bells n).product (a n)) atTop (𝓝 (1/2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (bound_limit bell_long a) tendsto_const_nhds
    (Eventually.of_forall fun n => (bells n).heisenberg (a n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact bell_upper n hn _

/-- No larger asymptotic constant works even on one chosen coordinate. -/
theorem optimal (a : Axis) (c : ℝ) :
    (∀ p : ℕ → Packet, LongWave p → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, c - ε ≤ (p n).product a) ↔ c ≤ 1/2 := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop 1).and
      (h bells bell_long ((c - 1/2) / 2) (by linarith))).exists
    linarith [bell_upper n hn a]
  · intro h p hp ε hε
    filter_upwards [continuum hp ε hε] with n hn
    linarith [hn a]

end C19Heisenberg
