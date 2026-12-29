/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Cycles
public import LeanPool.SunFourSquareCubic.A273568Primitives

/-! # Axis -/

@[expose] public section

namespace Sun273568

/-- No boundedness hypothesis is needed for a doubly infinite integral orbit. -/
theorem recurrence_zero (D A : ℤ) (hd : 1 < D.natAbs) (hg : IsCoprime D A)
    (f : ℤ → ℤ) (h : ∀ i, D * (f (i + 2) + f i) = A * f (i + 1)) (i : ℤ) :
    f i = 0 := by
  have allD (k : ℕ) (j : ℤ) : D ^ k ∣ f j := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      apply hg.pow_left.dvd_of_dvd_mul_left
      have e := h (j - 1)
      rw [show j - 1 + 2 = j + 1 by ring, sub_add_cancel] at e
      rw [← e, pow_succ']
      exact mul_dvd_mul_left D (dvd_add (ih _) (ih _))
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (allD (f i).natAbs i)
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self hd

lemma right_dot (r : Vec) (W : Mat) (v : Vec) :
    dot (right r W) v = dot r (act W v) := by
  simp only [right,add,scale,dot,act]
  ring

lemma dot_scale (a : ℤ) (u v : Vec) : dot (scale a u) v = a * dot u v := by
  simp only [dot,scale]
  ring

lemma scale_dot (a : ℤ) (u v : Vec) : dot u (scale a v) = a * dot u v := by
  simp only [dot,scale]
  ring

lemma dot_add (r s v : Vec) : dot (add r s) v = dot r v + dot s v := by
  simp only [dot,add]
  ring

theorem annihilate (c : Cycle) (hd : 1 < c.D.natAbs) (hg : IsCoprime c.D (coeff c))
    (V : ℤ → Vec) (step : ∀ i, act c.W (V i) = scale c.D (V (i + 1)))
    (r : Vec) (h : rowCheck c r = true) : dot r (V 0) = 0 := by
  apply recurrence_zero c.D (coeff c) hd hg (fun i => dot r (V i)) _ 0
  intro i
  have hh := congrArg (fun u => dot u (V i)) (eq_of_beq (show
    add (right (right r c.W) c.W) (scale (c.D ^ 2) r) ==
      scale (coeff c) (right r c.W) from h))
  simp only [dot_add, dot_scale, right_dot, step, scale_dot, show i + 1 + 1 = i + 2 by ring] at hh
  have hn : c.D ≠ 0 := by intro e; rw [e] at hd; contradiction
  apply mul_left_cancel₀ hn
  linear_combination hh

lemma bezout (v : Vec) (h : Primitive v.1 v.2.1 v.2.2) :
    ∃ a b c : ℤ, a * v.1 + b * v.2.1 + c * v.2.2 = 1 := by
  let g : ℤ := Int.gcd v.1 v.2.1
  have hg : Int.gcd g v.2.2 = 1 := by
    by_contra he
    obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd he
    have hd := Int.natCast_dvd_natCast.mpr hpg
    have hl := dvd_trans hd (Int.gcd_dvd_left g v.2.2)
    exact h p hp (dvd_trans hl (Int.gcd_dvd_left _ _))
      (dvd_trans hl (Int.gcd_dvd_right _ _)) (dvd_trans hd (Int.gcd_dvd_right _ _))
  refine ⟨Int.gcdA v.1 v.2.1 * Int.gcdA g v.2.2,
    Int.gcdB v.1 v.2.1 * Int.gcdA g v.2.2, Int.gcdB g v.2.2, ?_⟩
  have h1 : g = _ := Int.gcd_eq_gcd_ab v.1 v.2.1
  have h2 := Int.gcd_eq_gcd_ab g v.2.2
  rw [hg, Nat.cast_one] at h2
  linear_combination -h2 - Int.gcdA g v.2.2 * h1

theorem axis_bound (v r s u : Vec) (d : ℤ) (hd : d ≠ 0)
    (he : cross r s = scale d u) (hr : dot r v = 0) (hs : dot s v = 0)
    (h : Primitive v.1 v.2.1 v.2.2) (hu : 0 < dot u u) : dot v v ≤ dot u u := by
  have xy : u.1 * v.2.1 = u.2.1 * v.1 := by
    apply mul_left_cancel₀ hd
    have e : (cross r s).1 * v.2.1 = (cross r s).2.1 * v.1 := by
      simp only [cross,dot] at *
      linear_combination s.2.2 * hr - r.2.2 * hs
    rw [he] at e
    simpa only [scale,mul_assoc] using e
  have xz : u.1 * v.2.2 = u.2.2 * v.1 := by
    apply mul_left_cancel₀ hd
    have e : (cross r s).1 * v.2.2 = (cross r s).2.2 * v.1 := by
      simp only [cross,dot] at *
      linear_combination r.2.1 * hs - s.2.1 * hr
    rw [he] at e
    simpa only [scale,mul_assoc] using e
  have yz : u.2.1 * v.2.2 = u.2.2 * v.2.1 := by
    apply mul_left_cancel₀ hd
    have e : (cross r s).2.1 * v.2.2 = (cross r s).2.2 * v.2.1 := by
      simp only [cross,dot] at *
      linear_combination s.1 * hr - r.1 * hs
    rw [he] at e
    simpa only [scale,mul_assoc] using e
  obtain ⟨a,b,c,hb⟩ := bezout v h
  let t := a * u.1 + b * u.2.1 + c * u.2.2
  have htu : scale t v = u := by
    apply Prod.ext
    · dsimp [t,scale]
      linear_combination u.1 * hb - b * xy - c * xz
    apply Prod.ext
    · dsimp [t,scale]
      linear_combination u.2.1 * hb + a * xy - c * yz
    · dsimp [t,scale]
      linear_combination u.2.2 * hb + a * xz + b * yz
  have en : dot u u = t ^ 2 * dot v v := by
    calc
      _ = dot (scale t v) (scale t v) := by rw [htu]
      _ = _ := by rw [dot_scale,scale_dot]; ring
  have ht : t ≠ 0 := by intro h0; rw [h0] at en; norm_num at en; omega
  have ht1 : 1 ≤ t ^ 2 := by have := sq_pos_of_ne_zero ht; omega
  have hv : 0 ≤ dot v v := by unfold dot; nlinarith [sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]
  rw [en]
  exact le_mul_of_one_le_left hv ht1

theorem cycle_bound (c : Cycle) (hc : c ∈ cycles) (V : ℤ → Vec)
    (step : ∀ i, act c.W (V i) = scale c.D (V (i + 1)))
    (h : Primitive (V 0).1 (V 0).2.1 (V 0).2.2) : dot (V 0) (V 0) ≤ 131205 := by
  have ok := List.all_eq_true.mp checked c hc
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hg⟩,hr⟩,hs⟩,hf⟩,he⟩,hu⟩,hb⟩ := ok
  have cop : IsCoprime c.D (coeff c) := Int.isCoprime_iff_gcd_eq_one.mpr hg
  exact le_trans (axis_bound (V 0) c.r c.s c.axis c.factor hf he
    (annihilate c hd cop V step _ hr) (annihilate c hd cop V step _ hs) h hu) hb

end Sun273568
