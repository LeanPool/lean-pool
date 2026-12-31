/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic

/-! # Phase seminorms, defects and covering arguments -/

@[expose] public section
namespace FourierBank

open Set
namespace FourierHitCover

/-- A continuous, even, subadditive real function vanishing at zero. -/
structure PhaseSeminorm (ρ : ℝ → ℝ) : Prop where
  cont : Continuous ρ
  zero : ρ 0 = 0
  even : ∀ t, ρ (-t) = ρ t
  subadd : ∀ x y, ρ (x+y) ≤ ρ x + ρ y

theorem diff_le (ρ : ℝ → ℝ) (h : PhaseSeminorm ρ) (x y : ℝ) :
    |ρ x - ρ y| ≤ ρ (x-y) := by
  apply abs_le.mpr
  constructor
  · have hy : ρ y ≤ ρ (x-y) + ρ x := by
      have ee := h.subadd (y-x) x
      have he : ρ (y-x) = ρ (x-y) := by rw [← h.even (x-y)]; congr 1; ring
      rw [show y-x+x=y by ring, he] at ee
      exact ee
    linarith
  · have hx := h.subadd (x-y) y
    rw [show x-y+y=x by ring] at hx
    linarith

theorem same_ball (ρ : ℝ → ℝ) (h : PhaseSeminorm ρ) (x y c R : ℝ)
    (hx : ρ (x - c) ≤ R) (hy : ρ (y - c) ≤ R) : ρ (x-y) ≤ 2*R := by
  have ht := h.subadd (x-c) (c-y)
  rw [show x-c+(c-y)=x-y by ring] at ht
  have he : ρ (c-y) = ρ (y-c) := by rw [← h.even (y-c)]; congr 1; ring
  rw [he] at ht
  linarith

/-- A finite cover of a connected line by pseudometric balls bounds every
    distance to the origin. Direct intermediate-value proof, no graph. -/
theorem global_cover (ρ : ℝ → ℝ) (h : PhaseSeminorm ρ) (n : ℕ) (hn : 0 < n)
    (c : Fin n → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (cover : ∀ t, ∃ a, ρ (t - c a) ≤ R) :
    ∀ t, ρ t ≤ 2*(n:ℝ)*R := by
  classical
  intro t
  by_contra! bad
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let step : ℝ := ρ t / (n:ℝ)
  have hs : 2*R < step := by
    dsimp [step]
    apply (lt_div_iff₀ hnR).mpr
    nlinarith only [bad]
  have hstep : 0 < step := by linarith
  have heq : (n:ℝ)*step = ρ t := by dsimp [step]; field_simp
  have xexists (i : Fin (n+1)) : ∃ x, ρ x = (i.val:ℝ)*step := by
    have hi : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have hI : (i.val:ℝ)*step ∈ Icc (ρ 0) (ρ t) := by
      rw [h.zero, ← heq]
      exact ⟨mul_nonneg (by positivity) hstep.le, mul_le_mul_of_nonneg_right hi hstep.le⟩
    exact intermediate_value_univ 0 t h.cont hI
  choose x hx using xexists
  choose a ha using fun i : Fin (n+1) => cover (x i)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  have hball := same_ball ρ h (x i) (x j) (c (a i)) R (ha i) (by simpa [he] using ha j)
  have hdiff := (diff_le ρ h (x i) (x j)).trans hball
  rw [hx i, hx j, ← sub_mul, abs_mul, abs_of_pos hstep] at hdiff
  have hval : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hsep : (1:ℝ) ≤ |(i.val:ℝ)-(j.val:ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have H : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonpos (by linarith : (i.val:ℝ)-(j.val:ℝ) ≤ 0)]
      linarith
    · have H : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonneg (by linarith : 0 ≤ (i.val:ℝ)-(j.val:ℝ))]
      linarith
  have hsep' := mul_le_mul_of_nonneg_right hsep hstep.le
  linarith

/-- First crossing of a positive seminorm threshold. -/
theorem first_crossing (ρ : ℝ → ℝ) (hρ : PhaseSeminorm ρ) (R : ℝ) (hR : 0 < R)
    (hex : ∃ t, R < ρ t) :
    ∃ v > 0, ρ v = R ∧ ∀ u, |u| ≤ v → ρ u ≤ R := by
  obtain ⟨t, ht⟩ := hex
  have hta : ρ |t| = ρ t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hρ.even]
  have hRmem : R ∈ Icc (ρ 0) (ρ |t|) := by
    rw [hρ.zero, hta]
    exact ⟨hR.le, ht.le⟩
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (abs_nonneg t) hρ.cont.continuousOn hRmem
  let S : Set ℝ := Icc 0 |t| ∩ {x | ρ x = R}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hρ.cont continuous_const)
  obtain ⟨v, hv, hmin⟩ := hS.exists_isMinOn ⟨x, hx, hxe⟩ (f := id) continuous_id.continuousOn
  have hv0 : 0 < v := by
    have ha : 0 ≤ v := hv.1.1
    apply lt_of_le_of_ne ha
    intro ez
    have hh : ρ v = R := hv.2
    rw [← ez, hρ.zero] at hh
    linarith
  refine ⟨v,hv0,hv.2,?_⟩
  intro u hu
  have hua : ρ |u| = ρ u := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hρ.even]
  by_contra! bad
  have hRm : R ∈ Icc (ρ 0) (ρ |u|) := by
    rw [hρ.zero, hua]
    exact ⟨hR.le,bad.le⟩
  obtain ⟨z,hz,hze⟩ := intermediate_value_Icc (abs_nonneg u) hρ.cont.continuousOn hRm
  have Hz : z∈S := ⟨⟨hz.1, hz.2.trans (hu.trans hv.1.2)⟩,hze⟩
  have hvz : v ≤ z := hmin Hz
  have heq : z = |u| := le_antisymm hz.2 (hu.trans hvz)
  rw [heq,hua] at hze
  linarith

/-- A nearest point in the closed hit set controls every interpolated
    level inside the interval. -/
theorem nearest_hit (q : ℝ → ℝ) (H : Set ℝ) (hH : IsClosed H)
    (B l r x : ℝ) (_hB : 0 ≤ B) (hx : x ∈ Icc l r)
    (hn : (H ∩ Icc l r).Nonempty)
    (gap : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Ioo a b, t ∉ H) → |q b-q a| ≤ B) :
    ∃ z ∈ H ∩ Icc l r, |q z-q x| ≤ B := by
  let S := H ∩ Icc l r
  have hS : IsCompact S := isCompact_Icc.inter_left hH
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hn (f:=fun z:ℝ => |z-x|)
    ((continuous_id.sub continuous_const).abs.continuousOn)
  refine ⟨z,hz,?_⟩
  rcases le_total x z with h | h
  · apply gap x z h
    intro t ht htH
    have htl : l ≤ t := hx.1.trans ht.1.le
    have htr : t ≤ r := ht.2.le.trans hz.2.2
    have hts : t ∈ S := ⟨htH,htl,htr⟩
    have hm := hmin hts
    change |z-x| ≤ |t-x| at hm
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hm
    linarith [ht.2]
  · rw [abs_sub_comm]
    apply gap z x h
    intro t ht htH
    have htl : l ≤ t := hz.2.1.trans ht.1.le
    have htr : t ≤ r := ht.2.le.trans hx.2
    have hts : t ∈ S := ⟨htH,htl,htr⟩
    have hm := hmin hts
    change |z-x| ≤ |t-x| at hm
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr ht.2.le)] at hm
    linarith [ht.1]

theorem difference_lower_from_two_closenesses {a b x y B : ℝ}
    (hx : |x - a| ≤ B) (hy : |y - b| ≤ B) (hab : 6 * B ≤ |a - b|) :
    4*B ≤ |x-y| := by
  have h1 := abs_sub_le a x b
  have h2 := abs_sub_le x y b
  rw [abs_sub_comm a x] at h1
  linarith

/-- A long q excursion yields a spacing u of mandatory hits. This is
    the pigeonhole step of the quantitative hit-cover argument. -/
theorem excursion_forces_hits (ρ q : ℝ → ℝ) (hρ : PhaseSeminorm ρ)
    (hq : Continuous q) (H : Set ℝ) (hH : IsClosed H)
    (n : ℕ) (hn : 0 < n) (centers : Fin n → ℝ) (B y v : ℝ)
    (hB : 0 < B) (hv : 0 < v)
    (gap : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Ioo a b, t ∉ H) → |q b-q a| ≤ B)
    (cover : ∀ z ∈ H, ∃ i, ρ (z-centers i) ≤ B)
    (osc : ∀ t x z : ℝ, |(q (x+t)-q x)-(q (z+t)-q z)| ≤ ρ t)
    (large : q (y+v)-q y > (8*(n:ℝ)+7)*B) :
    ∃ u > 0, u ≤ v ∧ ∀ s, (H ∩ Icc s (s+u)).Nonempty := by
  classical
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hgapN : (H ∩ Icc y (y+v)).Nonempty := by
    by_contra h
    have hh := gap y (y+v) (by linarith) (by
      intro t ht htH
      exact h ⟨t,htH,ht.1.le,ht.2.le⟩)
    have hlarge : B < q (y+v)-q y := by nlinarith [mul_pos hnR hB]
    exact (not_lt_of_ge (abs_le.mp hh).2) hlarge
  let level (i : Fin (n+1)) := q y + (6*(i.val:ℝ)+2)*B
  have levExists (i : Fin (n+1)) : ∃ x ∈ Icc y (y+v), q x=level i := by
    have hi : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hlo : q y ≤ level i := by
      dsimp [level]
      have hp : 0 ≤ (6*(i.val:ℝ)+2)*B := by positivity
      linarith
    have hhi : level i ≤ q (y+v) := by
      dsimp [level]
      have hiB : (i.val:ℝ)*B ≤ (n:ℝ)*B := mul_le_mul_of_nonneg_right hi hB.le
      nlinarith [hiB,mul_pos hnR hB]
    exact intermediate_value_Icc (by linarith : y≤y+v) hq.continuousOn ⟨hlo,hhi⟩
  choose x hx hxe using levExists
  have hitExists (i : Fin (n+1)) : ∃ z ∈ H ∩ Icc y (y+v), |q z-level i|≤B := by
    obtain ⟨z,hz,hcl⟩ := nearest_hit q H hH B y (y+v) (x i) hB.le (hx i) hgapN gap
    exact ⟨z,hz,by simpa [hxe i] using hcl⟩
  choose z hz hclose using hitExists
  choose center hc using fun i : Fin (n+1) => cover (z i) (hz i).1
  obtain ⟨i,j,hij,hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt center (by simp)
  have hval : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hsep : (1:ℝ) ≤ |(i.val:ℝ)-(j.val:ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have HH : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith : (i.val:ℝ)-(j.val:ℝ) ≤ 0)]
      linarith
    · have HH : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith : 0 ≤ (i.val:ℝ)-(j.val:ℝ))]
      linarith
  have hlevel : 6*B ≤ |level i-level j| := by
    dsimp [level]
    rw [show q y+(6*(i.val:ℝ)+2)*B-(q y+(6*(j.val:ℝ)+2)*B) = (6*B)*((i.val:ℝ)-(j.val:ℝ)) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0≤6*B)]
    nlinarith [mul_le_mul_of_nonneg_left hsep (by positivity : 0 ≤ 6*B)]
  have hlargeZ := difference_lower_from_two_closenesses (hclose i) (hclose j) hlevel
  have hsame := same_ball ρ hρ (z i) (z j) (centers (center i)) B (hc i)
      (by simpa [hcij] using hc j)
  -- Orient the distinct hits in temporal order.
  have hze : z i ≠ z j := by
    intro he
    rw [he,sub_self,abs_zero] at hlargeZ
    linarith
  let u := |z i-z j|
  have hu : 0 < u := abs_pos.mpr (sub_ne_zero.mpr hze)
  have huv : u ≤ v := by
    dsimp [u]
    apply abs_le.mpr
    have hi := (hz i).2
    have hj := (hz j).2
    constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]
  have hρu : ρ u ≤ 2*B := by
    dsimp [u]
    rcases le_total 0 (z i-z j) with h | h
    · simpa [abs_of_nonneg h] using hsame
    · rw [abs_of_nonpos h,hρ.even]; exact hsame
  have inc : ∃ a, 4*B ≤ |q (a+u)-q a| := by
    rcases le_total (z i) (z j) with h | h
    · refine ⟨z i,?_⟩
      have eu : z i+u=z j := by dsimp [u]; rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      rw [eu,abs_sub_comm]
      exact hlargeZ
    · refine ⟨z j,?_⟩
      have eu : z j+u=z i := by dsimp [u]; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      rw [eu]
      exact hlargeZ
  obtain ⟨a,ha⟩ := inc
  refine ⟨u,hu,huv,?_⟩
  intro s
  by_contra hnone
  have sgap := gap s (s+u) (by linarith) (by
    intro w hw hwH
    exact hnone ⟨w,hwH,hw.1.le,hw.2.le⟩)
  have ho := (osc u a s).trans hρu
  have htri := abs_sub_le (q (a+u)-q a) (q (s+u)-q s) 0
  simp only [sub_zero] at htri
  linarith

/-- Full polynomial hit-cover theorem under the exact oscillation-seminorm
    axioms. The literal oscillation definition is discharged separately. -/
theorem hit_cover_bound (ρ q : ℝ → ℝ) (hρ : PhaseSeminorm ρ)
    (hq : Continuous q) (H : Set ℝ) (hH : IsClosed H)
    (n : ℕ) (hn : 0 < n) (centers : Fin n → ℝ) (B : ℝ)
    (hB : 0 < B)
    (gap : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Ioo a b, t ∉ H) → |q b-q a| ≤ B)
    (cover : ∀ z ∈ H, ∃ i, ρ (z-centers i) ≤ B)
    (osc : ∀ t x z : ℝ, |(q (x+t)-q x)-(q (z+t)-q z)| ≤ ρ t)
    (tight : ∀ t a : ℝ, 2*a < ρ t → ∃ y, a < |q (y+t)-q y|) :
    ∀ t, ρ t ≤ 32*(n:ℝ)*((n:ℝ)+2)*B := by
  classical
  let R : ℝ := 16*((n:ℝ)+1)*B
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  intro t
  by_contra! bad
  have hR : 0 < R := by dsimp [R]; positivity
  have hBound : R ≤ 32*(n:ℝ)*((n:ℝ)+2)*B := by
    dsimp [R]
    have hN : 0 ≤ ((n:ℝ)-1)*((n:ℝ)+1) := mul_nonneg (sub_nonneg.mpr hn1) (by positivity)
    have hN2 : 0 ≤ ((((n:ℝ)-1)*((n:ℝ)+1)))*B := mul_nonneg hN hB.le
    nlinarith [mul_pos hnR hB]
  obtain ⟨v,hv,hvR,hfirst⟩ := first_crossing ρ hρ R hR ⟨t,hBound.trans_lt bad⟩
  have hAbs : 2*((8*(n:ℝ)+7)*B)<ρ v := by rw [hvR]; dsimp [R]; linarith
  obtain ⟨y,hy⟩ := tight v ((8*(n:ℝ)+7)*B) hAbs
  have huExists : ∃ u>0, u≤v ∧ ∀ s, (H ∩ Icc s (s+u)).Nonempty := by
    by_cases hp : 0≤q (y+v)-q y
    · rw [abs_of_nonneg hp] at hy
      exact excursion_forces_hits ρ q hρ hq H hH n hn centers B y v hB hv gap cover osc hy
    · rw [abs_of_neg (lt_of_not_ge hp)] at hy
      have gapNeg : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Ioo a b, t ∉ H) →
          |(-q b)-(-q a)| ≤ B := by
        intro a b hab hh
        rw [show -q b - -q a = -(q b-q a) by ring,abs_neg]
        exact gap a b hab hh
      have oscNeg : ∀ t x z : ℝ, |(-q (x+t)-(-q x))-(-q (z+t)-(-q z))|≤ρ t := by
        intro t x z
        rw [show -q (x+t)- -q x - (-q (z+t)- -q z) =
          -((q (x+t)-q x)-(q (z+t)-q z)) by ring,abs_neg]
        exact osc t x z
      exact excursion_forces_hits ρ (fun x=>-q x) hρ hq.neg H hH n hn centers B y v hB hv gapNeg
          cover oscNeg (by linarith)
  obtain ⟨u,hu,huv,hhits⟩ := huExists
  have hglobal : ∀ s, ∃ i, ρ (s-centers i) ≤ R+B := by
    intro s
    obtain ⟨z,hz⟩ := hhits s
    obtain ⟨i,hi⟩ := cover z hz.1
    refine ⟨i,?_⟩
    have hzu : |z-s|≤v := by
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2.1)]
      linarith [hz.2.2,huv]
    have hzρ := hfirst (z-s) hzu
    have hzs : ρ (s-z) = ρ (z-s) := by rw [←hρ.even (z-s)]; congr 1; ring
    have hh := hρ.subadd (s-z) (z-centers i)
    rw [show s-z+(z-centers i)=s-centers i by ring,hzs] at hh
    linarith
  have hb := global_cover ρ hρ n hn centers (R+B) (by linarith) hglobal t
  have hh : 2*(n:ℝ)*(R+B) ≤ 32*(n:ℝ)*((n:ℝ)+2)*B := by
    dsimp [R]
    nlinarith [mul_nonneg hnR.le hB.le]
  exact (not_lt_of_ge (hb.trans hh)) bad

/-- The increment `q (x + t) - q x`. -/
def incr (q : ℝ → ℝ) (t x : ℝ) : ℝ := q (x+t)-q x
/-- The supremum over pairs of points of the difference between the `t`-increments of `q`. -/
noncomputable def phaseDefect (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (range (fun P : ℝ × ℝ => |incr q t P.1-incr q t P.2|))

theorem increment_bounded (q : ℝ → ℝ) (hq : UniformContinuous q) (t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |incr q t x|≤B := by
  obtain ⟨δ,hδ,hUC⟩ := (Metric.uniformContinuous_iff.mp hq) 1 (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (|t|/δ)
  have hnR : 0 < (n:ℝ) := (div_nonneg (abs_nonneg t) hδ.le).trans_lt hn
  let u := t/(n:ℝ)
  have hu : |u|<δ := by
    dsimp [u]
    rw [abs_div,abs_of_pos hnR]
    apply (div_lt_iff₀ hnR).mpr
    have hh := (div_lt_iff₀ hδ).mp hn
    linarith
  have localBound (x : ℝ) : |q (x+u)-q x|≤1 := by
    have hh : dist (x+u) x < δ := by
      rw [Real.dist_eq,show x+u-x=u by ring]
      exact hu
    exact (by simpa [Real.dist_eq] using (hUC hh).le)
  have aux (k : ℕ) : ∀ x, |q (x+(k:ℝ)*u)-q x|≤(k:ℝ) := by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 := ih x
      have h2 := localBound (x+(k:ℝ)*u)
      have htri := abs_sub_le (q ((x+(k:ℝ)*u)+u)) (q (x+(k:ℝ)*u)) (q x)
      rw [Nat.cast_succ,show x+((k:ℝ)+1)*u=(x+(k:ℝ)*u)+u by ring]
      linarith
  have en : (n:ℝ)*u=t := by dsimp [u]; field_simp
  refine ⟨n,hnR.le,?_⟩
  intro x
  have h := aux n x
  rw [en] at h
  exact h

theorem defect_bddAbove (q : ℝ → ℝ) (hq : UniformContinuous q) (t : ℝ) :
    BddAbove (range (fun P : ℝ×ℝ => |incr q t P.1-incr q t P.2|)) := by
  obtain ⟨B,_,hh⟩ := increment_bounded q hq t
  refine ⟨2*B,?_⟩
  rintro a ⟨P,rfl⟩
  calc
    _ ≤ |incr q t P.1|+|incr q t P.2| := abs_sub _ _
    _ ≤ 2*B := by linarith [hh P.1,hh P.2]

theorem defect_pair_le (q : ℝ → ℝ) (hq : UniformContinuous q) (t x y : ℝ) :
    |incr q t x-incr q t y|≤phaseDefect q t :=
  le_csSup (defect_bddAbove q hq t) ⟨(x,y),rfl⟩

theorem defect_le_of_pair (q : ℝ → ℝ) (t R : ℝ)
    (hh : ∀ x y, |incr q t x - incr q t y| ≤ R) : phaseDefect q t≤R := by
  apply csSup_le (range_nonempty _)
  rintro a ⟨P,rfl⟩
  exact hh P.1 P.2

theorem defect_nonneg (q : ℝ → ℝ) (hq : UniformContinuous q) (t : ℝ) :
    0≤phaseDefect q t := by
  have h := defect_pair_le q hq t 0 0
  simpa using h

theorem defect_zero (q : ℝ → ℝ) (hq : UniformContinuous q) :
    phaseDefect q 0=0 := by
  apply le_antisymm _ (defect_nonneg q hq 0)
  apply defect_le_of_pair
  intro x y
  simp [incr]

theorem defect_even (q : ℝ → ℝ) (hq : UniformContinuous q) (t : ℝ) :
    phaseDefect q (-t)=phaseDefect q t := by
  have he (u x : ℝ) : incr q (-u) x = -incr q u (x-u) := by
    simp only [incr]
    rw [show x-u+u=x by ring,show x+ -u=x-u by ring]
    ring
  apply le_antisymm
  · apply defect_le_of_pair
    intro x y
    rw [he t x, he t y,show -incr q t (x-t)- -incr q t (y-t)=
      -(incr q t (x-t)-incr q t (y-t)) by ring, abs_neg]
    exact defect_pair_le q hq t (x-t) (y-t)
  · apply defect_le_of_pair
    intro x y
    have hh := defect_pair_le q hq (-t) (x+t) (y+t)
    rw [he t (x+t),he t (y+t),show x+t-t=x by ring,show y+t-t=y by ring,
      show -incr q t x- -incr q t y= -(incr q t x-incr q t y) by ring,abs_neg] at hh
    exact hh

theorem defect_subadd (q : ℝ → ℝ) (hq : UniformContinuous q) (u v : ℝ) :
    phaseDefect q (u+v)≤phaseDefect q u+phaseDefect q v := by
  have he (x : ℝ) : incr q (u+v) x = incr q u x + incr q v (x+u) := by
    simp only [incr]
    rw [show x+(u+v)=x+u+v by ring]
    ring
  apply defect_le_of_pair
  intro x y
  rw [he x,he y,show incr q u x+incr q v (x+u)-(incr q u y+incr q v (y+u))=
    (incr q u x-incr q u y)+(incr q v (x+u)-incr q v (y+u)) by ring]
  calc
    _ ≤ |incr q u x-incr q u y|+|incr q v (x+u)-incr q v (y+u)| := abs_add_le _ _
    _ ≤ _ := add_le_add (defect_pair_le q hq u x y) (defect_pair_le q hq v (x+u) (y+u))

theorem defect_diff_le (q : ℝ → ℝ) (hq : UniformContinuous q) (x y : ℝ) :
    |phaseDefect q x-phaseDefect q y|≤phaseDefect q (x-y) := by
  apply abs_le.mpr
  constructor
  · have h := defect_subadd q hq (y-x) x
    rw [show y-x+x=y by ring,show y-x=-(x-y) by ring,defect_even q hq] at h
    linarith
  · have h := defect_subadd q hq (x-y) y
    rw [show x-y+y=x by ring] at h
    linarith

theorem defect_cont (q : ℝ → ℝ) (hq : UniformContinuous q) : Continuous (phaseDefect q) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨δ,hδ,huc⟩ := (Metric.uniformContinuous_iff.mp hq) (ε/3) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  apply lt_of_le_of_lt (defect_diff_le q hq y x)
  have hd : phaseDefect q (y-x)≤2*ε/3 := by
    apply defect_le_of_pair
    intro a b
    have h1 : |incr q (y-x) a|<ε/3 := by
      have hD : dist (a+(y-x)) a<δ := by rw [Real.dist_eq,show a+(y-x)-a=y-x by ring]; exact hy
      have hh := huc hD
      simpa [Real.dist_eq,incr] using hh
    have h2 : |incr q (y-x) b|<ε/3 := by
      have hD : dist (b+(y-x)) b<δ := by rw [Real.dist_eq,show b+(y-x)-b=y-x by ring]; exact hy
      have hh := huc hD
      simpa [Real.dist_eq,incr] using hh
    have hh := abs_sub (incr q (y-x) a) (incr q (y-x) b)
    linarith
  linarith

theorem defect_sem (q : ℝ → ℝ) (hq : UniformContinuous q) :
    PhaseSeminorm (phaseDefect q) :=
  ⟨defect_cont q hq,defect_zero q hq,defect_even q hq,defect_subadd q hq⟩

theorem defect_tight (q : ℝ → ℝ) (t a : ℝ) (h : 2 * a < phaseDefect q t) :
    ∃ y, a < |incr q t y| := by
  by_contra! hh
  apply (not_le_of_gt h)
  apply defect_le_of_pair
  intro x y
  have hh' := abs_sub (incr q t x) (incr q t y)
  linarith [hh x,hh y]

/-- Continuous q may be bounded on closed intervals missing H; the endpoint
    version for intervals with open interiors disjoint follows. -/
theorem gap_closure (q : ℝ → ℝ) (hq : Continuous q) (H : Set ℝ) (B : ℝ)
    (hB : 0 ≤ B)
    (closed_gap : ∀ a b : ℝ, a≤b → (∀ z∈Icc a b, z∉H) → |q b-q a|≤B) :
    ∀ a b : ℝ, a≤b → (∀ z∈Ioo a b,z∉H) → |q b-q a|≤B := by
  intro a b hab hgap
  rcases lt_or_eq_of_le hab with hlt | heq
  · by_contra! bad
    let F : ℝ→ℝ := fun u=>|q (b-u)-q (a+u)|
    have hF : Continuous F := by
      exact ((hq.comp (continuous_const.sub continuous_id)).sub
        (hq.comp (continuous_const.add continuous_id))).abs
    have F0 : F 0 = |q b-q a| := by simp [F]
    have hp : 0<(F 0-B)/2 := by rw [F0]; linarith
    obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hF.continuousAt ((F 0-B)/2) hp
    let u : ℝ := min (δ/2) ((b-a)/4)
    have hu : 0<u := by dsimp [u]; exact lt_min (by linarith) (by linarith)
    have huδ : u<δ := (min_le_left _ _).trans_lt (by linarith)
    have hua : u≤(b-a)/4 := min_le_right _ _
    have hD : dist u 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hu]; exact huδ
    have hc := hcont hD
    rw [Real.dist_eq] at hc
    have hg := closed_gap (a+u) (b-u) (by linarith) (by
      intro z hz
      exact hgap z ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    have hgu : F u≤B := hg
    have hc' := (abs_lt.mp hc).1
    linarith
  · rw [heq,sub_self,abs_zero]
    exact hB

/-- Literal oscillation phase-defect hit-cover theorem from a uniformly
    continuous real phase. This gives the same 32 n(n+2) B as the written proof. -/
theorem actual_hit_cover_bound (q : ℝ → ℝ) (hq : UniformContinuous q)
    (H : Set ℝ) (hH : IsClosed H) (n : ℕ) (hn : 0 < n) (centers : Fin n → ℝ)
    (B : ℝ) (hB : 0 < B)
    (gap : ∀ a b : ℝ, a≤b → (∀ z∈Icc a b,z∉H) → |q b-q a|≤B)
    (cover : ∀ z∈H, ∃ i, phaseDefect q (z-centers i)≤B) :
    ∀ t, phaseDefect q t≤32*(n:ℝ)*((n:ℝ)+2)*B :=
  hit_cover_bound (phaseDefect q) q (defect_sem q hq) hq.continuous H hH n hn centers B hB
    (gap_closure q hq.continuous H B hB.le gap) cover (defect_pair_le q hq) (defect_tight q)

theorem empty_hit_cover_bound (q : ℝ → ℝ) (B : ℝ)
    (gap : ∀ a b : ℝ, a≤b → |q b-q a|≤B) :
    ∀ t, phaseDefect q t≤2*B := by
  intro t
  apply defect_le_of_pair
  intro x y
  have absinc (z : ℝ) : |incr q t z|≤B := by
    rcases le_total z (z+t) with h | h
    · exact gap z (z+t) h
    · rw [incr,abs_sub_comm]
      exact gap (z+t) z h
  calc
    _≤|incr q t x|+|incr q t y| := abs_sub _ _
    _≤2*B := by linarith [absinc x,absinc y]


end FourierHitCover

end FourierBank
