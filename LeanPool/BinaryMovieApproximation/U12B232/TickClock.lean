/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B229.CanonicalJ1
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite set of literal jumps can all be moved to their first
following sample times by a real order clock. No enumeration or
pathwise bilateral independence is used. -/

@[expose] public section
namespace U12B232
open Set Filter U12B229
noncomputable section



open scoped Topology Classical BigOperators in
/-- Round a time down to the grid of step size `h`, for positive `h`. -/
def readTick (h t : ℝ) : ℝ := h*(⌊t/h⌋:ℤ)
open scoped Topology Classical BigOperators in
/-- Round a time up to the grid of step size `h`, for positive `h`. -/
def nextTick (h t : ℝ) : ℝ := h*(⌈t/h⌉:ℤ)

open scoped Topology Classical BigOperators in
theorem readTick_bounds {h : ℝ} (hp : 0 < h) (t : ℝ) :
    t-h<readTick h t ∧ readTick h t≤t := by
  have A := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t/h))
  have B := (le_div_iff₀ hp).mp (Int.floor_le (t/h))
  unfold readTick
  constructor <;> linarith

open scoped Topology Classical BigOperators in
theorem nextTick_bounds {h : ℝ} (hp : 0 < h) (t : ℝ) :
    t≤nextTick h t ∧ nextTick h t<t+h := by
  have A := (div_le_iff₀ hp).mp (Int.le_ceil (t/h))
  have B := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t/h)) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at B
  unfold nextTick
  constructor <;> linarith

open scoped Topology Classical BigOperators in
theorem readTick_iff {h : ℝ} (hp : 0 < h) (s t : ℝ) :
    t≤readTick h s ↔ nextTick h t≤s := by
  unfold readTick nextTick
  rw [mul_comm h,←div_le_iff₀ hp,←Int.ceil_le,Int.le_floor,le_div_iff₀ hp,mul_comm]

open scoped Topology Classical BigOperators in
/-- Triangular test function centered at `a`, with unit peak and radius `ρ` for positive `ρ`. -/
def hat (ρ a t : ℝ) : ℝ := max (1-|t-a|/ρ) 0

open scoped Topology Classical BigOperators in
theorem hat_bounds {ρ : ℝ} (rp : 0 < ρ) (a t : ℝ) : 0≤hat ρ a t ∧ hat ρ a t≤1 :=
  ⟨le_max_right ..,max_le (sub_le_self _ (div_nonneg (abs_nonneg _) rp.le)) (by norm_num)⟩

open scoped Topology Classical BigOperators in
theorem hat_center (ρ a : ℝ) : hat ρ a a=1 := by simp [hat]

open scoped Topology Classical BigOperators in
theorem hat_zero {ρ a t : ℝ} (rp : 0 < ρ) (h : ρ ≤ |t - a|) : hat ρ a t=0 := by
  unfold hat
  exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ rp).mpr (by simpa using h)))

open scoped Topology Classical BigOperators in
theorem hat_diff {ρ : ℝ} (rp : 0 < ρ) (a s t : ℝ) :
    |hat ρ a t-hat ρ a s|≤|t-s|/ρ := by
  calc
    _ ≤ |(1-|t-a|/ρ)-(1-|s-a|/ρ)| := by
      simpa only [hat] using
        abs_max_sub_max_le_abs (1-|t-a|/ρ) (1-|s-a|/ρ) 0
    _ = abs (abs (t-a)-abs (s-a))/ρ := by
      rw [show (1-|t-a|/ρ)-(1-|s-a|/ρ)=-((|t-a|-|s-a|)/ρ) by ring,
        abs_neg,abs_div,abs_of_pos rp]
    _ ≤ |t-s|/ρ := by
      apply (div_le_div_iff_of_pos_right rp).mpr
      simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (t-a) (s-a)

open scoped Topology Classical BigOperators in
theorem finite_pos_lower {α : Type*} (s : Finset α) (v : α → ℝ) (p : ∀ x ∈ s, 0 < v x) :
    ∃ ρ>0,∀ x∈s,ρ≤v x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ,dp,d⟩:=ih (fun x hx=>p x (Finset.mem_insert_of_mem hx))
    have a0 := p a (Finset.mem_insert_self a s)
    refine ⟨min (v a) δ,lt_min a0 dp,fun x hx=>?_⟩
    rcases Finset.mem_insert.mp hx with rfl|m
    · exact min_le_left ..
    · exact (min_le_right ..).trans (d x m)

open scoped Topology Classical BigOperators in
theorem separated_radius (S : Finset ℝ) {a b : ℝ} (an : a ∉ S) (bn : b ∉ S) :
    ∃ ρ>0,(∀ t∈S,ρ≤|a-t| ∧ ρ≤|b-t|) ∧ (∀ t∈S,∀ s∈S,s≠t→ρ≤|s-t|) := by
  obtain ⟨l,lp,L⟩:=finite_pos_lower S (fun t=>min |a-t| |b-t|) (by
    intro x hx
    exact lt_min (abs_pos.mpr (sub_ne_zero.mpr (fun e=>an (e ▸ hx))))
      (abs_pos.mpr (sub_ne_zero.mpr (fun e=>bn (e ▸ hx)))))
  let F (p : ℝ×ℝ) : ℝ := if p.1=p.2 then 1 else |p.1-p.2|
  obtain ⟨r,rp,R⟩:=finite_pos_lower (S×ˢS) F (by
    intro x _
    unfold F
    split
    · exact one_pos
    · exact abs_pos.mpr (sub_ne_zero.mpr ‹_›))
  refine ⟨min l r,lt_min lp rp,fun t ht=>⟨(min_le_left ..).trans ((L t ht).trans (min_le_left ..)),
    (min_le_left ..).trans ((L t ht).trans (min_le_right ..))⟩,fun t ht s hs ne=>?_⟩
  have h := R (s,t) (Finset.mem_product.mpr ⟨hs,ht⟩)
  exact (min_le_right ..).trans (by simpa [F,ne] using h)

open scoped Topology Classical BigOperators in
theorem finite_tick_clock (S : Finset ℝ) {a b ε : ℝ} (an : a ∉ S) (bn : b ∉ S) (ep : 0 < ε) :
    ∃ δ>0,∀ h,0<h→h<δ→∃ c : ℝ ≃o ℝ,
      c a=a ∧ c b=b ∧ (∀ t,|c t-t|<ε) ∧ ∀ t∈S,c t=nextTick h t := by
  obtain ⟨ρ,rp,Ends,Sep⟩:=separated_radius S an bn
  let M : ℝ := S.card+1
  have Mp : 0<M := by dsimp [M]; positivity
  let δ := min ε ρ/(2*M)
  have dp : 0<δ := div_pos (lt_min ep rp) (by positivity)
  refine ⟨δ,dp,fun h hp hh=>?_⟩
  have K : (S.card:ℝ)*h<min ε ρ/2 := by
    have H := (lt_div_iff₀ (by positivity : 0<2*M)).mp hh
    have non : (0:ℝ)≤S.card := by positivity
    dsimp [M] at H
    nlinarith
  have Ke : (S.card:ℝ)*h<ε := by linarith [min_le_left ε ρ]
  have Kr : (S.card:ℝ)*h/ρ<1 := by
    apply (div_lt_iff₀ rp).mpr
    linarith [min_le_right ε ρ]
  let D (t : ℝ) := nextTick h t-t
  have hd (t : ℝ) : 0≤D t ∧ D t≤h := by
    obtain ⟨x,y⟩:=nextTick_bounds hp t
    exact ⟨by dsimp [D];linarith,by dsimp [D];linarith⟩
  let F (x : ℝ) := ∑ t∈S,D t*hat ρ t x
  let q (x : ℝ) := x+F x
  have FB (x : ℝ) : 0≤F x ∧ F x≤(S.card:ℝ)*h := by
    have hi (t : ℝ) : D t*hat ρ t x≤h := by
      calc
        _ ≤ D t*1 := mul_le_mul_of_nonneg_left (hat_bounds rp t x).2 (hd t).1
        _ ≤ _ := by simpa using (hd t).2
    refine ⟨Finset.sum_nonneg fun t _=>mul_nonneg (hd t).1 (hat_bounds rp t x).1,?_⟩
    calc
      _ ≤ ∑ _t∈S,h := Finset.sum_le_sum fun t _=>hi t
      _ = _ := by simp
  have FD (x y : ℝ) : |F y-F x|≤((S.card:ℝ)*h/ρ)*|y-x| := by
    unfold F
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ t∈S,|D t*hat ρ t y-D t*hat ρ t x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t∈S,h*(|y-x|/ρ) := Finset.sum_le_sum fun t _=>by
        rw [←mul_sub,abs_mul,abs_of_nonneg (hd t).1]
        exact (mul_le_mul_of_nonneg_left (hat_diff rp t x y) (hd t).1).trans
          (mul_le_mul_of_nonneg_right (hd t).2 (div_nonneg (abs_nonneg _) rp.le))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring
  have qm : StrictMono q := by
    intro x y xy
    have v := (FD x y)
    rw [abs_of_pos (sub_pos.mpr xy)] at v
    have u := (abs_le.mp v).1
    have le := mul_lt_mul_of_pos_right Kr (sub_pos.mpr xy)
    dsimp only [q]
    linarith
  have qC : Continuous q := by
    have fc : Continuous F := continuous_finsetSum _ (fun i _=>by
      have C : Continuous (hat ρ i) := by unfold hat;fun_prop
      exact continuous_const.mul C)
    exact continuous_id.add fc
  have qs : Function.Surjective q := by
    intro y
    let z := y-(S.card:ℝ)*h-1
    have zy : z≤y := by dsimp [z];nlinarith [show (0:ℝ)≤(S.card:ℝ)*h by positivity]
    have ql : q z≤y := by dsimp only [q,z];linarith [(FB z).2]
    have qr : y≤q y := by dsimp only [q];linarith [(FB y).1]
    obtain ⟨x,_,e⟩:=intermediate_value_Icc zy qC.continuousOn (show y∈Icc (q z) (q y) from ⟨ql,qr⟩)
    exact ⟨x,e⟩
  let c := StrictMono.orderIsoOfSurjective q qm qs
  refine ⟨c,?_,?_,fun t=>?_,fun t ht=>?_⟩
  · change a+F a=a
    rw [show F a=0 from Finset.sum_eq_zero
      (fun t ht=>by rw [hat_zero rp (Ends t ht).1,mul_zero]),add_zero]
  · change b+F b=b
    rw [show F b=0 from Finset.sum_eq_zero
      (fun t ht=>by rw [hat_zero rp (Ends t ht).2,mul_zero]),add_zero]
  · change |t+F t-t|<ε
    rw [add_sub_cancel_left,abs_of_nonneg (FB t).1]
    exact (FB t).2.trans_lt Ke
  · change t+F t=nextTick h t
    have e : F t=D t := by
      unfold F
      rw [Finset.sum_eq_single_of_mem t ht (fun s hs ne=>by
        rw [hat_zero rp (Sep s hs t ht ne.symm),mul_zero]),hat_center,mul_one]
    rw [e]
    unfold D
    ring

end
end U12B232
