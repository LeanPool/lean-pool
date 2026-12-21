/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzvDirectedProbe

/-! Recover the clipped physical edges of the S2 film solely from
forward/backward rational evaluations, including the containing A visit. -/

@[expose] public section
noncomputable section


namespace A62U12.Ideal
open MeasureTheory Set Real
theorem layer_of_runs {R : ℝ} (hR : 0 ≤ R) (m : Film) (x : ℕ → ℝ) (x0 : x 0 = 0)
    (inc : StrictMono x) (runs : ∀ n t, x n < t → t < x (n + 1) → m t = on false n) (n : ℕ) :
    layer R m n=min R (x n) := by
  induction n with
  | zero => simp [layer,x0,min_eq_right hR]
  | succ n ih =>
    rw [layer,ih]
    apply seek_step hR (x0 ▸ inc.monotone (Nat.zero_le n)) (inc (Nat.lt_succ_self n)) (inc
      (Nat.lt_succ_self (n+1)))
    · intro t l h;rw [runs n t l h,Nat.cast_add_one,on_next];simp
    · exact runs (n+1)
/-- Forward offsets of interval boundaries from the proposed origin, initialized at zero. -/
def forwardEdge (v : Lengths) (a : ℝ) : ℕ→ℝ
  | 0 => 0
  | n+1 => edge v (n+1:ℕ)-a
/-- Backward distances from the proposed origin to successive leftward interval boundaries. -/
def backwardEdge (v : Lengths) (a : ℝ) : ℕ→ℝ
  | 0 => 0
  | n+1 => a-edge v (-(n:ℤ))
theorem forward_runs {v : Lengths} (hg : good v) {a : ℝ} (h : (v, a) ∈ inside) :
    StrictMono (forwardEdge v a) ∧ ∀ n t,forwardEdge v a n<t → t<forwardEdge v a (n+1) →
      paintAt true false (v,a) t=on false n := by
  have z := edge_zero v;have one : edge v 1=(v 0:ℝ) := by simpa [z] using edge_next v 0
  constructor
  · apply strictMono_nat_of_lt_succ;intro n;cases n with
    | zero => change 0<edge v 1-a;rw [one];exact sub_pos.mpr h.2
    | succ n =>
      change edge v _-a<edge v _-a;apply sub_lt_sub_right;apply edge_strict hg;omega
  · intro n t l r;apply paint_owns hg
    · cases n with
      | zero => change (0:ℝ)<t at l;change edge v 0≤a+t;linarith [h.1]
      | succ n => change edge v _-a<t at l;linarith
    · change t<edge v (n+1:ℕ)-a at r
      rw [Nat.cast_add_one] at r;linarith
theorem backward_runs {v : Lengths} (hg : good v) {a : ℝ} (h : (v, a) ∈ inside) :
    StrictMono (backwardEdge v a) ∧ ∀ n t,backwardEdge v a n<t → t<backwardEdge v a (n+1) →
      paintAt true false (v,a) (-t)=on false n := by
  have z := edge_zero v;have one : edge v 1=(v 0:ℝ) := by simpa [z] using edge_next v 0
  constructor
  · apply strictMono_nat_of_lt_succ;intro n;cases n with
    | zero => simpa [backwardEdge,z] using h.1
    | succ n =>
      change a-edge v _<a-edge v _;apply sub_lt_sub_left;apply edge_strict hg;omega
  · intro n t l r;rw [←on_neg false (n:ℤ)];apply paint_owns hg
    · change t<a-edge v (-(n:ℤ)) at r;linarith
    · cases n with
      | zero => change 0<t at l;change a+ -t<edge v 1;linarith [h.2]
      | succ n =>
        change a-edge v (-(n:ℤ))<t at l
        rw [show -((n+1:ℕ):ℤ)+1= -(n:ℤ) by omega];linarith
/-- Decode an integer-indexed boundary by seeking forwards or backwards, with separate caps. -/
def decoded (L R : ℝ) (m : Film) (i : ℤ) :=
  if (0 : ℤ) < i then layer R m i.toNat else -layer L (fun t => m (-t)) (1-i).toNat
theorem decoded_meas (L R : ℝ) (i : ℤ) : Measurable (fun m => decoded L R m i) := by
  unfold decoded;split_ifs
  · exact layer_meas ..
  · exact ((layer_meas ..).comp (Measurable.of_eval (fun t => measurable_pi_apply (-t)))).neg
/-- Clamp time to the interval between the left and right observation horizons. -/
def clipped (L R t : ℝ) := max (-L) (min R t)
theorem decoded_paint {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) {v : Lengths} {a : ℝ} (hg : good v) (h :
    (v,
    a) ∈ inside) (i : ℤ) :
    decoded L R (paintAt true false (v,a)) i=clipped L R (edge v i-a) := by
  have hp := forward_runs hg h;have hm := backward_runs hg h
  cases i with
  | ofNat i =>
    cases i with
    | zero =>
      simp [decoded,layer_of_runs hL _ _ rfl hm.1 hm.2,backwardEdge,edge_zero,clipped,min_eq_right
          (by linarith [h.1] : -a≤R),←max_neg_neg]
    | succ n =>
      have pos := hp.1 (Nat.zero_lt_succ n)
      change 0<edge v (n+1:ℕ)-a at pos
      simp [decoded,layer_of_runs hR _ _ rfl hp.1 hp.2,forwardEdge,clipped]
      push_cast at pos;constructor <;> linarith
  | negSucc n =>
    have nn : (1-Int.negSucc n).toNat=n+2 := by omega
    have ix : -((n+1:ℕ):ℤ)=Int.negSucc n := by omega
    have pos := hm.1 (Nat.zero_lt_succ (n+1))
    change 0<a-edge v (-((n+1:ℕ):ℤ)) at pos;rw [ix] at pos
    have e := layer_of_runs hL _ _ rfl hm.1 hm.2 (n+2)
    simp only [backwardEdge,ix] at e
    simp [decoded,nn,e,clipped,min_eq_right
      (by linarith : edge v (Int.negSucc n)-a≤R),←max_neg_neg,neg_sub]
end A62U12.Ideal
