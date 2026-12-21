/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ8PoissonMoments

/-! The signed periodic clock and honest seam charges at a fixed physical
age. The bad stop is an explicit event of the two Poisson endpoints. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open scoped NNReal
private theorem elin {u : ℝ≥0} {f g : ℕ → ℝ} {v w : ℝ} (a b : ℝ)
    (hf : Eval u f v) (hg : Eval u g w) :
    Eval u (fun x => a*f x+b*g x) (a*v+b*w) := by
  unfold Eval at *
  convert (hf.mul_left a).add (hg.mul_left b) using 1
  ext k; ring
theorem pair_linear {u v : ℝ≥0} {f g s t} (a b : ℝ)
    (hf : PairEval u v f s) (hg : PairEval u v g t) :
    PairEval u v (fun x y => a*f x y+b*g x y) (a*s+b*t) := by
  obtain ⟨h,hi,ho⟩ := hf; obtain ⟨k,ki,ko⟩ := hg
  exact ⟨_,fun x => elin a b (hi x) (ki x),elin a b ho ko⟩
private theorem single_bound {u : ℝ≥0} {f g : ℕ → ℝ} {s : ℝ}
    (h : Eval u g s) (lo : ∀ x, 0 ≤ f x) (le : ∀ x, f x ≤ g x) :
    (∑' x, pm u x*f x) ≤ s := by
  unfold Eval at h
  have lo' x := mul_nonneg (pm_nonneg u x) (lo x)
  have le' x := mul_le_mul_of_nonneg_left (le x) (pm_nonneg u x)
  exact ((Summable.of_nonneg_of_le lo' le' h.summable).tsum_le_tsum le' h.summable).trans_eq
    h.tsum_eq
theorem pair_bound {u v : ℝ≥0} {f g : ℕ → ℕ → ℝ} {s : ℝ}
    (h : PairEval u v g s) (lo : ∀ x y, 0 ≤ f x y) (le : ∀ x y, f x y ≤ g x y) :
    pairMean u v f ≤ s := by
  obtain ⟨h,hi,ho⟩ := h
  exact single_bound ho (fun x => tsum_nonneg fun y => mul_nonneg (pm_nonneg _ _) (lo x y))
    (fun x => single_bound (hi x) (lo x) (le x))
theorem attempts (v : ℝ≥0) :
    PairEval (2*v) v (fun x y => (x:ℝ)+y) (3*(v:ℝ)) := by
  refine ⟨fun x => (x:ℝ)+v,fun x => ?_,?_⟩
  · simpa using quartic v (x:ℝ) 1 0 0 0
  · convert quartic (2*v) (v:ℝ) 1 0 0 0 using 1
    · ext x; ring
    · push_cast; ring

/-- Centered representative on the actual ring -R,...,R. -/
def signed (R : ℕ) (k : ℤ) : ℤ := (k+R) % (2*(R:ℤ)+1)-R
theorem signed_clean (R x y : ℕ) (h : x + y ≤ R) : signed R ((x:ℤ)-y)=(x:ℤ)-y := by
  simp only [signed,Int.emod_eq_of_lt (by omega : 0 ≤ (x:ℤ)-y+R)
    (by omega : (x:ℤ)-y+R<2*(R:ℤ)+1)]; omega
theorem signed_step (R : ℕ) (k e : ℤ) : signed R (signed R k+e)=signed R (k+e) := by
  unfold signed
  rw [show ((k+R)%(2*(R:ℤ)+1)-R+e+R)=(k+R)%(2*(R:ℤ)+1)+e by ring,
      Int.emod_add_emod,show k+R+e=k+e+R by ring]
/-- No ordering of these right and left attempts can cross the seam before
time t unless the endpoint pair has enough attempts. -/
theorem no_prefix_wrap (R x y : ℕ) (h : x + y ≤ R) :
    ∀ x'≤x, ∀ y'≤y, signed R ((x':ℤ)-y')=(x':ℤ)-y' := by
  intro x' hx y' hy; exact signed_clean _ _ _ (by omega)
theorem seam_tail (v : ℝ≥0) {R : ℕ} (hR : 0 < R) :
    pairMean (2*v) v (fun x y => if R<x+y then 1 else 0) ≤ 3*(v:ℝ)/R := by
  have h := pair_linear (1/(R:ℝ)) 0 (attempts v) (attempts v)
  apply le_trans _ (show (1/(R:ℝ))*(3*(v:ℝ))+0*(3*(v:ℝ))=3*(v:ℝ)/R by ring).le
  apply pair_bound h
  · intro x y; split <;> norm_num
  · intro x y
    simp only [zero_mul,add_zero,one_div]
    by_cases e : R<x+y
    · rw [ite_eq_left e,←div_eq_inv_mul]
      apply (le_div_iff₀ (by positivity)).mpr
      simpa using (show (R:ℝ)≤(x:ℝ)+y by exact_mod_cast e.le)
    · rw [ite_eq_right e]; positivity

/-- True time and reading fall on opposite sides of a threshold, allowing margin `a`. -/
def bad (t z a r : ℝ) : Prop := (t≤z ∧ z+a≤r) ∨ (z≤t ∧ r≤z-a)
instance (t z a r : ℝ) : Decidable (bad t z a r) := inferInstanceAs (Decidable (_ ∨ _))
theorem bad_distance {t z a r : ℝ} (h : bad t z a r) : |t-z|+a ≤ |r-t| := by
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]; linarith [le_abs_self (r-t)]
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]; linarith [neg_le_abs (r-t)]

/-- Poisson-pair weight of a threshold crossing error in the signed ring reading. -/
def crossing (R n : ℕ) (t : ℝ≥0) (z a : ℝ) : ℝ :=
  pairMean (2*(n*t)) (n*t) fun x y =>
    if bad t z a ((signed R ((x:ℤ)-y):ℝ)/n) then 1 else 0

theorem crossing_bound (R n : ℕ) (t : ℝ≥0) (z a : ℝ) (hn : 0 < n) (hR : 0 < R)
    (hgap : 0 < |(t : ℝ) - z| + a) :
    crossing R n t z a ≤
      (27*((n:ℝ)*t)^2+3*((n:ℝ)*t))/((n:ℝ)*(|(t:ℝ)-z|+a))^4 + 3*((n:ℝ)*t)/R := by
  let v : ℝ≥0 := n*t
  let D := (n:ℝ)*(|(t:ℝ)-z|+a)
  have dn : 0<D := mul_pos (by positivity) hgap
  have vr : (v:ℝ)=(n:ℝ)*t := by simp [v]
  have h := pair_linear (1/D^4) (1/(R:ℝ)) (centered4 v) (attempts v)
  apply le_trans _ (show 1/D^4*(27*(v:ℝ)^2+3*v)+1/(R:ℝ)*(3*(v:ℝ))=_ by rw [vr]; dsimp [D]; ring).le
  apply pair_bound h
  · intro x y; split <;> norm_num
  · intro x y
    have p : 0 ≤ 1/D^4*(((x:ℝ)-y-v)^4) := by positivity
    have q : 0 ≤ 1/(R:ℝ)*((x:ℝ)+y) := by positivity
    by_cases e : bad t z a ((signed R ((x:ℤ)-y):ℝ)/n)
    · rw [ite_eq_left e]
      by_cases clean : x+y ≤ R
      · rw [signed_clean _ _ _ clean] at e
        push_cast at e
        have gap := mul_le_mul_of_nonneg_left (bad_distance e) (show (0:ℝ)≤n by positivity)
        have ident : (n:ℝ)*|((x:ℝ)-y)/n-t|=|(x:ℝ)-y-v| := by
          rw [← abs_of_nonneg (show (0:ℝ)≤n by positivity),←abs_mul,
            abs_of_nonneg (show (0:ℝ)≤n by positivity), vr]
          congr 1; field_simp
        rw [ident] at gap
        have fourth := pow_le_pow_left₀ dn.le gap 4
        rw [pow_abs,abs_of_nonneg (by positivity)] at fourth
        have u : 1 ≤ (1/D^4)*(((x:ℝ)-y-v)^4) := by
          rw [one_div,←div_eq_inv_mul]; exact (one_le_div (by positivity)).mpr fourth
        linarith only [u,q]
      · have enough : (R:ℝ) ≤ (x:ℝ)+y := by exact_mod_cast (Nat.le_of_lt (by omega : R<x+y))
        have u : 1 ≤ 1/(R:ℝ)*((x:ℝ)+y) := by
          rw [one_div,←div_eq_inv_mul]; exact (one_le_div (by positivity)).mpr enough
        linarith only [u,p]
    · rw [ite_eq_right e]; linarith only [p,q]
end A62U12.Accuracy
