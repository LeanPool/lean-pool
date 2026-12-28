/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Trace

/-! # Loss of one dimension under vanishing endpoint tests

A mixed product with a * single * nonzero factor suffices to identify
all projected radii up to sign. In particular there is no need to
choose a basis for the quotient plane or to put a topology on it.
-/
@[expose] public section

namespace FourTranslations
open Module Finset
noncomputable section

variable {m n : ℕ} {r s x y : ℂ} {V : Space}

theorem separate_point (h : x ∉ V) : ∃ F : Form, Kills V F ∧ F x ≠ 0 := by
  classical
  obtain ⟨F, ne, e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨F, fun w hw => ?_, ne⟩
  have a : F w ∈ V.map F := ⟨w, hw, rfl⟩
  rw [e] at a
  exact a

theorem dual_closed (h : ∀ F : Form, Kills V F → F x = 0) : x ∈ V := by
  classical
  by_contra e
  obtain ⟨F, k, b⟩ := separate_point e
  exact b (h F k)

/-- Two vectors represent the same coset up to a sign modulo `V`. -/
def Signed (V : Space) (x y : ℂ) := x - y ∈ V ∨ x + y ∈ V

theorem signed_of_test {F : Form} (k : Kills V F) (ne : F y ≠ 0)
    (h : ∀ G : Form, Kills V G → test F G x = test F G y) : Signed V x y := by
  classical
  have e : F x ^ 2 = F y ^ 2 := by simpa [test, sq] using h F k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · left
    apply dual_closed
    intro G g
    rw [map_sub, sub_eq_zero]
    exact mul_left_cancel₀ ne (by simpa only [test, e] using h G g)
  right
  apply dual_closed
  intro G g
  rw [map_add]
  apply mul_left_cancel₀ ne
  have b := h G g
  rw [test, test, e] at b
  linarith

theorem signed_of_all
    (h : ∀ F G : Form, Kills V F → Kills V G → test F G x = test F G y) :
    Signed V x y := by
  classical
  by_cases a : y ∈ V
  · left
    apply dual_closed
    intro F k
    have e := h F F k k
    rw [test, test, k _ a, mul_zero] at e
    rw [map_sub, k _ a, sub_zero]
    exact (mul_eq_zero.mp e).elim id id
  obtain ⟨F, k, b⟩ := separate_point a
  exact signed_of_test k b (fun G g => h F G k g)

/-- The directional moments vanish for every pair of linear forms that kill `V`. -/
def Vanishes (V : Space) (n : ℕ) (r : ℂ) :=
  ∀ F G : Form, Kills V F → Kills V G → ∀ d, moment n r d F G = 0

/-- Both polygons have equal directional moments for every pair of forms that kill `V`. -/
def Balanced (V : Space) (m : ℕ) (r : ℂ) (n : ℕ) (s : ℂ) :=
  ∀ F G : Form, Kills V F → Kills V G → ∀ d, moment m r d F G = moment n s d F G

theorem Balanced.symm (b : Balanced V m r n s) : Balanced V n s m r :=
  fun F G f g d => (b F G f g d).symm

theorem Balanced.transfer (b : Balanced V m r n s) (a : Vanishes V m r) : Vanishes V n s :=
  fun F G f g d => (b F G f g d).symm.trans (a F G f g d)

theorem Vanishes.signed (a : Vanishes V n r) (hn : 3 ≤ n) (ev : Even n) (hr : r ≠ 0)
    (i : ℕ) (hi : i < n) : Signed V (radial n r i) r :=
  signed_of_all fun F G f g => constant_of_zero hn ev hr (a F G f g) i hi

theorem Vanishes.small (a : Vanishes V n r) (hn : 3 ≤ n) (ev : Even n) (hr : r ≠ 0) :
    radii n r ≤ V ⊔ Submodule.span ℚ {r} := by
  classical
  apply radii_le
  intro i hi
  let U := V ⊔ Submodule.span ℚ {r}
  have h : r ∈ U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton r))
  rcases a.signed hn ev hr i hi with p | p
  · simpa using U.add_mem (Submodule.mem_sup_left p) h
  simpa using U.sub_mem (Submodule.mem_sup_left p) h

theorem Signed.test_eq (a : Signed V x y) {F G : Form} (f : Kills V F) (g : Kills V G) :
    test F G x = test F G y := by
  classical
  rcases a with h | h
  · rw [test, test, sub_eq_zero.mp ((map_sub F _ _).symm.trans (f _ h)),
      sub_eq_zero.mp ((map_sub G _ _).symm.trans (g _ h))]
  have p : F x = -F y := eq_neg_of_add_eq_zero_left ((map_add F _ _).symm.trans (f _ h))
  have q : G x = -G y := eq_neg_of_add_eq_zero_left ((map_add G _ _).symm.trans (g _ h))
  rw [test, test, p, q, neg_mul_neg]

/-- Unless all moments vanish, each projected span lies in the other. -/
theorem Balanced.dichotomy (b : Balanced V m r n s) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ev : Even n) (hs : s ≠ 0) :
    radii n s ≤ V ⊔ radii m r ∨ Vanishes V n s := by
  classical
  by_cases all : ∀ i < n, radial n s i ∈ V ⊔ radii m r
  · exact .inl (radii_le all)
  right
  push Not at all
  obtain ⟨i, hi, miss⟩ := all
  obtain ⟨F, k, h⟩ := separate_point miss
  have f : Kills V F := fun _ a => k _ (Submodule.mem_sup_left a)
  have stepEq (G : Form) (g : Kills V G) (j : ℕ) (hj : j < n) :
      test F G (radial n s j) = test F G s := by
    refine constant_of_zero hn ev hs (fun d => ?_) j hj
    rw [← b F G f g]
    have z (l : ℕ) : F (radial m r l) = 0 := k _ (Submodule.mem_sup_right (radial_mem hm _ _))
    simp [moment, trace, test, z]
  have ne : F s ≠ 0 := by
    intro zero
    have e := stepEq F f i hi
    simp [test, zero, h] at e
  have sign (j : ℕ) (hj : j < n) : Signed V (radial n s j) s :=
    signed_of_test f ne (fun G g => stepEq G g j hj)
  intro L H l u d
  have eq (j : ℕ) (hj : j ≤ n) : test L H (radial n s j) = test L H s := by
    rcases hj.eq_or_lt with rfl | t
    · rw [radial_end hn]
    exact (sign j t).test_eq l u
  unfold moment trace
  apply sum_eq_zero
  intro j hj
  have t := mem_range.mp hj
  simp only [zero_add, eq j t.le, eq (j + 1) t, sub_self, ite_self]

/-- In a centrally symmetric regular polygon with an inscribed regular
hexagon the possible loss of one dimension disappears. -/
theorem Vanishes.sixfold (a : Vanishes V n r) (hr : r ≠ 0)
    {k : ℕ} (kp : 0 < k) (fac : n = 6 * k) : radii n r ≤ V := by
  classical
  have hn : 3 ≤ n := by omega
  have ev : Even n := ⟨3 * k, by omega⟩
  have eq : step n ^ k = step 6 := by rw [fac, Conjugates.step_reduce kp]
  have unit : step 6 ^ 2 = step 6 - 1 := by
    have e : step 6 ^ 3 = -1 := by
      simpa only [show (3 : ℕ) + 3 = 6 by decide] using step_half (by decide : 0 < 3)
    have ne : step 6 + 1 ≠ 0 := by
      intro z
      have c := congrArg Complex.im z
      simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at c
      exact (step_pos (by decide : 3 ≤ 6)).ne' c
    apply mul_right_cancel₀ ne
    linear_combination e
  have rel : radial n r (k + k) = radial n r k - r := by
    rw [radial, radial, pow_add, eq,← sq, unit, mul_sub, mul_one]
  have hv : r ∈ V := by
    apply dual_closed
    intro F f
    have stepSq (i : ℕ) (hi : i < n) : F (radial n r i) ^ 2 = F r ^ 2 := by
      simpa [sq, test] using constant_of_zero hn ev hr (a F F f f) i hi
    have u := stepSq (k + k) (by omega)
    rw [rel, map_sub] at u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (stepSq k (by omega)) with w | w <;>
      rw [w] at u <;> nlinarith
  exact (a.small hn ev hr).trans (sup_le le_rfl (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr hv)))

end
end FourTranslations
