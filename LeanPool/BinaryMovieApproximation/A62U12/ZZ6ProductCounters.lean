/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ5RingWork

/-! A concrete heterogeneous product of periodic biassed walks realizes the
local generator and true escape inputs of the payment theorem. All coordinate
steps are explicit, including the seam; no independence postulate is needed. -/

@[expose] public section
noncomputable section
namespace A62U12.Work
open A62U12.Palm A62U12.Stopped
variable (s : ℕ → ℕ)
/-- Product of the first `k+1` finite ring coordinates. -/
abbrev Vec (k : ℕ) := (i : Fin (k+1)) → ZMod (s i+1)
/-- Increment or decrement the selected ring coordinate while leaving all others unchanged. -/
def stepAt {k : ℕ} (i : Fin (k + 1)) (p : Vec s k) (right : Bool) : Vec s k :=
  Function.update p i (if right then p i+1 else p i-1)
/-- Total rate of the single-coordinate moves taking vector `p` to `q`. -/
def edge {k : ℕ} (p q : Vec s k) : ℝ :=
  ∑ i, ((if q=stepAt s i p true then 2*scale i else 0)+
        (if q=stepAt s i p false then scale i else 0))
theorem edge_observable {k : ℕ} (p : Vec s k) (v : Vec s k → ℝ) :
    (∑ q, edge s p q * v q) =
      ∑ i : Fin (k+1), (2*scale i*v (stepAt s i p true) + scale i*v (stepAt s i p false)) := by
  classical
  simp only [edge,Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  simp [add_mul,ite_mul,Finset.sum_add_distrib]
theorem edge_mass {k : ℕ} (p : Vec s k) : (∑ q, edge s p q) = workPrefix pay k := by
  have e := edge_observable s p (fun _ => 1)
  rw [workPrefix,←Fin.sum_univ_eq_sum_range pay]
  simp only [mul_one] at e
  rw [e]; apply Finset.sum_congr rfl; intro i _; unfold pay; ring

theorem prefix_pos (k : ℕ) : 0 < workPrefix pay k := by
  unfold workPrefix
  apply Finset.sum_pos' (fun j _ => by simp [pay,scale])
  exact ⟨0,Finset.mem_range.mpr (by omega),by norm_num [pay,scale]⟩

/-- Clock on the product of rings using the prescribed entrance law and biased coordinate moves. -/
def concrete {k : ℕ} (a : Vec s k → ℝ) (ha : ∑ x, a x = 1) (h₀ : ∀ x, 0 ≤ a x) :
    Clock (Vec s k) where
  a := a
  unitStart := ha
  startNonneg := h₀
  rate := workPrefix pay k
  rateNonneg := (prefix_pos k).le
  K x y := edge s x y / workPrefix pay k
  stochastic := by intro x; rw [← Finset.sum_div, edge_mass, div_self (prefix_pos k).ne']
  nonneg := by
    intro x y; apply div_nonneg _ (prefix_pos k).le; apply Finset.sum_nonneg
    intro i _; unfold scale; positivity

theorem concrete_res {k : ℕ} (a : Vec s k → ℝ) (ha h₀) (v : Vec s k → ℝ) (p : Vec s k) :
    (concrete s a ha h₀).res v p =
    v p + ∑ i : Fin (k+1), (2*scale i*(v p-v (stepAt s i p true))+
                          scale i*(v p-v (stepAt s i p false))) := by
  have fac : (∑ y, edge s p y / workPrefix pay k * v y) = (∑ y,
    edge s p y*v y)/workPrefix pay k := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro y _; ring
  simp only [Clock.res,act,concrete,fac]
  rw [show workPrefix pay k * ((∑ y, edge s p y*v y) / workPrefix pay k) = ∑ y,
    edge s p y*v y by field_simp [(prefix_pos k).ne'],edge_observable]
  rw [show workPrefix pay k = ∑ i : Fin (k+1), pay i.val by
    exact (Fin.sum_univ_eq_sum_range pay _).symm]
  rw [add_mul,one_mul,Finset.sum_mul,add_sub_assoc,←Finset.sum_sub_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i _; unfold pay; ring

theorem concrete_coordinate {k : ℕ} (a : Vec s k → ℝ) (ha h₀) (i : Fin (k + 1))
    (v : ZMod (s i + 1) → ℝ) (p : Vec s k) :
    (concrete s a ha h₀).res (fun z => v (z i)) p = ringRes (scale i) v (p i) := by
  classical
  rw [concrete_res,Finset.sum_eq_single i]
  · simp only [stepAt,↓reduceIte,Bool.false_eq_true,Function.update_self,ringRes]; ring
  · intro j _ h; simp [stepAt,Function.update_of_ne h.symm]
  · simp

theorem concrete_escape {k : ℕ} (a : Vec s k → ℝ) (ha h₀)
    (room : ∀ i : Fin (k+1), 0 < s i) (p : Vec s k) :
    (∑ j, q (concrete s a ha h₀) p j) = workPrefix pay k := by
  have neq (i : Fin (k+1)) (r : Bool) : p ≠ stepAt s i p r := by
    intro eq
    have ev := congrFun eq i
    have hn : (1:ZMod (s i+1)) ≠ 0 := by
      have h := room i
      intro zero
      have h' := congrArg ZMod.val zero
      have val1 : (1:ZMod (s i+1)).val = 1 := ZMod.val_natCast_of_lt (a:=1) (by omega)
      rw [val1,ZMod.val_zero] at h'; omega
    cases r
    · simp only [stepAt,Function.update_self,Bool.false_eq_true,↓reduceIte] at ev
      apply hn; linear_combination ev
    · simp [stepAt,hn] at ev
  have edge0 : edge s p p = 0 := by simp [edge,neq]
  rw [←edge_mass s p]; apply Finset.sum_congr rfl; intro j _
  by_cases h : j=p
  · subst j; simp [q,edge0]
  · simp only [q,h,↓reduceIte,concrete]; field_simp [(prefix_pos k).ne']
end A62U12.Work
