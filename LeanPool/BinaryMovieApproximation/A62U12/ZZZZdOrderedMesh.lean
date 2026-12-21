/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZbBinaryCylinders

/-! Explicit nested ordered-time integrals with one summand per marked
route. Binary masks are placed at the ends of the original observation
intervals, not just at the last crossing. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Flow A62U12.Palm A62U12.Physical NormedSpace Matrix Filter
open scoped Matrix.Norms.Operator NNReal Topology
variable {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W]
/-- Product of no-crossing propagators and marked crossing matrices along one stratum. -/
def stratumM (S : Mat Y) (G : W → Mat Y) (r : ℝ) : List (ℝ×W)→Mat Y
  | [] => propM S r
  | (s,w)::ls => propM S s * G w * stratumM S G r ls
/-- Cap n means fewer than n crossings. A completed route supplies elapsed
gaps and the remaining silent interval to the integrand. Integration in
remaining time makes the iterated simplex orientation positive. -/
def routeInt : ℕ→ℝ→(List (ℝ×W)→ℝ→ℝ)→ℝ
  | 0,_,_ => 0
  | n+1,t,F => F [] t + ∫ x in 0..t,∑ w,routeInt n x (fun ls r => F ((t-x,w)::ls) r)
theorem route_congr (n : ℕ) (t : ℝ) {F H : List (ℝ × W) → ℝ → ℝ}
    (eq : ∀ ls r, F ls r = H ls r) : routeInt n t F = routeInt n t H := by
  rw [show F = H from funext fun ls => funext (eq ls)]
theorem integral_strata (S : Mat Y) (G : W → Mat Y) (n : ℕ) (t : ℝ) (Ψ : Mat Y →L[ℝ] ℝ) :
    routeInt n t (fun ls r => Ψ (stratumM S G r ls))=Ψ (partialP S (∑ w,G w) n t) := by
  induction n generalizing t Ψ with
  | zero => simp [routeInt,partialP]
  | succ n ih =>
    rw [routeInt,partialP,map_add]
    apply congrArg₂ (·+·) rfl
    let B := partialP S (∑ w,G w) n
    have hB : Continuous B := partial_cont ..
    have eq (x : ℝ) (w : W) :
        routeInt n x (fun ls r => Ψ (stratumM S G r ((t-x,w)::ls))) =
          Ψ (propM S (t-x)*G w*B x) :=
      ih x (Ψ.comp (ContinuousLinearMap.mul ℝ _ (propM S (t-x)*G w)))
    simp_rw [eq]
    have cont : Continuous (fun x : ℝ => propM S (t-x)*(∑ w,G w)*B x) :=
      (((continuous_prop S).comp (continuous_const.sub continuous_id)).mul continuous_const).mul hB
    rw [conv]
    let f (x : ℝ) := propM S (t - x) * (∑ w, G w) * B x
    change (∫ x in 0..t, ∑ w, Ψ (propM S (t - x) * G w * B x)) = Ψ (∫ x in 0..t, f x)
    calc
      _ = ∫ x in 0..t, Ψ (f x) := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [f, Finset.mul_sum, Finset.sum_mul, map_sum]
      _ = _ := Ψ.intervalIntegral_comp_comm (cont.intervalIntegrable (μ := volume) 0 t)
/-- Diagonal projection retaining states with the specified observed color. -/
def colorMask (color : Y → Bool) (b : Bool) : Mat Y := diagonal
    (fun y => if color y=b then 1 else 0)
/-- Integrate over a separate ordered simplex per bin, but retain the full
microscopic endpoint state between bins. No reinitialization at a mask. -/
def meshInt (S : Mat Y) (G : W → Mat Y) (n : ℕ) (color : Y → Bool) :
    List (ℝ≥0×Bool)→(Mat Y→ℝ)→ℝ
  | [],Ψ => Ψ 1
  | (t,b)::mesh,Ψ => routeInt n t fun ls r =>
      meshInt S G n color mesh (fun B => Ψ (stratumM S G r ls * colorMask color b * B))
theorem mesh_integral (S : Mat Y) (G : W → Mat Y) (n : ℕ) (color : Y → Bool)
    (mesh : List (ℝ≥0 × Bool)) (Ψ : Mat Y →L[ℝ] ℝ) :
    meshInt S G n color mesh Ψ=Ψ (markedProduct (fun t => partialP S
      (∑ w,G w) n t) color mesh) := by
  induction mesh generalizing Ψ with
  | nil => rfl
  | cons a ls ih =>
    rcases a with ⟨t,b⟩
    let B := markedProduct (fun t => partialP S (∑ w,G w) n t) color ls
    let D := colorMask color b
    let Φ := Ψ.comp ((ContinuousLinearMap.mul ℝ (Mat Y)).flip (D*B))
    change routeInt n t _=_
    calc
      _ = routeInt n t (fun g r => Φ (stratumM S G r g)) := by
        apply route_congr;intro g r
        have e := ih (Ψ.comp (ContinuousLinearMap.mul ℝ (Mat Y) (stratumM S G r g*D)))
        change _=Ψ (stratumM S G r g*(D*B))
        rw [←mul_assoc];exact e
      _ = Φ (partialP S (∑ w,G w) n t) := integral_strata ..
      _ = _ := by change Ψ (_*(D*B))=Ψ (_*D*B); rw [mul_assoc]
/-- Continuous linear functional summing matrix entries against the starting row. -/
def rowTotal (p : Y → ℝ) : Mat Y→L[ℝ]ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun K => ∑ x,∑ y,p x*K x y
    map_add' := by intro K H;simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intro a K;simp [Finset.mul_sum,mul_left_comm] }
variable {M L : Type*} [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem integrated_stationary_cylinder (color : W → Bool) (mesh : List (ℝ≥0 × Bool)) :
    Tendsto (fun n => meshInt (Sblock A) (gate A) n (fun x => color x.1.1) mesh (rowTotal
      (rho A))) atTop
      (𝓝 (cylinder A (fun t => exp ((t:ℝ) • full A)) color mesh)) := by
  simp_rw [mesh_integral,gates_partition]
  exact stationary_binary_mesh A color mesh
end A62U12.Path
