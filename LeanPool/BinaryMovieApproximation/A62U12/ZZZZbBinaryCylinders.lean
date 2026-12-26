/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZaOriginPush

/-! Stationary CTMC cylinder weights on any (possibly irregular) finite
sequence of physical lags are limits of the boundary expansion, with the
binary observation masks inserted at the actual observation times. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Palm A62U12.Physical A62U12.Bridge A62U12.Window A62U12.Family
  A62U12.Mark NormedSpace Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ENNReal NNReal
variable {Y : Type*} [Fintype Y] [DecidableEq Y]
/-- Multiply evolution matrices interleaved with diagonal observations of the requested colors. -/
def markedProduct (K : ℝ≥0 → Mat Y) (color : Y → Bool) : List (ℝ≥0×Bool)→Mat Y
  | [] => 1
  | (t,b)::rest => K t * diagonal (fun y => if color y=b then 1 else 0) * markedProduct K color rest
theorem mesh_limit (S R : Mat Y) (color : Y → Bool) (w : List (ℝ≥0 × Bool)) :
    Tendsto (fun n => markedProduct (fun t => partialP S R n t) color w) atTop
      (𝓝 (markedProduct (fun t => exp ((t:ℝ) • (S+R))) color w)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons a w ih =>
    rcases a with ⟨t, b⟩
    exact ((all_orders S R t t.val_nonneg).mul tendsto_const_nhds).mul ih
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
omit [DecidableEq L] [∀ m : M, (l : L) → DecidableEq (X m l)] in
theorem gates_partition : (∑ u,gate A u)=Eblock A := by ext x y;simp [gate,Matrix.sum_apply]
/-- Stationary mass of a finite Boolean observation cylinder. -/
def cylinder (K : ℝ≥0 → Mat (Site A)) (color : W → Bool) (w : List (ℝ≥0 × Bool)) :=
  ∑ x,∑ y,rho A x*markedProduct K (fun z => color z.1.1) w x y
theorem stationary_binary_mesh (color : W → Bool) (w : List (ℝ≥0 × Bool)) :
    Tendsto (fun n => cylinder A (fun t => partialP (Sblock A) (Eblock A) n t) color w) atTop
      (𝓝 (cylinder A (fun t => exp ((t:ℝ) • full A)) color w)) := by
  rw [full_split]
  have h := mesh_limit (Sblock A) (Eblock A) (fun z => color z.1.1) w
  apply tendsto_finsetSum;intro x _;apply tendsto_finsetSum;intro y _
  exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h x) y)
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
    (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A0" => wordMachine k u J B ha G cal
theorem word_machine_origin (w : Reg k) (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (atOrigin A0 w (micro A0 s []))=pRow k w*
      ∫⁻ t : ℝ≥0,timedRow k u J B ha G cal (w,t)*((t:ℝ≥0∞)*uniformFraction {θ :
        Fraction | s<(1-(θ:ℝ))*(t:ℝ)}) ∂clockVol := by
  rw [stationary_origin_push _ _ _ hs]
  simp_rw [s2_timed_row]
  rfl
end A62U12.Path
