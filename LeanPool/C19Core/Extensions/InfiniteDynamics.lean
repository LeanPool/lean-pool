/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Incident
public import LeanPool.C19Core.OrbitTools
public import LeanPool.C19Core.VariationalTools
public import LeanPool.C19Core.V37Substrate
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # The free C19 Cauchy problem

Shared infinite-lattice evolution from C19Born and C19LightDeflection.
The gradient sign convention uses the incident energy, and the centered
update subtracts the gradient multiplied by the squared time step.
-/

@[expose] public section


namespace Stage1Native

noncomputable section

variable {Site : Type}

/-- Pulling a field back by a map of sites that permutes the weighted neighbor stencil
commutes with the scalar C19 Laplacian. -/
theorem scalarC19Laplacian_equivariant (geometry : C19Lattice Site) (siteMap : Site → Site)
    (permutation : Equiv.Perm C19Neighbor)
    (weight : ∀ direction, c19Weight (permutation direction) = c19Weight direction)
    (neighbor : ∀ site direction, siteMap (geometry.neighbor site direction) =
      geometry.neighbor (siteMap site) (permutation direction))
    (field : Site → ℂ) (site : Site) :
    scalarC19Laplacian geometry (fun y => field (siteMap y)) site =
      scalarC19Laplacian geometry field (siteMap site) := by
  unfold scalarC19Laplacian
  apply Fintype.sum_equiv permutation
  intro direction
  simp only [weight, neighbor]


end
end Stage1Native

noncomputable section
namespace LeanEinstein.Stage1.InfiniteDynamics
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

/-- Pair of complex triplet fields on the infinite cubic lattice. -/
abbrev Field := State CubicSite
/-- The incident variational step with unit kinetic normalization. -/
abbrev Step := EulerStepForSitePotential (incidentPotential infiniteGeometry) 1

/-- Adjoint of the map sending u to c ∧ u in the Core component order. -/
def adj (c w : C3) : C3
  | 0 => -conj (c 1) * w 0 - conj (c 2) * w 1
  | 1 => conj (c 0) * w 0 - conj (c 2) * w 2
  | _ => conj (c 0) * w 1 + conj (c 1) * w 2

/-- Exported C19Core declaration: area_pair. -/
theorem area_pair (p c w u v : C3) :
    c3RealPair w (c3Add (wedge v p) (wedge c u)) =
    c3RealPair (adj c w) u - c3RealPair (adj p w) v := by
  simp [c3RealPair, Fin.sum_univ_succ, c3Add,
      adj, wedge, Complex.mul_re, Complex.mul_im]
  ring

/-- C19 difference on each component. -/
def lap (f : CubicSite → C3) (x : CubicSite) : C3 :=
  fun j => scalarC19Laplacian infiniteGeometry (fun y => f y j) x

/-- Oriented area formed by χ and Ψ at a site. -/
abbrev W (q : Field) (x : CubicSite) : C3 := wedge (q.chi x) (q.psi x)

/-- C19 difference on the exterior product. -/
def areaLap (q : Field) := lap (W q)

/-- Matter gradient in terms of the onsite fields and the area difference. -/
abbrev matterGradient (p c g : C3) : C3 :=
  c3Add (c3ScaleReal (density c + density p) p)
    (c3ScaleReal (2 / 19 ^ 2) (adj c g))

/-- Second field gradient in terms of the onsite fields and the spatial differences. -/
abbrev regulatorGradient (p c g l : C3) : C3 :=
  c3Add (c3ScaleReal (density p +
    3 * (density c - 19 ^ 2) ^ 5 / 19 ^ 8) c)
    (c3Add (c3ScaleReal (-2 / 19 ^ 2) (adj p g)) (c3ScaleReal 2 l))

/-- Matter gradient of the incident energy. -/
def gradP (q : Field) (x : CubicSite) : C3 :=
  matterGradient (q.psi x) (q.chi x) (areaLap q x)

/-- Second field gradient of the incident energy. -/
def gradC (q : Field) (x : CubicSite) : C3 :=
  regulatorGradient (q.psi x) (q.chi x) (areaLap q x) (lap q.chi x)

/-- Exported C19Core declaration: gradient. -/
theorem gradient (q : Field) (x : CubicSite) (u v : C3) :
    HasDerivAt (fun t => incidentPotential infiniteGeometry q x
      (c3Line (q.psi x) u t) (c3Line (q.chi x) v t))
    (c3RealPair (gradP q x) u + c3RealPair (gradC q x) v) 0 := by
  simp only [← incident_is_native]
  have hd := v37_site_slope 19 q x u v
  dsimp only at hd
  rw [spring_empty_force_pair, area_pair] at hd
  have hw := (((density_line_hasDerivAt (q.chi x) v).sub_const ((19:ℝ) ^ 2)).pow 6).div_const
    (4 * (19:ℝ) ^ 8)
  apply (hd.fun_add hw).congr_deriv
  have he : c3Line (q.chi x) v 0 = q.chi x := by
    funext j
    simp [c3Line, c3Add, c3ScaleReal]
  rw [he]
  have sum (a b d : C3) : c3RealPair (c3Add a b) d =
      c3RealPair a d + c3RealPair b d := c3_real_pair_add_left a b d
  unfold gradP gradC matterGradient regulatorGradient areaLap W lap
  simp only [sum, c3_real_pair_scale_left, Nat.cast_ofNat, Nat.reduceSub]
  ring

/-- Centered second difference solved for the next value. -/
def advance (h : ℝ) (a b g : C3) : C3 :=
  fun j => 2 * b j - a j - (h:ℂ) ^ 2 * g j

/-- One simultaneous update. -/
def next (h : ℝ) (p q : Field) : Field :=
  ⟨fun x => advance h (p.psi x) (q.psi x) (gradP q x),
   fun x => advance h (p.chi x) (q.chi x) (gradC q x)⟩

/-- Exported C19Core declaration: kick. -/
private theorem kick (h : ℝ) (a b g u : C3) :
    c3RealPair (fun j => advance h a b g j - 2 * b j + a j) u =
    -(h ^ 2) * c3RealPair g u := by
  rw [← c3_real_pair_scale_left]
  congr 1
  funext j
  simp [advance, c3ScaleReal]
  ring

/-- Exported C19Core declaration: next_step. -/
theorem next_step (h : ℝ) (p q : Field) : Step h p q (next h p q) := by
  intro x u v
  refine ⟨_, gradient q x u v, ?_⟩
  simp only [next, kick]
  ring

/-- Exported C19Core declaration: separates. -/
private theorem separates (u v : C3) (he : ∀ d, c3RealPair u d = c3RealPair v d) : u = v := by
  have hz : density (fun j => u j - v j) = 0 := by
    rw [← c3_real_pair_self, show (fun j => u j - v j) =
        (fun j => u j + c3ScaleReal (-1) v j) by
          funext j
          simp [c3ScaleReal, sub_eq_add_neg],
      c3_real_pair_add_left, c3_real_pair_scale_left, he]
    ring
  funext j
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hz
    j (Finset.mem_univ _)

/-- Exported C19Core declaration: unique_step. -/
theorem unique_step {h : ℝ} {p q r s : Field}
    (hr : Step h p q r) (hs : Step h p q s) : r = s := by
  have eq (x : CubicSite) (u v : C3) :
      c3RealPair (fun j => r.psi x j - 2 * q.psi x j + p.psi x j) u +
        c3RealPair (fun j => r.chi x j - 2 * q.chi x j + p.chi x j) v =
      c3RealPair (fun j => s.psi x j - 2 * q.psi x j + p.psi x j) u +
        c3RealPair (fun j => s.chi x j - 2 * q.chi x j + p.chi x j) v := by
    obtain ⟨_, ha, ea⟩ := hr x u v
    obtain ⟨_, hb, eb⟩ := hs x u v
    rw [ha.unique hb] at ea
    linarith
  have zero (u : C3) : c3RealPair u 0 = 0 := by simp [c3RealPair]
  have hp : r.psi = s.psi := by
    funext x j
    have e := separates (fun k => r.psi x k - 2 * q.psi x k + p.psi x k)
      (fun k => s.psi x k - 2 * q.psi x k + p.psi x k)
      (fun u => by simpa only [zero, add_zero] using eq x u 0)
    exact sub_left_inj.mp (add_right_cancel (congrFun e j))
  have hc : r.chi = s.chi := by
    funext x j
    have e := separates (fun k => r.chi x k - 2 * q.chi x k + p.chi x k)
      (fun k => s.chi x k - 2 * q.chi x k + p.chi x k)
      (fun v => by simpa only [zero, zero_add] using eq x 0 v)
    exact sub_left_inj.mp (add_right_cancel (congrFun e j))
  cases r
  cases s
  exact State.mk.injEq .. |>.mpr ⟨hp, hc⟩

/-- Solution from two Cauchy layers. -/
def evolve (h : ℝ) (p q : Field) : ℕ → Field
  | 0 => p
  | 1 => q
  | n + 2 => next h (evolve h p q n) (evolve h p q (n + 1))

/-- The Cauchy history from the two initial fields. -/
abbrev run (h : ℝ) (p q : Field) := evolve h p q

/-- Exported C19Core declaration: free. -/
theorem free (h : ℝ) (p q : Field) : FreelyEvolves h (evolve h p q) :=
  fun n => by rw [evolve]; exact next_step _ _ _

/-- Exported C19Core declaration: unique_run. -/
theorem unique_run {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f) :
    f = evolve h (f 0) (f 1) := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => rw [evolve]
  | one => rw [evolve]
  | more n h0 h1 =>
    rw [evolve, ← h0, ← h1]
    exact unique_step (hf n) (next_step h _ _)

end LeanEinstein.Stage1.InfiniteDynamics
end
