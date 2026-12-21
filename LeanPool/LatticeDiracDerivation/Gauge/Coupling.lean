/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeAction
public import LeanPool.LatticeDiracDerivation.Gauge.Obstruction
public import LeanPool.LatticeDiracDerivation.CubicalClifford

/-! # An explicit added phase link and its charged difference -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Complex
variable {S : Type}

/-- A complex link maps the target value into the source frame. -/
def shift (g : S → ℂ) (L : S → S → ℂ) (x y : S) := g x * L x y / g y

/-- Transported difference of scalar values. -/
def delta (L : S → S → ℂ) (f : S → ℂ) (x y : S) := L x y * f y - f x

theorem covariant (g : S → ℂ) (hg : ∀ x, g x ≠ 0) (L : S → S → ℂ)
    (f : S → ℂ) (x y : S) :
    delta (shift g L) (fun z => g z * f z) x y = g x * delta L f x y := by
  unfold delta shift
  field_simp [hg y]

/-- Multiply the matter field by a sitewise phase. -/
def twist (s : State S) (g : S → ℂ) : State S :=
  ⟨fun x i => g x * s.psi x i, s.chi⟩

/-- One component of the native exterior product. -/
def area (s : State S) (i : Fin 3) (x : S) := wedge (s.chi x) (s.psi x) i

theorem twist_area (s : State S) (g : S → ℂ) (i : Fin 3) :
    area (twist s g) i = fun x => g x * area s i x := by
  funext x
  fin_cases i <;> simp [area, twist, wedge] <;> ring

/-- Only the wedge comparison is changed. Chi is neutral in this extension. -/
def linkedBond (r : ℝ) (s : State S) (e : Bond S) (L : S → S → ℂ) :=
  e.weight / (2 * r^2) * density (fun i => delta L (area s i) e.source e.target)

theorem trivial_link (r : ℝ) (s : State S) (e : Bond S) :
    linkedBond r s e (fun _ _ => 1) = exteriorAreaBond r s e := by
  simp only [linkedBond, delta, area, exteriorAreaBond, one_mul]
  rfl

theorem linked_invariant (r : ℝ) (s : State S) (e : Bond S) (L : S → S → ℂ)
    (g : S → ℂ) (hg : ∀ x, normSq (g x) = 1) :
    linkedBond r (twist s g) e (shift g L) = linkedBond r s e L := by
  have hn (x : S) : g x ≠ 0 := by
    intro h
    have v := hg x
    simp [h] at v
  unfold linkedBond density
  simp only [twist_area, covariant g hn, map_mul, hg, one_mul]

/-- Gauge invariance of a four-link loop, including nonconstant site phases. -/
def loop (L : S → S → ℂ) (x y z w : S) := L x y * L y z * L z w * L w x

theorem loop_invariant (L : S → S → ℂ) (g : S → ℂ) (hg : ∀ x, g x ≠ 0)
    (x y z w : S) : loop (shift g L) x y z w = loop L x y z w := by
  unfold loop shift
  field_simp [hg]

/-- Exact finite-spacing split into free difference and link correction. -/
theorem split_link (u v L h : ℂ) :
    (L*v-u)/h = (v-u)/h + ((L-1)/h)*v := by ring

/-- The small-link generator is an input. The connection term follows by a product limit. -/
theorem charged_limit (v L : ℕ → ℂ) (h : ℕ → ℂ) (u dv : ℂ) (charge potential : ℝ)
    (hv : Filter.Tendsto v Filter.atTop (nhds u))
    (hd : Filter.Tendsto (fun n => (v n - u) / h n) Filter.atTop (nhds dv))
    (hl : Filter.Tendsto (fun n => (L n - 1) / h n) Filter.atTop
      (nhds (-I * charge * potential))) :
    Filter.Tendsto (fun n => (L n*v n - u) / h n) Filter.atTop
      (nhds (dv - I * charge * potential * u)) := by
  simp only [split_link]
  simpa only [neg_mul, sub_eq_add_neg] using hd.add (hl.mul hv)

/-- For a constant potential, the exponential link has the required tangent. -/
theorem link_tangent (k : ℂ) :
    HasDerivAt (fun t : ℂ => Complex.exp (t*k)) k 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const k).cexp

/-- The same coupling in the audited free-mode Hamiltonian for constant potentials. -/
theorem minimal_symbol (m x y z q a b c v : ℂ) (f : CubicalCell4) (i : Fin 4) :
    cubicalStandardHamiltonian m (x-q*a) (y-q*b) (z-q*c) f i + q*v*f i =
      cubicalStandardHamiltonian m x y z f i +
        q * (v*f i - cubicalStandardSpatial a b c f i) := by
  simp only [cubicalStandardHamiltonian, cubicalStandardSpatial]
  ring

end
end LeanGauge
