/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call02StoppedAction

/-! # Actual indexed prefixes and splitting the stopped log errors

The input is the sequence of physical endpoint values and its actual
noise-minus-integrated-force relation. All declarations are finite algebra;
the Riemann and probability convergence are separate. -/

@[expose] public section
namespace C173.Call13

open C173.Call02
variable {A : Type} [Lean.Grind.CommRing A]

/-- Sum the first n cells starting at index j. -/
def cells (row : Nat → A) (j : Nat) : Nat → A
  | 0 => 0
  | n+1 => row j + cells row (j+1) n

/-- The checked round-1 list of steps for the indexed cells starting at j. -/
def stepList {B : Type} (row : Nat → B) (j : Nat) : Nat → List B
  | 0 => []
  | n+1 => row j :: stepList row (j+1) n

/-- The telescope ends at the actual physical endpoint, given the exact
noise-minus-integrated-force relation on the grid. -/
theorem prefix_endpoint (sig : A) (x : Nat → A) (s : Nat → Step A)
    (j n : Nat) (hx : ∀ k < j+n, x (k+1) = x k + dx (s k) sig) :
    endpoint sig (x j) (stepList s j n) = x (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [stepList, endpoint, ← hx j (by omega)]
    rw [ih (j+1) (fun k hk => hx k (by omega)), show j+1+n = j+(n+1) by omega]

/-- The list telescope evaluates its row at each actual left state. -/
theorem prefix_rows (sig : A) (x : Nat → A) (s : Nat → Step A)
    (row : A → Step A → A) (j n : Nat)
    (hx : ∀ k < j+n, x (k+1) = x k + dx (s k) sig) :
    sumRows sig row (x j) (stepList s j n) =
      cells (fun k => row (x k) (s k)) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [stepList, sumRows, cells, ← hx j (by omega)]
    rw [ih (j+1) (fun k hk => hx k (by omega))]

/-- One active factor of `C173.Call01.weight`, after taking its real
logarithm and multiplying by 8T. The supplied inverse and half are
literal reciprocals in the physical real-valued specialization. -/
theorem scaled_gaussian_log_row (g T sig invsig half x : A) (s : Step A)
    (hsig : sig^2 = 2*T) (hi : sig*invsig = 1) (hh : 2*half = 1) :
    let theta := -g*invsig*x^3
    8*T*(theta*s.dw - s.dt*theta^2*half) = gridRow g sig x s := by
  dsimp only
  have h1 : (2*T)*invsig = sig := by
    calc
      (2*T)*invsig = sig^2*invsig := by rw [hsig]
      _ = sig*(sig*invsig) := by grind
      _ = sig := by rw [hi]; grind
  have h2 : (2*T)*invsig^2 = 1 := by
    calc
      (2*T)*invsig^2 = ((2*T)*invsig)*invsig := by grind
      _ = 1 := by rw [h1, hi]
  let L := g*x^3*s.dw
  let Q := g^2*x^6*s.dt
  have hL : ((2*T)*invsig)*L = sig*L := congrArg (fun z : A => z*L) h1
  have hQ : ((2*T)*invsig^2)*(4*half)*Q = (2:A)*Q := by
    rw [h2]
    have hhQ := congrArg (fun z : A => 2*z*Q) hh
    grind
  calc
    _ = -4*(((2*T)*invsig)*L) - ((2*T)*invsig^2)*(4*half)*Q := by
      dsimp only [L,Q]
      grind
    _ = gridRow g sig x s := by
      rw [hL,hQ]
      unfold gridRow L Q
      grind

/-- The real log of the initial Gibbs tilt divided by c contributes the
two initial quartic units, before endpoint telescoping. -/
theorem scaled_gibbs_log (g T inv4T S : A) (hi : (4*T)*inv4T = 1) :
    (8*T)*(-g*S*inv4T) = -2*g*S := by
  have h := congrArg (fun z : A => (-2*g*S)*z) hi
  grind

/-- The printed bulk row; in particular the harmonic force integral is
not replaced with an Euler approximation. -/
def limitingRow (g T x : A) (s : Step A) : A :=
  -4*g*x^3*s.forceIntegral + 12*g*T*x^2*s.dt - 2*g^2*x^6*s.dt

/-- The one-coordinate residual decomposed as weighted centered raw Brownian
square, explicit drift correction, and cubic/quartic state increments. -/
def errorRow (g sig x : A) (s : Step A) : A :=
  let d := dx s sig
  6*g*x^2 * (sig^2*(s.dw^2-s.dt) +
     s.forceIntegral^2 - 2*(sig*s.dw)*s.forceIntegral) + 4*g*x*d^3 + g*d^4

/-- Exact separation of the weighted centered Brownian square from the
quadratic variation of the physical displacement. -/
theorem centered_square_split (sig T w a dt : A) (hsig : sig^2 = 2*T) :
    (sig*w-a)^2 - 2*T*dt =
      sig^2*(w^2-dt) + a^2 - 2*(sig*w)*a := by
  have hh := congrArg (fun y : A => y * dt) hsig
  grind

/-- Round-1 telescope bound to the actual indexed active prefix and split
into its deterministic bulk row and native centered Brownian error. -/
theorem physical_prefix_telescope (g T sig : A) (hsig : sig^2 = 2*T)
    (x : Nat → A) (s : Nat → Step A)
    (n : Nat) (hx : ∀ j < n, x (j+1) = x j + dx (s j) sig) :
    -2*g*(x 0)^4 + cells (fun j => gridRow g sig (x j) (s j)) 0 n =
      -g*((x 0)^4 + (x n)^4) +
      cells (fun j => limitingRow g T (x j) (s j) + errorRow g sig (x j) (s j)) 0 n := by
  have h (u : A) (st : Step A) :
      actionRow g T sig u st = limitingRow g T u st + errorRow g sig u st := by
    have hh := centered_square_split sig T st.dw st.forceIntegral st.dt hsig
    change (dx st sig)^2 - 2*T*st.dt = _ at hh
    simp only [actionRow, limitingRow, errorRow, hh]
    grind
  have hz : ∀ k < 0+n, x (k+1) = x k + dx (s k) sig := by simpa using hx
  simpa only [prefix_rows sig x s _ 0 n hz, prefix_endpoint sig x s 0 n hz, Nat.zero_add, h]
    using stopped_grid_log_telescope g T sig (x 0) (stepList s 0 n)

/-- Sum of per-cell durations is the actual elapsed time of any prefix. -/
theorem cells_elapsed (t : Nat → A) (j n : Nat) :
    cells (fun k => t (k+1) - t k) j n = t (j+n) - t j := by
  induction n generalizing j with
  | zero => simp only [cells, Nat.add_zero]; grind
  | succ n ih =>
    simp only [cells]
    rw [ih (j+1), show j+1+n = j+(n+1) by omega]
    grind

section OrderedBounds
open Std Lean.Grind
variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

omit [LawfulOrderLT A] in
/-- Sum an arbitrary upper bound over the actual indexed cells. -/
theorem cells_mono (f h : Nat → A) (j n : Nat) (hh : ∀ k, j ≤ k → k < j+n → f k ≤ h k) :
    cells f j n ≤ cells h j n := by
  induction n generalizing j with
  | zero => exact Std.le_refl _
  | succ n ih =>
    simp only [cells]
    exact OrderedAdd.add_le_add (hh j (by omega) (by omega))
      (ih (j+1) (fun k hk hl => hh k (by omega) (by omega)))

omit [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
/-- A constant factor times elapsed cell duration sums to that factor
times the exact indexed endpoint difference. -/
theorem cells_scaled_elapsed (t : Nat → A) (c : A) (j n : Nat) :
    cells (fun i => c * (t (i+1)-t i)) j n = c * (t (j+n)-t j) := by
  induction n generalizing j with
  | zero => simp only [cells, Nat.add_zero]; grind
  | succ n ih =>
    simp only [cells]
    rw [ih (j+1), show j+1+n = j+(n+1) by omega]
    grind

/-- Deterministic square-integrated-force envelope on a prefix. If the
actual force integral on a cell is sandwiched by its duration times a
supremum bound, its squared sum is bounded by force supremum squared
times mesh times the elapsed time. No stochastic bounds are assumed. -/
theorem force_square_bound (t Aint : Nat → A) (M mesh : A) (hm : 0 ≤ M)
    (j n : Nat)
    (hcell : ∀ k, j ≤ k → k < j+n → let h := t (k+1)-t k
      0 ≤ h ∧ h ≤ mesh ∧ -(M*h) ≤ Aint k ∧ Aint k ≤ M*h) :
    cells (fun k => (Aint k)^2) j n ≤ M^2 * mesh * (t (j+n)-t j) := by
  have he : ∀ k, j ≤ k → k < j+n →
      (Aint k)^2 ≤ (M^2*mesh)*(t (k+1)-t k) := by
    intro k hj hk
    let h := t (k+1)-t k
    obtain ⟨h0, hmsh, hlo, hhi⟩ := hcell k hj hk
    change (Aint k)^2 ≤ M^2*mesh*h
    have h1 : 0 ≤ M*h-Aint k := OrderedAdd.sub_nonneg_iff.mpr hhi
    have h2 : 0 ≤ M*h+Aint k := by
      have hh := OrderedAdd.add_le_left hlo (M*h)
      grind
    have hab := OrderedRing.mul_nonneg h1 h2
    have hs : (Aint k)^2 ≤ (M*h)^2 := by grind
    have hw : 0 ≤ mesh-h := OrderedAdd.sub_nonneg_iff.mpr hmsh
    have hm2 := OrderedRing.mul_nonneg hm hm
    have hc := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hm2 h0) hw
    have ht : (M*h)^2 ≤ M^2*mesh*h := by grind
    exact Std.le_trans hs ht
  calc
    cells (fun k => (Aint k)^2) j n ≤ cells (fun k => M^2*mesh*(t (k+1)-t k)) j n :=
      cells_mono _ _ j n he
    _ = _ := cells_scaled_elapsed t (M^2*mesh) j n

omit [LawfulOrderLT A] in
/-- A uniform error in the left-value integrand of each cell propagates
with the actual elapsed time, not the number of cells. Each pair can be
an approximate and exact cell integral (including the force-weighted case). -/
theorem cells_signed_integral_error (t approximate exact : Nat → A)
    (E : A) (j n : Nat)
    (herr : ∀ k, j ≤ k → k < j+n →
      -(E*(t (k+1)-t k)) ≤ approximate k - exact k ∧
        approximate k - exact k ≤ E*(t (k+1)-t k)) :
    -(E*(t (j+n)-t j)) ≤ cells approximate j n - cells exact j n ∧
      cells approximate j n - cells exact j n ≤ E*(t (j+n)-t j) := by
  have hd (f g : Nat → A) (j n : Nat) :
      cells (fun k => f k - g k) j n = cells f j n - cells g j n := by
    induction n generalizing j with
    | zero => simp only [cells]; grind
    | succ n ih => simp only [cells, ih]; grind
  have hneg : cells (fun k => -(E*(t (k+1)-t k))) j n = -(E*(t (j+n)-t j)) := by
    have hh : (fun k => -(E*(t (k+1)-t k))) = (fun k => (-E)*(t (k+1)-t k)) := by
      funext k
      grind
    rw [hh, cells_scaled_elapsed]
    grind
  have lo := cells_mono (fun k => -(E*(t (k+1)-t k)))
      (fun k => approximate k - exact k) j n (fun k hk hl => (herr k hk hl).1)
  have hi := cells_mono (fun k => approximate k - exact k)
      (fun k => E*(t (k+1)-t k)) j n (fun k hk hl => (herr k hk hl).2)
  rw [hneg, hd] at lo
  rw [hd, cells_scaled_elapsed] at hi
  exact ⟨lo,hi⟩

end OrderedBounds

end C173.Call13
