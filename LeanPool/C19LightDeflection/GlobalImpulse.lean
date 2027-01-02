/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from gpartin/LeanLensingDerivation at exact revision
6081d477354a97e768dcfc0b87b9c3df13c734ec (upstream MIT). -/
module

public import LeanPool.C19LightDeflection.CarrierEnergy
public import LeanPool.C19LightDeflection.FlightBalance

/-! Global projected transverse impulse of the prepared compact carrier.
The enclosing finite causal support contains every contributing link. This
is a polarization readout, not the total mechanical momentum or a physical
scattering-angle theorem. -/

@[expose] public section

noncomputable section
namespace LightDeflection.Dynamic.Flyby.GlobalImpulse
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The complex scalar carrier layer on the native cubic sites. -/
abbrev Layer := CubicSite → ℂ
/-- The real weights selecting a projected lattice direction. -/
abbrev Axis := C19Neighbor → ℝ

/-- The antisymmetric two-layer projected link pairing. -/
def bracket (x y : Layer) (i : CubicSite) (d : C19Neighbor) :=
  dotR (x i) (y (nb i d)) - dotR (y i) (x (nb i d))

/-- The native directional projection weight on a stencil link. -/
def beamWeight (a : Axis) (d : C19Neighbor) := a d * c19Weight d / 4

/-- The finite-support sum of the weighted projected two-layer link pairings. -/
def projection (a : Axis) (D : Patch) (x y : Layer) :=
  ∑ i ∈ D, ∑ d, beamWeight a d * bracket x y i d

private theorem realSwap (a b : ℂ) : dotR a b = dotR b a := by
  simp [dotR,Complex.mul_re]
  ring

/-- The signed bond shear contribution to the projected transfer. -/
def shear (x : Layer) (d : C19Neighbor) : Bond := fun i e =>
  c19Weight e * (dotR (x (nb (nb i e) d)) (x i) -
    dotR (x (nb i e)) (x (nb i d)))

private theorem shearReverse (x : Layer) (d : C19Neighbor) (i : CubicSite) (e : C19Neighbor) :
    shear x d (nb i e) (c19Reverse e) = -shear x d i e := by
  rw [shear,shear,weightBack,reverseSite,realSwap (x (nb i d)) (x (nb i e)),
    realSwap (x i) (x (nb (nb i e) d))]
  ring

private theorem shearInside (x : Layer) (d : C19Neighbor) (D : Patch) :
    (∑ i ∈ D, ∑ e, shear x d i e) =
    ∑ i ∈ D, ∑ e, if nb i e ∈ D then 0 else shear x d i e := by
  have a := bondInterior (shearReverse x d) evenMass D
  rw [interior,Finset.sum_filter,Finset.sum_product] at a
  simp only [mass,one_mul] at a
  conv_rhs => rw [← zero_add (∑ i ∈ D, ∑ e, if nb i e ∈ D then 0 else shear x d i e),← a]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp [*]

private theorem springBracket (x : Layer) (i : CubicSite) (d : C19Neighbor) :
    bracket x (fun l => bonds l x) i d = ∑ e, shear x d i e := by
  have h (v) (k : CubicSite) : dotR (bonds k x) v =
      ∑ e : C19Neighbor, c19Weight e * (dotR (x (nb k e)) v - dotR (x k) v) := by
    have a := resolveWork 0 v k x
    have b : dotR (0+2*bonds k x) v / 2 = dotR (bonds k x) v := by
      simp [dotR,Complex.mul_re]
      ring
    rw [b,show dotR 0 v = 0 by simp [dotR],zero_div,zero_add] at a
    exact a
  unfold bracket
  rw [realSwap, h,h,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [shear,commuteStep i d e,realSwap (x (nb i d)) (x i)]
  ring

variable (r : Run) (s : ℝ) (a : Axis)

/-- The actual prepared compact carrier amplitude at a committed tick. -/
def launchField (n : ℕ) : Layer := Carrier.amp (lit r s) n

/-- The enclosing finite causal support at the given tick. -/
def cloud (n : ℕ) : Patch := reach r.A (n+1)

/-- The global projected carrier readout over its complete finite causal support. -/
def momentum (n : ℕ) := projection a (cloud r n) (launchField r s n) (launchField r s (n+1))

private theorem silent {N : ℕ} {i : CubicSite} (hi : i ∉ reach r.A N)
    (n : ℕ) (hn : n ≤ N) : launchField r s n i = 0 ∧ launchField r s (n+1) i = 0 := by
  have h := offSupport r.a r.e r.A r.c s n i (fun h => hi (reachMono r.A hn h))
  exact ⟨h.1.1,h.2.1⟩

theorem extendMomentum (n m : ℕ) (le : n ≤ m) :
    momentum r s a n = projection a (cloud r m) (launchField r s n) (launchField r s (n+1)) := by
  apply Finset.sum_subset (reachMono r.A (show n+1 ≤ m+1 by omega))
  intro i _ hi
  have z := silent r s (N:=n+1) hi n (by omega)
  simp [bracket,z.1,z.2,dotR]

/-- The actual native centered-update increment of the carrier amplitude. -/
def increment (n : ℕ) : Layer := fun i =>
  let q := lit r s (n+1)
  (Wave.tick:ℂ)^2 * (Carrier.forcing q i + 2*bonds i (fun l => q.chi l 0))

private theorem nativeStep (n : ℕ) (i : CubicSite) :
    launchField r s (n+2) i = 2*launchField r s (n+1) i - launchField r s n i +
      increment r s n i := by
  have h : Stage1.FreelyEvolves Wave.tick (lit r s) := launched _ _ _ _ _
  unfold launchField Carrier.amp increment
  rw [forced h n,advance_formula]
  simp only [advanceRow_formula,Carrier.kickSplit]

theorem stepMomentum (n : ℕ) :
    momentum r s a (n+1) - momentum r s a n =
      projection a (cloud r (n+1)) (launchField r s (n+1)) (increment r s n) := by
  rw [extendMomentum r s a n (n+1) (by omega),momentum,projection,projection,projection]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  simp [bracket,nativeStep,dotR,Complex.mul_re]
  ring

/-- Internal spring links cancel in the full causal support of the prepared carrier. -/
theorem noSpringImpulse (n : ℕ) :
    let x := launchField r s (n+1)
    projection a (cloud r (n+1)) x (fun i => bonds i x) = 0 := by
  dsimp only
  rw [projection,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  simp only [← Finset.mul_sum,springBracket,shearInside]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro e _
  split
  · rfl
  next h =>
    have out : nb i e ∉ reach r.A (n+1+1) := h
    have u := silent r s (smaller (A:=reach r.A (n+1)) out) (n+1) le_rfl
    have v := silent r s (around (A:=reach r.A (n+1)) out d) (n+1) le_rfl
    simp [shear,u.1,v.1,dotR]

/-- The local signed native restoring-rate coefficient. -/
def localRate (q : Q) (i : CubicSite) :=
  -(density (q.psi i) + 3*(density (q.chi i)-361)^5/19^8)

/-- The native area-coupling contribution to the carrier force. -/
def areaTerm (q : Q) (i : CubicSite) : ℂ :=
  ((2/361:ℝ):ℂ) * adj (q.psi i) (lap (W q) i) 0

/-- The projected contribution from the difference of local restoring rates. -/
def tilt (q : Q) (i : CubicSite) (d : C19Neighbor) :=
  (localRate q (nb i d) - localRate q i) * dotR (q.chi i 0) (q.chi (nb i d) 0)

private theorem splitLocal (q : Q) (i : CubicSite) (d : C19Neighbor) :
    bracket (fun l => q.chi l 0) (Carrier.forcing q) i d =
    tilt q i d + bracket (fun l => q.chi l 0) (areaTerm q) i d := by
  have e (l) : Carrier.forcing q l = (localRate q l:ℂ) * q.chi l 0 + areaTerm q l := rfl
  simp only [bracket,tilt,e]
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

private theorem bracketUpdate (x y : Layer) (i : CubicSite) (d : C19Neighbor) :
    bracket x (fun l => (Wave.tick:ℂ)^2 * (y l + 2*bonds l x)) i d =
      Wave.tick^2 * (bracket x y i d + 2*bracket x (fun l => bonds l x) i d) := by
  simp [bracket,dotR,Complex.mul_re,Complex.mul_im,pow_two]
  ring

/-- The complete native projected impulse transfer across one committed step. -/
def transfer (n : ℕ) :=
  let q := lit r s (n+1)
  Wave.tick^2 * (∑ i ∈ cloud r (n+1), ∑ d, beamWeight a d *
    (tilt q i d + bracket (launchField r s (n+1)) (areaTerm q) i d))

/-- The exact change separates local restoring-rate differences and area coupling. -/
theorem transferLaw (n : ℕ) :
    momentum r s a (n+1) - momentum r s a n = transfer r s a n := by
  rw [stepMomentum,transfer]
  have z := noSpringImpulse r s a n
  dsimp only at z ⊢
  have aux (b : ℝ) : b = b + 2 * projection a (cloud r (n+1)) (launchField r s (n+1))
      (fun i => bonds i (launchField r s (n+1))) := by rw [z]; ring
  conv_rhs => arg 2; apply aux
  simp only [projection,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  let q := lit r s (n+1)
  let x : Layer := fun l => q.chi l 0
  have p := bracketUpdate x (Carrier.forcing q) i d
  rw [show bracket x (Carrier.forcing q) i d = _ from splitLocal q i d] at p
  change beamWeight a d * bracket x (fun l => (Wave.tick:ℂ)^2 *
    (Carrier.forcing q l + 2*bonds l x)) i d = _
  rw [p]
  change _ = Wave.tick^2 * (beamWeight a d * (tilt q i d +
    bracket x (areaTerm q) i d) + 2 * (beamWeight a d * bracket x (fun l => bonds l x) i d))
  ring

/-- Telescoped projected impulse, valid for every finite tick and causal support. -/
theorem globalImpulse (n : ℕ) :
    momentum r s a n = momentum r s a 0 + ∑ k ∈ Finset.range n, transfer r s a k := by
  simp_rw [← transferLaw]
  rw [Finset.sum_range_sub]
  ring

end LightDeflection.Dynamic.Flyby.GlobalImpulse
