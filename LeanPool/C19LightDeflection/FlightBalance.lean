/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19LightDeflection.Flight

/-! # FlightBalance -/

@[expose] public section

/-! A plane can be read on its links or reconstructed from the balance
of all sites downstream. Only the two plane terms survive in a slab. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A bond weight unchanged by reversal of its orientation. -/
def evenBond (w : Bond) := ∀ i d, w (nb i d) (c19Reverse d) = w i d

theorem evenMass : evenBond mass := fun _ _ => rfl
theorem evenOffset (b : ℤ) : evenBond (offset b) := by
  intro i d
  rw [offset,offset,reverseSite,add_comm]

variable (r : Run)

theorem bondInterior {T : Bond} (rev : ∀ i d, T (nb i d) (c19Reverse d) = -T i d)
    {w : Bond} (hw : evenBond w) (D : Patch) :
    ∑ p ∈ interior D, w p.1 p.2 * T p.1 p.2 = 0 := by
  let J := fun p : CubicSite × C19Neighbor => w p.1 p.2 * T p.1 p.2
  have closed (p) (h : p ∈ interior D) : reverseLink p ∈ interior D := by
    have hh : p.1 ∈ D ∧ nb p.1 p.2 ∈ D := by
      simpa [interior] using h
    simpa [interior,reverseLink,reverseSite] using hh.symm
  have swap : ∑ p ∈ interior D, J p = -∑ p ∈ interior D, J p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun p _ => reverseLink p)
    · exact closed
    · exact fun p _ q _ e => Function.Involutive.injective undoLink e
    · exact fun p hp => ⟨_,closed p hp,undoLink p⟩
    · intro p _
      simp [J,reverseLink,hw _ _,rev]
  exact eq_zero_of_neg_eq swap.symm

theorem interiorZero {w : Bond} (hw : evenBond w) (D : Patch) (s : ℝ) (N : ℕ) :
    ∑ p ∈ interior D, w p.1 p.2 * transfer r s N p.1 p.2 = 0 :=
  bondInterior (antisymm r s N) hw D

/-- Sites on or beyond the selected depth plane. -/
def downstream (D : Patch) (t : ℤ) := D.filter fun i => t ≤ depth i

theorem bondDownstream (R : Patch) (t : ℤ) {w T : Bond} (hw : evenBond w)
    (rev : ∀ i d, T (nb i d) (c19Reverse d) = -T i d)
    (off : ∀ i, i ∉ R → ∀ d, T i d = 0) :
    plane R t w T = ∑ i ∈ downstream R t, ∑ d, w i d * T i d := by
  let D := downstream R t
  have can := bondInterior rev hw D
  rw [interior,Finset.sum_filter,Finset.sum_product] at can
  change _ = ∑ i ∈ D, ∑ d, w i d * T i d
  have restrict : plane R t w T = ∑ i ∈ D, ∑ d,
      if depth (nb i d) < t then w i d * T i d else 0 := by
    unfold D downstream plane
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t ≤ depth i <;> simp [h]
  rw [restrict,← zero_add (∑ i ∈ D, ∑ d, if depth (nb i d) < t then
      w i d * T i d else 0)]
  conv_lhs => lhs; rw [← can]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : nb i d ∈ R
  · by_cases k : depth (nb i d) < t
    · simp [D,downstream,k,not_le.mpr k]
    · simp [D,downstream,k,le_of_not_gt k,h]
  · have z := off (nb i d) h (c19Reverse d)
    rw [rev,neg_eq_zero] at z
    simp [z]

theorem downstreamLaw (t : ℤ) {w : Bond} (hw : evenBond w) (s : ℝ) (N : ℕ) :
    scan r t w s N =
      ∑ i ∈ downstream (reach r.A (N + 1)) t, ∑ d, w i d * transfer r s N i d :=
  bondDownstream _ t hw (antisymm r s N) (outside r s N)

/-- Sites between two selected depth planes. -/
def strip (D : Patch) (u v : ℤ) := D.filter fun i => u ≤ depth i ∧ depth i < v

theorem stripLaw {u v : ℤ} (uv : u ≤ v) {w : Bond} (hw : evenBond w) (s : ℝ) (N : ℕ) :
    scan r u w s N - scan r v w s N =
      ∑ i ∈ strip (reach r.A (N + 1)) u v, ∑ d, w i d * transfer r s N i d := by
  rw [downstreamLaw r u hw,downstreamLaw r v hw,downstream,downstream,strip,
    Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

/-- Change in native energy with the discrete remainder kept explicitly. -/
def accounted (q : History) (N : ℕ) (i : CubicSite) :=
  Stage2.nativeEnergy (q N) (q (N + 1)) i - Stage2.nativeEnergy (q 0) (q 1) i -
    ∑ n ∈ Finset.range N, remainder q n i

/-- The difference of accounted work between the launch and its blank control. -/
def retained (s : ℝ) (N : ℕ) (i : CubicSite) :=
  accounted (lit r s) N i - accounted (blank r s) N i

theorem transportLaw (s : ℝ) (N : ℕ) (i : CubicSite) :
    (∑ d, transfer r s N i d) = retained r s N i := by
  have law {q : History} (f : Stage1.FreelyEvolves Wave.tick q) :
      accounted q N i = ∑ n ∈ Finset.range N, ∑ k, ∑ d, current q n k i d := by
    rw [accounted,budget f,Finset.sum_add_distrib,add_sub_cancel_left]
  rw [retained,law (q:=lit r s) (launched r.a r.e r.A r.c s),
    law (q:=blank r s) (launched r.a r.e ∅ r.c s)]
  unfold transfer
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_sub_distrib _ _

/-- The corresponding transverse displacement moment of the bond current. -/
def driftAcross (s : ℝ) (N : ℕ) (i : CubicSite) :=
  (∑ d, sideways d * transfer r s N i d)/2

theorem transmission {u v : ℤ} (uv : u ≤ v) (s : ℝ) (N : ℕ) :
    scan r u mass s N - scan r v mass s N =
      ∑ i ∈ strip (reach r.A (N + 1)) u v, retained r s N i := by
  rw [stripLaw r uv evenMass]
  simp only [mass,one_mul,transportLaw]

/-- Change of the transmitted first moment is the sideways transport
less the moment of the accounted energy left between the detectors. -/
theorem displacement {u v : ℤ} (uv : u ≤ v) (b : ℤ) (s : ℝ) (N : ℕ) :
    scan r v (offset b) s N - scan r u (offset b) s N =
      ∑ i ∈ strip (reach r.A (N + 1)) u v,
        (driftAcross r s N i - arm b i * retained r s N i) := by
  rw [← neg_sub,stripLaw r uv (evenOffset b),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [driftAcross,← transportLaw,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [armStep b i d,offset]
  ring

end LightDeflection.Dynamic.Flyby
