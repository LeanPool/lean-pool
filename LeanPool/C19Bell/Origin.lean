/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Source

/-! # Nonfactorization and the source of the alternating coefficient -/

@[expose] public section

noncomputable section

namespace C19Bell.OneWord
open LeanDirac (CubicalCell8 LatticeMomentum UniformCell2)
open LeanEinstein.Stage1 C19Born C19Heisenberg SpinDimension Unequal

/-- For complete inputs at a common momentum, this characterizes the
nonzero algebraic singlet in terms of the original eight-entry words. -/
theorem sector_pair (c : Bool) (k : LatticeMomentum) (x y : CubicalCell8)
    (hx : x ∈ copySpace c) (ex : shell8 k x) (hy : y ∈ copySpace c) (ey : shell8 k y)
    (nx : x ≠ 0) (w : CubicalCell8) (hw : w 0 = 1) :
    ∃ u v, mode c k u = x ∧ mode c k v = y ∧
      let W := CornerPair.pair u v w
      (W 6 = 0 ↔ ∃ z : ℂ, y = z • x) ∧
      (W 6 ≠ 0 → ∀ p q, expand c c k k (unit W) ≠ Whole.product p q) := by
  obtain ⟨u,v,a,b,_,_,dep,_⟩ := CornerPair.full_sector c k x y hx ex hy ey nx
  refine ⟨u,v,a,b,?_⟩
  intro W
  refine ⟨?_,fun e => nonproduct W e c c k k⟩
  rw [← dep,CornerPair.zero_iff]
  simp [W,CornerPair.amplitude,hw]

/-- Extract the two layers from one and the same two-mode history. -/
def output (h : ℝ) (k l : LatticeMomentum) (w : CubicalCell8) :=
  let f := path h k l 1 1
  localWord (f 1) (f 2) 0 w

theorem one_history {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (c d : Bool)
    (w : CubicalCell8) (hw : w 0 = 1) :
    let f := path h k l 1 1
    let W := output h k l w
    let p := W 6 / (‖W 6‖ : ℂ)
    FreelyEvolves h f ∧
    (∀ s copy, let m := if s then k else l
               let z := LeanDirac.canonicalSpectralMomentumReadout LeanDirac.chi0
                 (shellEnergy m) m (Crossing.channel h f s)
               shell4 m z ∧ C19Pauli.embed copy z ≠ 0 ∧ shell8 m (C19Pauli.embed copy z)) ∧
    W 6 = factor h k l ∧ W 6 ≠ 0 ∧
    ‖p‖ = 1 ∧ unit W 0 0 = 0 ∧ unit W 0 1 = p / Real.sqrt 2 ∧
    unit W 1 0 = -(p / Real.sqrt 2) ∧ unit W 1 1 = 0 ∧
    expand c d k l (unit W) = Crossing.target c d k l (W 6 / (length W : ℂ)) ∧
    (∀ u v, expand c d k l (unit W) ≠ Whole.product u v) := by
  intro f W p
  have val : W 6 = factor h k l := (value (f 1) (f 2) 0 w hw).trans (record h k l)
  have nw : W 6 ≠ 0 := by rw [val]; exact nonzero hh ne
  obtain ⟨a,b,g,i,j⟩ := normalized W nw
  exact ⟨live h k l 1 1,fun s copy => (inputs hh k l s copy).2,val,nw,a,b,g,i,j,
    full W c d k l,nonproduct W nw c d k l⟩

/-- The two energies can differ at arbitrarily small nonzero momenta.
This is a launch example, not a calibrated energy. -/
theorem example_pair (t : ℝ) (ht : 0 < t) :
    shellEnergy ![t,0,0] ≠ shellEnergy ![-2*t,0,0] := by
  intro eq
  have p := shell_square ![t,0,0]
  rw [eq,shell_square] at p
  simp [mul_pow,LeanDirac.c19_continuum_speed_square] at p
  nlinarith [sq_pos_of_pos ht]

/-- Remove the joint dynamics from the second sample while retaining
the summed readings of isolated launches. Every spin coefficient agrees.
The extra native term itself is nonzero for a positive step. -/
theorem control {h : ℝ} (hh : 0 < h) (k l : LatticeMomentum)
    (w : CubicalCell8) (hw : w 0 = 1) :
    let f := path h k l 1 1
    let v := separateSum h k l
    (f 2).psi 0 ≠ v ∧
    entry (output h k l w) = entry (Creation.raiseBits ((f 1).psi 0) (Creation.raiseBits v w)) := by
  intro f isolated
  constructor
  · intro e
    have a := congrFun e 0
    change (path h k l 1 1 2).psi 0 0 = separateSum h k l 0 at a
    rw [extra] at a
    have nz := Complex.ofReal_ne_zero.mpr hh.ne'
    simp [separateSum,field,at_zero,nz] at a
  · let W := output h k l w
    let V := Creation.raiseBits ((f 1).psi 0) (Creation.raiseBits isolated w)
    have eq : W 6 = V 6 := by
      change localWord (f 1) (f 2) 0 w 6 =
        Creation.raiseBits ((f 1).psi 0) (Creation.raiseBits isolated w) 6
      rw [value _ _ _ _ hw,CornerPair.components]
      change Arrival.memory (f 1) (f 2) 0 =
        LeanEinstein.V37Substrate.wedge ((f 1).psi 0) isolated 0 * w 0
      rw [hw,mul_one]
      exact no_extra_area h k l
    obtain ⟨a,b,g,i⟩ := entries W
    obtain ⟨j,m,n,r⟩ := entries V
    change entry W = entry V
    funext s t
    fin_cases s <;> fin_cases t <;> simp [a,b,g,i,j,m,n,r,eq]

end C19Bell.OneWord

namespace C19Bell.Origin
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born
open LeanDirac (CubicalCell8)
open OneWord (Coeff entry localWord unit)

/-- Bookkeeping before either ordering is discarded. No new evolved field. -/
def ordered (u v : C3) : Coeff :=
  fun i j => u (Fin.castAdd 1 i) * v (Fin.castAdd 1 j)

/-- Nonzero alternating table in the spin coordinates. -/
def singlet (T : Coeff) : Prop :=
  T 0 0 = 0 ∧ T 1 1 = 0 ∧ T 0 1 ≠ 0 ∧ T 1 0 = -T 0 1

/-- No individual ordered product, even for arbitrarily interacting
samples and after rescaling, has the full nonzero singlet pattern. -/
theorem before (u v : C3) (z : ℂ) : ¬ singlet (fun i j => z * ordered u v i j) := by
  let T : Coeff := fun i j => z * ordered u v i j
  have minor : T 0 0 * T 1 1 = T 0 1 * T 1 0 := by unfold T ordered; ring
  intro e
  change singlet T at e
  obtain ⟨a,_,b,c⟩ := e
  rw [a,zero_mul,c] at minor
  exact mul_ne_zero b (neg_ne_zero.mpr b) minor.symm

/-- The subtraction here is a theorem about the existing cubical maps,
not the definition of the readout. -/
theorem trace (p q : C19Born.Field) (x : Site) (w : CubicalCell8) (hw : w 0 = 1) :
    let T := ordered (p.psi x) (q.psi x)
    ∀ i j, entry (localWord p q x w) i j = T i j - T j i := by
  intro T i j
  obtain ⟨a,b,c,d⟩ := OneWord.entries (localWord p q x w)
  rw [OneWord.value p q x w hw] at b c
  fin_cases i <;> fin_cases j
  · exact a.trans (sub_self _).symm
  · exact b
  · exact c.trans (neg_sub _ _)
  · exact d.trans (sub_self _).symm

theorem after_iff (W : CubicalCell8) : singlet (entry W) ↔ W 6 ≠ 0 := by
  obtain ⟨a,b,c,d⟩ := OneWord.entries W
  simp [singlet,a,b,c,d]

/-- Scale-free comparison of all four complex coefficients, retaining
relative phase. Equal cross-products mean a common overall factor. -/
def sameRay (X Y : Coeff) : Prop :=
  X 0 1 ≠ 0 ∧ Y 0 1 ≠ 0 ∧ ∀ i j, X i j * Y 0 1 = Y i j * X 0 1

theorem common_shape (W V : CubicalCell8) (a : W 6 ≠ 0) (b : V 6 ≠ 0) :
    sameRay (unit W) (unit V) := by
  obtain ⟨p,q,r,s⟩ := OneWord.entries W
  obtain ⟨i,j,k,l⟩ := OneWord.entries V
  have pos (u : CubicalCell8) (nz : u 6 ≠ 0) : 0 < OneWord.length u := by
    rw [OneWord.size]
    exact mul_pos (by positivity) (norm_pos_iff.mpr nz)
  refine ⟨div_ne_zero (q.symm ▸ a) (Complex.ofReal_ne_zero.mpr (pos W a).ne'),
    div_ne_zero (j.symm ▸ b) (Complex.ofReal_ne_zero.mpr (pos V b).ne'),?_⟩
  intro m n
  fin_cases m <;> fin_cases n <;> simp [OneWord.unit,p,q,r,s,i,j,k,l,mul_comm,neg_div]

/-- This includes any two times in the interacting run, any two times
in its isolated comparison, and any later Ψ–χ feedback. -/
theorem any_layers (p q r s : C19Born.Field) (x y : Site) (w : CubicalCell8)
    (hw : w 0 = 1) (a : Arrival.memory p q x ≠ 0) (b : Arrival.memory r s y ≠ 0) :
    sameRay (unit (localWord p q x w)) (unit (localWord r s y w)) :=
  common_shape _ _ (by rwa [OneWord.value p q x w hw]) (by rwa [OneWord.value r s y w hw])

end C19Bell.Origin

namespace C19Bell.Origin
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Heisenberg
open Stage1Native
open LeanDirac (CubicalCell8 LatticeMomentum c19TransportSymbol)
open OneWord (entry unit localWord output)
open Complex (I)

/-- Part of the spatial response that enters the alternating record. -/
def drive (q : C19Born.Field) (x : Site) : ℂ :=
  wedge (q.psi x) (adj (q.chi x) (areaLap q x)) 0

/-- No restriction to plane waves, axial χ, or an early-time expansion.
The density part of the local force cancels exactly in the area. -/
theorem balance {h : ℝ} {f : History} (hf : FreelyEvolves h f) (n : ℕ) (x : Site) :
    Arrival.memory (f (n + 1)) (f (n + 2)) x =
      Arrival.memory (f n) (f (n + 1)) x - (h:ℂ)^2 * (2/19^2) * drive (f (n + 1)) x := by
  rw [unique_step (hf n) (next_step h _ _)]
  simp only [Arrival.memory,wedge,C19Born.next,advance,gradP,
    InfiniteDynamics.matterGradient,c3Add,LeanDirac.c3Add,c3ScaleReal,LeanDirac.c3ScaleReal,
    drive,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

theorem change_iff {h : ℝ} (hh : 0 < h) {f : History} (hf : FreelyEvolves h f)
    (n : ℕ) (x : Site) :
    Arrival.memory (f (n + 1)) (f (n + 2)) x ≠ Arrival.memory (f n) (f (n + 1)) x ↔
      drive (f (n + 1)) x ≠ 0 := by
  have nz : (h:ℂ)^2 * (2/19^2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')) (by norm_num)
  rw [balance hf]
  simp [nz]

/-- The dynamics can supply the missing nonzero coefficient exactly
when this component of the existing spatial force turns the local Ψ.
This criterion only concerns the specified cubical reading. -/
theorem switch_on {h : ℝ} (hh : 0 < h) {f : History} (hf : FreelyEvolves h f)
    (n : ℕ) (x : Site) (w : CubicalCell8) (hw : w 0 = 1)
    (z : Arrival.memory (f n) (f (n + 1)) x = 0) :
    singlet (entry (localWord (f (n + 1)) (f (n + 2)) x w)) ↔
      drive (f (n + 1)) x ≠ 0 := by
  rw [after_iff,OneWord.value _ _ _ _ hw,← change_iff hh hf n x,z]

/-- Distinguish the spatial χ–Ψ wedge used by the action from a
two-time Ψ–Ψ wedge in the proof. Only the transverse component is zero. -/
theorem spatial (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) (n : ℕ) (x : Site) :
    let q := Unequal.path h k l a b n
    InfiniteDynamics.W q x 0 = 0 ∧ areaLap q x 0 = 0 := by
  have t : Arrival.transverse (Unequal.field k l a b) := fun _ => ⟨rfl,rfl,rfl⟩
  have p : Arrival.transverse (Unequal.before h k l a b) := by
    intro y
    obtain ⟨_,_,i,j,m⟩ := Arrival.plane t y
    simp [Unequal.before,i,j,m,(t y).1,(t y).2.1,(t y).2.2,Unequal.speed]
  exact ⟨(Arrival.plane (Arrival.invariant (Unequal.live h k l a b) p t n) x).1,
    (Arrival.plane (Arrival.invariant (Unequal.live h k l a b) p t n) x).2.1⟩

/-- The prepared layers, before the first forward update. -/
theorem prepared (h : ℝ) (k l : LatticeMomentum) :
    let f := Unequal.path h k l 1 1
    Arrival.memory (f 0) (f 1) 0 =
      I * (h:ℂ) * ((shellEnergy k:ℂ) - shellEnergy l) -
        (h:ℂ)^2/2 * ((c19TransportSymbol k:ℂ) - c19TransportSymbol l) := by
  intro f
  change Arrival.memory (Unequal.before h k l 1 1) (Unequal.field k l 1 1) 0 = _
  simp only [Arrival.memory,wedge,Unequal.before,Unequal.kick]
  simp [Unequal.field,Unequal.at_zero,Unequal.speed]
  ring

/-- Even before normalization the first forward step preserves the
size of the pair coefficient on this centered preparation. -/
theorem equal_size (h : ℝ) (k l : LatticeMomentum) :
    let f := Unequal.path h k l 1 1
    ‖Arrival.memory (f 0) (f 1) 0‖ = ‖Arrival.memory (f 1) (f 2) 0‖ := by
  intro f
  unfold f
  rw [prepared, Unequal.record]
  have eq : I * (h:ℂ) * ((shellEnergy k:ℂ) - shellEnergy l) -
      (h:ℂ)^2/2 * ((c19TransportSymbol k:ℂ) - c19TransportSymbol l) =
      -star (Unequal.factor h k l) := by
    simp [Unequal.factor]
    ring
  rw [eq,norm_neg,norm_star]

theorem initial_nonzero {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) :
    let f := Unequal.path h k l 1 1
    Arrival.memory (f 0) (f 1) 0 ≠ 0 := by
  intro f
  have im : (Arrival.memory (f 0) (f 1) 0).im = h * (shellEnergy k - shellEnergy l) := by
    unfold f
    rw [prepared]
    simp [pow_two,Complex.mul_im,Complex.mul_re,div_eq_mul_inv]
  intro z
  rw [z,Complex.zero_im] at im
  exact mul_ne_zero hh.ne' (sub_ne_zero.mpr ne) im.symm

/-- Contrast of the *uncontracted* products of the joint reading and
the summed isolated reading. All four changes are equal, not alternating. -/
theorem interaction_only (h : ℝ) (k l : LatticeMomentum) (i j : Fin 2) :
    let f := Unequal.path h k l 1 1
    ordered ((f 1).psi 0) ((f 2).psi 0) i j -
      ordered ((f 1).psi 0) (Unequal.separateSum h k l) i j = -(h:ℂ)^2 / 2 := by
  intro f
  unfold f ordered
  rw [Unequal.extra]
  change (Unequal.field k l 1 1).psi 0 (Fin.castAdd 1 i) * _ -
    (Unequal.field k l 1 1).psi 0 (Fin.castAdd 1 i) * _ = _
  fin_cases i <;> fin_cases j <;>
    simp [Unequal.field,Unequal.separateSum,Unequal.at_zero] <;> ring

/-- On the exact unequal-energy launch the normalized singlet ray
already exists in the prepared samples. Any later reading on the same
site or elsewhere either vanishes or has precisely that same ray. -/
theorem verdict {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (hw : w 0 = 1) :
    let f := Unequal.path h k l 1 1
    let first := localWord (f 0) (f 1) 0 w
    let second := output h k l w
    FreelyEvolves h f ∧
    singlet (entry first) ∧ singlet (entry second) ∧
    sameRay (unit first) (unit second) ∧
    (∀ m n x, ¬ singlet (ordered ((f m).psi x) ((f n).psi x))) ∧
    (∀ m n x, let W := localWord (f m) (f n) x w
              entry W = 0 ∨ sameRay (unit first) (unit W)) ∧
    (f 2).psi 0 ≠ Unequal.separateSum h k l ∧
    entry second = entry (Creation.raiseBits ((f 1).psi 0)
      (Creation.raiseBits (Unequal.separateSum h k l) w)) := by
  intro f first second
  have a : first 6 ≠ 0 := by
    unfold first
    rw [OneWord.value _ _ _ _ hw]
    exact initial_nonzero hh ne
  have b : second 6 ≠ 0 := by
    unfold second output
    rw [OneWord.value _ _ _ _ hw,Unequal.record]
    exact Unequal.nonzero hh ne
  refine ⟨Unequal.live h k l 1 1,(after_iff _).mpr a,(after_iff _).mpr b,
    common_shape _ _ a b,?_,?_,OneWord.control hh k l w hw⟩
  · intro m n x
    simpa only [one_mul] using before ((f m).psi x) ((f n).psi x) 1
  intro m n x W
  by_cases e : W 6 = 0
  · left
    obtain ⟨u,v,y,z⟩ := OneWord.entries W
    funext i j
    fin_cases i <;> fin_cases j <;> simp [u,v,y,z,e]
  exact Or.inr (common_shape _ _ a e)

end C19Bell.Origin
