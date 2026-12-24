/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Modes
public import LeanPool.C19Exclusion.Pairs

/-! # Two successive samples from a freely evolving pair of modes -/

@[expose] public section

noncomputable section

namespace C19Bell.OneWord
open LeanDirac (CubicalCell8 LatticeMomentum cubicalBoundaryAxis UniformCell2)
open SpinDimension (mode)
open SingletCoefficients (up down)
open LeanEinstein.Stage1 C19Born

/-- Two spin indices, each with two values. -/
abbrev Coeff := Fin 2 → Fin 2 → ℂ

/-- Read two boundary operations at the empty address. -/
def entry (w : CubicalCell8) (i j : Fin 2) : ℂ :=
  cubicalBoundaryAxis (Fin.castAdd 1 j)
    (cubicalBoundaryAxis (Fin.castAdd 1 i) w) 0

theorem diagonal (w : CubicalCell8) (i : Fin 2) : entry w i i = 0 := by
  unfold entry
  rw [(Bits.address _ _).2.1]
  rfl

theorem reversal (w : CubicalCell8) (i j : Fin 2) : entry w j i = -entry w i j := by
  exact congrFun (eq_neg_iff_add_eq_zero.mpr
    (Bits.relations (Fin.castAdd 1 i) (Fin.castAdd 1 j) w).2.1) 0

/-- An important control. This identity knows nothing of the dynamics. -/
theorem entries (w : CubicalCell8) :
    entry w 0 0 = 0 ∧ entry w 0 1 = w 6 ∧
    entry w 1 0 = -w 6 ∧ entry w 1 1 = 0 := by
  have e : entry w 0 1 = w 6 := by
    change (1:ℂ)*(1*w 6) = _
    ring
  exact ⟨diagonal w 0,e,(reversal w 0 1).trans (congrArg Neg.neg e),diagonal w 1⟩

/-- Euclidean norm of the four coefficients. -/
def length (w : CubicalCell8) : ℝ :=
  Real.sqrt (∑ i, ∑ j, Complex.normSq (entry w i j))

/-- Divide the coefficient table by its norm. -/
def unit (w : CubicalCell8) : Coeff := fun i j => entry w i j / (length w : ℂ)

theorem size (w : CubicalCell8) : length w = Real.sqrt 2 * ‖w 6‖ := by
  obtain ⟨a,b,c,d⟩ := entries w
  simp only [length,Fin.sum_univ_two,a,b,c,d,norm_neg,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add,add_zero,Complex.normSq_eq_norm_sq]
  rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (norm_nonneg _)]

/-- Exact normalized table up to the single phase of the original entry. -/
theorem normalized (w : CubicalCell8) (nz : w 6 ≠ 0) :
    let p := w 6 / (‖w 6‖ : ℂ)
    ‖p‖ = 1 ∧ unit w 0 0 = 0 ∧ unit w 0 1 = p / Real.sqrt 2 ∧
      unit w 1 0 = -(p / Real.sqrt 2) ∧ unit w 1 1 = 0 := by
  intro p
  obtain ⟨a,b,c,d⟩ := entries w
  have phase : ‖p‖ = 1 := by simp [p,nz]
  refine ⟨phase,?_,?_,?_,?_⟩ <;>
    simp [unit,p,a,b,c,d,size,mul_comm,div_eq_mul_inv,mul_assoc]

/-- Basis state indexed by the spin component. -/
def basis (i : Fin 2) : UniformCell2 := ![up,down] i

/-- Ordinary tensor expansion in the two complete Dirac bases. -/
def expand (c d : Bool) (k l : LatticeMomentum) (T : Coeff) : Whole.Table :=
  fun x y => ∑ i, ∑ j, T i j * mode c k (basis i) x * mode d l (basis j) y

theorem full (w : CubicalCell8) (c d : Bool) (k l : LatticeMomentum) :
    expand c d k l (unit w) = Crossing.target c d k l (w 6 / (length w : ℂ)) := by
  obtain ⟨a,b,g,f⟩ := entries w
  funext x y
  simp [expand,Fin.sum_univ_two,unit,a,b,g,f,basis,Crossing.target]
  ring

theorem nonproduct (w : CubicalCell8) (nw : w 6 ≠ 0) (c d : Bool) (k l : LatticeMomentum)
    (u v : CubicalCell8) : expand c d k l (unit w) ≠ Whole.product u v := by
  have pos : 0 < length w := by rw [size]; exact mul_pos (by positivity) (norm_pos_iff.mpr nw)
  rw [full]
  exact Ne.symm (Crossing.not_two_local_words id id u v c d k l
    (div_ne_zero nw (Complex.ofReal_ne_zero.mpr pos.ne')))

/-- The old two-layer construction. Arbitrary spectator entries are allowed. -/
def localWord (p q : C19Born.Field) (x : Site) (w : CubicalCell8) :=
  Creation.raiseBits (p.psi x) (Creation.raiseBits (q.psi x) w)

theorem value (p q : C19Born.Field) (x : Site) (w : CubicalCell8) (hw : w 0 = 1) :
    localWord p q x w 6 = Arrival.memory p q x := by
  rw [localWord,CornerPair.native_memory,hw,mul_one]

end C19Bell.OneWord

namespace C19Bell.Unequal
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Heisenberg
open LeanDirac (LatticeMomentum cubicLatticeCharacter c19TransportSymbol
  canonicalSpectralMomentumReadout nativePhaseOfFrequencyAmplitudes)
open Stage1Native Stage1Native.SharedAction
open SingletCoefficients (up down)
open Complex (I)

/-- Two Fourier modes in distinct matter channels on the axial reference. -/
def field (k l : LatticeMomentum) (a b : ℂ) : C19Born.Field :=
  ⟨fun x => ![a * cubicLatticeCharacter k x,b * cubicLatticeCharacter l x,0],
   fun _ => ![0,0,19]⟩

/-- Initial matter velocity at the corresponding shell energies. -/
def speed (k l : LatticeMomentum) (a b : ℂ) (x : Site) : C3 :=
  ![-I * shellEnergy k * (field k l a b).psi x 0,
    -I * shellEnergy l * (field k l a b).psi x 1,0]

/-- Previous layer reconstructed from the desired centered velocity. -/
def before (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) : C19Born.Field :=
  let q := field k l a b
  ⟨fun x j => q.psi x j - (h:ℂ)*speed k l a b x j - (h:ℂ)^2/2 * gradP q x j,
   fun x j => q.chi x j - (h:ℂ)^2/2 * gradC q x j⟩

/-- Free solution from the two initial layers. -/
def path (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) :=
  run h (before h k l a b) (field k l a b)

theorem live (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) :
    FreelyEvolves h (path h k l a b) := free _ _ _

theorem nextP (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) (x : Site) (i : Fin 3) :
    (path h k l a b 2).psi x i =
      (field k l a b).psi x i + (h:ℂ)*speed k l a b x i -
      (h:ℂ)^2/2 * gradP (field k l a b) x i := by
  rw [unique_step (live h k l a b 0) (next_step h _ _)]
  simp only [path,run,InfiniteDynamics.evolve,C19Born.next,advance,before]
  ring

theorem initial {h : ℝ} (hh : 0 < h) (k l : LatticeMomentum) (a b : ℂ) (x : Site) :
    Crossing.velocity h (path h k l a b) x = speed k l a b x ∧
    (path h k l a b 2).chi x = (path h k l a b 0).chi x := by
  constructor
  · funext i
    rw [Crossing.velocity,nextP]
    have nz := Complex.ofReal_ne_zero.mpr hh.ne'
    simp only [path,run,InfiniteDynamics.evolve,before]
    field_simp
    ring
  · funext i
    simp only [path,run,InfiniteDynamics.evolve,C19Born.next,advance,before]
    ring

theorem at_zero (k : LatticeMomentum) : cubicLatticeCharacter k 0 = 1 := by
  simp [cubicLatticeCharacter,LeanDirac.latticePhase]

/-- Verify all four Dirac entries using the measured centered derivative,
then the whole cubical embedding, in either copy. -/
theorem inputs {h : ℝ} (hh : 0 < h) (k l : LatticeMomentum) (s c : Bool) :
    let m := if s then k else l
    let z := canonicalSpectralMomentumReadout LeanDirac.chi0 (shellEnergy m) m
      (Crossing.channel h (path h k l 1 1) s)
    z = spinor m (if s then up else down) ∧ SpinDimension.shell4 m z ∧
      C19Pauli.embed c z ≠ 0 ∧ SpinDimension.shell8 m (C19Pauli.embed c z) := by
  intro m z
  let v := if s then up else down
  have eq : Crossing.channel h (path h k l 1 1) s =
      nativePhaseOfFrequencyAmplitudes (shellEnergy m) v (fun _ => 0) := by
    have p := (initial hh k l 1 1 0).1
    cases s <;> apply Prod.ext <;> funext i <;>
      simp [Crossing.channel,m,v,nativePhaseOfFrequencyAmplitudes,p,speed,
        show path h k l 1 1 1 = field k l 1 1 from rfl,field,at_zero]
  have ze : z = spinor m v := by unfold z; rw [eq]; rfl
  have vn : v ≠ 0 := by
    intro e
    cases s
    · simpa [v,down] using congrFun e 1
    · simpa [v,up] using congrFun e 0
  rw [ze]
  exact ⟨rfl,(SpinDimension.complete _ _).mpr ⟨_,rfl⟩,Whole.nonzero c m vn,
    ((SpinDimension.characterize c m _).mp ⟨v,rfl⟩).2⟩

theorem area (k l : LatticeMomentum) (a b : ℂ) (x : Site) :
    areaLap (field k l a b) x =
      ![0, ((c19TransportSymbol k : ℂ)/2) * ((-19*a)*cubicLatticeCharacter k x),
           ((c19TransportSymbol l : ℂ)/2) * ((-19*b)*cubicLatticeCharacter l x)] := by
  funext i
  fin_cases i
  · simp [areaLap,InfiniteDynamics.W,lap,scalarC19Laplacian,field,wedge]
  · simpa [areaLap,InfiniteDynamics.W,lap,field,wedge,mul_assoc] using Crossing.spectral k (-19*a) x
  · simpa [areaLap,InfiniteDynamics.W,lap,field,wedge,mul_assoc] using Crossing.spectral l (-19*b) x

theorem kick (k l : LatticeMomentum) (a b : ℂ) :
    gradP (field k l a b) 0 =
      ![((361:ℂ) + Crossing.power a b + c19TransportSymbol k)*a,
        ((361:ℂ) + Crossing.power a b + c19TransportSymbol l)*b,0] := by
  rw [gradP,area]
  funext j
  fin_cases j <;> norm_num [field,InfiniteDynamics.matterGradient,c3ScaleReal,
    LeanDirac.c3ScaleReal,c3Add,LeanDirac.c3Add,adj,density,
    Fin.sum_univ_succ,at_zero,Crossing.power,map_ofNat] <;> ring

/-- There is a genuine nonlinear cross term. Its direction is parallel
to the current local field, so it makes no contribution to this area. -/
theorem extra (h : ℝ) (k l : LatticeMomentum) :
    (path h k l 1 1 2).psi 0 =
      (path h k l 1 0 2).psi 0 + (path h k l 0 1 2).psi 0 -
        ((h:ℂ)^2 / 2) • (field k l 1 1).psi 0 := by
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,nextP,kick]
  fin_cases j <;> simp [field,speed,Crossing.power,at_zero] <;> ring

/-- Sum of the two separately evolved matter samples. -/
def separateSum (h : ℝ) (k l : LatticeMomentum) :=
  (path h k l 1 0 2).psi 0 + (path h k l 0 1 2).psi 0

theorem no_extra_area (h : ℝ) (k l : LatticeMomentum) :
    let f := path h k l 1 1
    Arrival.memory (f 1) (f 2) 0 = wedge ((f 1).psi 0) (separateSum h k l) 0 := by
  intro f
  change wedge ((field k l 1 1).psi 0) ((path h k l 1 1 2).psi 0) 0 =
    wedge ((field k l 1 1).psi 0) (separateSum h k l) 0
  rw [extra]
  simp only [wedge,separateSum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Coefficient of the alternating two-layer record. -/
def factor (h : ℝ) (k l : LatticeMomentum) : ℂ :=
  I * (h:ℂ) * ((shellEnergy k:ℂ) - shellEnergy l) +
    (h:ℂ)^2/2 * ((c19TransportSymbol k:ℂ) - c19TransportSymbol l)

theorem record (h : ℝ) (k l : LatticeMomentum) :
    Arrival.memory (path h k l 1 1 1) (path h k l 1 1 2) 0 = factor h k l := by
  simp only [Arrival.memory,wedge,nextP,kick,show path h k l 1 1 1 = field k l 1 1 from rfl]
  simp [factor,field,at_zero,speed]
  ring

theorem nonzero {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) : factor h k l ≠ 0 := by
  have im : (factor h k l).im = h * (shellEnergy k - shellEnergy l) := by
    simp [factor,pow_two,Complex.mul_im,Complex.mul_re,div_eq_mul_inv]
  intro z
  rw [z,Complex.zero_im] at im
  exact mul_ne_zero hh.ne' (sub_ne_zero.mpr ne) im.symm

end C19Bell.Unequal
