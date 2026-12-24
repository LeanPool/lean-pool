/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.LaunchData

/-! # C19 light deflection · Energy -/

@[expose] public section

/-! ## Work -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Coefficients of the cross-site forces. The self term is subtracted
separately. A common 2 times the bond weight is factored out. -/
def pullC (x : Q) (i j : CubicSite) (k : Fin 3) :=
  x.chi j k - adj (x.psi i) (W x j) k / 361
/-- Matter contribution at the receiving site from a neighboring oriented area. -/
def pullP (x : Q) (i j : CubicSite) (k : Fin 3) :=
  adj (x.chi i) (W x j) k / 361

/-- Local part of the regulator acceleration in one component. -/
def onC (x : Q) (i : CubicSite) (k : Fin 3) :=
  ((-(density (x.psi i)+3*(density (x.chi i)-361)^5/19^8):ℝ):ℂ)*x.chi i k
/-- Local density force on one matter component. -/
def onP (x : Q) (i : CubicSite) (k : Fin 3) :=
  ((-(density (x.chi i)+density (x.psi i)):ℝ):ℂ)*x.psi i k

/-- Weighted sum of neighboring scalar values relative to the central value. -/
def bonds (i : CubicSite) (f : CubicSite → ℂ) :=
  ∑ d : C19Neighbor, (c19Weight d:ℂ)*(f (nb i d)-f i)

theorem adjLap (a : C3) (x : CubicSite → C3) (i : CubicSite) (k : Fin 3) :
    adj a (lap x i) k = -bonds i (fun j => adj a (x j) k) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases hk with rfl | rfl | rfl <;>
    simp only [adj_formula, Stage1.InfiniteDynamics.lap, scalarC19Laplacian, bonds, nb,
      Finset.mul_sum,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem decompose (x : Q) (i : CubicSite) (k : Fin 3) :
    kickC (x.psi i) (x.chi i) (lap (W x) i) (lap x.chi i) k =
      onC x i k + 2*bonds i (fun j => pullC x i j k) ∧
    kickP (x.psi i) (x.chi i) (lap (W x) i) k =
      onP x i k + 2*bonds i (fun j => pullP x i j k) := by
  constructor
  · simp only [kickC_formula,c3Add,c3ScaleReal,onC,adjLap,pullC,add_right_inj,bonds,
      Stage1.InfiniteDynamics.lap,scalarC19Laplacian,nb,LeanDirac.c3Add,LeanDirac.c3ScaleReal]
    rw [mul_neg,← neg_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    push_cast
    ring
  · simp only [kickP_formula,c3Add,c3ScaleReal,onP,adjLap,pullP,add_right_inj,bonds,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]
    rw [mul_neg,← neg_mul,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    push_cast
    ring

/-- Real inner product of two complex scalars. -/
def dotR (a b : ℂ) : ℝ := (a*star b).re
/-- Squared step velocity divided by two at the native time spacing. -/
def kinetic (x y : ℂ) : ℝ := Complex.normSq (y-x)/(2*(1/19:ℝ)^2)

theorem tickWork (a b f : ℂ) :
    let c := 2*b-a+((Wave.tick:ℂ)^2)*f
    kinetic b c - kinetic a b = dotR f (c-a)/2 := by
  change let c := 2*b-a+((((1/19:ℝ):ℂ))^2)*f
         kinetic b c - kinetic a b = dotR f (c-a)/2
  simp [kinetic,dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im, sq]
  ring

theorem resolveWork (a d : ℂ) (i : CubicSite) (f : CubicSite → ℂ) :
    dotR (a+2*bonds i f) d/2 = dotR a d/2 +
      ∑ k : C19Neighbor, c19Weight k * (dotR (f (nb i k)) d - dotR (f i) d) := by
  have eq (z : ℂ) : dotR (a+2*z) d/2 = dotR a d/2 + dotR z d := by
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq]
  congr 1
  unfold bonds dotR
  rw [Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re,Complex.mul_im]
  ring

end LightDeflection.Dynamic

end

/-! ## Current -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Sequence of lattice states indexed by nonnegative time. -/
abbrev History := ℕ → Q
/-- Regulator displacement across the two steps centered at the force evaluation. -/
def dc (q : History) (n : ℕ) (i : CubicSite) (k : Fin 3) :=
  (q (n+2)).chi i k - (q n).chi i k
/-- Matter displacement across the same two steps. -/
def dp (q : History) (n : ℕ) (i : CubicSite) (k : Fin 3) :=
  (q (n+2)).psi i k - (q n).psi i k
/-- Work pairing of the incoming link terms with both displacements. -/
def feed (q : History) (n : ℕ) (k : Fin 3) (i j : CubicSite) :=
  dotR (pullC (q (n+1)) i j k) (dc q n i k) +
  dotR (pullP (q (n+1)) i j k) (dp q n i k)

/-- Incoming oriented work. Reverse the endpoints to obtain opposite sign. -/
def current (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (feed q n k i (nb i d) - feed q n k (nb i d) i) / 2

/-- On-site work plus the symmetric part of the neighboring work contributions. -/
def localWork (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) :=
  dotR (onC (q (n+1)) i k) (dc q n i k)/2 +
  dotR (onP (q (n+1)) i k) (dp q n i k)/2 +
  ∑ d : C19Neighbor, c19Weight d *
    ((feed q n k i (nb i d) + feed q n k (nb i d) i)/2 - feed q n k i i)

/-- Sum of the regulator and matter kinetic terms for one component. -/
def motion (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) :=
  kinetic ((q n).chi i k) ((q (n+1)).chi i k) +
  kinetic ((q n).psi i k) ((q (n+1)).psi i k)

theorem reverseCurrent (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) (d : C19Neighbor) :
    current q n k (nb i d) (c19Reverse d) = -current q n k i d := by
  rw [current,current,reverseSite,
      show c19Weight (c19Reverse d) = c19Weight d by fin_cases d <;> rfl]
  ring

theorem ledger {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (n : ℕ) (k : Fin 3) (i : CubicSite) :
    motion q (n+1) k i - motion q n k i =
      localWork q n k i + ∑ d, current q n k i d := by
  let x := q (n+1)
  let c := kickC (x.psi i) (x.chi i) (lap (W x) i) (lap x.chi i) k
  let p := kickP (x.psi i) (x.chi i) (lap (W x) i) k
  have step : motion q (n+1) k i - motion q n k i =
      dotR c (dc q n i k)/2 + dotR p (dp q n i k)/2 := by
    unfold motion dc dp
    rw [show n+1+1=n+2 by rfl,forced h n,advance_formula]
    simp only [advanceRow_formula]
    rw [add_sub_add_comm]
    exact congrArg₂ (· + ·) (tickWork _ _ c) (tickWork _ _ p)
  rw [step,show c = _ from (decompose x i k).1,show p = _ from (decompose x i k).2,
    resolveWork,resolveWork,localWork,add_add_add_comm]
  conv_rhs => rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold current feed
  dsimp only [x]
  ring

end LightDeflection.Dynamic

end

/-! ## Meter -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Incoming-link projection onto the launch axis. -/
def forward (d : C19Neighbor) : ℝ := -((c19Coord 1 d:ℝ)+c19Coord 2 d)
/-- Incoming-link projection onto the transverse axis. -/
def sideways (d : C19Neighbor) : ℝ := (c19Coord 2 d:ℝ)-c19Coord 1 d

/-- Sum of the oriented currents projected onto the specified axis. -/
def reading (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite)
    (axis : C19Neighbor → ℝ) := ∑ d, axis d * current q n k i d

/-- Detector reading accumulated over the first N updates and the finite patch D. -/
def window (q : History) (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :=
  ∑ n ∈ Finset.range N, ∑ i ∈ D, reading q n k i axis

/-- Difference between the prepared and empty-patch readings in the same background. -/
def contrast (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :=
  window (packet a e A c s) D N k axis - window (packet a e ∅ c s) D N k axis

theorem quiet {q : History} {n : ℕ} {j : CubicSite}
    (h : axial (q (n + 1)) j) (i : CubicSite) : feed q n 0 i j = 0 := by
  simp [feed,pullC,pullP,axialArea h,h.1,adj_formula,dotR]

theorem darkReading (a : Launch) (e : ℝ) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (axis : C19Neighbor → ℝ) :
    reading (packet a e ∅ c s) n 0 i axis = 0 := by
  have z (i j : CubicSite) : feed (packet a e ∅ c s) n 0 i j = 0 :=
    quiet (dark a e c s _ j) i
  simp [reading,current,z]

theorem transverseOnly (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (D : Patch) (N : ℕ) (axis : C19Neighbor → ℝ) :
    contrast a e A c s D N 0 axis = window (packet a e A c s) D N 0 axis := by
  simp [contrast,window,darkReading]

/-- Site potential plus the incident bond contributions. -/
def stored (x : Q) (i : CubicSite) :=
  Stage1.onsite (x.psi i) (x.chi i) + ∑ d : C19Neighbor,
    Stage1.bond d (x.psi i) (x.chi i) (x.psi (nb i d)) (x.chi (nb i d))

/-- Local work summed over components plus the change in stored energy. -/
def remainder (q : History) (n : ℕ) (i : CubicSite) :=
  (∑ k, localWork q n k i) + (stored (q (n+1)) i - stored (q n) i)

theorem energySplit (q : History) (n : ℕ) (i : CubicSite) :
    Stage2.nativeEnergy (q n) (q (n+1)) i =
      (∑ k, motion q n k i) + stored (q n) i := by
  unfold Stage2.nativeEnergy motion kinetic density difference stored nb
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
  ring

theorem budget {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (N : ℕ) (i : CubicSite) :
    Stage2.nativeEnergy (q N) (q (N+1)) i - Stage2.nativeEnergy (q 0) (q 1) i =
    ∑ n ∈ Finset.range N, (remainder q n i + ∑ k, ∑ d, current q n k i d) := by
  let E := fun n => Stage2.nativeEnergy (q n) (q (n+1)) i
  change E N - E 0 = _
  rw [← Finset.sum_range_sub E N]
  apply Finset.sum_congr rfl
  intro n _
  unfold E
  rw [energySplit,energySplit,add_sub_add_comm,← Finset.sum_sub_distrib]
  simp_rw [ledger h n]
  rw [Finset.sum_add_distrib,remainder]
  ring

end LightDeflection.Dynamic

end

/-! ## Tip Meter -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem silentSite {q : History} {n : ℕ} {i : CubicSite}
    (h : Stage1.FreelyEvolves Wave.tick q) (prev : axial (q n) i)
    (now : axial (q (n + 1)) i) :
    motion q (n+1) 0 i = 2 * ∑ d, current q n 0 i d := by
  have no (j : CubicSite) : feed q n 0 j i = 0 := quiet now j
  have none : motion q n 0 i = 0 := by
    simp [motion,kinetic,prev.1,prev.2.2.1,now.1,now.2.2.1]
  have localEq : localWork q n 0 i = ∑ d, current q n 0 i d := by
    have z : onC (q (n+1)) i 0 = 0 := by simp [onC,now.1]
    have y : onP (q (n+1)) i 0 = 0 := by simp [onP,now.2.2.1]
    simp [localWork,current,no,z,y,dotR,mul_div_assoc]
  have e := ledger h n 0 i
  rw [none,sub_zero,localEq,← two_mul] at e
  exact e

theorem direct {q : History} {n : ℕ} {i : CubicSite}
    (h : Stage1.FreelyEvolves Wave.tick q) (prev : axial (q n) i)
    (now : axial (q (n + 1)) i)
    (near : ∀ d, d ≠ 14 → axial (q (n + 1)) (nb i d)) :
    reading q n 0 i sideways = 0 ∧ reading q n 0 i forward = motion q (n+1) 0 i := by
  have none (d : C19Neighbor) (hd : d ≠ 14) : current q n 0 i d = 0 := by
    rw [current,quiet now,quiet (near d hd)]
    ring
  have only (a : C19Neighbor → ℝ) : reading q n 0 i a = a 14*current q n 0 i 14 := by
    rw [reading,Finset.sum_eq_single (14 : C19Neighbor)]
    · intro d _ hd; rw [none d hd,mul_zero]
    · simp
  rw [only,only,silentSite h prev now,Finset.sum_eq_single (14 : C19Neighbor)]
  · norm_num [forward,sideways,c19Coord, LeanDirac.c19Coord]
  · exact fun d _ hd => none d hd
  · simp

theorem bright {q : History} {n : ℕ} {i : CubicSite}
    (now : axial (q (n + 1)) i) (lit : Live (q (n + 2)) i) :
    0 < motion q (n+1) 0 i := by
  simp only [motion,kinetic,now.1,now.2.2.1,sub_zero,Complex.normSq_eq_norm_sq]
  rcases lit.signal with h | h <;> positivity

theorem directBright {q : History} {n : ℕ} {i : CubicSite}
    (h : Stage1.FreelyEvolves Wave.tick q) (prev : axial (q n) i)
    (now : axial (q (n + 1)) i)
    (near : ∀ d, d ≠ 14 → axial (q (n + 1)) (nb i d))
    (lit : Live (q (n + 1 + 1)) i) :
    reading q n 0 i sideways = 0 ∧ reading q n 0 i forward = motion q (n+1) 0 i ∧
    0 < reading q n 0 i forward := by
  have v := direct h prev now near
  exact ⟨v.1, v.2, lt_of_lt_of_eq (bright (n:=n) now lit) v.2.symm⟩

/-- The first arrival has positive forward work and zero lateral work even
off axis. No flat matching law or eikonal transport premise is used. -/
theorem firstDirection (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ (n : ℕ) (i : CubicSite),
    depth i = c+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
      let q := packet a e A c s
      reading q n 0 i sideways = 0 ∧
      reading q n 0 i forward = motion q (n+1) 0 i ∧
      0 < reading q n 0 i forward := by
  filter_upwards [environment] with s hs
  intro n i hi lit
  refine directBright (n:=n) (i:=i) (launched a e A c s)
    (oldAxial a e A c hs.1 n i hi) (packetCone a e A c hs.1 n i (by omega)) ?_
    (spot a e A c hs.1 (n+1) i (by omega) lit).1
  intro d hd
  refine packetCone a e A c hs.1 n (nb i d) ?_
  rw [stepDepth]
  have := (bounds d).2.2 hd
  omega

end LightDeflection.Dynamic

end

/-! ## Routes -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Outgoing displacement measured along the launch axis. -/
def rise (d : C19Neighbor) := c19Coord 1 d+c19Coord 2 d
/-- Outgoing displacement measured along the transverse axis. -/
def skew (d : C19Neighbor) := c19Coord 1 d-c19Coord 2 d
/-- Site two layers ahead of the isolated tip. -/
def lead (j : CubicSite) := nb j 17
/-- Endpoint reached by stepping from the leading site along a given link. -/
def endSite (j : CubicSite) (d : C19Neighbor) := nb (lead j) d

theorem leadDepth (j : CubicSite) : depth (lead j) = depth j+2 := by
  rw [lead,stepDepth]; rfl

theorem endDepth (j : CubicSite) {d : C19Neighbor} (hd : rise d = 1) :
    depth (endSite j d) = depth j+3 := by
  rw [endSite,stepDepth,leadDepth,← rise,hd]; omega

theorem lateralStep (j : CubicSite) (d : C19Neighbor) :
    lateral (nb j d) = lateral j + skew d := by
  simp only [lateral,stepAt,skew]; ring

theorem commuteStep (j : CubicSite) (d t : C19Neighbor) :
    nb (nb j d) t = nb (nb j t) d := by
  funext k
  simp only [stepAt]; ring

theorem uniqueOffset (j : CubicSite) (u v : C19Neighbor)
    (eq : nb j u = nb j v) : u = v := by
  have h : ∀ d t : C19Neighbor, c19Coord 0 d = c19Coord 0 t →
      c19Coord 1 d = c19Coord 1 t → c19Coord 2 d = c19Coord 2 t → d = t := by decide
  have e (k) : c19Coord k u = c19Coord k v :=
    add_left_cancel (show j k + c19Coord k u = j k + c19Coord k v from congrFun eq k)
  exact h _ _ (e 0) (e 1) (e 2)

theorem backStep (j : CubicSite) (d : C19Neighbor) : back (endSite j d) = nb j d := by
  unfold endSite lead back
  rw [commuteStep j 17 d]
  exact reverseSite _ 17

theorem weightBack (d : C19Neighbor) : c19Weight (c19Reverse d) = c19Weight d := by
  fin_cases d <;> rfl

theorem distinctStep {d : C19Neighbor} (hd : rise d = 1) : c19Reverse d ≠ 14 := by
  have h : ∀ t, rise t = 1 → c19Reverse t ≠ 14 := by decide
  exact h _ hd

/-- To gain three planes in two hops the unique double step must
occur exactly once. The other step is then fixed by the endpoint. -/
theorem paths (j : CubicSite) {d : C19Neighbor} (hd : rise d = 1)
    (u v : C19Neighbor) (hu : u ≠ c19Reverse d) (ht : u ≠ 14) :
    nb (nb (endSite j d) u) v ≠ j := by
  intro eq
  have b : ∀ t, t ≠ 14 → -2 < rise t := by decide
  have h := congrArg depth eq
  rw [stepDepth,stepDepth,endDepth j hd,← rise,← rise] at h
  have vv : v = 14 := by by_contra hn; have := b u ht; have := b v hn; omega
  subst v
  rw [commuteStep] at eq
  change nb (back (endSite j d)) u = j at eq
  rw [backStep] at eq
  exact hu (uniqueOffset _ _ _ (eq.trans (reverseSite j d).symm))

theorem flipFacts (d : C19Neighbor) :
    rise (flipDir d) = rise d ∧ skew (flipDir d) = -skew d ∧
        c19Reverse (flipDir d) = flipDir (c19Reverse d) := by
  revert d; decide

theorem fixedMirror {j : CubicSite} {b : ℤ} (h : lateral j = b) : mirror b j = j := by
  unfold lateral at h
  funext k; fin_cases k <;> simp [mirror] <;> omega

theorem pairOrder (j : CubicSite) (b : ℤ) (hj : lateral j = b) (hb : 0 < b)
    {d : C19Neighbor} (hd : skew d = 1) :
    c19SliceKernel (nb j d) < c19SliceKernel (nb j (flipDir d)) := by
  have e : flipDir (flipDir d) = d := by clear hd; revert d; decide
  have lt : lateral (nb j (flipDir d)) < b := by
    rw [lateralStep,(flipFacts d).2.1,hd,hj]; omega
  simpa only [mirroredNeighbor,fixedMirror hj,e] using greenOrder hb _ lt

end LightDeflection.Dynamic

end

/-! ## Variation -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Componentwise differentiability of a family of states at zero source strength. -/
def regular (x : ℝ → Q) :=
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).chi i k) 0) ∧
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).psi i k) 0)

theorem orbitSmooth (n : ℕ) : regular (fun s => history s n) := by
  have hr (i) : DifferentiableAt ℝ (fun s => rad s i) 0 := by unfold rad radius; fun_prop
  have hp (i) : DifferentiableAt ℝ (fun s => pop s i) 0 := by
    unfold pop population radius w
    fun_prop (disch := norm_num)
  have pos (i) : 0 < pop 0 i := by simpa [pop,population,radius,K] using background_interior.1
  have band (i) : 0 < V2.centeredPhaseRateSq (1/19) (rad 0 i ^2+pop 0 i) := by
    simpa [rad,pop,population,radius,K] using background_interior.2.2.2
  have pitch (i) : DifferentiableAt ℝ
      (fun s => Real.sqrt (V2.centeredPhaseRateSq (1/19) (rad s i ^2+pop s i))) 0 := by
    have dh : DifferentiableAt ℝ
        (fun s => V2.centeredPhaseRateSq (1/19) (rad s i ^2+pop s i)) 0 := by
      unfold V2.centeredPhaseRateSq
      fun_prop
    exact dh.sqrt (band i).ne'
  constructor
  · intro i k
    change DifferentiableAt ℝ (fun s => V2.clockAmplitude 1 (1/19) K n *
      ((rad s i:ℂ)*haloDirection k)) 0
    fun_prop
  · intro i k
    change DifferentiableAt ℝ (fun s => V2.clockAmplitude (pop s i) (1/19)
      (rad s i ^ 2 + pop s i) n * haloDirection k) 0
    have root := (hp i).sqrt (pos i).ne'
    have unit : DifferentiableAt ℝ
        (fun s => V2.harmonicPhaseStep (1/19) (rad s i ^2 + pop s i)) 0 := by
      simp only [V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
      fun_prop
    unfold V2.clockAmplitude
    fun_prop

theorem areaSmooth {x : ℝ → Q} (h : regular x) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => W (x s) i k) 0 := by
  obtain ⟨a,b⟩ := h
  fin_cases k
  · simp only [wedge, Fin.zero_eta, Fin.isValue]
    fun_prop
  · simp only [wedge, Fin.mk_one, Fin.isValue]
    fun_prop
  · simp only [wedge, Fin.reduceFinMk, Fin.isValue]
    fun_prop

theorem adjSmooth {x y : ℝ → C3}
    (a : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0)
    (b : ∀ k, DifferentiableAt ℝ (fun s => y s k) 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => adj (x s) (y s) k) 0 := by
  fin_cases k
  · simp only [adj_formula, Fin.isValue, RCLike.star_def, neg_mul, Fin.zero_eta,
    Matrix.cons_val_zero]
    fun_prop
  · simp only [adj_formula, Fin.isValue, RCLike.star_def, neg_mul, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    fun_prop
  · simp only [adj_formula, Fin.isValue, RCLike.star_def, neg_mul, Fin.reduceFinMk, Matrix.cons_val]
    fun_prop

theorem lapSmooth {x : ℝ → CubicSite → C3}
    (a : ∀ i k, DifferentiableAt ℝ (fun s => x s i k) 0) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => lap (x s) i k) 0 := by
  unfold lap Stage1.InfiniteDynamics.lap scalarC19Laplacian
  fun_prop

theorem densitySmooth {x : ℝ → C3}
    (h : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0) :
    DifferentiableAt ℝ (fun s => density (x s)) 0 := by
  simp only [density,Complex.normSq_apply]
  fun_prop

theorem nextSmooth {x y : ℝ → Q} (h : regular x) (g : regular y) :
    regular (fun s => advance Wave.tick (x s) (y s)) := by
  have w := lapSmooth (x:=fun s => W (y s)) (areaSmooth g)
  have l := lapSmooth (x:=fun s => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := densitySmooth (x:=fun s => (y s).chi i) (bc i)
    have p := densitySmooth (x:=fun s => (y s).psi i) (bp i)
  · have z := adjSmooth (x:=fun s => (y s).psi i) (y:=fun s => lap (W (y s)) i) (bp i) (w i) k
    simp only [advance_formula,advanceRow_formula,kickC_formula,c3Add,c3ScaleReal,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]
    fun_prop
  · have z := adjSmooth (x:=fun s => (y s).chi i) (y:=fun s => lap (W (y s)) i) (bc i) (w i) k
    simp only [advance_formula,advanceRow_formula,kickP_formula,c3Add,c3ScaleReal,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]
    fun_prop

theorem packetSmooth (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (n : ℕ) :
    regular (fun s => packet a e A c s n) := by
  have init (m : ℕ) : regular (fun s => join c (source a e A m) (history s m)) := by
    obtain ⟨u,v⟩ := orbitSmooth m
    constructor <;> intro i k <;> by_cases h : depth i ≤ c <;>
      simp only [join, h, ↓reduceIte, differentiableAt_const] <;> first | exact u i k | exact v i k
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n u v =>
    exact nextSmooth (x:=fun s => packet a e A c s n)
      (y:=fun s => packet a e A c s (n+1)) u v

theorem feedSmooth {q : ℝ → History} (h : ∀ n, regular (fun s => q s n))
    (n : ℕ) (k : Fin 3) (i j : CubicSite) :
    DifferentiableAt ℝ (fun s => feed (q s) n k i j) 0 := by
  have w := areaSmooth (x:=fun s => q s (n+1)) (h (n+1)) j
  have p := adjSmooth (x:=fun s => (q s (n+1)).psi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).2 i) w k
  have c := adjSmooth (x:=fun s => (q s (n+1)).chi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).1 i) w k
  have u (m : ℕ) := (h m).1
  have v (m : ℕ) := (h m).2
  unfold feed dotR pullC pullP dc dp
  simp only [star_sub, RCLike.star_def, Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re,
    Complex.conj_re, Complex.sub_im, Complex.div_ofNat_im, Complex.conj_im, sub_neg_eq_add]
  fun_prop

theorem windowSmooth (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :
    DifferentiableAt ℝ (fun s => window (packet a e A c s) D N k axis) 0 := by
  have hf := feedSmooth (q:=packet a e A c) (packetSmooth a e A c)
  unfold window reading current
  fun_prop

theorem contrastSmooth (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :
    DifferentiableAt ℝ (fun s => contrast a e A c s D N k axis) 0 :=
  (windowSmooth a e A c D N k axis).sub (windowSmooth a e ∅ c D N k axis)

end LightDeflection.Dynamic

end

/-! ## Coherence -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2
/-- Background matter in the axial component at time two. -/
def matter2 (i : CubicSite) (s : ℝ) := (history s 2).psi i 2
/-- Background regulator in the axial component at time two. -/
def reg2 (i : CubicSite) (s : ℝ) := (history s 2).chi i 2

/-- Real inner product of the two axial matter samples. -/
def overlap (i j : CubicSite) (s : ℝ) := dotR (matter2 i s) (matter2 j s)
/-- Joint axial density of the background at time two. -/
def load2 (i : CubicSite) (s : ℝ) :=
  Complex.normSq (matter2 i s) + Complex.normSq (reg2 i s)

/-- Scalar work coefficient for two paths meeting at a common destination. -/
def pairWork (p r u v : ℂ) :=
  2 + (3*dotR p u + dotR p v)/361 +
    (Complex.normSq p + Complex.normSq r)*(Complex.normSq u + dotR u v)/361^2
/-- Two-path coefficient evaluated on the time-two background. -/
def response2 (i m h : CubicSite) (s : ℝ) :=
  pairWork (matter2 i s) (reg2 i s) (matter2 m s) (matter2 h s)

theorem normMatter (i : CubicSite) :
    (fun s => Complex.normSq (matter2 i s)) =ᶠ[𝓝 0] fun s => pop s i := by
  filter_upwards [environment] with s hs
  rw [Complex.normSq_eq_norm_sq]
  exact (hs.2 2 i).2

theorem normReg (i : CubicSite) :
    (fun s => Complex.normSq (reg2 i s)) =ᶠ[𝓝 0] fun s => rad s i ^ 2 := by
  filter_upwards [environment] with s hs
  rw [Complex.normSq_eq_norm_sq,reg2,(hs.2 2 i).1]

theorem baseline (i : CubicSite) :
    Complex.normSq (matter2 i 0) = bath ∧ Complex.normSq (reg2 i 0) = χref^2 := by
  constructor
  · exact (normMatter i).self_of_nhds.trans (by simp [pop,population,radius,K])
  · exact (normReg i).self_of_nhds.trans (by simp [rad,radius])

theorem sameMatter (i j : CubicSite) : matter2 i 0 = matter2 j 0 := by
  simp [matter2,history,bodyHistory,V37WeakSourceBalance.rotatingLayers,population,radius]

theorem overlapZero (i j : CubicSite) : overlap i j 0 = bath := by
  rw [overlap,sameMatter j i,← (baseline i).1]
  simp [dotR,Complex.mul_re,Complex.normSq_apply]

/-- First variation coefficient of the matter population at a site. -/
def P1 (i : CubicSite) := 2*χref*Stage2.slope*c19SliceKernel i
/-- First variation coefficient of the squared regulator radius. -/
def R1 (i : CubicSite) := -2*χref*c19SliceKernel i

theorem regRate (i : CubicSite) : HasDerivAt (fun s => Complex.normSq (reg2 i s)) (R1 i) 0 := by
  apply HasDerivAt.congr_of_eventuallyEq _ (normReg i)
  have dr := (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
  convert dr.pow 2 using 1
  · funext s; rfl
  · simp [R1]

theorem matterRate (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (fun s => Complex.normSq (matter2 i s)) (P1 i) 0 := by
  apply HasDerivAt.congr_of_eventuallyEq _ (normMatter i)
  have dr := (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
  have dw := ((((dr.pow 2).sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  have eq : (fun s => pop s i) = fun s => K-w (rad s i ^ 2) := by
    funext s
    rw [pop,population,show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
    simp [hi,rad]
  rw [eq]
  convert dw.const_sub K using 1
  · funext s; rfl
  · simp only [P1,Stage2.slope,Pi.pow_apply,zero_mul,sub_zero]
    ring

/-- At zero strength the two complex phases agree. The squared norm of
their difference has vanishing derivative, even when their phase rates differ. -/
theorem overlapRate (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    HasDerivAt (overlap i j) ((P1 i+P1 j)/2) 0 := by
  let f := fun s => Complex.normSq (matter2 i s - matter2 j s)
  have dif : DifferentiableAt ℝ f 0 := by
    have h (l) : DifferentiableAt ℝ (matter2 l) 0 := (orbitSmooth 2).2 l 2
    simp only [f,Complex.normSq_apply]
    fun_prop
  have low : IsLocalMin f 0 := by
    filter_upwards with s
    simp only [f,sameMatter i j,sub_self,map_zero]
    exact Complex.normSq_nonneg _
  have z : HasDerivAt f 0 0 := by
    have hd := dif.hasDerivAt
    rw [low.hasDerivAt_eq_zero hd] at hd
    exact hd
  have h := (((matterRate i hi).add (matterRate j hj)).sub z).div_const 2
  rw [sub_zero] at h
  apply HasDerivAt.congr_of_eventuallyEq h
  filter_upwards with s
  simp [overlap,dotR,f,Complex.normSq_apply,Complex.mul_re]
  ring

/-- Value of the two-path work coefficient in the uniform background. -/
def ambientWork := 2 + 4*bath/361 + (bath+χref^2)*(2*bath)/361^2

theorem workBase (i m h : CubicSite) : response2 i m h 0 = ambientWork := by
  change 2+(3*overlap i m 0+overlap i h 0)/361 +
    (Complex.normSq (matter2 i 0)+Complex.normSq (reg2 i 0))*
    (Complex.normSq (matter2 m 0)+overlap m h 0)/361^2 = _
  rw [overlapZero,overlapZero,overlapZero,(baseline i).1,(baseline i).2,(baseline m).1,ambientWork]
  ring

/-- Linear variation of the work coefficient in the point-source strength. -/
def workRate (i m h : CubicSite) :=
  (3*((P1 i+P1 m)/2)+(P1 i+P1 h)/2)/361 +
    ((P1 i+R1 i)*(2*bath)+(bath+χref^2)*(P1 m+(P1 m+P1 h)/2))/361^2

theorem workDerivative (i m h : CubicSite) (hi : i ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) :
    HasDerivAt (response2 i m h) (workRate i m h) 0 := by
  have a := (((overlapRate i m hi hm).const_mul 3).add (overlapRate i h hi hh)).div_const 361
  have b := (((matterRate i hi).add (regRate i)).mul
    ((matterRate m hm).add (overlapRate m h hm hh))).div_const (361^2)
  have d := (a.const_add 2).add b
  simp only [Pi.add_apply,overlapZero,(baseline i).1,(baseline i).2,(baseline m).1,← two_mul] at d
  exact d

end LightDeflection.Dynamic

end

/-! ## Link Algebra -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Regulator transmission coefficient including the complex phase of the matter pair. -/
def yc (p u : ℂ) := 1+star p*u/361
/-- Matter transmission coefficient coupling regulator and incident matter. -/
def yp (r u : ℂ) := -(star r*u)/361

theorem complexWork (p r u v : ℂ) :
    dotR (yc p u) (yc p u+yc p v) + dotR (yp r u) (yp r u+yp r v) =
    pairWork p r u v := by
  simp [pairWork,dotR,yc,yp,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,div_eq_mul_inv]
  ring

theorem scaleDot (A x y : ℂ) :
    dotR (A*x) (gain*(A*y)) = (2/361)*Complex.normSq A*dotR x y := by
  have eq : gain = ((2/361 : ℝ):ℂ) := by
    change 2*((((1/19:ℝ):ℂ))^2) = _
    push_cast
    ring
  rw [eq]
  simp [dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- Nonnegative scale contributed by the squared weight and incoming amplitude. -/
def factor (w : ℝ) (A : ℂ) := w^2 * Complex.normSq A / 361
theorem linkWork (w : ℝ) (A p r u v : ℂ) :
    w*(dotR (A*yc p u) (gain*((w:ℂ)*(A*yc p u)+(w:ℂ)*A*yc p v)) +
       dotR (A*yp r u) (gain*((w:ℂ)*(A*yp r u)+(w:ℂ)*A*yp r v)))/2 =
      factor w A * pairWork p r u v := by
  have h (x y : ℂ) : dotR (A*x) (gain*((w:ℂ)*(A*x)+(w:ℂ)*A*y)) =
      (2/361)*Complex.normSq A*(w*dotR x (x+y)) := by
    rw [show (w:ℂ)*(A*x)+(w:ℂ)*A*y = A*((w:ℂ)*(x+y)) by ring,scaleDot]
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring_nf
    simp
  rw [h,h,← complexWork,factor]
  ring

theorem forceAtRest {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (n : ℕ) (i : CubicSite) (old : axial (q n) i) (now : axial (q (n + 1)) i) :
    dc q n i 0 = gain * ∑ d : C19Neighbor, (c19Weight d:ℂ)*pullC (q (n+1)) i (nb i d) 0 ∧
    dp q n i 0 = gain * ∑ d : C19Neighbor, (c19Weight d:ℂ)*pullP (q (n+1)) i (nb i d) 0 := by
  have hc : pullC (q (n+1)) i i 0 = 0 := by simp [pullC,axialArea now,adj_formula,now.1]
  have hp : pullP (q (n+1)) i i 0 = 0 := by simp [pullP,axialArea now,adj_formula]
  obtain ⟨c,p⟩ := decompose (q (n+1)) i 0
  rw [dc,dp,forced h n]
  simp only [advance_formula,advanceRow_formula,c,p,onC,onP,bonds,hc,hp,now.1,now.2.2.1,old.1,
    old.2.2.1,
    gain,sub_zero,mul_zero,zero_add]
  constructor <;> ring

end LightDeflection.Dynamic

end

/-! ## Head -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The selected site belongs to the patch and all others trail by at least two layers. -/
def isolated (A : Patch) (j : CubicSite) :=
  j ∈ A ∧ ∀ l ∈ A, l ≠ j → depth l ≤ depth j-2

/-- Carrier component scaled by the first transfer coefficient. -/
def headAmp (a : Launch) (e : ℝ) (j : CubicSite) := gain*(beam a e 1).chi j 0

theorem litHead (a : Launch) (e : ℝ) (j : CubicSite) : headAmp a e j ≠ 0 := by
  apply mul_ne_zero gainNe
  intro z
  have eq := (launchData a e j).1
  rw [z,map_zero] at eq
  exact pow_ne_zero 2 a.lit eq.symm

/-- Free evolution and local initial data required to compute the head transfer. -/
structure Starting (q : History) (j : CubicSite) (s : ℝ) (u : ℂ) : Prop where
  free : Stage1.FreelyEvolves Wave.tick q
  prev : ∀ i, depth j < depth i → same (q 0) (Stage2.history s 0) i
  now : ∀ i, depth j < depth i → same (q 1) (Stage2.history s 1) i
  flat : W (q 1) = 0
  spot : ∀ i, depth j-1 ≤ depth i → (q 1).chi i 0 = if i = j then u else 0

theorem initial (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j) (s : ℝ) :
    Starting (packet a e A (depth j) s) j s ((beam a e 1).chi j 0) := by
  refine ⟨launched _ _ _ _ _,?_,?_,?_,?_⟩
  · intro i hi
    simp [same,packet,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · intro i hi
    simp [same,packet,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · funext i
    by_cases hi : depth i ≤ depth j
    · funext k; fin_cases k <;> simp [wedge,packet,cross,source,
      Stage1.InfiniteDynamics.evolve,join,prepared,hi]
    · simpa [W, Stage1.InfiniteDynamics.W,packet,cross,Stage1.InfiniteDynamics.evolve,join,
      hi] using axialArea (gravityAxial s 1 i)
  · intro i hi
    by_cases ij : i = j
    · subst i
      simp [packet,cross,Stage1.InfiniteDynamics.evolve,join,source,prepared,h.1]
    · have na : i ∉ A := fun h' => by have := h.2 i h' ij; omega
      by_cases l : depth i ≤ depth j
      · simp [packet,cross,Stage1.InfiniteDynamics.evolve,join,l,source,prepared,na,ij,vacuum]
      · simpa [packet,cross,Stage1.InfiniteDynamics.evolve,join,l,ij] using (gravityAxial s 1 i).1

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem toAxial {x y : Q} {i : CubicSite} (h : same x y i) (a : axial y i) :
    axial x i := by rwa [axial,h.1,h.2]

theorem firstMatter (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (l : CubicSite) (hl : depth j < depth l) :
    (q 2).psi l = (Stage2.history s 2).psi l := by
  have z : W (Stage2.history s 1) = 0 := funext fun i => axialArea (hb.axis 1 i)
  rw [forced t.free 0,forced hb.free 0]
  simp only [advance_formula,t.flat,z,(t.prev l hl).1,(t.now l hl).1,(t.now l hl).2]

theorem firstField (t : Starting q j s u) (l : CubicSite) (hl : depth j < depth l) :
    (q 2).chi l 0 = gain * ∑ v : C19Neighbor, (c19Weight v:ℂ)*
      (if nb l v = j then u else 0) := by
  have old := toAxial (t.prev l hl) (gravityAxial s 0 l)
  have now := toAxial (t.now l hl) (gravityAxial s 1 l)
  have eq := (forceAtRest t.free 0 l old now).1
  change (q 2).chi l 0 - (q 0).chi l 0 = _ at eq
  rw [old.1,sub_zero] at eq
  rw [eq]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  have b : depth j - 1 ≤ depth (nb l d) := by rw [stepDepth]; have := (bounds d).1; omega
  have flat : W (q 1) (nb l d) = 0 := congrFun t.flat _
  rw [pullC, flat]
  simp [adj_formula,t.spot _ b]

theorem atNeighbor (t : Starting q j s u) (d : C19Neighbor) (hd : 0 < rise d) :
    (q 2).chi (nb j d) 0 = (c19Weight d:ℂ)*(gain*u) := by
  have hi : depth j < depth (nb j d) := by rw [stepDepth,← rise]; omega
  rw [firstField t _ hi,Finset.sum_eq_single (c19Reverse d)]
  · rw [reverseSite,weightBack,ite_eq_left (show j = j from rfl)]
    ring
  · intro v _ hv
    have e : nb (nb j d) v ≠ j := fun he =>
      hv (uniqueOffset _ _ _ (he.trans (reverseSite j d).symm))
    simp [e]
  · simp

theorem endpointQuiet (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {d : C19Neighbor} (hd : rise d = 1) :
    same (q 2) (Stage2.history s 2) (endSite j d) := by
  have hl : depth j < depth (endSite j d) := by rw [endDepth j hd]; omega
  rw [forced t.free 0,forced hb.free 0]
  apply locality _ (t.prev _ hl) (t.now _ hl)
  intro v
  apply t.now
  rw [stepDepth,endDepth j hd]
  have := (bounds v).1
  omega

end LightDeflection.Dynamic

end

/-! ## Work Order -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Distinct source contributions from the receiving site and the
intermediate site on the alternative path. -/
def receiver := 4*χref*(361*Stage2.slope + bath*(Stage2.slope-1))/361^2
/-- Coefficient multiplying the alternate path in the first variation. -/
def alternate := χref*Stage2.slope*(361+bath+χref^2)/361^2

theorem coefficientSigns : 0 < receiver ∧ 0 < alternate ∧ 0 < ambientWork := by
  norm_num [receiver,alternate,ambientWork,Stage2.slope,bath,w]

theorem rateDifference (i l m u v : CubicSite) :
    workRate i m u - workRate l m v =
      receiver * (c19SliceKernel i - c19SliceKernel l) +
      alternate * (c19SliceKernel u - c19SliceKernel v) := by
  unfold workRate P1 R1 receiver alternate
  ring

/-- Two-path response for an outgoing direction from the leading site. -/
def via (j : CubicSite) (d : C19Neighbor) :=
  response2 (endSite j d) (lead j) (nb j d)
/-- First variation of the direction-specific response. -/
def viaRate (j : CubicSite) (d : C19Neighbor) :=
  workRate (endSite j d) (lead j) (nb j d)

theorem leadSide (j : CubicSite) : lateral (lead j) = lateral j := by
  rw [lead,lateralStep,show skew 17 = 0 by rfl,add_zero]

theorem closerWins {j : CubicSite} (hj : 0 < lateral j)
    {d : C19Neighbor} (hd : skew d = 1) : viaRate j d < viaRate j (flipDir d) := by
  have one := pairOrder j _ rfl hj hd
  have two := pairOrder (lead j) _ (leadSide j) hj hd
  rw [← sub_pos,viaRate,viaRate,rateDifference]
  exact add_pos (mul_pos coefficientSigns.1 (sub_pos.mpr two))
    (mul_pos coefficientSigns.2.1 (sub_pos.mpr one))

theorem viaDerivative {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) :
    HasDerivAt (via j d) (viaRate j d) 0 := by
  have k : -1 ≤ skew d := by
    have h : ∀ t, rise t = 1 → -1 ≤ skew t := by decide
    exact h d hd
  have n (i : CubicSite) (h : 0 < lateral i) : i ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0:ℤ)) h
  apply workDerivative
  · apply n; rw [endSite,lateralStep,leadSide]; omega
  · apply n; rw [leadSide]; omega
  · apply n; rw [lateralStep]; omega

theorem viaBase (j : CubicSite) (d : C19Neighbor) : via j d 0 = ambientWork :=
  workBase _ _ _

theorem compareRight {f g : ℝ → ℝ} {x y z : ℝ} (u : HasDerivAt f x 0) (v : HasDerivAt g y 0)
    (hf : f 0 = z) (hg : g 0 = z) (hz : 0 < z) (hxy : x < y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < f s ∧ f s < g s := by
  have h := (v.sub u).tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr hxy))
  have b : 0 < f 0 := hz.trans_eq hf.symm
  filter_upwards [h,self_mem_nhdsWithin,
    (u.continuousAt.eventually (lt_mem_nhds b)).filter_mono nhdsWithin_le_nhds] with s hs hp hb
  change 0 < s at hp
  simp only [Pi.sub_apply,zero_add,hf,hg,sub_self,sub_zero,smul_eq_mul] at hs
  exact ⟨hb,sub_pos.mp (pos_of_mul_pos_right hs (inv_nonneg.mpr hp.le))⟩

theorem viaOrder {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) (ho : skew d = 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < via j d s ∧ via j d s < via j (flipDir d) s := by
  have u := viaDerivative hj hd
  have v := viaDerivative hj ((flipFacts d).1.trans hd)
  exact compareRight u v (viaBase _ _) (viaBase _ _) coefficientSigns.2.2
    (closerWins (j:=j) (by omega) ho)

end LightDeflection.Dynamic

end
