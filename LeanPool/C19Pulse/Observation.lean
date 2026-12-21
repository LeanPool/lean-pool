/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import LeanPool.C19Pulse.Launch

/-! # Clocks, spatial isolation and exact arrival records -/

@[expose] public section

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

open C19Pulse.EnergyTransfer
/-- The clock, line, and energy read at one site over the next update. -/
def value (P : Block) (i : ℤ) :=
  sample axial i (fields P.1) (fields P.2) (fields (step P).2)
/-- The transverse chi phase tag at the current layer and specified site. -/
def lineTag (P : Block) (i : ℤ) := helix ((fields P.2).chi i)
/-- The local psi beat at the current layer and specified site. -/
def beatTag (P : Block) (i : ℤ) := beat ((fields P.2).psi i)

theorem valueEq (P : Block) (i : ℤ) (n : ℕ) :
    record axial i (history P) n = value (run P n) i := by
  rw [record,history,history,succ]; rfl

theorem marks (P : Block) (i : ℤ) :
    lineTag P i = P.2.z i ∧ beatTag P i = P.2.b i * star (P.2.a i) :=
  ⟨(readout _ _).1,(readout _ _).2⟩

theorem constants {p : ℝ} (_hp : p ∈ domain) : 0 < A p ∧ 0 < B p ∧ 0 < clk p := by
  have b : 0 < B p := by unfold B; nlinarith [sq_nonneg p]
  exact ⟨by unfold A; linarith,b,Real.arctan_pos.mpr (by positivity)⟩

/-- The local phase, clock, and energy measurements associated with a tagged pulse. -/
structure Measured (P : Block) (i : ℤ) (T : ℂ) (p v : ℝ) : Prop where
  tag : lineTag P i = Z T
  beat : beatTag P i = (p : ℂ)^2
  second : lineTag (step P) i = tailZ T v
  clock : (value P i).clock = clk p
  light : (value P i).line = phase v
  power : 0 < (value P i).energy
  rise : density ((fields P.2).chi i) < density ((fields (step P).2).chi i)

private theorem flow (w : ℝ) (a z : ℂ) :
    chiBondCurrent w (vec 0 z) (vec 0 0)
      (half (vec 0 0) (vec 0 (a*z))) (half (vec 0 0) (vec 0 z)) =
      w * Complex.normSq z * (a.re+1) := by
  simp [chiBondCurrent,realPair,c3Add,difference,half,vec,Fin.sum_univ_succ,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

private theorem changeHalf (x y : ℂ) :
    half (vec 0 x) (vec 0 y) = half (vec 0 0) (vec 0 (y-x)) := by
  funext j
  fin_cases j <;> simp [half,vec]
  ring

theorem readPulse {P : Block} {i : ℤ} {T : ℂ} {p v : ℝ}
    (u : Complex.normSq T = 1) (hp : p ∈ domain) (b : amp ≤ v)
    (h : Head P i T p) (k : (step P).2.z i = tailZ T v)
    (e : quiet P (i + 1)) (l : (step P).2.z (i + 1) = Z T)
    (o : P.1.z i = 0 ∨ P.1.z i = beforeZ p T) : Measured P i T p v := by
  have pv : 7/10 < v := (bounds hp).2.2.2.1.trans_le b
  have nz := Zsize u
  have a : beatTag P i = (p : ℂ)^2 := by
    rw [(marks P i).2,h.a,h.b,Complex.star_def,Complex.conj_ofReal]
    ring
  have z : lineTag P i = Z T := (marks P i).1.trans h.z
  have w : lineTag (step P) i = tailZ T v := (marks _ _).1.trans k
  refine ⟨z,a,w,?_,?_,?_,?_⟩
  · have beta : beatTag (step P) i = (A p : ℂ)*((B p : ℂ)+Complex.I)*beatTag P i := by
      rw [(marks _ _).2,(h.clock u).1,(h.clock u).2,a,ac,bc]
      simp only [star_mul,star_neg,Complex.star_def,Complex.conj_ofReal]
      ring
    have bp : 0 < Complex.normSq (beatTag P i) := by
      rw [a,map_pow,Complex.normSq_ofReal]
      have := (bounds hp).1
      positivity
    have cp : star (beatTag P i) * beatTag (step P) i =
        ((Complex.normSq (beatTag P i)*A p : ℝ) : ℂ) * ((B p : ℂ)+Complex.I) := by
      rw [beta,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,Complex.star_def]
      ring
    change (star (beatTag P i) * beatTag (step P) i).arg = _
    rw [cp,Complex.arg_ofReal_mul _ (mul_pos bp (constants hp).1),
      phaseSlope _ (by simpa using (constants hp).2.1)]
    simp [clk]
  · have cp : star (tailZ T v) * Z T =
        (Complex.normSq (Z T) : ℂ)*((v : ℂ)+Complex.I*amp) := by
      rw [tailZ,star_mul,star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,
        Complex.conj_I,Complex.conj_ofReal,Complex.normSq_eq_conj_mul_self]
      ring
    change (star (lineTag (step P) i) * lineTag P i).arg = _
    rw [z,w,cp,Complex.arg_ofReal_mul _ (by rw [nz]; norm_num),
      phaseSlope _ (by simp; linarith)]
    simp [phase]
  · have c : ∃ m : ℂ, P.1.z i = m*Z T ∧ m.re ≤ 0 := by
      rcases o with f|f
      · exact ⟨0,by simp [f],by simp⟩
      refine ⟨((deltaW-drag p : ℝ) : ℂ) - ((amp : ℂ)-Complex.I*amp),?_,?_⟩
      · rw [f,beforeZ,tailZ]
        ring
      simp only [Complex.ofReal_sub, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
        tsub_le_iff_right, zero_add]
      unfold amp
      linarith [(bounds hp).2.1,show 0 < deltaW by norm_num [deltaW]]
    obtain ⟨m,hm,neg⟩ := c
    have dir (d : C19Neighbor) (hd : c19Coord 0 d = 1) :
        0 < localPower axial (fields P.1) (fields P.2) (fields (step P).2) i d := by
      have rd (q : Amplitudes) (j : ℤ) : read (fields q) j = vec 0 (q.z j) := by
        funext g
        fin_cases g <;> simp [read,fields,optical,vec]
      simp only [localPower,rd,axial,hd,hm,h.z,h.before,k,e.2.1,l]
      rw [changeHalf (m*Z T),tailZ,← sub_mul,flow,nz]
      have cw : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
      apply mul_pos (by positivity)
      simp
      linarith
    simp only [value,sample]
    apply Finset.sum_pos'
    · intro d _
      split
      · exact (dir _ ‹_›).le
      exact le_rfl
    refine ⟨0,Finset.mem_univ _,?_⟩
    rw [ite_eq_left (show c19Coord 0 0 = 1 by decide)]
    exact dir 0 (by decide)
  · have inc : 1 < Complex.normSq ((v : ℂ) - Complex.I*amp) := by
      have x : Complex.normSq ((v : ℂ) - Complex.I*amp) = v^2+amp^2 := by
        simp [Complex.normSq_apply,pow_two]
      rw [x]
      have t : 72/100 < amp := by norm_num [amp,deltaW]
      nlinarith
    simp only [fields,Rising.densityVec,h.r,h.z,k,tailZ,map_mul,nz,map_zero]
    linarith [Complex.normSq_nonneg ((step P).2.r i)]

theorem sent {p : ℝ} {T : ℂ} (u : Complex.normSq T = 1) (hp : p ∈ domain)
    {N : ℕ} (n : 2 ≤ N) (s : ℤ) :
    Measured (launch s N T p) s T p amp := by
  obtain ⟨h,o,k,e,g,_⟩ := emit u (bounds hp).1 n s
  exact readPulse u hp le_rfl h k (e _ (by omega)) g.1.2.1 (Or.inr o)

theorem arrived {p : ℝ} {T : ℂ} (u : Complex.normSq T = 1) (hp : p ∈ domain)
    {N : ℕ} (n : 2 ≤ N) (s : ℤ) :
    Measured (run (launch s N T p) N) (s+N) T p (boost p N) := by
  obtain ⟨h,o,k,e⟩ := receive u (bounds hp).1 n s
  let P := run (launch s N T p) N
  let i := s+(N : ℤ)
  have b : amp ≤ boost p N := by
    have a : (2 : ℝ) ≤ N := by exact_mod_cast n
    unfold boost
    linarith [(bounds hp).2.1,(bounds hp).2.2.1,mul_le_mul_of_nonneg_right a
      (by norm_num [deltaW] : 0 ≤ deltaW)]
  have c : psi P (i + 1) = 0 := by
    cases N with
    | zero => omega
    | succ m =>
      have d := (travel u (bounds hp).1 n s m le_rfl).2 (s+↑(m + 1)+1) (by omega)
      rw [deviceAt,ite_eq_right (by omega : s+↑(m + 1)+1 ≠ s+↑(m + 1)),emptyDial] at d
      exact d
  have l := blankStep (j:=i + 1) (P:=P) (e _ (by unfold i; omega))
    (by rw [add_sub_cancel_right]; exact h.r) (e _ (by unfold i; omega)) (Or.inr c)
  rw [add_sub_cancel_right] at l
  exact readPulse u hp b h k (e _ (by omega)) (l.2.trans h.z) (Or.inl o)

theorem observed {P : Block} {i : ℤ} {T : ℂ} {p v : ℝ}
    (hp : p ∈ domain) (b : amp ≤ v) (m : Measured P i T p v) :
    valid (value P i) ∧ frequency (value P i) = phase v / clk p := by
  have a : 0 < amp := by norm_num [amp,deltaW]
  have h := a.trans_le b
  rw [valid,frequency,m.light,m.clock]
  exact ⟨⟨(constants hp).2.2,Real.arctan_pos.mpr (div_pos a h),m.power⟩,rfl⟩

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/-- The phase step of each of the two counter-rotating clock components. -/
def phi := Real.pi/8
/-- The common amplitude of the counter-rotating components in the spatially uniform clock. -/
def rad := Real.sqrt (8*(1-Real.cos phi))
/-- The complex unit phase corresponding to the real angle `t`. -/
def turn (t : ℝ) := Complex.exp (t*Complex.I)
/-- The phase tag at step `n` in the reference clock. -/
def mark (n : ℕ) := turn (2*(n*phi))
/-- A spatially uniform clock layer with counter-rotating psi components and zero chi. -/
def pend (v : ℝ) : Amplitudes :=
  ⟨fun _ ↦ rad*turn (-v),fun _ ↦ rad*turn v,fun _ ↦ 0,fun _ ↦ 0⟩
/-- Consecutive uniform clock layers whose current phase parameter is `v`. -/
def dialAt (v : ℝ) : Block := (pend (v-phi),pend v)

theorem radRule : 0 < rad ∧ rad^2 = 8*(1-Real.cos phi) := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) (y:=phi) le_rfl
    (by unfold phi; linarith [Real.pi_pos]) (by unfold phi; positivity)
  rw [Real.cos_zero] at h
  have a : 0 < 8*(1-Real.cos phi) := by linarith
  exact ⟨Real.sqrt_pos.mpr a,Real.sq_sqrt a.le⟩

theorem tAdd (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn,add_mul,Complex.exp_add]
theorem tStar (x : ℝ) : star (turn x) = turn (-x) := by
  simp [turn,← Complex.exp_conj]
theorem unit (x : ℝ) : Complex.normSq (turn x) = 1 := by
  simp [turn,Complex.normSq_eq_norm_sq,Complex.norm_exp]
theorem marked (n : ℕ) : Complex.normSq (mark n) = 1 := unit _

theorem harmonics (x : ℝ) :
    turn (x-phi) + turn (x+phi) = 2 * (Real.cos phi : ℂ) * turn x := by
  rw [sub_eq_add_neg,tAdd,tAdd]
  have h : turn (-phi)+turn phi = 2*(Real.cos phi : ℂ) := by
    unfold turn
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    simp
    ring
  rw [← mul_add,h,mul_comm]

theorem clockStep (v : ℝ) : step (dialAt v) = dialAt (v+phi) := by
  have s (i : ℤ) : localS (fields (pend v)) i = 3*rad^2 := by
    simp [localS,fields,Rising.densityVec,pend,map_mul,unit,Complex.normSq_ofReal]
    ring
  have kin (x : ℝ) :
      2*(rad*turn x)-rad*turn (x-phi)+1/12*
        (-((3*rad^2 : ℝ) : ℂ)*(rad*turn x)) = rad*turn (x+phi) := by
    rw [radRule.2]
    push_cast
    have u := harmonics x
    push_cast at u
    linear_combination -(rad : ℂ) * u
  have extA {a b : Amplitudes} (a₁ : a.a=b.a) (b₁ : a.b=b.b)
      (r : a.r=b.r) (z : a.z=b.z) : a=b := by cases a; cases b; simp_all only
  apply Prod.ext
  · simp only [step,dialAt,add_sub_cancel_right]
  apply extA <;> funext i <;> simp only [step,dialAt,next,advance,s,stepSq] <;>
    simp [det,bond,pend]
  · have a := kin (-v)
    rw [show -v-phi = -phi-v by ring,show -v+phi = phi-v by ring] at a
    push_cast at a
    linear_combination a
  · have a := kin v
    push_cast at a
    linear_combination a

theorem clockRun (n : ℕ) : run (dialAt 0) n = dialAt (n*phi) := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [succ,ih,clockStep]; push_cast; ring_nf

theorem clockTag (n : ℕ) (i : ℤ) :
    beatTag (run (dialAt 0) n) i = ((rad^2 : ℝ) : ℂ) * mark n := by
  rw [clockRun,(marks _ _).2]
  simp only [dialAt,pend,star_mul,tStar,neg_neg,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_pow,mark,two_mul,tAdd]
  ring

theorem phaseGap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n k : ℕ) (hk : k ≤ 4) :
    delta (a*mark n) (b*mark (n+k)) = k*(Real.pi/4) := by
  have e : star ((a : ℂ)*mark n) * (b*mark (n+k)) =
      ((a*b : ℝ) : ℂ) * turn (k*(Real.pi/4)) := by
    rw [mark,mark,star_mul,tStar,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
    rw [show (k : ℝ)*(Real.pi/4) = -(2*(n*phi))+2*((↑(n+k) : ℝ)*phi) by
      unfold phi; push_cast; ring,tAdd]
    ring
  rw [delta,e,Complex.arg_ofReal_mul _ (mul_pos ha hb),turn,Complex.exp_mul_I]
  apply Complex.arg_cos_add_sin_mul_I
  have h : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  constructor
  · linarith [Real.pi_pos,show 0 ≤ (k : ℝ)*(Real.pi/4) by positivity]
  · nlinarith [Real.pi_pos]

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

theorem beatSame {P Q : Block} {i : ℤ} (h : matchAt P Q i) :
    beatTag P i = beatTag Q i := by
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h
  rw [(marks _ _).2,(marks _ _).2,h.2.1,h.2.2.1]

theorem lineSame {P Q : Block} {i : ℤ} (h : matchAt P Q i) :
    lineTag P i = lineTag Q i := by
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h
  rw [(marks _ _).1,(marks _ _).1,h.2.2.2.2]

theorem transfer {P Q : Block} {i : ℤ} {T : ℂ} {p v : ℝ}
    (h : matchAt P Q i) (k : matchAt (step P) (step Q) i)
    (l : matchAt P Q (i + 1)) (w : matchAt (step P) (step Q) (i + 1))
    (m : Measured Q i T p v) : Measured P i T p v := by
  refine ⟨(lineSame h).trans m.tag,(beatSame h).trans m.beat,
    (lineSame k).trans m.second,?_,?_,?_,?_⟩
  · change delta (beatTag P i) (beatTag (step P) i) = _
    rw [beatSame h,beatSame k]
    exact m.clock
  · change delta (lineTag (step P) i) (lineTag P i) = _
    rw [lineSame k,lineSame h]
    exact m.light
  · have eq : (value P i).energy = (value Q i).energy := by
      simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h k l w
      simp only [value,sample]
      apply Finset.sum_congr rfl
      intro d _
      split
      · simp only [localPower,read,axial,fields,‹c19Coord 0 d = 1›,
          h.1.2.2.1,h.1.2.2.2,h.2.2.2.1,h.2.2.2.2,k.2.2.2.1,k.2.2.2.2,
          l.1.2.2.1,l.1.2.2.2,l.2.2.2.1,l.2.2.2.2,w.2.2.2.1,w.2.2.2.2]
      · rfl
    rw [eq]
    exact m.power
  · simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h k
    simp only [fields,h.2.2.2.1,h.2.2.2.2,k.2.2.2.1,k.2.2.2.2]
    exact m.rise

/-- The source blocks agree with the backward preparation on the spatial interval needed for a
reading. -/
def lands (f : ℤ → Block) (P : Block) (a n : ℕ) (i : ℤ) :=
  ∀ j : ℤ, i-↑(a+n)-1 ≤ j → j ≤ i+↑(a+n)+2 → f j = seed P a

theorem measuredPatch {f : ℤ → Block} {P : Block} {a n : ℕ} {i : ℤ}
    {T : ℂ} {p v : ℝ} (h : lands f P a n i) (m : Measured (run P n) i T p v) :
    Measured (run (stitch f) (a+n)) i T p v := by
  apply transfer _ _ _ _ m
  · exact atPatch fun j l u ↦ h j (by omega) (by omega)
  · rw [←succ,←succ,Nat.add_assoc]
    exact atPatch fun j l u ↦ h j (by omega) (by omega)
  · exact atPatch fun j l u ↦ h j (by omega) (by omega)
  · rw [←succ,←succ,Nat.add_assoc]
    exact atPatch fun j l u ↦ h j (by omega) (by omega)

/-- The site-dependent preparation for both trips, the reference emitter, and the uniform clock. -/
def patches (p : ℝ) (j : ℤ) : Block :=
  if j < 16 then seed (launch 0 4 (mark 0) p) 0
  else if j < 48 then seed (launch 32 2 (mark 2) p) 2
  else if j < 80 then seed (launch 64 2 (mark 4) p) 4
  else seed (dialAt 0) 0
/-- The global initial block assembled site by site from the prepared patches. -/
def world (p : ℝ) := stitch (patches p)
/-- The station record at the common observation time, step four. -/
def nowAt (P : Block) (i : ℤ) := record axial i (history P) 4
/-- The line phase tag at the common observation time. -/
def signal (P : Block) (i : ℤ) := lineTag (run P 4) i
/-- The phase interval between the line tags at sites `i` and `j`. -/
def age (P : Block) (i j : ℤ) := delta (signal P i) (signal P j)
/-- The total clock phase accumulated at site 96 from step `a` up to step `b`. -/
def watch (P : Block) (a b : ℕ) := (collect (record axial 96 (history P)) a b).clock

theorem synced (p : ℝ) (n : ℕ) (hn : n ≤ 4) :
    beatTag (run (world p) n) 96 = ((rad^2 : ℝ) : ℂ)*mark n := by
  have h : matchAt (run (world p) n) (run (dialAt 0) n) 96 := by
    unfold world
    have e := atPatch (a:=0) (n:=n) (i:=96) (f:=patches p) (P:=dialAt 0) (by
      intro j l u
      simp [patches,show ¬j < 16 by omega,show ¬j < 48 by omega,show ¬j < 80 by omega])
    simpa only [Nat.zero_add] using e
  exact (beatSame h).trans (clockTag n 96)

theorem materialAge (p : ℝ) (a b : ℕ) (_h : a ≤ b) (u : b ≤ 4) :
    watch (world p) a b = ((b-a : ℕ) : ℝ)*(Real.pi/4) := by
  have c (i : ℕ) (hi : i ∈ Finset.Ico a b) :
      (record axial 96 (history (world p)) i).clock = Real.pi/4 := by
    have t := (Finset.mem_Ico.mp hi).2
    change delta (beatTag (run (world p) i) 96) (beatTag (run (world p) (i + 1)) 96) = _
    have pos := pow_pos radRule.1 2
    rw [synced p i (by omega),synced p (i + 1) (by omega),phaseGap pos pos i 1 (by decide)]
    norm_num
  simp only [watch,collect]
  rw [Finset.sum_congr rfl c,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/- E and the forward magnetic difference in transverse complex coordinates.
The quarter-turn of the magnetic basis and the common 1/dt are absorbed
into the units. The effective source is entirely native. -/
/-- The electric component, given by the transverse chi difference between the two time layers. -/
def E (P : Block) (i : ℤ) := P.2.z i - P.1.z i
/-- The magnetic component, given by the forward spatial difference in the current chi layer. -/
def M (P : Block) (i : ℤ) := P.2.z i - P.2.z (i + 1)
/-- The local source in the electric update, including the chi load and cross-area response. -/
def source (P : Block) (i : ℤ) :=
  (dt : ℂ)^2 * (-(loadTerm (fields P.2) i : ℂ)*P.2.z i +
      strength*bond (det P.2) i*star (P.2.a i))
/-- The coupled discrete curl equations for one electric and magnetic update at a site. -/
def Maxwell (P : Block) (i : ℤ) :=
  E (step P) i = E P i + M P (i - 1) - M P i + source P i ∧
  M (step P) i = M P i + E (step P) i - E (step P) (i + 1)

theorem curl (P : Block) (i : ℤ) : Maxwell P i := by
  simp only [Maxwell,E,M,source,step,next,advance,stepSq,bond,sub_add_cancel]
  constructor <;> ring

theorem headCurrent {P : Block} {i : ℤ} {T : ℂ} {p : ℝ}
    (u : Complex.normSq T = 1) (h : Head P i T p) :
    source P i = ((deltaW-drag p : ℝ) : ℂ)*Z T := by
  rw [source,stepSq,h.area,h.z,h.a,(h.coefficients u).2,Complex.star_def,
    Complex.conj_ofReal,strength,chi0,drag]
  push_cast
  ring

/-- Load at the advancing transverse front. The first sample is unchanged.
The following sample records the exact cumulative well and material terms. -/
def Front (P : Block) (i : ℤ) (T : ℂ) (p : ℝ) :=
  E P i = Z T ∧ M P i = Z T ∧ lineTag P i = Z T ∧
  source P i = ((deltaW-drag p : ℝ) : ℂ)*Z T ∧
  density ((fields P.2).chi i) = 1444/5

theorem along {T : ℂ} {p : ℝ} {k N : ℕ} (s : ℤ)
    (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (hk : 0 < k) (l : k ≤ N) :
    let P := run (launch s N T p) k
    Front P (s+k) T (if k=N then p else 0) ∧
    ∀ j, s+k < j → lineTag P j = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨h,c⟩ := travel u hp n s m l
    rw [show s+(m : ℤ)+1 = s+↑(m + 1) by omega] at h c
    have e := c _ le_rfl
    have z : psi (run (launch s N T p) (m + 1)) (s+↑(m + 1)) =
        face 1 (if m + 1=N then p else 0) := by
      rw [e,deviceAt]
      by_cases d : m + 1=N
      · subst N
        simp only [ite_true,rewind]
      rw [ite_eq_right (by omega : s+↑(m + 1) ≠ s+(N : ℤ)),emptyDial,ite_eq_right d]
      simp [face]; rfl
    obtain ⟨q,_⟩ := contact u h z
    refine ⟨⟨?_,?_,?_,headCurrent u q,?_⟩,fun j hj ↦ ?_⟩
    · rw [E,q.z,h.2.1,sub_zero]
    · rw [M,q.z,q.before,sub_zero]
    · exact (marks _ _).1.trans q.z
    · simp only [fields,q.r,q.z,(siteLoad p u).2]
    · exact (marks _ _).1.trans (h.1.2.2 j hj).2.2.2

theorem frontSame {P Q : Block} {i : ℤ} {T : ℂ} {p : ℝ}
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → matchAt P Q j)
    (f : Front Q i T p) : Front P i T p := by
  have a := h i (by omega) (by omega)
  have b := h (i + 1) (by omega) le_rfl
  have c := h (i - 1) le_rfl (by omega)
  have t := lineSame a
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at a b c
  obtain ⟨⟨_,_,_,pz⟩,⟨qa,qb,qr,qz⟩⟩ := a
  obtain ⟨_,⟨ra,rb,rr,rz⟩⟩ := b
  obtain ⟨_,⟨la,lb,lr,lz⟩⟩ := c
  simp only [Front,E,M,t,source,bond,det,loadTerm,radialCoefficient,fields,
    pz,qa,qb,qr,qz,ra,rb,rr,rz,la,lb,lr,lz]
  exact f

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/-- A measured trip from site `s` at time `a` to site `s + N` at time `a + N`. -/
structure Trip (P : Block) (s : ℤ) (a N : ℕ) (p : ℝ) : Prop where
  start : Measured (run P a) s (mark a) p amp
  finish : Measured (run P (a+N)) (s+N) (mark a) p (boost p N)
  silent : ∀ k < N, lineTag (run P (a+k)) (s+N) = 0
  motion : ∀ k, 0 < k → k ≤ N →
    Front (run P (a+k)) (s+k) (mark a) (if k=N then p else 0)
  change : lineTag (step (run P (a+N))) (s+N) - lineTag (step (run P a)) s =
    (((N : ℝ)*deltaW-drag p : ℝ) : ℂ) * lineTag (run P a) s

theorem trip {p : ℝ} (hp : p ∈ domain) (s : ℤ) (a N : ℕ) (n : 2 ≤ N)
    (h : ∀ j : ℤ, s-↑(a+N)-1 ≤ j → j ≤ s+↑N+↑(a+N)+2 →
      patches p j = seed (launch s N (mark a) p) a) :
    Trip (world p) s a N p := by
  have u := marked a
  have pos := (bounds hp).1
  have beginM : Measured (run (world p) a) s (mark a) p amp :=
    measuredPatch (a:=a) (n:=0) (P:=launch s N (mark a) p)
      (fun j l v ↦ h j (by omega) (by omega)) (sent u hp n s)
  have endM : Measured (run (world p) (a+N)) (s+N) (mark a) p (boost p N) :=
    measuredPatch (a:=a) (n:=N) (fun j l v ↦ h j (by omega) (by omega))
      (arrived u hp n s)
  refine ⟨beginM,endM,?_,?_,?_⟩
  · intro k l
    have z := atPatch (a:=a) (n:=k) (P:=launch s N (mark a) p)
      (i:=s+N) (f:=patches p) (fun j r v ↦ h j (by omega) (by omega))
    rw [world,lineSame z]
    by_cases d : k=0
    · subst k
      rw [(marks _ _).1]
      exact (outside (T:=mark a) (N:=N) (p:=p) (by omega : s+(N : ℤ) ≠ s)).1.2.2.2
    exact (along s u pos n (Nat.pos_of_ne_zero d) l.le).2 _ (by omega)
  · intro k lo hi
    apply frontSame _ (along s u pos n lo hi).1
    intro i l v
    exact atPatch (a:=a) (n:=k) (fun j r t ↦ h j (by omega) (by omega))
  · rw [beginM.second,endM.second,beginM.tag,tailZ,tailZ,boost]
    push_cast
    ring

theorem farTrip {p : ℝ} (hp : p ∈ domain) : Trip (world p) 0 0 4 p := by
  apply trip hp _ _ _ (by decide)
  intro j _ u
  rw [patches,ite_eq_left (by omega : j < 16)]

theorem nearTrip {p : ℝ} (hp : p ∈ domain) : Trip (world p) 32 2 2 p := by
  apply trip hp _ _ _ (by decide)
  intro j l u
  rw [patches,ite_eq_right (by omega : ¬ j < 16),ite_eq_left (by omega : j < 48)]

theorem reference {p : ℝ} (hp : p ∈ domain) :
    Measured (run (world p) 4) 64 (mark 4) p amp := by
  apply measuredPatch (a:=4) (n:=0) (P:=launch 64 2 (mark 4) p) _
    (sent (marked 4) hp (by decide) 64)
  intro j l u
  rw [patches,ite_eq_right (by omega : ¬ j < 16),ite_eq_right (by omega : ¬ j < 48),
    ite_eq_left (by omega : j < 80)]

theorem decode {P : Block} {i j : ℤ} {n : ℕ} (_h : n ≤ 2)
    (s : signal P i = Z (mark n)) (t : signal P j = Z (mark (n + 2))) :
    age P i j = Real.pi/2 := by
  have a : 0 < Real.sqrt (722/5) := by positivity
  rw [age,s,t,Z,Z,phaseGap a a n 2 (by decide)]
  push_cast
  ring

theorem timing {p : ℝ} (hp : p ∈ domain) :
    age (world p) 4 34 = watch (world p) 0 2 ∧
    age (world p) 34 64 = watch (world p) 2 4 ∧
    age (world p) 4 34 = Real.pi/2 ∧ age (world p) 34 64 = Real.pi/2 := by
  have f : signal (world p) 4 = Z (mark 0) := (farTrip hp).finish.tag
  have n : signal (world p) 34 = Z (mark 2) := (nearTrip hp).finish.tag
  have r : signal (world p) 64 = Z (mark 4) := (reference hp).tag
  have a := decode (n:=0) (by decide) f n
  have b := decode (n:=2) (by decide) n r
  rw [a,b,materialAge p 0 2 (by decide) (by decide),materialAge p 2 4 (by decide) (by decide)]
  norm_num
  ring

end
end C19Pulse.Station.CircularSector.Pulse
