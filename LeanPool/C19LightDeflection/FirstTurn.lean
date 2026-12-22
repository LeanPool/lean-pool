/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.Energy

/-! # C19 light deflection · FirstTurn -/

@[expose] public section

/-! ## Fan -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}

theorem pullLaw (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1)
    (l : CubicSite) (hl : depth j < depth l) :
    let i := endSite j d
    pullC (q 2) i l 0 = (q 2).chi l 0 * yc (matter2 i s) (matter2 l s) ∧
    pullP (q 2) i l 0 = (q 2).chi l 0 * yp (reg2 i s) (matter2 l s) := by
  intro i
  have eq : same (q 2) (Stage2.history s 2) i := endpointQuiet t hb hd
  have left := firstMatter t hb l hl
  have zero := (hb.axis 2 l).2.2.1
  simp [pullC,pullP,adj_formula,wedge,eq.1,eq.2,left,zero,yc,yp,matter2,
    reg2,
    (hb.axis 2 l).2.2.2]
  ring_nf
  trivial

theorem others (t : Starting q j s u) (hd : rise d = 1) (v : C19Neighbor)
    (h : v ≠ c19Reverse d) (h' : v ≠ 14) :
    (q 2).chi (nb (endSite j d) v) 0 = 0 := by
  rw [firstField t _ (by rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega)]
  have z (x) := paths j hd v x h h'
  simp [z]

private theorem twoBonds (t : Starting q j s u) (hd : rise d = 1)
    (f : CubicSite → ℂ) :
    (∑ v : C19Neighbor, (c19Weight v:ℂ) *
      ((q 2).chi (nb (endSite j d) v) 0 * f (nb (endSite j d) v))) =
      (c19Weight d:ℂ) * (gain*u*f (lead j)) + (c19Weight d:ℂ)*(gain*u)*f (nb j d) := by
  let g := fun v : C19Neighbor => (c19Weight v:ℂ) *
    ((q 2).chi (nb (endSite j d) v) 0 * f (nb (endSite j d) v))
  have r : ∑ v ∈ ({c19Reverse d,14} : Finset C19Neighbor), g v = ∑ v, g v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ h
    simp at h
    simp [g,others t hd v h.1 h.2]
  change (∑ v, g v) = _
  rw [← r,Finset.sum_pair (distinctStep hd)]
  have m : nb (endSite j d) (c19Reverse d) = lead j := reverseSite _ _
  have n : nb (endSite j d) 14 = nb j d := backStep j d
  have a : (q 2).chi (lead j) 0 = gain*u := by
    rw [lead,atNeighbor t 17 (by decide)]
    norm_num [c19Weight, LeanDirac.c19Weight]
  simp only [g,m,n,a,weightBack,atNeighbor t d (by omega : 0 < rise d)]
  norm_num [c19Weight, LeanDirac.c19Weight]

theorem twoKicks (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    let i := endSite j d
    let w : ℂ := c19Weight d
    let A := gain*u
    let U := matter2 (lead j) s
    let V := matter2 (nb j d) s
    dc q 1 i 0 = gain*(w*(A*yc (matter2 i s) U)+w*A*yc (matter2 i s) V) ∧
    dp q 1 i 0 = gain*(w*(A*yp (reg2 i s) U)+w*A*yp (reg2 i s) V) := by
  intro i w A U V
  have old := toAxial (t.now i (by unfold i; rw [endDepth j hd]; omega)) (hb.axis 1 i)
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have h (v : C19Neighbor) : depth j < depth (nb i v) := by
    unfold i; rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega
  obtain ⟨a,b⟩ := forceAtRest t.free 1 i old now
  constructor
  · rw [a]
    apply congrArg (gain * ·)
    apply Eq.trans _ (twoBonds t hd (fun l => yc (matter2 i s) (matter2 l s)))
    exact Finset.sum_congr rfl fun v _ => congrArg ((c19Weight v:ℂ)* ·) (pullLaw t hb hd _ (h v)).1
  · rw [b]
    apply congrArg (gain * ·)
    apply Eq.trans _ (twoBonds t hd (fun l => yp (reg2 i s) (matter2 l s)))
    exact Finset.sum_congr rfl fun v _ => congrArg ((c19Weight v:ℂ)* ·) (pullLaw t hb hd _ (h v)).2

/-- Component-zero current at an endpoint along the reverse of the outgoing link. -/
def exitWork (q : History) (j : CubicSite) (d : C19Neighbor) :=
  current q 1 0 (endSite j d) (c19Reverse d)

theorem exitExact (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    exitWork q j d = factor (c19Weight d) (gain*u)*via j d s := by
  let i := endSite j d
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have m : nb i (c19Reverse d) = lead j := reverseSite _ _
  have am : (q 2).chi (lead j) 0 = gain*u := by
    rw [lead,atNeighbor t 17 (by decide)]
    norm_num [c19Weight, LeanDirac.c19Weight]
  obtain ⟨ac,ap⟩ := pullLaw t hb hd (lead j) (by rw [leadDepth]; omega)
  obtain ⟨c,p⟩ := twoKicks t hb hd
  change current q 1 0 i (c19Reverse d) = _
  rw [current,weightBack,m,quiet (q:=q) (n:=1) now,sub_zero,feed,ac,ap,am,c,p]
  exact linkWork _ _ _ _ _ _

end LightDeflection.Dynamic

end

/-! ## Gate -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) {s : ℝ}

theorem before (hb : Bath (Stage2.history s)) (i : CubicSite)
    (N : ℕ) (h : c + 2 * ((N : ℤ) + 1) ≤ depth i) (axis : C19Neighbor → ℝ) :
    contrast a e A c s {i} N 0 axis = 0 := by
  rw [transverseOnly,window]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.sum_singleton,reading]
  apply Finset.sum_eq_zero
  intro d _
  have hn' := Finset.mem_range.mp hn
  have u := packetCone a e A c hb n i (by omega)
  have v := packetCone a e A c hb n (nb i d) (by
    rw [stepDepth]
    have := (bounds d).1
    omega)
  rw [current,quiet (q:=packet a e A c s) (n:=n) v,quiet (q:=packet a e A c s) (n:=n) u]
  ring

theorem addTick (i : CubicSite) (N : ℕ) (axis : C19Neighbor → ℝ) :
    contrast a e A c s {i} (N+1) 0 axis =
    contrast a e A c s {i} N 0 axis + reading (packet a e A c s) N 0 i axis := by
  rw [transverseOnly,transverseOnly,window,window,Finset.sum_range_succ,Finset.sum_singleton]

private theorem liftReading (F G : (C19Neighbor → ℝ) → ℝ) (α : ℝ)
    (eq : ∀ d, F d = 0 + G d)
    (h : G sideways = 0 ∧ G forward = α ∧ 0 < G forward) :
    F sideways = 0 ∧ 0 < F forward := by
  rw [eq sideways,eq forward,zero_add,zero_add]
  exact ⟨h.1,h.2.2⟩

/-- Include all samples up to and including first arrival. -/
theorem firstWindow :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ (n : ℕ) (i : CubicSite),
    depth i = c+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
      contrast a e A c s {i} (n+1) 0 sideways = 0 ∧
      0 < contrast a e A c s {i} (n+1) 0 forward := by
  filter_upwards [environment,firstDirection a e A c] with s h t
  intro n i hi lit
  refine liftReading (contrast a e A c s {i} (n+1) 0) (reading (packet a e A c s) n 0 i)
    (motion (packet a e A c s) (n+1) 0 i) ?_ (t n i hi lit)
  intro d
  exact (addTick a e A c (s:=s) i n d).trans
    (congrArg (fun r => r + reading (packet a e A c s) n 0 i d) (before a e A c h.1 i n hi.ge d))

theorem nullEarlyRate (n : ℕ) (i : CubicSite)
    (hi : depth i = c + 2 * ((n : ℤ) + 1)) (lit : (back^[n + 1]) i ∈ A) :
    HasDerivAt (fun s => contrast a e A c s {i} (n+1) 0 sideways /
      contrast a e A c s {i} (n+1) 0 forward) 0 0 ∧
    0 < contrast a e A c 0 {i} (n+1) 0 forward := by
  have h := firstWindow a e A c
  refine ⟨(hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_,(h.self_of_nhds n i hi lit).2⟩
  filter_upwards [h] with s hs
  rw [(hs n i hi lit).1,zero_div]

/-- A fixed observation time gives no distant signal. -/
theorem fixedWindow (hb : Bath (Stage2.history s)) (N : ℕ) (axis : C19Neighbor → ℝ)
    (sites : ℕ → CubicSite) (far : Tendsto (fun n => depth (sites n)) atTop atTop) :
    ∀ᶠ n in atTop, contrast a e A c s {sites n} N 0 axis = 0 := by
  filter_upwards [far.eventually_ge_atTop (c+2*((N:ℤ)+1))] with n hn
  exact before a e A c hb _ N hn axis

end LightDeflection.Dynamic

end

/-! ## Screen -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}

theorem fromLead (q : History) (j : CubicSite) (d : C19Neighbor) :
    exitWork q j d = -current q 1 0 (lead j) d := reverseCurrent _ _ _ _ _

theorem otherExact (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    current q 1 0 (endSite j d) 14 =
    factor (c19Weight d) (gain*u)*response2 (endSite j d) (nb j d) (lead j) s := by
  let i := endSite j d
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have m : nb i 14 = nb j d := backStep j d
  have am := atNeighbor t d (by omega : 0 < rise d)
  have hl : depth j < depth (nb j d) := by rw [stepDepth,← rise,hd]; omega
  obtain ⟨ac,ap⟩ := pullLaw t hb hd (nb j d) hl
  obtain ⟨c,p⟩ := twoKicks t hb hd
  change current q 1 0 i 14 = _
  rw [current,show c19Weight 14 = 1 by norm_num [c19Weight, LeanDirac.c19Weight],one_mul,m,
    quiet (q:=q) (n:=1) now,sub_zero,feed,ac,ap,am,c,p]
  have swap (x y : ℂ) : dotR ((c19Weight d:ℂ)*(gain*u)*x)
      (gain*((c19Weight d:ℂ)*(gain*u*y)+(c19Weight d:ℂ)*(gain*u)*x)) =
      c19Weight d * dotR ((gain*u)*x)
      (gain*((c19Weight d:ℂ)*(gain*u*x)+(c19Weight d:ℂ)*(gain*u)*y)) := by
    rw [mul_assoc,
      mul_assoc (c19Weight d:ℂ) (gain*u) y,add_comm ((c19Weight d:ℂ)*(gain*u*y))]
    generalize (gain*u*x) = X
    generalize (gain*((c19Weight d:ℂ)*X+(c19Weight d:ℂ)*(gain*u*y))) = Y
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring
  rw [swap,swap,← mul_add]
  exact linkWork _ _ _ _ _ _

theorem noThird (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1)
    (v : C19Neighbor) (h : v ≠ c19Reverse d) (h' : v ≠ 14) :
    current q 1 0 (endSite j d) v = 0 := by
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 _)
  have hl : depth j < depth (nb (endSite j d) v) := by
    rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega
  obtain ⟨ac,ap⟩ := pullLaw t hb hd _ hl
  rw [current,quiet (q:=q) (n:=1) now,feed,ac,ap,others t hd v h h']
  simp [dotR]

theorem readTwo (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1)
    (axis : C19Neighbor → ℝ) :
    reading q 1 0 (endSite j d) axis =
    axis (c19Reverse d)*exitWork q j d + axis 14*current q 1 0 (endSite j d) 14 := by
  unfold reading
  rw [← Finset.sum_subset (Finset.subset_univ ({c19Reverse d,14} : Finset C19Neighbor)),
    Finset.sum_pair (distinctStep hd)]
  · rfl
  · intro v _ h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [noThird t hb hd v h.1 h.2,mul_zero]

/-- Packet with the cut placed through the selected tip. -/
def runHead (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (s : ℝ) :=
  packet a e A (depth j) s

/-- Contribution at a single endpoint projected onto a detector axis. -/
def single (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (d : C19Neighbor)
    (axis : C19Neighbor → ℝ) (s : ℝ) :=
  contrast a e A (depth j) s {endSite j d} 2 0 axis

theorem sensor (a : Launch) (e : ℝ) {A : Patch} (h : isolated A j)
    (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    let f := factor (c19Weight d) (headAmp a e j)
    single a e A j d sideways s = (skew d:ℝ)* (f*via j d s) ∧
    single a e A j d forward s =
      f*via j d s + 2*(f*response2 (endSite j d) (nb j d) (lead j) s) := by
  intro f
  have t := initial a e h s
  have first (axis) : single a e A j d axis s =
      reading (runHead a e A j s) 1 0 (endSite j d) axis := by
    rw [single,addTick a e A (depth j) (s:=s) (endSite j d) 1 axis]
    have z : contrast a e A (depth j) s {endSite j d} 1 0 axis = 0 := by
      have eq : ∀ v, current (runHead a e A j s) 0 0 (endSite j d) v = 0 := by
        intro v
        have m : depth j < depth (endSite j d) := by rw [endDepth j hd]; omega
        have n : depth j < depth (nb (endSite j d) v) := by
          rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega
        have p := toAxial (t.now _ m) (hb.axis 1 _)
        have r := toAxial (t.now _ n) (hb.axis 1 _)
        rw [current,quiet (q:=runHead a e A j s) (n:=0) p,quiet (q:=runHead a e A j s) (n:=0) r]
        ring
      rw [transverseOnly]
      change window (runHead a e A j s) _ _ _ _ = _
      simp [window,reading,eq]
    rw [z,zero_add]
    rfl
  have l : sideways (c19Reverse d) = (skew d:ℝ) := by
    unfold sideways skew; rw [c19_reverse_coord,c19_reverse_coord]; push_cast; ring
  have r : forward (c19Reverse d) = 1 := by
    unfold forward; rw [c19_reverse_coord,c19_reverse_coord]
    unfold rise at hd
    push_cast
    have hh : (c19Coord 1 d:ℝ)+c19Coord 2 d = 1 := by exact_mod_cast hd
    linarith
  rw [first,first,runHead,readTwo t hb hd,readTwo t hb hd,exitExact t hb hd,otherExact t hb hd,l,r,
    show sideways 14 = 0 by norm_num [sideways,c19Coord, LeanDirac.c19Coord],
    show forward 14 = 2 by norm_num [forward,c19Coord, LeanDirac.c19Coord],
    zero_mul,add_zero,one_mul]
  exact ⟨rfl,rfl⟩

end LightDeflection.Dynamic

end

/-! ## Aperture -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem currentMirror {q r : History} {b : ℤ} (m : ∀ n, q n = viewed b (r n))
    (n : ℕ) (k : Fin 3) (i : CubicSite) (d : C19Neighbor) :
    current q n k i d = current r n k (mirror b i) (flipDir d) := by
  have f (i j : CubicSite) : feed q n k i j = feed r n k (mirror b i) (mirror b j) := by
    simp only [feed,dp,dc,m]
    rfl
  rw [current,current,f,f,mirroredNeighbor,keepWeight]

theorem windowMirror {q r : History} {b : ℤ} (m : ∀ n, q n = viewed b (r n))
    (D : Patch) (N : ℕ) (k : Fin 3) {axis : C19Neighbor → ℝ} {z : ℝ}
    (par : ∀ d, axis d = z * axis (flipDir d)) :
    window q D N k axis = z * window r (reflected b D) N k axis := by
  unfold window
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [reading,reading,Finset.mul_sum]
  apply Fintype.sum_equiv flipDir
  intro d
  rw [currentMirror m,par d,mul_assoc]

theorem parity (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0)
    (D : Patch) (N : ℕ) (k : Fin 3) :
    contrast a e A c s D N k sideways =
      -contrast a e (reflected b A) c s (reflected b D) N k sideways ∧
    contrast a e A c s D N k forward =
      contrast a e (reflected b A) c s (reflected b D) N k forward := by
  have l : ∀ d, sideways d = -1 * sideways (flipDir d) := by
    intro d
    have h : c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
      revert d; decide
    rw [sideways,sideways,h.1,h.2]; ring
  have f : ∀ d, forward d = 1 * forward (flipDir d) := by
    intro d
    have h : c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
      revert d; decide
    rw [forward,forward,h.1,h.2]; ring
  have x := packetMirror a e A c ok
  have y := packetMirror a e ∅ c ok
  have emp : reflected b ∅ = ∅ := by simp [reflected]
  constructor
  · unfold contrast
    rw [windowMirror x D N k l,windowMirror y D N k l,emp]
    ring
  · unfold contrast
    rw [windowMirror x D N k f,windowMirror y D N k f,emp,one_mul,one_mul]

theorem noBias (a : Launch) (e : ℝ) (c : ℤ) {A D : Patch}
    {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0)
    (hA : reflected b A = A) (hD : reflected b D = D) (N : ℕ) (k : Fin 3) :
    contrast a e A c s D N k sideways = 0 := by
  have h := (parity a e A c ok D N k).1
  rw [hA,hD] at h
  exact eq_zero_of_neg_eq h.symm

end LightDeflection.Dynamic

end

/-! ## Complete -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The sums run over time at a fixed detector. No exchange of an infinite
observation window and a weak-source derivative without a tail estimate. -/
def sample (U : ℝ → ℕ → ℝ) (s : ℝ) (n : ℕ) := U s (n+1) - U s n
/-- Infinite sum of incremental readings, used with convergence hypotheses. -/
def collected (U : ℝ → ℕ → ℝ) (s : ℝ) := ∑' n, sample U s n
/-- Sum of the incremental derivatives at zero source strength. -/
def sensitivitySum (U : ℝ → ℕ → ℝ) :=
  ∑' n, deriv (fun s => sample U s n) 0

/-- Summable control of the increments and their response near zero source strength. -/
structure Tail (U : ℝ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  total : Summable B
  bound : ∀ᶠ s : ℝ in 𝓝 0, ∀ n, ‖sample U s n‖ ≤ B n ∧
    ‖s⁻¹ * (sample U s n - sample U 0 n)‖ ≤ B n

theorem collect {U : ℝ → ℕ → ℝ} {B : ℕ → ℝ} (h : Tail U B)
    (start : ∀ s, U s 0 = 0) (smooth : ∀ n, DifferentiableAt ℝ (fun s => U s n) 0) :
    (∀ᶠ s : ℝ in 𝓝 0, Tendsto (U s) atTop (𝓝 (collected U s))) ∧
    HasDerivAt (collected U) (sensitivitySum U) 0 ∧
    Summable (fun n => deriv (fun s => sample U s n) 0) := by
  have sum (s : ℝ) (b : ∀ n, ‖sample U s n‖ ≤ B n) : Summable (sample U s) :=
    h.total.of_norm_bounded b
  have z := sum 0 (fun n => (h.bound.self_of_nhds n).1)
  let f : ℝ → ℕ → ℝ := fun s n => s⁻¹ * (sample U s n - sample U 0 n)
  let g : ℕ → ℝ := fun n => deriv (fun s => sample U s n) 0
  have dh (n : ℕ) : Tendsto (fun s => f s n) (𝓝[≠] 0) (𝓝 (g n)) := by
    have d : DifferentiableAt ℝ (fun s => sample U s n) 0 := (smooth (n+1)).sub (smooth n)
    simpa only [f,g,zero_add,smul_eq_mul] using d.hasDerivAt.tendsto_slope_zero
  have bound := h.bound.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have fb : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ n, ‖f s n‖ ≤ B n :=
    bound.mono fun s hs n => (hs n).2
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.bound] with s hs
    have l := (sum s (fun n => (hs n).1)).hasSum.tendsto_sum_nat
    simpa only [collected,sample,Finset.sum_range_sub,start,sub_zero] using l
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (tendsto_tsum_of_dominated_convergence h.total dh fb).congr'
    filter_upwards [bound] with s hs
    have y := sum s (fun n => (hs n).1)
    simp only [f,zero_add,smul_eq_mul,collected,tsum_mul_left,y.tsum_sub z]
  · refine h.total.of_norm_bounded ?_
    intro n
    exact le_of_tendsto (dh n).norm (fb.mono fun _ hs => hs n)

/-- Launch and detector data symmetric about a common lateral plane. -/
structure Experiment where
  /-- Carrier polarization and offset. -/
  a : Launch
  /-- Carrier scale parameter. -/
  e : ℝ
  /-- Initial finite patch. -/
  A : Patch
  /-- Depth at which initial layers are joined. -/
  c : ℤ
  /-- Finite detector aperture. -/
  D : Patch
  /-- Lateral coordinate of the symmetry plane. -/
  b : ℤ
  aperture : reflected b D = D
  launch : reflected b A = A

/-- Accumulated contrast measured by a symmetric experiment. -/
def recordAt (x : Experiment) (k : Fin 3) (axis : C19Neighbor → ℝ) (s : ℝ) (N : ℕ) :=
  contrast x.a x.e x.A x.c s x.D N k axis

theorem zeroSide (x : Experiment) (k : Fin 3) (N : ℕ) :
    recordAt x k sideways 0 N = 0 :=
  noBias x.a x.e x.c (Or.inr rfl) x.launch x.aperture N k

theorem finiteResponse (x : Experiment) (k : Fin 3) (N : ℕ)
    (pos : 0 < recordAt x k forward 0 N) :
    HasDerivAt (fun s => recordAt x k sideways s N / recordAt x k forward s N)
      (deriv (fun s => recordAt x k sideways s N) 0 / recordAt x k forward 0 N) 0 := by
  have d (v) : DifferentiableAt ℝ (fun s => recordAt x k v s N) 0 :=
    contrastSmooth _ _ _ _ _ _ _ _
  convert (d sideways).hasDerivAt.div (d forward).hasDerivAt pos.ne' using 1
  rw [zeroSide,zero_mul,sub_zero]
  field_simp

theorem longWindow (x : Experiment) (k : Fin 3) (v : C19Neighbor → ℝ)
    {B : ℕ → ℝ} (h : Tail (recordAt x k v) B) :
    (∀ᶠ s : ℝ in 𝓝 0, Tendsto (recordAt x k v s) atTop (𝓝 (collected (recordAt x k v) s))) ∧
    HasDerivAt (collected (recordAt x k v)) (sensitivitySum (recordAt x k v)) 0 ∧
    Summable (fun n => deriv (fun s => sample (recordAt x k v) s n) 0) :=
  collect h (by intro s; simp [recordAt,contrast,window])
    (fun n => contrastSmooth _ _ _ _ _ _ _ _)

theorem completeResponse (x : Experiment) (k : Fin 3) {B C : ℕ → ℝ}
    (hb : Tail (recordAt x k sideways) B) (hc : Tail (recordAt x k forward) C)
    (pos : 0 < collected (recordAt x k forward) 0) :
    let T := collected (recordAt x k sideways)
    let S := collected (recordAt x k forward)
    let rate := sensitivitySum (recordAt x k sideways)
    HasDerivAt (fun s => T s / S s) (rate / S 0) 0 ∧
    (deriv (fun s => T s / S s) 0 < 0 ↔ rate < 0) := by
  intro T S rate
  have u := (longWindow x k sideways hb).2.1
  have v := (longWindow x k forward hc).2.1
  have base : collected (recordAt x k sideways) 0 = 0 := by
    simp [collected,sample,zeroSide]
  have d : HasDerivAt (fun s => T s / S s) (rate / S 0) 0 := by
    convert u.div v pos.ne' using 1
    unfold rate S
    rw [base,zero_mul,sub_zero]
    field_simp
  exact ⟨d,by rw [d.deriv,div_lt_iff₀ pos,zero_mul]⟩

theorem remainingBound (x : Experiment) (k : Fin 3) (N : ℕ) {B : ℕ → ℝ}
    (hb : Tail (recordAt x k sideways) B) :
    let T := recordAt x k sideways
    |sensitivitySum T - deriv (fun s => T s N) 0| ≤ ∑' n, B (n+N) := by
  intro T
  let g := fun n => deriv (fun s => sample T s n) 0
  have smooth (n) : DifferentiableAt ℝ (fun s => T s n) 0 :=
    contrastSmooth _ _ _ _ _ _ _ _
  have lim (n : ℕ) : ‖g n‖ ≤ B n := by
    have d : DifferentiableAt ℝ (fun s => sample T s n) 0 := (smooth (n+1)).sub (smooth n)
    apply le_of_tendsto d.hasDerivAt.tendsto_slope_zero.norm
    filter_upwards [hb.bound.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))] with s hs
    simpa only [zero_add,smul_eq_mul] using (hs n).2
  have part : ∑ n ∈ Finset.range N, g n = deriv (fun s => T s N) 0 := by
    have eq (n : ℕ) : g n = deriv (fun s => T s (n+1)) 0 - deriv (fun s => T s n) 0 :=
      ((smooth (n+1)).hasDerivAt.sub (smooth n).hasDerivAt).deriv
    simp_rw [eq]
    rw [Finset.sum_range_sub (fun m => deriv (fun s => T s m) 0)]
    have init : (fun s => T s 0) = fun _ => 0 := by
      funext s; simp [T,recordAt,contrast,window]
    rw [init,deriv_const,sub_zero]
  have sg : Summable g := (longWindow x k sideways hb).2.2
  change |(∑' n, g n) - _| ≤ _
  rw [← sg.sum_add_tsum_nat_add N,part,add_sub_cancel_left,← Real.norm_eq_abs]
  have tail := (summable_nat_add_iff N).mpr hb.total
  have sn : Summable (fun n => ‖g (n+N)‖) := (tail.of_norm_bounded (fun n => lim (n+N))).norm
  exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum (fun n => lim (n+N)) tail)

end LightDeflection.Dynamic

end

/-! ## Inference -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem central (x : Experiment) (h : x.b = 0) (k : Fin 3) (s : ℝ) :
    HasSum (sample (recordAt x k sideways) s) 0 := by
  have z (n) : recordAt x k sideways s n = 0 :=
    noBias x.a x.e x.c (Or.inl h) x.launch x.aperture n k
  have eq : sample (recordAt x k sideways) s = fun _ => 0 := by funext n; simp [sample,z]
  rw [eq]
  exact hasSum_zero

theorem collectedBound (x : Experiment) (k : Fin 3) (v : C19Neighbor → ℝ) (N : ℕ)
    {B : ℕ → ℝ} (h : Tail (recordAt x k v) B) :
    let U := recordAt x k v
    |collected U 0 - U 0 N| ≤ ∑' n, B (n+N) := by
  intro U
  have b (n : ℕ) : ‖sample U 0 n‖ ≤ B n := (h.bound.self_of_nhds n).1
  have sm : Summable (sample U 0) := h.total.of_norm_bounded b
  have z : U 0 0 = 0 := by simp [U,recordAt,contrast,window]
  have part : ∑ n ∈ Finset.range N, sample U 0 n = U 0 N := by
    rw [show sample U 0 = (fun n => U 0 (n+1)-U 0 n) from rfl,Finset.sum_range_sub,z,sub_zero]
  rw [collected,← sm.sum_add_tsum_nat_add N,part,add_sub_cancel_left,← Real.norm_eq_abs]
  have tail := (summable_nat_add_iff N).mpr h.total
  have sn : Summable (fun n => ‖sample U 0 (n+N)‖) := (tail.of_norm_bounded (fun n => b (n+N))).norm
  exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum (fun n => b (n+N)) tail)

/-- Ratio of total transverse to forward contrast. -/
def ratio (x : Experiment) (k : Fin 3) (s : ℝ) :=
  collected (recordAt x k sideways) s / collected (recordAt x k forward) s

/-- For positive impact a negative ratio is inward. The forward total and
the sign of the weak turn can both be certified using finite data and
absolute tail budgets. Neither budget follows from first arrival. -/
theorem signTest (x : Experiment) (k : Fin 3) (N : ℕ) {B C : ℕ → ℝ}
    (hb : Tail (recordAt x k sideways) B) (hc : Tail (recordAt x k forward) C)
    (bright : (∑' n, C (n + N)) < recordAt x k forward 0 N) :
    let rate := deriv (fun s => recordAt x k sideways s N) 0
    let err := ∑' n, B (n+N)
    0 < collected (recordAt x k forward) 0 ∧
    (rate < -err → deriv (ratio x k) 0 < 0) ∧
    (err < rate → 0 < deriv (ratio x k) 0) := by
  intro rate err
  have p : 0 < collected (recordAt x k forward) 0 := by
    linarith [(abs_le.mp (collectedBound x k forward N hc)).1]
  have h : |sensitivitySum (recordAt x k sideways)-rate| ≤ err := remainingBound x k N hb
  have d := (completeResponse x k hb hc p).1.deriv
  refine ⟨p,?_,?_⟩
  · intro hi
    apply (completeResponse x k hb hc p).2.mpr
    linarith [(abs_le.mp h).2]
  · intro ho
    unfold ratio
    rw [d]
    exact div_pos (by linarith [(abs_le.mp h).1]) p

end LightDeflection.Dynamic

end

/-! ## Six -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Representatives of the three mirrored pairs of slanted directions. -/
def outerThree : Finset C19Neighbor := {2,7,9}
/-- Six directions that advance by one longitudinal layer. -/
def six : Finset C19Neighbor := Finset.univ.filter (fun d => rise d = 1)
/-- Six endpoints obtained by following those directions from the leading site. -/
def screen (j : CubicSite) : Patch := six.image (endSite j)

theorem outerFacts {d : C19Neighbor} (hd : d ∈ outerThree) :
    rise d = 1 ∧ skew d = 1 := by
  have t : ∀ v, v ∈ outerThree → rise v = 1 ∧ skew v = 1 := by decide
  exact t d hd

theorem pairSix (f : C19Neighbor → ℝ) :
    ∑ d ∈ six, f d = ∑ d ∈ outerThree, (f d + f (flipDir d)) := by
  have eq : six = outerThree ∪ outerThree.image flipDir := by decide
  have dis : Disjoint outerThree (outerThree.image flipDir) := by decide
  rw [eq,Finset.sum_union dis,Finset.sum_image flipDir.injective.injOn,Finset.sum_add_distrib]

theorem endInjective (j : CubicSite) : Function.Injective (endSite j) :=
  fun _ _ h => uniqueOffset _ _ _ h

/-- Early component-zero contrast on the six-site screen. -/
def monitor (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite)
    (axis : C19Neighbor → ℝ) (s : ℝ) :=
  contrast a e A (depth j) s (screen j) 2 0 axis

theorem monitorSum (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite)
    (axis : C19Neighbor → ℝ) (s : ℝ) :
    monitor a e A j axis s = ∑ d ∈ six, single a e A j d axis s := by
  simp only [monitor,single,transverseOnly,window,screen,
    Finset.sum_image (endInjective j).injOn,Finset.sum_singleton]
  rw [Finset.sum_comm]

/-- Common positive amplitude factor in the six-site work. -/
def unitScale (a : Launch) := (2/361:ℝ)^2 * a.amp^2 / 361

theorem unitPos (a : Launch) : 0 < unitScale a := by
  have := a.lit
  unfold unitScale
  positivity

theorem strength (a : Launch) (e : ℝ) (j : CubicSite) (d : C19Neighbor) :
    factor (c19Weight d) (headAmp a e j) = unitScale a * (c19Weight d)^2 := by
  rw [factor,headAmp,Complex.normSq_mul,(launchData a e j).1,
      Complex.normSq_eq_norm_sq,gainNorm,unitScale]
  ring

/-- Weighted sum of paired transverse first variations. -/
def lateralRate (j : CubicSite) := ∑ d ∈ outerThree,
  c19Weight d ^ 2 * (viaRate j d - viaRate j (flipDir d))

theorem inwardRate {j : CubicSite} (hj : 2 ≤ lateral j) : lateralRate j < 0 := by
  apply Finset.sum_neg
  · intro d hd
    have pos : 0 < c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos pos)
      (sub_neg.mpr (closerWins (j:=j) (by omega) (outerFacts hd).2))
  · exact ⟨2,by decide⟩

/-- Difference of two reflected path responses with their squared link weight. -/
def pairSide (j : CubicSite) (d : C19Neighbor) (s : ℝ) :=
  c19Weight d ^ 2 * (via j d s - via j (flipDir d) s)

theorem screenLaw (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j) :
    monitor a e A j sideways =ᶠ[𝓝 0] fun s => unitScale a * ∑ d ∈ outerThree, pairSide j d s := by
  filter_upwards [environment] with s hs
  rw [monitorSum,pairSix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨u,v⟩ := outerFacts hd
  rw [(sensor a e h hs.1 u).1,(sensor a e h hs.1 ((flipFacts d).1.trans u)).1,
    (flipFacts d).2.1,v,strength,strength,keepWeight,pairSide]
  push_cast
  ring

theorem originReadings (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j) :
    monitor a e A j sideways 0 = 0 ∧
    monitor a e A j forward 0 = unitScale a * (36 * ambientWork) := by
  constructor
  · exact (screenLaw a e h).self_of_nhds.trans (by simp [pairSide,viaBase])
  · have wt : ∑ d ∈ six, c19Weight d ^ 2 = 12 := by
      rw [pairSix]
      simp only [keepWeight]
      norm_num [outerThree,c19Weight, LeanDirac.c19Weight]
    rw [monitorSum]
    calc
      _ = ∑ d ∈ six, (c19Weight d)^2 * (unitScale a * (3*ambientWork)) := by
        apply Finset.sum_congr rfl
        intro d hd
        have r := (Finset.mem_filter.mp hd).2
        rw [(sensor a e h environment.self_of_nhds.1 r).2,viaBase,workBase,strength]
        ring
      _ = _ := by rw [← Finset.sum_mul,wt]; ring

theorem sideDerivative (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j) :
    HasDerivAt (monitor a e A j sideways) (unitScale a * lateralRate j) 0 := by
  have r (d : C19Neighbor) (hd : d ∈ outerThree) : HasDerivAt (pairSide j d)
      (c19Weight d ^ 2 * (viaRate j d - viaRate j (flipDir d))) 0 := by
    have k := (outerFacts hd).1
    exact ((viaDerivative hj k).sub (viaDerivative hj ((flipFacts d).1.trans k))).const_mul _
  exact ((HasDerivAt.fun_sum r).const_mul (unitScale a)).congr_of_eventuallyEq (screenLaw a e h)

end LightDeflection.Dynamic

end

/-! ## Turn -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}

/-- Early sideways reading divided by the early forward reading. -/
def turnRatio (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (s : ℝ) :=
  monitor a e A j sideways s / monitor a e A j forward s
/-- First-order tilt coefficient normalized by the ambient forward response. -/
def tiltRate (j : CubicSite) := lateralRate j / (36*ambientWork)

theorem forwardLit (h : isolated A j) : 0 < monitor a e A j forward 0 := by
  rw [(originReadings a e h).2]
  exact mul_pos (unitPos a) (mul_pos (by norm_num) coefficientSigns.2.2)

private theorem ratioSlope {T S : ℝ → ℝ} {w x z : ℝ}
    (t : HasDerivAt T (w * x) 0) (f : DifferentiableAt ℝ S 0)
    (ht : T 0 = 0) (hs : S 0 = w * z) (hw : 0 < w) (hz : 0 < z) :
    HasDerivAt (fun s => T s / S s) (x/z) 0 := by
  have p : 0 < S 0 := hs.symm ▸ mul_pos hw hz
  convert t.div f.hasDerivAt p.ne' using 1
  rw [ht,hs,zero_mul,sub_zero]
  field_simp

theorem forwardSmooth :
    DifferentiableAt ℝ (monitor a e A j forward) 0 :=
  contrastSmooth a e A (depth j) (screen j) 2 0 forward

theorem turnDerivative (h : isolated A j) (hj : 2 ≤ lateral j) :
    HasDerivAt (turnRatio a e A j) (tiltRate j) 0 :=
  ratioSlope (sideDerivative a e h hj) (forwardSmooth a e)
    (originReadings a e h).1 (originReadings a e h).2 (unitPos a)
    (mul_pos (by norm_num) coefficientSigns.2.2)

private theorem negativeRight {f : ℝ → ℝ} {x : ℝ} (d : HasDerivAt f x 0)
    (z : f 0 = 0) (neg : x < 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < 0 := by
  filter_upwards [d.tendsto_slope_zero_right.eventually (gt_mem_nhds neg),self_mem_nhdsWithin]
    with s h hp
  change 0 < s at hp
  simp only [smul_eq_mul,zero_add,z,sub_zero] at h
  by_contra! hn
  exact (not_lt.mpr (mul_nonneg (inv_nonneg.mpr hp.le) hn)) h

private theorem directed {S T : ℝ → ℝ} {r : ℝ}
    (f : DifferentiableAt ℝ S 0) (p : 0 < S 0) (t : HasDerivAt T r 0)
    (z : T 0 = 0) (n : r < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < S s ∧ T s < 0 ∧ T s / S s < 0 := by
  filter_upwards [(f.continuousAt.eventually (lt_mem_nhds p)).filter_mono nhdsWithin_le_nhds,
    negativeRight t z n] with s hs ht
  exact ⟨hs,ht,div_neg_of_neg_of_pos ht hs⟩

/-- Strict sign at positive weak strengths, without fitting the mode fractions. -/
theorem inward (h : isolated A j) (hj : 2 ≤ lateral j) :
    tiltRate j < 0 ∧ HasDerivAt (turnRatio a e A j) (tiltRate j) 0 ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < monitor a e A j forward s ∧ monitor a e A j sideways s < 0 ∧
      monitor a e A j sideways s / monitor a e A j forward s < 0 := by
  have m : 0 < 36 * ambientWork := mul_pos (by norm_num) coefficientSigns.2.2
  have z : tiltRate j < 0 := div_neg_of_neg_of_pos (inwardRate hj) m
  exact ⟨z,
    turnDerivative a e h hj, directed (S:=monitor a e A j forward)
        (T:=monitor a e A j sideways) (forwardSmooth a e) (forwardLit a e h)
      (sideDerivative a e h hj) (originReadings a e h).1
      (mul_neg_of_pos_of_neg (unitPos a) (inwardRate hj))⟩

private theorem twoSigns {a b w p q : ℝ} (h : a = w * p) (k : b = w * q)
    (hw : 0 < w) (hp : 0 < p ∧ p < q) : 0 < a ∧ a < b := by
  rw [h,k]
  exact ⟨mul_pos hw hp.1,mul_lt_mul_of_pos_left hp.2 hw⟩

private theorem compareLinks {q : History} {s : ℝ} {v : ℂ} {d : C19Neighbor}
    (t : Starting q j s v) (hb : Bath (Stage2.history s)) (r : rise d = 1)
    (p : 0 < factor (c19Weight d) (gain * v))
    (hv : 0 < via j d s ∧ via j d s < via j (flipDir d) s) :
    0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d) := by
  have b := exitExact (d:=flipDir d) t hb ((flipFacts d).1.trans r)
  rw [keepWeight] at b
  exact twoSigns (exitExact (d:=d) t hb r) b p hv

theorem allPairs (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ d ∈ outerThree,
      let q := runHead a e A j s
      0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d) := by
  rw [Filter.eventually_all_finset]
  intro d hd
  obtain ⟨r,k⟩ := outerFacts hd
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,viaOrder hj r k] with s hs hv
  have t := initial a e h s
  have p : 0 < factor (c19Weight d) (gain*(beam a e 1).chi j 0) := by
    change 0 < factor _ (headAmp a e j)
    rw [strength]
    have w : 0 < c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
    exact mul_pos (unitPos a) (by positivity)
  exact compareLinks t hs.1 r p hv

/-- Control for the interpretation of this short window. At fixed head
and amplitude these readings are identical even for zero phase step. -/
theorem staticControl (h : isolated A j) :
    ∀ᶠ s : ℝ in 𝓝 0, monitor a e A j sideways s = monitor a 0 A j sideways s ∧
      monitor a e A j forward s = monitor a 0 A j forward s := by
  filter_upwards [environment] with s hs
  constructor <;> rw [monitorSum,monitorSum] <;> apply Finset.sum_congr rfl <;> intro d hd
  · have r := (Finset.mem_filter.mp hd).2
    rw [(sensor a e h hs.1 r).1,(sensor a 0 h hs.1 r).1,strength,strength]
  · have r := (Finset.mem_filter.mp hd).2
    rw [(sensor a e h hs.1 r).2,(sensor a 0 h hs.1 r).2,strength,strength]

end LightDeflection.Dynamic

end

/-! ## Plane -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem mirrorScreen (j : CubicSite) :
    reflected (lateral j) (screen j) = screen j := by
  have m : mirror (lateral j) (lead j) = lead j := fixedMirror (leadSide j)
  have stable (i : CubicSite) (hi : i ∈ screen j) : mirror (lateral j) i ∈ screen j := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    have eq : flipDir d ∈ six := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(flipFacts d).1.trans (Finset.mem_filter.mp hd).2⟩
    exact Finset.mem_image.mpr ⟨_,eq,by rw [endSite,endSite,mirroredNeighbor,m]⟩
  ext i
  constructor
  · intro hi
    obtain ⟨l,h,rfl⟩ := Finset.mem_image.mp hi
    exact stable _ h
  · exact fun h => Finset.mem_image.mpr ⟨_,stable i h,twice _ _⟩

theorem reachable {i j : CubicSite} (depthEq : depth i = depth j + 3)
    (d v : C19Neighbor) (hit : nb (nb i d) v = j) : i ∈ screen j := by
  have r := congrArg depth hit
  rw [stepDepth,stepDepth,depthEq,← rise,← rise] at r
  have k : rise d + rise v = -3 := by omega
  have cases : ∀ l n, rise l + rise n = -3 →
      (l = 14 ∧ rise (c19Reverse n) = 1) ∨ (n = 14 ∧ rise (c19Reverse l) = 1) := by decide
  have path : nb (nb j (c19Reverse v)) (c19Reverse d) = i := by
    rw [← hit,reverseSite,reverseSite]
  rcases cases d v k with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rw [commuteStep] at path
    exact Finset.mem_image.mpr ⟨c19Reverse v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,path⟩
  · exact Finset.mem_image.mpr ⟨c19Reverse d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,path⟩

theorem restOfPlane (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j)
    {s : ℝ} (hb : Bath (Stage2.history s)) (i : CubicSite)
    (hi : depth i = depth j + 3) (outside : i ∉ screen j)
    (axis : C19Neighbor → ℝ) :
    contrast a e A (depth j) s {i} 2 0 axis = 0 := by
  let q := packet a e A (depth j) s
  have t : Starting q j s ((beam a e 1).chi j 0) := initial a e h s
  have now : axial (q 2) i := packetCone a e A (depth j) hb 1 i (by omega)
  have no (v : C19Neighbor) : (q 2).chi (nb i v) 0 = 0 ∧ (q 2).psi (nb i v) 0 = 0 := by
    have d : depth j < depth (nb i v) := by rw [stepDepth]; have := (bounds v).1; omega
    have z (l) : nb (nb i v) l ≠ j := fun he => outside (reachable hi v l he)
    rw [firstField t _ d,firstMatter t hb _ d]
    simp [z,(hb.axis 2 (nb i v)).2.2.1]
  have zero (n : ℕ) (hn : n ∈ Finset.range 2) (d : C19Neighbor) :
      current q n 0 i d = 0 := by
    rw [Finset.mem_range] at hn
    interval_cases n
    · have m := toAxial (t.now i (by omega)) (hb.axis 1 i)
      have l := toAxial (t.now (nb i d) (by rw [stepDepth]; have := (bounds d).1; omega))
        (hb.axis 1 (nb i d))
      rw [current,quiet (q:=q) (n:=0) m,quiet (q:=q) (n:=0) l]; ring
    · rw [current,quiet (q:=q) (n:=1) now]
      simp [feed,pullC,pullP,adj_formula,wedge,(no d).1,(no d).2,dotR]
  rw [transverseOnly,window]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.sum_singleton,reading]
  change ∑ d, axis d * current q n 0 i d = _
  simp [zero n hn]

end LightDeflection.Dynamic

end

/-! ## Downstream -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}

/-- All stencil directions with strictly positive depth increment. -/
def advancing := Finset.univ.filter (fun d : C19Neighbor => 0 < rise d)
/-- Outgoing work summed over advancing directions with the given integer projection. -/
def emitted (q : History) (j : CubicSite) (axis : C19Neighbor → ℤ) :=
  ∑ d ∈ advancing, (axis d:ℝ)*exitWork q j d

theorem advancingSplit : advancing = insert 17 six ∧ (17 : C19Neighbor) ∉ six := by decide

theorem sameLateral (h : isolated A j) {s : ℝ} (hb : Bath (Stage2.history s)) :
    emitted (runHead a e A j s) j skew = monitor a e A j sideways s := by
  rw [emitted,advancingSplit.1,Finset.sum_insert advancingSplit.2,
    show skew 17 = 0 by rfl,Int.cast_zero,zero_mul,zero_add,monitorSum]
  apply Finset.sum_congr rfl
  intro d hd
  have hr := (Finset.mem_filter.mp hd).2
  rw [(sensor a e h hb hr).1,runHead,exitExact (initial a e h s) hb hr]
  rfl

private theorem straightPositive {q : History} (j : CubicSite)
    (n : ∀ v : C19Neighbor, v ≠ 14 → current q 1 0 (lead (lead j)) v = 0)
    (lit : 0 < reading q 1 0 (lead (lead j)) forward) :
    0 < exitWork q j 17 := by
  rw [reading,Finset.sum_eq_single (14:C19Neighbor)] at lit
  · rw [show forward 14 = 2 by norm_num [forward,c19Coord, LeanDirac.c19Coord]] at lit
    change 0 < current q 1 0 (lead (lead j)) 14
    linarith
  · intro v _ hv; rw [n v hv,mul_zero]
  · simp

private def tips (A : Patch) (j : CubicSite) (q : History) : Prop :=
  ∀ (n : ℕ) (i : CubicSite), depth i = depth j+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
    reading q n 0 i sideways = 0 ∧ reading q n 0 i forward = motion q (n+1) 0 i ∧
    0 < reading q n 0 i forward

private theorem straight {q : History} (h : isolated A j) (hs : tips A j q)
    (cone : ∀ (n : ℕ) (i : CubicSite), depth j + 2 * (n : ℤ) < depth i → axial (q (n + 1)) i) :
    0 < exitWork q j 17 := by
  let i := lead (lead j)
  have hi : depth i = depth j+2*((1:ℤ)+1) := by unfold i; rw [leadDepth,leadDepth]; omega
  have hit : (back^[1+1]) i ∈ A := by
    have eq (l) : back (lead l) = l := reverseSite _ 17
    change back (back (lead (lead j))) ∈ A
    rw [eq,eq]
    exact h.1
  refine straightPositive (q:=q) j ?_ (hs 1 i hi hit).2.2
  intro v hv
  have r := cone 1 i (by omega)
  have m := cone 1 (nb i v) (by
    rw [stepDepth]; have := (bounds v).2.2 hv; omega)
  change current q 1 0 i v = 0
  rw [current,quiet (q:=q) (n:=1) m,quiet (q:=q) (n:=1) r]
  ring

private theorem forwardTotal (q : History) (j : CubicSite)
    (center : 0 < exitWork q j 17)
    (pairs : ∀ d ∈ outerThree, 0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d)) :
    0 < emitted q j rise := by
  rw [emitted,advancingSplit.1,Finset.sum_insert advancingSplit.2,show rise 17 = 2 by rfl,pairSix]
  apply add_pos_of_pos_of_nonneg (mul_pos (by norm_num) center)
  apply Finset.sum_nonneg
  intro d hd
  have r := (outerFacts hd).1
  rw [(flipFacts d).1,r,Int.cast_one,one_mul,one_mul]
  exact (add_pos (pairs d hd).1 ((pairs d hd).1.trans (pairs d hd).2)).le

private theorem combine {q : History} {t : ℝ} (h : isolated A j) (entry : tips A j q)
    (cone : ∀ (n : ℕ) (i : CubicSite), depth j + 2 * (n : ℤ) < depth i → axial (q (n + 1)) i)
    (pairs : ∀ d ∈ outerThree, 0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d))
    (eq : emitted q j skew = t) (neg : t < 0) :
    reading q 0 0 (lead j) sideways = 0 ∧ 0 < reading q 0 0 (lead j) forward ∧
    0 < emitted q j rise ∧ emitted q j skew < 0 ∧ emitted q j skew = t := by
  have hit : (back^[0+1]) (lead j) ∈ A := by
    change back (lead j) ∈ A
    rw [show back (lead j) = j from reverseSite j 17]
    exact h.1
  have r := entry 0 (lead j) (by rw [leadDepth]; omega) hit
  exact ⟨r.1,r.2.2,forwardTotal q j (straight h entry cone) pairs,eq.trans_lt neg,eq⟩

/-- At the same site that just registered a straight first arrival,
the next update sends net inward transverse work across its seven
forward bonds, with the double-depth link retained. -/
theorem behindTip (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let q := runHead a e A j s
      reading q 0 0 (lead j) sideways = 0 ∧ 0 < reading q 0 0 (lead j) forward ∧
      0 < emitted q j rise ∧ emitted q j skew < 0 ∧
      emitted q j skew = monitor a e A j sideways s := by
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,
    (firstDirection a e A (depth j)).filter_mono nhdsWithin_le_nhds,
    allPairs a e h hj,
    (inward a e h hj).2.2] with s hb entry pairs sign
  exact combine (q:=runHead a e A j s) h entry (packetCone a e A (depth j) hb.1)
    pairs (sameLateral a e h hb.1) sign.2.1

end LightDeflection.Dynamic

end
