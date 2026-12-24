/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.Reflection

/-! # C19 light deflection · FullSupport -/

@[expose] public section

/-! ## Entire -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem reachMono (A : Patch) : Monotone (reach A) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [reach]
  exact Finset.subset_union_left

theorem offSupport (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (hi : i ∉ reach A n) :
    axial (packet a e A c s n) i ∧ axial (packet a e A c s (n+1)) i := by
  have u := compact a e A c s n i hi
  exact ⟨toAxial u.1 (dark a e c s n i),toAxial u.2 (dark a e c s (n+1) i)⟩

private theorem zeroLink {q : History} {n : ℕ} {i : CubicSite}
    (a : axial (q n) i) (b : axial (q (n + 1)) i) (c : axial (q (n + 2)) i) (d : C19Neighbor) :
    current q n 0 i d = 0 := by
  rw [current,quiet (q:=q) (n:=n) b]
  simp [feed,dc,dp,a.1,c.1,a.2.2.1,c.2.2.1,dotR]

theorem outsideCurrent (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    {N n : ℕ} (hn : n < N) (i : CubicSite) (hi : i ∉ reach A N) (d : C19Neighbor) :
    current (packet a e A c s) n 0 i d = 0 := by
  have p := offSupport a e A c s n i (fun k => hi (reachMono A hn.le k))
  have r := offSupport a e A c s (n+1) i (fun k => hi (reachMono A hn k))
  exact zeroLink (q:=packet a e A c s) (n:=n) p.1 p.2 r.2 d

theorem noBoundary (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (b : ℤ) {D : Patch} {N n : ℕ} (hn : n < N) (cover : reach A N ⊆ D) :
    boundaryMoment (packet a e A c s) b D n = 0 := by
  unfold boundaryMoment
  apply Finset.sum_eq_zero
  intro p hp
  have out := (Finset.mem_filter.mp hp).2
  have h := outsideCurrent a e A c s hn (nb p.1 p.2) (fun k => out (cover k)) (c19Reverse p.2)
  rw [reverseCurrent,neg_eq_zero] at h
  rw [h,mul_zero]

theorem noOmission (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    {D : Patch} {N : ℕ} (cover : reach A N ⊆ D) (v : C19Neighbor → ℝ) :
    window (packet a e A c s) D N 0 v = window (packet a e A c s) (reach A N) N 0 v := by
  unfold window
  apply Finset.sum_congr rfl
  intro n hn
  symm
  apply Finset.sum_subset cover
  intro i _ hi
  simp [reading,outsideCurrent a e A c s (Finset.mem_range.mp hn) i hi]

/-- At every finite horizon the aperture can include all transverse current
on the infinite lattice, with no missing boundary term. -/
theorem entirePulse (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) (b : ℤ) (N : ℕ) :
    let D := reach A N
    let q := packet a e A c s
    window q D N 0 sideways = 2 * (balanceMoment q b D N - balanceMoment q b D 0 -
      ∑ n ∈ Finset.range N, ∑ i ∈ D, arm b i * drift (q n) (q (n+1)) i) := by
  intro D q
  have p := polarWindow (launched a e A c s) b D N
  have h : (∑ n ∈ Finset.range N, crossingCost q b D n) =
      2 * ∑ n ∈ Finset.range N, ∑ i ∈ D, arm b i * drift (q n) (q (n+1)) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [crossingCost]
    have z : boundaryMoment q b D n = 0 :=
        noBoundary a e A c s b (Finset.mem_range.mp hn) (D:=D) (by exact le_rfl)
    rw [z,zero_add]
  change window q D N 0 sideways + _ = 2 * (balanceMoment q b D N - balanceMoment q b D 0) at p
  rw [h] at p
  linarith only [p]

end LightDeflection.Dynamic

end

/-! ## Changing -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Coefficient of the local regulator restoring term including matter density. -/
def chiLoad (x : Q) (i : CubicSite) :=
  density (x.psi i)+3*(density (x.chi i)-361)^5/(19:ℝ)^8
/-- Joint density multiplying the local matter field. -/
def psiLoad (x : Q) (i : CubicSite) := density (x.chi i)+density (x.psi i)

/-- Cross term between the component-zero sample and changes in another component. -/
def areaChange (x y : Q) (i : CubicSite) (k : Fin 3) :=
  y.chi i 0 * (x.psi i k - y.psi i k) - (x.chi i k - y.chi i k) * y.psi i 0

/-- Neighboring oriented area paired with the local area-change terms. -/
def changeLink (x y : Q) (i j : CubicSite) :=
  (dotR (W x j 0) (areaChange x y i 1) + dotR (W x j 1) (areaChange x y i 2))/361

/-- Direct regulator overlap plus overlaps of the two relevant area components. -/
def overlapLink (x y : Q) (i j : CubicSite) :=
  dotR (x.chi j 0) (y.chi i 0) +
    (dotR (W x j 0) (W y i 0) + dotR (W x j 1) (W y i 1))/361

private theorem adjPair (p c z : ℂ) (a b : ℂ) :
    dotR (star p*z/361) a + dotR (-star c*z/361) b =
      dotR z (a*p-c*b)/361 := by
  simp [dotR,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
  ring

private theorem addDot (a b c : ℂ) : dotR (a+b) c = dotR a c + dotR b c := by
  simp [dotR,add_mul]

private theorem changeDot (a b c : ℂ) : dotR a (b+c) = dotR a b + dotR a c := by
  simp [dotR,mul_add]

theorem varyingLink (x y : Q) (i j : CubicSite) :
    linkPair x y i j = overlapLink x y i j + changeLink x y i j := by
  have step (p c z u v : ℂ) :
      dotR (star p*z/361) u + dotR (-star c*z/361) v =
        dotR z (u*p-c*v)/361 := adjPair _ _ _ _ _
  have split (k : Fin 3) :
      y.chi i 0 * x.psi i k - x.chi i k * y.psi i 0 =
      y.chi i 0 * y.psi i k - y.chi i k * y.psi i 0 + areaChange x y i k := by
    unfold areaChange; ring
  have neg (a b c : ℂ) : a - (-b/361 + -c/361) = a+b/361+c/361 := by ring
  have sub (a b : ℂ) : (a-b)/361 = a/361 + -b/361 := by ring
  simp only [linkPair,pullC,pullP,adj_formula,Matrix.cons_val_zero,
    neg_mul,neg,sub,addDot]
  have a := step (x.psi i 1) (x.chi i 1) (W x j 0) (y.chi i 0) (y.psi i 0)
  have b := step (x.psi i 2) (x.chi i 2) (W x j 1) (y.chi i 0) (y.psi i 0)
  rw [split,changeDot] at a b
  simp only [neg_mul] at a b
  unfold overlapLink changeLink
  change _ = dotR (x.chi j 0) (y.chi i 0) +
    (dotR (W x j 0) (y.chi i 0*y.psi i 1-y.chi i 1*y.psi i 0) +
     dotR (W x j 1) (y.chi i 0*y.psi i 2-y.chi i 2*y.psi i 0))/361 + _
  linarith only [a,b]

/-- Weighted symmetric link contribution of area changes relative to the center. -/
def vary (x y : Q) (i : CubicSite) :=
  ∑ d : C19Neighbor, c19Weight d *
    ((changeLink x y i (nb i d) + changeLink x y (nb i d) i)/2 - changeLink x y i i)

/-- Work from changes in the two local load coefficients. -/
def pump (x y : Q) (i : CubicSite) :=
  (chiLoad y i - chiLoad x i) * dotR (x.chi i 0) (y.chi i 0) / 2 +
  (psiLoad y i - psiLoad x i) * dotR (x.psi i 0) (y.psi i 0) / 2 +
  (vary x y i - vary y x i)

theorem driftChanges (x y : Q) (i : CubicSite) : drift x y i = pump x y i := by
  have sym (a b : ℂ) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  have swap (j k) : overlapLink y x j k = overlapLink x y k j := by
    unfold overlapLink
    rw [sym (y.chi k 0),sym (W y k 0),sym (W y k 1)]
  have scal (r : ℝ) (a b : ℂ) : dotR ((↑(-r):ℂ)*a) b = -r * dotR a b := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  rw [driftEq,polarization,polarization,add_sub_add_comm,pump]
  congr 1
  · simp only [onC,onP,scal,chiLoad,psiLoad]
    rw [sym (y.chi i 0),sym (y.psi i 0)]
    ring
  · rw [vary,vary,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [varyingLink,swap]
    ring

end LightDeflection.Dynamic

end

/-! ## Exit Balance -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Spatial moment with the direct chi interaction eliminated from the bulk. -/
def changingMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ i ∈ D, arm b i * pump (q n) (q (n+1)) i

theorem fieldBalance (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) (b : ℤ) (N : ℕ) :
    let D := reach A N
    let q := packet a e A c s
    window q D N 0 sideways = 2 * (balanceMoment q b D N - balanceMoment q b D 0 -
      ∑ n ∈ Finset.range N, changingMoment q b D n) := by
  simpa only [changingMoment,driftChanges] using entirePulse a e A c s b N

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

/-- Boundary moment accumulated on the screen after the two initial updates. -/
def edgeSum (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, boundaryMoment q (lateral j) (screen j) (n+2)
/-- Time sum of the changing-field moment after the initial signal. -/
def changeSum (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, changingMoment q (lateral j) (screen j) (n+2)

theorem lateSplit (q : History) (j : CubicSite) (N : ℕ) :
    after q j N = edgeSum q j N + 2 * changeSum q j N := by
  simp only [after,crossingCost,edgeSum,changeSum,changingMoment,driftChanges,
    Finset.sum_add_distrib,Finset.mul_sum]

/-- A net transverse reading that survives the local pulse must be
accounted for by crossing links and changes in the coupled coefficients. -/
theorem clearedRecord (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) {B P : ℝ}
    (edge : Tendsto (edgeSum q j) atTop (𝓝 B))
    (change : Tendsto (changeSum q j) atTop (𝓝 P)) :
    passed q (screen j) sideways (threshold q j - (B + 2*P)) := by
  rw [departureIff t hb gone,sub_sub_cancel]
  exact (edge.add (change.const_mul 2)).congr fun n => (lateSplit q j n).symm

end LightDeflection.Dynamic

end

/-! ## Delayed -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- In the third update, changes in the rear sample can affect chi
before they affect the matter field on the occupied side. -/
structure MatchedFront (q r : History) (j : CubicSite) : Prop where
  freeQ : Stage1.FreelyEvolves Wave.tick q
  freeR : Stage1.FreelyEvolves Wave.tick r
  prev : ∀ i, depth j < depth i → same (q 0) (r 0) i
  now : ∀ i, depth j-1 ≤ depth i → same (q 1) (r 1) i
  emptyQ : ∀ i, depth i ≤ depth j → (q 2).psi i = 0
  emptyR : ∀ i, depth i ≤ depth j → (r 2).psi i = 0

variable {q r : History} {j : CubicSite}

theorem MatchedFront.two (h : MatchedFront q r j) (i : CubicSite) (hi : depth j < depth i) :
    same (q 2) (r 2) i := by
  rw [forced h.freeQ 0,forced h.freeR 0]
  apply locality _ (h.prev i hi) (h.now i (by omega))
  intro d
  apply h.now
  rw [stepDepth]
  have := (bounds d).1
  omega

theorem MatchedFront.area (h : MatchedFront q r j) : W (q 2) = W (r 2) := by
  funext i
  by_cases hi : depth j < depth i
  · rw [W, Stage1.InfiniteDynamics.W,W, Stage1.InfiniteDynamics.W,(h.two i hi).1,(h.two i hi).2]
  · funext k
    fin_cases k <;> simp [wedge,h.emptyQ i (le_of_not_gt hi),
      h.emptyR i (le_of_not_gt hi)]

theorem MatchedFront.matter (h : MatchedFront q r j) (i : CubicSite) (hi : depth j < depth i) :
    (q 3).psi i = (r 3).psi i := by
  rw [forced h.freeQ 1,forced h.freeR 1]
  simp only [advance_formula,h.area,(h.two i hi).1,(h.two i hi).2,(h.now i (by omega)).1]

theorem MatchedFront.three (h : MatchedFront q r j) (i : CubicSite) (hi : depth j + 2 < depth i) :
    same (q 3) (r 3) i := by
  rw [forced h.freeQ 1,forced h.freeR 1]
  apply locality _ (h.now i (by omega)) (h.two i (by omega))
  intro d
  apply h.two
  rw [stepDepth]
  have := (bounds d).1
  omega

private theorem vacant {s : ℝ} {u : ℂ} (h : Starting q j s u) (i : CubicSite)
    (a : (q 0).psi i = 0) (b : (q 1).psi i = 0) : (q 2).psi i = 0 := by
  have l : lap (0 : CubicSite → C3) i = 0 := by funext k; simp [Stage1.InfiniteDynamics.lap,
    scalarC19Laplacian]
  rw [forced h.free 0]
  funext k
  fin_cases k <;> simp [advance_formula,advanceRow_formula,a,b,kickP_formula,c3Add,c3ScaleReal,
    h.flat,l,adj_formula,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]

theorem rearDelay (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :
    MatchedFront (along a e j s) (against a e j s) j := by
  have x := initial a e (tandemTip j) s
  have y := reversedStart a e j s
  have head : (backwards (depth j) (beam a e) 1).chi j = (beam a e 1).chi j := by
    have eq : waveAngle e 1 (invertAt (depth j) j) = waveAngle e 1 j := by
      simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,invertAt,depth]
      ring
    change Wave.carrier (mode a) (waveAngle e 1 (invertAt (depth j) j)) =
      Wave.carrier (mode a) (waveAngle e 1 j)
    rw [eq]
  refine ⟨x.free,y.free,?_,?_,?_,?_⟩
  · intro i hi
    simp [along,runHead,packet,against,oppositeRun,releaseWave,same,cross,join,
      Stage1.InfiniteDynamics.evolve,not_le.mpr hi]
  · intro i hi
    have ne : i ≠ back j := fun h => by rw [h,retreat] at hi; omega
    by_cases hit : i = j
    · subst i
      simp [along,runHead,packet,against,oppositeRun,releaseWave,same,cross,join,source,
        Stage1.InfiniteDynamics.evolve,
        truncateWave,prepared,tandem,head]
    · simp [along,runHead,packet,against,oppositeRun,releaseWave,same,cross,join,source,
      Stage1.InfiniteDynamics.evolve,
        truncateWave,prepared,tandem,ne,hit]
  · intro i hi
    apply vacant x <;> simp [packet,cross,Stage1.InfiniteDynamics.evolve,join,source,prepared,hi]
  · intro i hi
    apply vacant y <;> simp [against,oppositeRun,releaseWave,cross,Stage1.InfiniteDynamics.evolve,
      join,truncateWave,hi]

end LightDeflection.Dynamic

end

/-! ## First Change -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j i : CubicSite} {s : ℝ} {u : ℂ}

private theorem silentPair {x y : Q} (a : axial x i) (l : CubicSite) :
    linkPair x y l i = 0 ∧ linkPair y x i l = 0 := by
  simp [linkPair,pullC,pullP,adj_formula,axialArea a,a.1,a.2.2.1,dotR]

private theorem unchangedPair {x y z w : Q} (a : axial x i)
    (b : same x z i) (c : same y w i)
    (d : ∀ v, same x z (nb i v))
    (e : ∀ v, y.psi (nb i v) = w.psi (nb i v))
    (f : ∀ v, x.psi (nb i v) 0 = 0) :
    pump x y i = pump z w i := by
  have az := toAxial (x:=z) (y:=x) ⟨b.1.symm,b.2.symm⟩ a
  have left (v) : linkPair x y i (nb i v) = linkPair z w i (nb i v) := by
    simp only [linkPair,pullC,pullP,W, Stage1.InfiniteDynamics.W,b.1,b.2,c.1,c.2,(d v).1,(d v).2]
  have right (v) : linkPair y x (nb i v) i = linkPair w z (nb i v) i := by
    have z0 : z.psi (nb i v) 0 = 0 := by rw [← (d v).1,f]
    simp [linkPair,pullC,W, Stage1.InfiniteDynamics.W,f,z0,e,c.1,c.2,(d v).2,dotR]
  rw [← driftChanges,← driftChanges,driftEq,driftEq]
  have p : polarization x y i = polarization z w i := by
    simp only [polarization,left,fun l => (silentPair (y:=y) a l).1,
      fun l => (silentPair (y:=w) az l).1,onC,onP,b.1,b.2,c.1,c.2]
  have v : polarization y x i = polarization w z i := by
    simp only [polarization,right,fun l => (silentPair (y:=y) a l).2,
      fun l => (silentPair (y:=w) az l).2,onC,onP,b.1,b.2,c.1,c.2]
  rw [p,v]

theorem firstChangeSite (t : Starting q j s u) (h : MatchedFront q r j)
    (hb : Bath (Stage2.history s)) (hi : i ∈ screen j) :
    pump (q 2) (q 3) i = pump (r 2) (r 3) i := by
  have depthI : depth i = depth j + 3 := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    exact endDepth j (Finset.mem_filter.mp hd).2
  have deep (v) : depth j < depth (nb i v) := by
    rw [stepDepth,depthI]
    have := (bounds v).1
    omega
  refine unchangedPair (silentEnd t hb hi).2 (h.two i (by omega)) (h.three i (by omega))
    (fun v => h.two _ (deep v)) (fun v => h.matter _ (deep v)) ?_
  intro v
  rw [firstMatter t hb _ (deep v)]
  exact (hb.axis 2 _).2.2.1

theorem firstChangeSum (t : Starting q j s u) (h : MatchedFront q r j)
    (hb : Bath (Stage2.history s)) : changeSum q j 1 = changeSum r j 1 := by
  rw [changeSum,changeSum,Finset.sum_range_one,Finset.sum_range_one]
  unfold changingMoment
  exact Finset.sum_congr rfl fun i hi => congrArg (arm (lateral j) i * ·)
    (firstChangeSite t h hb hi)

theorem sameInitialChange (a : Launch) (e : ℝ) (j : CubicSite)
    (hb : Bath (Stage2.history s)) :
    changeSum (along a e j s) j 1 = changeSum (against a e j s) j 1 :=
  firstChangeSum (q:=along a e j s) (r:=against a e j s)
    (initial a e (tandemTip j) s) (rearDelay a e j s) hb

end LightDeflection.Dynamic

end

/-! ## Paired Changes -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- These three terms refer to parts of the same update. -/
def chiPart (x y : Q) (i : CubicSite) :=
  (chiLoad y i - chiLoad x i) * dotR (x.chi i 0) (y.chi i 0) / 2
/-- Contribution from the change in the local matter load. -/
def psiPart (x y : Q) (i : CubicSite) :=
  (psiLoad y i - psiLoad x i) * dotR (x.psi i 0) (y.psi i 0) / 2
/-- Difference of the area-change terms with the two states interchanged. -/
def areaPart (x y : Q) (i : CubicSite) := vary x y i - vary y x i

/-- Screen moment of a two-layer quantity after the initial updates. -/
def layerSum (q : History) (j : CubicSite) (F : Q → Q → CubicSite → ℝ) (n : ℕ) :=
  ∑ i ∈ screen j, arm (lateral j) i * F (q (n+2)) (q (n+3)) i

theorem components (q : History) (j : CubicSite) (N : ℕ) :
    changeSum q j N = (∑ n ∈ Finset.range N, layerSum q j chiPart n) +
      (∑ n ∈ Finset.range N, layerSum q j psiPart n) +
      ∑ n ∈ Finset.range N, layerSum q j areaPart n := by
  simp only [changeSum,changingMoment,layerSum,pump,chiPart,psiPart,areaPart,mul_add,
    Finset.sum_add_distrib]

theorem firstAreaOnly {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) :
    layerSum q j chiPart 0 = 0 ∧ layerSum q j psiPart 0 = 0 ∧
    changeSum q j 1 = layerSum q j areaPart 0 := by
  have a : layerSum q j chiPart 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [chiPart,dotR,(silentEnd t hb hi).2.1]
  have b : layerSum q j psiPart 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [psiPart,dotR,(silentEnd t hb hi).2.2.2.1]
  exact ⟨a,b,by rw [components,Finset.sum_range_one,Finset.sum_range_one,
    Finset.sum_range_one,a,b,zero_add,zero_add]⟩

/-- After the shared term (2,3), compare the two endpoints with
the same middle layer. The order inside the second pump matters. -/
def residual (q : History) (j : CubicSite) (k : ℕ) :=
  ∑ i ∈ screen j, arm (lateral j) i *
    (pump (q (2*k+3)) (q (2*k+4)) i - pump (q (2*k+5)) (q (2*k+4)) i)

theorem twoLayerReturn (q : History) (j : CubicSite) (k : ℕ)
    (h : q (2 * k + 3) = q (2 * k + 5)) : residual q j k = 0 := by
  simp [residual,h]

theorem pairIdentity (q : History) (j : CubicSite) (k : ℕ) :
    residual q j k = layerSum q j pump (2*k+1) + layerSum q j pump (2*k+2) := by
  rw [residual,layerSum,layerSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e (x y : Q) : pump y x i = -pump x y i := by
    rw [← driftChanges,← driftChanges,drift,drift]; ring
  rw [e (q (2*k+4)) (q (2*k+5)),sub_neg_eq_add,mul_add]

theorem increment (q : History) (j : CubicSite) (n : ℕ) :
    changeSum q j (n+1) = changeSum q j n + layerSum q j pump n := by
  rw [changeSum,changeSum,Finset.sum_range_succ]
  rfl

theorem accumulated (q : History) (j : CubicSite) (N : ℕ) :
    changeSum q j (2*N+1) = changeSum q j 1 + ∑ k ∈ Finset.range N, residual q j k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,increment,increment,ih,Finset.sum_range_succ,pairIdentity]
    ring

theorem differenceSum (a : Launch) (e : ℝ) (j : CubicSite) {s : ℝ}
    (hb : Bath (Stage2.history s)) (N : ℕ) :
    let x := along a e j s
    let y := against a e j s
    changeSum x j (2*N+1) - changeSum y j (2*N+1) =
      ∑ k ∈ Finset.range N, (residual x j k - residual y j k) := by
  intro x y
  have first : changeSum x j 1 = changeSum y j 1 := sameInitialChange a e j hb
  rw [accumulated,accumulated,first,Finset.sum_sub_distrib]
  ring

end LightDeflection.Dynamic

end

/-! ## Load Cancellation -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Squared magnitude of the regulator in component zero. -/
def cPower (x : Q) (i : CubicSite) := Complex.normSq (x.chi i 0)
/-- Squared magnitude of matter in component zero. -/
def pPower (x : Q) (i : CubicSite) := Complex.normSq (x.psi i 0)
/-- Regulator density in components one and two. -/
def outsideC (x : Q) (i : CubicSite) :=
  Complex.normSq (x.chi i 1) + Complex.normSq (x.chi i 2)
/-- Matter density in components one and two. -/
def outsideP (x : Q) (i : CubicSite) :=
  Complex.normSq (x.psi i 1) + Complex.normSq (x.psi i 2)
/-- Nonlinear restoring coefficient relative to squared radius 361. -/
def radialLoad (x : Q) (i : CubicSite) := 3*(density (x.chi i)-361)^5/(19:ℝ)^8

/-- The two density terms confined to the measured component. -/
def selfPotential (x : Q) (i : CubicSite) :=
  (2*pPower x i*cPower x i + (pPower x i)^2)/4

/-- Coupling of changes in other components and radial load to component-zero powers. -/
def crossLoad (x y : Q) (i : CubicSite) :=
  ((outsideP y i - outsideP x i + (radialLoad y i - radialLoad x i)) *
      (cPower x i + cPower y i) +
    (outsideC y i - outsideC x i + (outsideP y i - outsideP x i)) *
      (pPower x i + pPower y i))/4

/-- Load increments weighted by squared component-zero displacements. -/
def stepLoad (x y : Q) (i : CubicSite) :=
  ((chiLoad y i-chiLoad x i)*Complex.normSq (y.chi i 0 - x.chi i 0) +
   (psiLoad y i-psiLoad x i)*Complex.normSq (y.psi i 0 - x.psi i 0))/4

/-- Interaction remaining after separating the telescoping potential change. -/
def remaining (x y : Q) (i : CubicSite) :=
  crossLoad x y i - stepLoad x y i + areaPart x y i

private theorem dotIdentity (a b : ℂ) :
    dotR a b = (Complex.normSq a + Complex.normSq b - Complex.normSq (b-a))/2 := by
  simp [dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem loadSplit (x y : Q) (i : CubicSite) :
    pump x y i = (selfPotential y i - selfPotential x i) + remaining x y i := by
  have c (z : Q) : chiLoad z i = pPower z i + outsideP z i + radialLoad z i := by
    simp [chiLoad,density,Fin.sum_univ_three,pPower,outsideP,radialLoad,add_assoc]
  have p (z : Q) : psiLoad z i = cPower z i + outsideC z i + pPower z i + outsideP z i := by
    simp [psiLoad,density,Fin.sum_univ_three,pPower,cPower,outsideP,outsideC,add_assoc]
  unfold pump remaining selfPotential crossLoad stepLoad areaPart
  simp only [dotIdentity,c,p,cPower,pPower]
  ring

/-- First moment of the component-zero self potential on the screen. -/
def selfMoment (q : History) (j : CubicSite) (n : ℕ) :=
  ∑ i ∈ screen j, arm (lateral j) i * selfPotential (q n) i

theorem telescoping (q : History) (j : CubicSite) (N : ℕ) :
    changeSum q j N = selfMoment q j (N+2) - selfMoment q j 2 +
      ∑ n ∈ Finset.range N, layerSum q j remaining n := by
  have step (n : ℕ) : layerSum q j pump n =
      (selfMoment q j (n+3) - selfMoment q j (n+2)) + layerSum q j remaining n := by
    simp only [layerSum,loadSplit,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      selfMoment]
  change (∑ n ∈ Finset.range N, layerSum q j pump n) = _
  simp_rw [step]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun n => selfMoment q j (n+2))]

theorem startEmpty {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) : selfMoment q j 2 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [selfPotential,pPower,(silentEnd t hb hi).2.2.2.1]

end LightDeflection.Dynamic

end

/-! ## Pump Mirror -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem mirrorArm (b : ℤ) (i : CubicSite) : arm b (mirror b i) = -arm b i := by
  simp [arm,mirror,lateral]
  ring

theorem mirrorVary (b : ℤ) (x y : Q) (i : CubicSite) :
    vary (viewed b x) (viewed b y) i = vary x y (mirror b i) := by
  have h (j k) : changeLink (viewed b x) (viewed b y) j k =
      changeLink x y (mirror b j) (mirror b k) := rfl
  unfold vary
  apply Fintype.sum_equiv flipDir
  intro d
  simp only [h,keepWeight,mirroredNeighbor]

theorem mirrorPump (b : ℤ) (x y : Q) (i : CubicSite) :
    pump (viewed b x) (viewed b y) i = pump x y (mirror b i) := by
  rw [pump,pump,mirrorVary,mirrorVary]
  rfl

theorem mirrorChange (b : ℤ) (q : History) (D : Patch) (n : ℕ) :
    changingMoment (fun k => viewed b (q k)) b D n =
      -changingMoment q b (reflected b D) n := by
  rw [changingMoment,changingMoment,reflected,
    Finset.sum_image (Function.Involutive.injective (twice b)).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mirrorPump,mirrorArm,neg_mul,neg_neg]

theorem changeBaseline (a : Launch) (e : ℝ) (j : CubicSite) {s : ℝ}
    (h : lateral j = 0 ∨ s = 0) (N : ℕ) :
    changeSum (along a e j s) j N = 0 := by
  have v : along a e j s = fun k => viewed (lateral j) (along a e j s k) := by
    funext k
    have t := packetMirror a e (tandem j) (depth j) h k
    rw [tandemSymmetry] at t
    exact t
  unfold changeSum
  apply Finset.sum_eq_zero
  intro n _
  have t := mirrorChange (lateral j) (along a e j s) (screen j) (n+2)
  rw [← v,mirrorScreen] at t
  exact eq_zero_of_neg_eq t.symm

end LightDeflection.Dynamic

end

/-! ## Fading -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {D : Patch}

private theorem centeredDot {x y : ℕ → ℂ} (h : limited x) (k : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => dotR (x (n+1)) (y (n+2)-y n)) atTop (𝓝 0) := by
  obtain ⟨M,m⟩ := h
  have z := (((tendsto_add_atTop_iff_nat 2).mpr k).sub k).norm.const_mul M
  rw [sub_zero,norm_zero,mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [eventually_atTop.2 (show ∃ n, ∀ b ≥ n, ‖x (b+1)‖ ≤ M by
    obtain ⟨n,r⟩ := eventually_atTop.1 m
    exact ⟨n,fun b hb => r _ (by omega)⟩)] with n hn
  rw [Real.norm_eq_abs,dotR]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem currentFades (h : Clears q D) {i : CubicSite} (hi : i ∈ D) (d : C19Neighbor) :
    Tendsto (fun n => current q n 0 i d) atTop (𝓝 0) := by
  have a : i ∈ expand D := Finset.mem_union_left _ hi
  have b : nb i d ∈ expand D :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨d,Finset.mem_univ _,rfl⟩⟩)
  have l (j) (hj : j ∈ expand D) (k) (hk : k ∈ expand D) :
      Tendsto (fun n => feed q n 0 j k) atTop (𝓝 0) := by
    simpa only [zero_add,feed,dc,dp] using
      (centeredDot (h.pulls j hj k hk).1 (h.fade j hj).1).add
      (centeredDot (h.pulls j hj k hk).2 (h.fade j hj).2)
  simpa [current] using (((l i a _ b).sub (l _ b i a)).const_mul (c19Weight d)).div_const 2

theorem pumpLedger (hq : Stage1.FreelyEvolves Wave.tick q) (i : CubicSite) (n : ℕ) :
    pump (q n) (q (n+1)) i =
      polarization (q n) (q (n+1)) i - polarization (q (n+1)) (q (n+2)) i +
      (motion q (n+1) 0 i - motion q n 0 i) - ∑ d, current q n 0 i d := by
  rw [← driftChanges,driftEq,ledger hq n 0 i,polarWork]
  ring

theorem pumpFades (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q D)
    (i : CubicSite) (hi : i ∈ D) :
    Tendsto (fun n => pump (q n) (q (n+1)) i) atTop (𝓝 0) := by
  have p := polarZero h i hi
  have k := kineticZero (h.fade i (Finset.mem_union_left _ hi))
  have l := p.sub ((tendsto_add_atTop_iff_nat 1).mpr p)
  have r := ((tendsto_add_atTop_iff_nat 1).mpr k).sub k
  have s := tendsto_finsetSum Finset.univ (fun d _ => currentFades h hi d)
  simp_rw [pumpLedger hq]
  simpa using! (l.add r).sub s

theorem changeFades (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q D) (b : ℤ) :
    Tendsto (changingMoment q b D) atTop (𝓝 0) := by
  unfold changingMoment
  simpa using! tendsto_finsetSum D (fun i hi => (pumpFades hq h i hi).const_mul (arm b i))

theorem edgeFades (h : Clears q D) (b : ℤ) :
    Tendsto (boundaryMoment q b D) atTop (𝓝 0) := by
  let S := (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter fun p => nb p.1 p.2 ∉ D
  have a (p) (hp : p ∈ S) := (currentFades h
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 p.2).const_mul
      (arm b p.1 + arm b (nb p.1 p.2))
  unfold boundaryMoment
  simpa [S] using! tendsto_finsetSum S a

end LightDeflection.Dynamic

end

/-! ## Pair Limit -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem oddTimes : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id

/-- Passing from paired to all observation lengths needs control of
the intermediate sample. This cannot be dropped for an oscillatory history. -/
theorem pairedLimit {U : ℕ → ℝ} {x : ℝ}
    (small : Tendsto (fun n => U (n + 1) - U n) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 x) ↔ Tendsto (fun k => U (2*k+1)) atTop (𝓝 x) := by
  refine ⟨fun h => h.comp oddTimes,fun h => ?_⟩
  have even : Tendsto (fun k => U (2*k+2)) atTop (𝓝 x) := by
    have r := (small.comp oddTimes).add h
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using r
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨N,a⟩ := eventually_atTop.1 (h.eventually hs)
  obtain ⟨M,b⟩ := eventually_atTop.1 (even.eventually hs)
  apply eventually_atTop.2
  refine ⟨2*(N+M)+2,fun k hk => ?_⟩
  by_cases r : k % 2 = 1
  · have eq : k = 2*(k/2)+1 := by omega
    rw [eq]; exact a _ (by omega)
  · have eq : k = 2*((k-2)/2)+2 := by omega
    rw [eq]; exact b _ (by omega)

theorem grouped (q : History) (j : CubicSite) {x : ℝ}
    (small : Tendsto (fun n => changeSum q j (n + 1) - changeSum q j n) atTop (𝓝 0)) :
    Tendsto (changeSum q j) atTop (𝓝 x) ↔
      Tendsto (fun N => ∑ k ∈ Finset.range N, residual q j k) atTop (𝓝 (x - changeSum q j 1)) := by
  rw [pairedLimit small]
  constructor
  · intro h
    apply (h.sub_const (changeSum q j 1)).congr
    intro n
    rw [accumulated,add_sub_cancel_left]
  · intro h
    have p := h.const_add (changeSum q j 1)
    rw [add_sub_cancel] at p
    exact p.congr fun n => (accumulated _ _ _).symm

end LightDeflection.Dynamic

end

/-! ## Accumulation -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem fieldLimit (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q (screen j)) (x : ℝ) :
    Tendsto (changeSum q j) atTop (𝓝 x) ↔
      Tendsto (fun N => ∑ k ∈ Finset.range N, residual q j k) atTop (𝓝 (x-changeSum q j 1)) := by
  apply grouped
  have a := (tendsto_add_atTop_iff_nat 2).mpr (changeFades hq h (lateral j))
  apply a.congr
  intro n
  rw [increment,add_sub_cancel_left]
  rfl

/-- Keep boundary and bulk together. Either one may fail to converge by itself. -/
def netPair (q : History) (j : CubicSite) (k : ℕ) :=
  boundaryMoment q (lateral j) (screen j) (2*k+3) +
  boundaryMoment q (lateral j) (screen j) (2*k+4) + 2*residual q j k

/-- Reversal threshold adjusted for the first subsequent crossing. -/
def offset (q : History) (j : CubicSite) := threshold q j - after q j 1

theorem netSum (q : History) (j : CubicSite) (N : ℕ) :
    after q j (2*N+1) = after q j 1 + ∑ k ∈ Finset.range N, netPair q j k := by
  have e : edgeSum q j (2*N+1) = edgeSum q j 1 + ∑ k ∈ Finset.range N,
      (boundaryMoment q (lateral j) (screen j) (2*k+3) +
       boundaryMoment q (lateral j) (screen j) (2*k+4)) := by
    induction N with
    | zero => simp
    | succ m ih =>
      unfold edgeSum at ih ⊢
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        Finset.sum_range_succ (n:=m)]
      ring
  rw [lateSplit,lateSplit,e,accumulated]
  simp only [netPair,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem afterSmall (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q (screen j)) :
    Tendsto (fun n => after q j (n+1)-after q j n) atTop (𝓝 0) := by
  have p := (edgeFades h (lateral j)).add ((changeFades hq h (lateral j)).const_mul 2)
  rw [mul_zero,add_zero] at p
  apply ((tendsto_add_atTop_iff_nat 2).mpr p).congr
  intro n
  rw [lateSplit,lateSplit]
  unfold changeSum edgeSum
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  ring

theorem pairedPassage (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (T : ℝ) :
    passed q (screen j) sideways T ↔
    Tendsto (fun N => ∑ k ∈ Finset.range N, netPair q j k) atTop (𝓝 (offset q j - T)) := by
  rw [departureIff t hb gone,pairedLimit (afterSmall t.free gone)]
  constructor
  · intro h
    have k := h.sub_const (after q j 1)
    rw [sub_right_comm,← offset] at k
    exact k.congr fun n => by rw [netSum,add_sub_cancel_left]
  · intro h
    have k := h.const_add (after q j 1)
    rw [offset,← add_sub_assoc,add_sub_cancel] at k
    exact k.congr fun n => (netSum q j n).symm

private theorem verdict (v : History) (D : Patch) (m p s : ℝ)
    (r : passed v D sideways (m - p)) (f : passed v D forward s) (pos : 0 < s) :
    passed v D sideways (m-p) ∧ ((m-p)/s < 0 ↔ m < p) ∧
    (m < p → ∀ᶠ N in atTop, 0 < window v D N 0 forward ∧ window v D N 0 sideways < 0) := by
  refine ⟨r,?_,fun h => (cleared v D (m-p) s r f pos (sub_neg.mpr h)).2.2⟩
  rw [div_lt_iff₀ pos,zero_mul,sub_neg]

theorem pairedDirection (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) {P S : ℝ}
    (p : Tendsto (fun N => ∑ k ∈ Finset.range N, netPair q j k) atTop (𝓝 P))
    (f : passed q (screen j) forward S) (pos : 0 < S) :
    let T := offset q j - P
    passed q (screen j) sideways T ∧
    (T/S < 0 ↔ offset q j < P) ∧
    (offset q j < P → ∀ᶠ N in atTop, 0 < window q (screen j) N 0 forward ∧
      window q (screen j) N 0 sideways < 0) := by
  apply verdict q (screen j) (offset q j) P S _ f pos
  rw [pairedPassage t hb gone,sub_sub_cancel]
  exact p

end LightDeflection.Dynamic

end

/-! ## Reduced -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

/-- Time sum of the remaining interaction moment on the screen. -/
def survivingSum (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, layerSum q j remaining n

theorem selfGone (h : ∀ i ∈ screen j, fadesAt q i) :
    Tendsto (selfMoment q j) atTop (𝓝 0) := by
  have a (i) (hi : i ∈ screen j) :
      Tendsto (fun n => arm (lateral j) i * selfPotential (q n) i) atTop (𝓝 0) := by
    have c := (h i hi).1.norm.pow 2
    have p := (h i hi).2.norm.pow 2
    have z := ((((p.const_mul 2).mul c).add (p.pow 2)).div_const 4).const_mul (arm (lateral j) i)
    simpa [selfPotential,pPower,cPower,Complex.normSq_eq_norm_sq] using z
  unfold selfMoment
  simpa using! tendsto_finsetSum (screen j) a

/-- Only component decay on the six sites is needed for this cancellation.
No rate and no summability hypothesis on the two loads individually. -/
theorem loadElimination (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (h : ∀ i ∈ screen j, fadesAt q i) :
    Tendsto (fun N => changeSum q j N - survivingSum q j N) atTop (𝓝 0) := by
  apply ((tendsto_add_atTop_iff_nat 2).mpr (selfGone h)).congr
  intro n
  rw [telescoping,startEmpty t hb,sub_zero,survivingSum,add_sub_cancel_right]

/-- Boundary sum plus twice the surviving interaction sum. -/
def reduced (q : History) (j : CubicSite) (N : ℕ) :=
  edgeSum q j N + 2 * survivingSum q j N

theorem reducedFinite (t : Starting q j s u) (hb : Bath (Stage2.history s)) (N : ℕ) :
    after q j N = reduced q j N + 2*selfMoment q j (N+2) := by
  rw [lateSplit,telescoping,startEmpty t hb,reduced,survivingSum]
  ring

theorem reducedPassage (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (T : ℝ) :
    passed q (screen j) sideways T ↔ Tendsto (reduced q j) atTop (𝓝 (threshold q j - T)) := by
  have h := selfGone (q:=q) (j:=j) (fun i hi => gone.fade i (Finset.mem_union_left _ hi))
  have z := ((tendsto_add_atTop_iff_nat 2).mpr h).const_mul 2
  rw [mul_zero] at z
  rw [departureIff t hb gone]
  constructor
  · intro p
    have a := p.sub z
    rw [sub_zero] at a
    apply a.congr
    intro n
    rw [reducedFinite t hb,add_sub_cancel_right]
  · intro p
    have a := p.add z
    rw [add_zero] at a
    exact a.congr fun n => (reducedFinite t hb n).symm

theorem netVerdict (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) {S L : ℝ} (lit : 0 < S)
    (f : passed q (screen j) forward S)
    (p : Tendsto (reduced q j) atTop (𝓝 L)) :
    let T := threshold q j - L
    passed q (screen j) sideways T ∧
    Tendsto (fun n => window q (screen j) n 0 sideways / window q (screen j) n 0 forward)
      atTop (𝓝 (T/S)) ∧ (T/S < 0 ↔ threshold q j < L) := by
  intro T
  have h : passed q (screen j) sideways T := by
    unfold T; rw [reducedPassage t hb gone,sub_sub_cancel]; exact p
  refine ⟨h,?_,?_⟩
  · unfold passed at h f
    exact h.div f lit.ne'
  · unfold T; rw [div_lt_iff₀ lit,zero_mul,sub_neg]

end LightDeflection.Dynamic

end

/-! ## All Sites -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction

/-- Balance moment with the self-potential moment removed. -/
def adjusted (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  balanceMoment q b D n - ∑ i ∈ D, arm b i * selfPotential (q n) i

/-- First moment of the remaining interaction summed over the observation window. -/
def accumulatedRest (q : History) (b : ℤ) (D : Patch) (N : ℕ) :=
  ∑ n ∈ Finset.range N, ∑ i ∈ D, arm b i * remaining (q n) (q (n+1)) i

private theorem allChanges (q : History) (b : ℤ) (D : Patch) (N : ℕ) :
    (∑ n ∈ Finset.range N, changingMoment q b D n) =
    (∑ i ∈ D, arm b i * selfPotential (q N) i) -
    (∑ i ∈ D, arm b i * selfPotential (q 0) i) + accumulatedRest q b D N := by
  let U := fun n => ∑ i ∈ D, arm b i * selfPotential (q n) i
  have step (n : ℕ) : changingMoment q b D n = U (n+1) - U n +
      ∑ i ∈ D, arm b i * remaining (q n) (q (n+1)) i := by
    simp only [changingMoment,loadSplit,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,U]
  simp_rw [step]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub U]
  rfl

/-- At every finite time the signed component-0 reading on any covering
aperture admits a test with no unknown boundary work and no decay premise. -/
theorem allSitesTest (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) (b : ℤ)
    {D : Patch} {N : ℕ} (cover : reach A N ⊆ D) :
    let R := reach A N
    let q := packet a e A c s
    window q D N 0 sideways < 0 ↔
      adjusted q b R N - adjusted q b R 0 < accumulatedRest q b R N := by
  intro R q
  rw [noOmission a e A c s cover,fieldBalance a e A c s b N]
  change 2 * (balanceMoment q b R N - balanceMoment q b R 0 -
    ∑ n ∈ Finset.range N, changingMoment q b R n) < 0 ↔ _
  rw [allChanges]
  unfold adjusted
  constructor <;> intro h <;> linarith only [h]

end LightDeflection.Dynamic

end
