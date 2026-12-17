/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19FieldSectors.Stage2.PointSource
public import LeanPool.C19Maxwell.Carrier
public import LeanPool.LatticeDiracDerivation.Core.Incident

/-! # C19 light deflection · LaunchData -/

@[expose] public section

/-! Unrestricted time evolution on the infinite C19 lattice.
Uses the incident slope from Core. The two-layer proof follows the
pattern of LeanDarkMatterDerivation/Base, without its polarization restriction. -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Values of both complex vector fields on one time layer. -/
abbrev Q := State CubicSite
/-- Site reached by one of the eighteen noncentral stencil directions. -/
abbrev nb := infiniteGeometry.neighbor
/-- Componentwise weighted C19 spatial difference on the infinite lattice. -/
def lap (f : CubicSite → C3) (i : CubicSite) : C3 :=
  fun k => scalarC19Laplacian infiniteGeometry (fun j => f j k) i
/-- Oriented area formed by χ and Ψ at a site. -/
def W (q : Q) (i : CubicSite) := wedge (q.chi i) (q.psi i)

/-- Adjoint of the wedge map with its first vector held fixed. -/
def adj (a g : C3) : C3 :=
  ![-star (a 1)*g 0-star (a 2)*g 1, star (a 0)*g 0-star (a 2)*g 2,
    star (a 0)*g 1+star (a 1)*g 2]

theorem adjoint (c p g u v : C3) :
    c3RealPair g (c3Add (wedge v p) (wedge c u)) =
      c3RealPair (adj c g) u - c3RealPair (adj p g) v := by
  simp [c3RealPair,c3Add,wedge,adj,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,
      LeanDirac.c3RealPair, LeanDirac.c3Add]
  ring

/-- Matter acceleration from the local density and spatial area difference. -/
def kickP (p c g : C3) : C3 :=
  c3Add (c3ScaleReal (-(density c + density p)) p)
    (c3ScaleReal (-2/361) (adj c g))

/-- Regulator acceleration including the restoring force and both spatial couplings. -/
def kickC (p c g l : C3) : C3 :=
  c3Add (c3ScaleReal (-(density p+3*(density c-361)^5/19^8)) c)
    (c3Add (c3ScaleReal (2/361) (adj p g)) (c3ScaleReal (-2) l))

/-- Centered second-order update for one vector from consecutive samples and acceleration. -/
def advanceRow (h : ℝ) (x y a : C3) : C3 :=
  fun j => 2*y j-x j+(h:ℂ)^2*a j

/-- Simultaneous update of both fields at every site. -/
def advance (h : ℝ) (old q : Q) : Q :=
  ⟨fun i => advanceRow h (old.psi i) (q.psi i) (kickP (q.psi i) (q.chi i) (lap (W q) i)),
   fun i => advanceRow h (old.chi i) (q.chi i)
     (kickC (q.psi i) (q.chi i) (lap (W q) i) (lap q.chi i))⟩

/-- History determined recursively by two initial layers and a fixed time step. -/
def evolve (h : ℝ) (x y : Q) : ℕ → Q
  | 0 => x
  | 1 => y
  | n+2 => advance h (evolve h x y n) (evolve h x y (n+1))

private theorem row (h : ℝ) (x y a u : C3) :
    c3RealPair (fun j => advanceRow h x y a j - 2*y j + x j) u =
      h^2 * c3RealPair a u := by
  rw [← c3_real_pair_scale_left]
  congr 1
  funext j
  unfold advanceRow c3ScaleReal LeanDirac.c3ScaleReal
  push_cast
  ring

private theorem add (x y u : C3) :
    c3RealPair (c3Add x y) u = c3RealPair x u + c3RealPair y u :=
  c3_real_pair_add_left _ _ _

theorem native (h : ℝ) (old q : Q) :
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h
      old q (advance h old q) := by
  intro i u v
  simp only [← Stage1.incident_is_native]
  have hd := v37_site_slope 19 q i u v
  dsimp only at hd
  rw [spring_empty_force_pair,adjoint] at hd
  have hw := (((density_line_hasDerivAt (q.chi i) v).sub_const ((19:ℝ)^2)).pow 6).div_const
    (4*(19:ℝ)^8)
  refine ⟨_,hd.fun_add hw,?_⟩
  have line : c3Line (q.chi i) v 0 = q.chi i := by
    funext k; simp [c3Line,
      LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  rw [line]
  simp only [advance,row,kickP,kickC,add,c3_real_pair_scale_left]
  unfold lap W
  ring

theorem free (h : ℝ) (x y : Q) : Stage1.FreelyEvolves h (evolve h x y) := by
  intro n
  rw [evolve]
  exact native h _ _

private theorem separate (a b x : C3)
    (h : ∀ u, c3RealPair (fun j => a j + x j) u = c3RealPair (fun j => b j + x j) u) :
    a=b := by
  funext j
  have r := h (fun k => if k=j then 1 else 0)
  have s := h (fun k => if k=j then Complex.I else 0)
  apply Complex.ext
  · fin_cases j <;>
      simpa [c3RealPair, Fin.sum_univ_succ, Complex.mul_re, LeanDirac.c3RealPair] using r
  · fin_cases j <;>
      simpa [c3RealPair, Fin.sum_univ_succ, Complex.mul_re, LeanDirac.c3RealPair] using s

theorem forced {h : ℝ} {q : ℕ → Q} (hq : Stage1.FreelyEvolves h q) (n : ℕ) :
    q (n+2) = advance h (q n) (q (n+1)) := by
  let a := q (n+2)
  let b := advance h (q n) (q (n+1))
  have eq (i : CubicSite) (u v : C3) :
      c3RealPair (fun j => a.psi i j-2*(q (n+1)).psi i j+(q n).psi i j) u +
      c3RealPair (fun j => a.chi i j-2*(q (n+1)).chi i j+(q n).chi i j) v =
      c3RealPair (fun j => b.psi i j-2*(q (n+1)).psi i j+(q n).psi i j) u +
      c3RealPair (fun j => b.chi i j-2*(q (n+1)).chi i j+(q n).chi i j) v := by
    obtain ⟨g,d,e⟩ := hq n i u v
    obtain ⟨g',d',e'⟩ := native h (q n) (q (n+1)) i u v
    rw [d.unique d'] at e
    dsimp [a,b]
    linarith only [e,e']
  have z (v : C3) : c3RealPair v 0 = 0 := by simp [c3RealPair,
      LeanDirac.c3RealPair]
  have ep : a.psi = b.psi := by
    funext i
    apply separate _ _ (fun j => -2*(q (n+1)).psi i j+(q n).psi i j)
    intro u
    simpa only [z,add_zero,sub_eq_add_neg,neg_mul,add_assoc] using eq i u 0
  have ec : a.chi = b.chi := by
    funext i
    apply separate _ _ (fun j => -2*(q (n+1)).chi i j+(q n).chi i j)
    intro v
    simpa only [z,zero_add,sub_eq_add_neg,neg_mul,add_assoc] using eq i 0 v
  exact congrArg₂ (fun p c => (⟨p,c⟩ : Q)) ep ec

end LightDeflection.Dynamic

end

/-! ## Crossing -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Longitudinal layer number along the launch diagonal. -/
def depth (i : CubicSite) := i 1+i 2
/-- Predecessor two layers behind a site on the same diagonal. -/
def back (i : CubicSite) := nb i 14

theorem stepDepth (i : CubicSite) (d : C19Neighbor) :
    depth (nb i d) = depth i + (c19Coord 1 d + c19Coord 2 d) := by
  unfold depth
  change i 1 + c19Coord 1 d + (i 2+c19Coord 2 d) = _
  ring

theorem bounds (d : C19Neighbor) :
    -2 ≤ c19Coord 1 d + c19Coord 2 d ∧ c19Coord 1 d + c19Coord 2 d ≤ 2 ∧
    (d ≠ 14 → -2 < c19Coord 1 d + c19Coord 2 d) := by
  revert d
  decide

theorem retreat (i : CubicSite) : depth (back i) = depth i-2 := by
  rw [back,stepDepth]
  rfl

/-- Agreement of the two fields at a single site. -/
def same (a b : Q) (i : CubicSite) := a.psi i = b.psi i ∧ a.chi i = b.chi i

theorem localLap {x y : CubicSite → C3} {i : CubicSite}
    (hi : x i = y i) (hn : ∀ d, x (nb i d) = y (nb i d)) :
    lap x i = lap y i := by
  funext k
  unfold lap scalarC19Laplacian
  exact Finset.sum_congr rfl fun d _ => by
      simp only [hi,show x (infiniteGeometry.neighbor i d) = _ from hn d]

theorem locality {a b x y : Q} {i : CubicSite} (h : ℝ) (old : same a b i)
    (now : same x y i) (around : ∀ d, same x y (nb i d)) :
    same (advance h a x) (advance h b y) i := by
  have w {j} (e : same x y j) : W x j = W y j := by rw [W,W,e.1,e.2]
  have hw := localLap (w now) (fun d => w (around d))
  have hc := localLap now.2 (fun d => (around d).2)
  simp only [same,advance,hw,hc,old.1,old.2,now.1,now.2,and_self]

/-- Splice two states, taking the first up to and including the cut layer. -/
def join (cut : ℤ) (a b : Q) : Q :=
  ⟨fun i => if depth i ≤ cut then a.psi i else b.psi i,
   fun i => if depth i ≤ cut then a.chi i else b.chi i⟩

/-- Free evolution after splicing both initial layers across the cut. -/
def cross (cut : ℤ) (a b : ℕ → Q) :=
  evolve Wave.tick (join cut (a 0) (b 0)) (join cut (a 1) (b 1))

theorem cone {cut : ℤ} {a b : ℕ → Q}
    (ha : Stage1.FreelyEvolves Wave.tick a) (hb : Stage1.FreelyEvolves Wave.tick b)
    (n : ℕ) (i : CubicSite) :
    (depth i ≤ cut-2*(n:ℤ) → same (cross cut a b (n+1)) (a (n+1)) i) ∧
    (cut+2*(n:ℤ) < depth i → same (cross cut a b (n+1)) (b (n+1)) i) := by
  have aux (m : ℕ) (j : CubicSite) :
      (depth j ≤ cut-2*((m-1:ℕ):ℤ) → same (cross cut a b m) (a m) j) ∧
      (cut+2*((m-1:ℕ):ℤ) < depth j → same (cross cut a b m) (b m) j) := by
    induction m using Nat.twoStepInduction generalizing j with
    | zero => simp [cross,evolve,same,join]; grind
    | one => simp [cross,evolve,same,join]; grind
    | more t h0 h1 =>
      have hc : Stage1.FreelyEvolves Wave.tick (cross cut a b) := free _ _ _
      rw [forced hc,forced ha,forced hb]
      constructor
      · intro h
        apply locality _ ((h0 j).1 (by omega)) ((h1 j).1 (by omega))
        intro d
        apply (h1 _).1
        rw [stepDepth]
        have := (bounds d).2.1
        omega
      · intro h
        apply locality _ ((h0 j).2 (by omega)) ((h1 j).2 (by omega))
        intro d
        apply (h1 _).2
        rw [stepDepth]
        have := (bounds d).1
        omega
  simpa using aux (n+1) i

theorem joined {k : Wave.V} (m : Wave.Mode k) (e : ℝ) (cut : ℤ) :
    ∀ᶠ s : ℝ in 𝓝 0,
    let a := Wave.history m e
    let b := Stage2.history s
    let q := cross cut a b
    Stage1.FreelyEvolves Wave.tick q ∧
    ∀ (n : ℕ) i, (depth i ≤ cut-2*(n:ℤ) → same (q (n+1)) (a (n+1)) i) ∧
      (cut+2*(n:ℤ) < depth i → same (q (n+1)) (b (n+1)) i) := by
  filter_upwards [Stage2.point_histories] with s hs
  exact ⟨free _ _ _,cone (Wave.native_wave m e) hs.1⟩

end LightDeflection.Dynamic

end

/-! ## Edge -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Both fields have support only in component two at the specified site. -/
def axial (q : Q) (i : CubicSite) :=
  q.chi i 0 = 0 ∧ q.chi i 1 = 0 ∧ q.psi i 0 = 0 ∧ q.psi i 1 = 0

theorem gravityAxial (s : ℝ) (n : ℕ) (i : CubicSite) : axial (Stage2.history s n) i := by
  simp [axial,Stage2.history,Stage2.bodyHistory,V37WeakSourceBalance.rotatingLayers,
    c3ScaleComplex,c3ScaleReal, LeanDirac.c3ScaleReal, haloDirection, basis]

theorem axialArea {q : Q} {i : CubicSite} (h : axial q i) : W q i = 0 := by
  obtain ⟨a,b,c,d⟩ := h
  funext j
  fin_cases j <;> simp [W,wedge,a,b,c,d]

theorem oneBond {x y : CubicSite → C3} {i : CubicSite}
    (hi : x i = y i) (hn : ∀ d, d ≠ 14 → x (nb i d) = y (nb i d)) (k : Fin 3) :
    lap x i k = lap y i k - (x (back i) k-y (back i) k) := by
  suffices h : lap x i k - lap y i k = - (x (back i) k-y (back i) k) by
    linear_combination h
  unfold lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single (14 : C19Neighbor)]
  · simp [hi,back, nb, c19Weight, LeanDirac.c19Weight]
  · intro d _ hd
    simp only [hi,show x (infiniteGeometry.neighbor i d) = _ from hn d hd, sub_self]
  · simp

/-- Twice the squared time step, the coefficient of transfer from the predecessor. -/
def gain : ℂ := 2*(Wave.tick:ℂ)^2

/-- Update identities at the advancing boundary relative to an axial background. -/
structure Arrival (q b : ℕ → Q) (n : ℕ) (i : CubicSite) : Prop where
  chi : (q (n+2)).chi i 0 =
    gain*((q (n+1)).chi (back i) 0 + star ((b (n+1)).psi i 2)*W (q (n+1)) (back i) 1 /361)
  psi : (q (n+2)).psi i 0 =
    -gain*star ((b (n+1)).chi i 2)*W (q (n+1)) (back i) 1 /361
  regulator : (q (n+2)).chi i 2 - (b (n+2)).chi i 2 =
    gain*((q (n+1)).chi (back i) 2 - (b (n+1)).chi (back i) 2)
  matter : (q (n+2)).psi i 2 = (b (n+2)).psi i 2

/-- Exact identities on the earliest diagonal, with all nonlinear
on-site terms retained until the unperturbed history is subtracted. -/
theorem incoming {a b : ℕ → Q} {cut : ℤ}
    (ha : Stage1.FreelyEvolves Wave.tick a) (hb : Stage1.FreelyEvolves Wave.tick b)
    (axis : ∀ n i, axial (b n) i) (n : ℕ) (i : CubicSite)
    (here : depth i = cut + 2 * ((n : ℤ) + 1)) :
    Arrival (cross cut a b) b n i := by
  let q := cross cut a b
  have hq : Stage1.FreelyEvolves Wave.tick q := free _ _ _
  have old : same (q n) (b n) i := by
    cases n with
    | zero =>
      have h : ¬ depth i ≤ cut := by omega
      simp [q,cross,evolve,same,join,h]
    | succ n => exact (cone ha hb n i).2 (by omega)
  have now : same (q (n+1)) (b (n+1)) i := (cone ha hb n i).2 (by omega)
  have other (d : C19Neighbor) (h : d ≠ 14) :
      same (q (n+1)) (b (n+1)) (nb i d) := by
    apply (cone ha hb n _).2
    rw [stepDepth]
    have := (bounds d).2.2 h
    omega
  have eq {x y : Q} {j} (h : same x y j) : W x j = W y j := by rw [W,W,h.1,h.2]
  have dw := oneBond (eq now) (fun d h => eq (other d h)) 1
  rw [axialArea (axis _ _),Pi.zero_apply,sub_zero] at dw
  have dr := oneBond now.2 (fun d h => (other d h).2)
  have a0 := (axis (n+1) (back i)).1
  have c1 := (axis (n+1) i).2.1
  have p1 := (axis (n+1) i).2.2.2
  have c0 := (axis (n+1) i).1
  have p0 := (axis (n+1) i).2.2.1
  have eh := (axis (n+2) i).1
  have ep := (axis (n+2) i).2.2.1
  change Arrival q b n i
  constructor
  · rw [← sub_zero ((q (n+2)).chi i 0),← eh,forced hq,forced hb]
    simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal,
      old.2,now.1,now.2,dw,dr,a0,p1,gain]
    ring
  · rw [← sub_zero ((q (n+2)).psi i 0),← ep,forced hq,forced hb]
    simp [advance,advanceRow,kickP,c3Add,c3ScaleReal,adj,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal,
      old.1,now.1,now.2,dw,c1,gain]
    ring
  · rw [forced hq,forced hb]
    simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,old.2,now.1,now.2,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal,
      dr,p0,p1,gain]
    ring
  · rw [forced hq,forced hb]
    simp [advance,advanceRow,kickP,c3Add,c3ScaleReal,adj,old.1,now.1,now.2,c0,c1,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]
end LightDeflection.Dynamic

end

/-! ## Beam -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Diagonal propagation direction in lattice coordinates. -/
def direction : Wave.V := ![0,1,1]

/-- Nonzero transverse amplitude and axial offset with joint squared length 361. -/
structure Launch where
  /-- Signed transverse carrier amplitude. -/
  amp : ℝ
  /-- Signed axial regulator offset. -/
  bias : ℝ
  radius : bias^2+amp^2=361
  lit : amp ≠ 0
  offset : bias ≠ 0

/-- Admissible unit-amplitude preparation. -/
def exampleLaunch : Launch :=
  ⟨1,Real.sqrt 360,by rw [Real.sq_sqrt (by norm_num)]; norm_num,one_ne_zero,by positivity⟩

/-- Linearly polarized Maxwell mode associated with the given launch. -/
def mode (a : Launch) : Wave.Mode direction where
  u := ![a.amp,0,0]
  v := 0
  bias := ![0,0,a.bias]
  transverseU := by simp [Wave.inner3,direction]
  transverseV := by simp [Wave.inner3]
  orthU := by simp [Wave.inner3]
  orthV := by simp [Wave.inner3]
  radius := by simpa [Wave.inner3,sq] using a.radius

/-- Untruncated vacuum carrier history before splicing. -/
def beam (a : Launch) (e : ℝ) := Wave.history (mode a) e

theorem launchData (a : Launch) (e : ℝ) (i : CubicSite) :
    Complex.normSq ((beam a e 1).chi i 0) = a.amp^2 ∧
    (beam a e 1).chi i 2 = (a.bias:ℂ) ∧ W (beam a e 1) i 1 = 0 := by
  have aux (θ : ℝ) : Complex.normSq (Wave.carrier (mode a) θ 0) = a.amp^2 := by
    simp [Complex.normSq_apply,Wave.carrier,Wave.profile,Wave.tangent,mode]
    linear_combination a.amp^2 * Real.sin_sq_add_cos_sq θ
  refine ⟨aux _,?_,?_⟩
  · apply Complex.ext <;> simp [beam,Wave.history,Wave.carrier,Wave.profile,Wave.tangent,mode]
  · simp [W,wedge,beam,Wave.history,c3Zero,
      LeanDirac.c3Zero]

/-- Free axial background satisfying the bounds needed for transmission. -/
structure Bath (b : ℕ → Q) : Prop where
  free : Stage1.FreelyEvolves Wave.tick b
  axis : ∀ n i, axial (b n) i
  radius : ∀ n i, 14 < ‖(b n).chi i 2‖ ∧ ‖(b n).chi i 2‖ < 16
  bound : ∀ n i, ‖(b n).psi i 2‖ < 38
  present : ∀ n i, (b n).psi i 2 ≠ 0

/-- Point-source population parameter sampled at a lattice site. -/
def pop (s : ℝ) (i : CubicSite) := population s (c19SliceKernel i) (FlatClock.L c19SliceKernel i)
/-- Point-source radius parameter evaluated on the lattice kernel. -/
def rad (s : ℝ) (i : CubicSite) := radius s (c19SliceKernel i)

theorem environment : ∀ᶠ s : ℝ in 𝓝 0, Bath (history s) ∧ ∀ n i,
    ‖(history s n).chi i 2‖ = rad s i ∧ ‖(history s n).psi i 2‖^2 = pop s i := by
  obtain ⟨M,hm,bound⟩ := c19_slice_kernel_inverse_distance_bound
  have h : 0 < M+1 := by linarith
  have hu (i : CubicSite) : |c19SliceKernel i| ≤ M+1 :=
    ((bound i).trans (div_le_self hm
        (by linarith [lattice_radius_nonnegative i]))).trans (by linarith)
  have hl (i : CubicSite) : |FlatClock.L c19SliceKernel i| ≤ M+1 := by
    rw [show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
    split <;> simp <;> linarith
  filter_upwards [point_histories,admissible h hu hl,
    Metric.ball_mem_nhds (0:ℝ) (show 0 < (1/2)/(M+1) by positivity)] with s hs ok small
  have eq (n : ℕ) (i : CubicSite) :
      ‖(history s n).chi i 2‖ = rad s i ∧ ‖(history s n).psi i 2‖^2 = pop s i := by
    have hc := infinite_clock_density 1 (1/19) K n (by norm_num) background_interior.2.2.1.le
    simp only [one_div] at hc
    have hp := infinite_clock_density _ _ _ n (ok i).2.1.le (ok i).2.2.le
    constructor
    · rw [← Real.sqrt_sq (norm_nonneg _),← Complex.normSq_eq_norm_sq]
      simp [history,bodyHistory,V37WeakSourceBalance.rotatingLayers,c3ScaleComplex,
        c3ScaleReal, LeanDirac.c3ScaleReal, haloDirection, basis,
        Complex.normSq_mul,Complex.normSq_ofReal,hc,
        ← sq,Real.sqrt_sq (ok i).1.le,rad]
    · rw [← Complex.normSq_eq_norm_sq]
      simpa [history,bodyHistory,V37WeakSourceBalance.rotatingLayers,c3ScaleComplex,
        haloDirection,basis,pop] using hp
  refine ⟨⟨hs.1,gravityAxial s,?_,?_,?_⟩,eq⟩
  · intro n i
    rw [(eq n i).1]
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_div_iff₀ h] at small
    have m : |s*c19SliceKernel i| < 1/2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)) small
    unfold rad radius
    constructor <;> linarith [(abs_lt.mp m).1,(abs_lt.mp m).2]
  · intro n i
    have hb := (ok i).2.2
    unfold V2.centeredPhaseRateSq at hb
    have hp := (ok i).2.1
    have part := pos_of_mul_pos_right hb (by positivity)
    have ea := (eq n i).2
    unfold pop at ea
    nlinarith [sq_nonneg (radius s (c19SliceKernel i))]
  · intro n i he
    have z := (eq n i).2
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at z
    exact (ok i).2.1.ne z

theorem gainNorm : ‖gain‖ = 2/361 := by
  change ‖2*((((1/19:ℝ):ℂ))^2)‖ = _
  norm_num [norm_mul,norm_pow]

theorem gainNe : gain ≠ 0 := norm_pos_iff.mp (by rw [gainNorm]; norm_num)

end LightDeflection.Dynamic

end

/-! ## Front -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Sum of component-zero magnitudes at the advancing front. -/
def size (x : Q) (i : CubicSite) := ‖x.chi i 0‖ + ‖x.psi i 0‖

/-- Nonvanishing signal and auxiliary field conditions used in the front induction. -/
structure Live (x : Q) (i : CubicSite) : Prop where
  signal : x.chi i 0 ≠ 0 ∨ x.psi i 0 ≠ 0
  reg : x.chi i 2 ≠ 0
  small : ‖x.chi i 2‖ ≤ 19
  bounded : ‖x.psi i 2‖ ≤ 38

theorem Live.area {x : Q} {i : CubicSite} (h : Live x i) :
    ‖W x i 1‖ ≤ 38*size x i := by
  change ‖x.chi i 0*x.psi i 2 - x.chi i 2*x.psi i 0‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,size]
  nlinarith [mul_le_mul_of_nonneg_left h.bounded (norm_nonneg (x.chi i 0)),
    mul_le_mul_of_nonneg_right h.small (norm_nonneg (x.psi i 0)),norm_nonneg (x.psi i 0)]

theorem transfer {q b : ℕ → Q} {n : ℕ} {i : CubicSite}
    (hb : Bath b) (t : Arrival q b n i) (h : Live (q (n + 1)) (back i)) :
    Live (q (n+2)) i ∧ size (q (n+2)) i ≤ (1/20)*size (q (n+1)) (back i) := by
  have r := hb.radius (n+1) i
  have rn : (b (n+1)).chi i 2 ≠ 0 := norm_pos_iff.mp (by linarith [r.1])
  have d : ‖(q (n+2)).chi i 2 - (b (n+2)).chi i 2‖ < 1 := by
    rw [t.regulator,norm_mul,gainNorm]
    have lim := (hb.radius (n+1) (back i)).2
    linarith [h.small,norm_sub_le ((q (n+1)).chi (back i) 2) ((b (n+1)).chi (back i) 2)]
  have r' := hb.radius (n+2) i
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · by_contra! dead
    obtain ⟨u,v⟩ := dead
    rw [t.psi] at v
    have zero : W (q (n+1)) (back i) 1 = 0 := by
      simpa [gainNe,rn] using v
    rw [t.chi,zero] at u
    have c : (q (n+1)).chi (back i) 0 = 0 := by simpa [gainNe] using u
    have p := h.signal.resolve_left (not_not.mpr c)
    simp [W,wedge,c,h.reg,p] at zero
  · intro he
    rw [he,zero_sub,norm_neg] at d
    linarith [r'.1]
  · linarith [norm_sub_norm_le ((q (n+2)).chi i 2) ((b (n+2)).chi i 2),r'.2]
  · rw [t.matter]
    exact (hb.bound _ _).le
  · rw [size,t.chi,t.psi,norm_mul,gainNorm,norm_div,norm_mul,norm_mul,norm_neg,gainNorm,norm_star]
    refine le_trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)) _) ?_
    rw [norm_div,norm_mul,norm_star]
    norm_num
    have ha := h.area
    have pw := mul_le_mul_of_nonneg_right (hb.bound (n+1) i).le
        (norm_nonneg (W (q (n+1)) (back i) 1))
    have rw' := mul_le_mul_of_nonneg_right r.2.le (norm_nonneg (W (q (n+1)) (back i) 1))
    unfold size at *
    linarith only [ha,pw,rw',norm_nonneg ((q (n+1)).chi (back i) 0),
      norm_nonneg ((q (n+1)).psi (back i) 0)]

theorem seed (a : Launch) (e : ℝ) (cut : ℤ) (b : ℕ → Q) (i : CubicSite)
    (hi : depth i = cut) :
    Live (cross cut (beam a e) b 1) i ∧ size (cross cut (beam a e) b 1) i = |a.amp| ∧
    W (cross cut (beam a e) b 1) i 1 = 0 := by
  obtain ⟨u,r,w⟩ := launchData a e i
  have en : ‖(beam a e 1).chi i 0‖ = |a.amp| := by
    rw [← Real.sqrt_sq (norm_nonneg _),← Complex.normSq_eq_norm_sq,u,Real.sqrt_sq_eq_abs]
  have pos := norm_pos_iff.mp (en.symm ▸ abs_pos.mpr a.lit : 0 < ‖(beam a e 1).chi i 0‖)
  have hb : |a.bias| ≤ 19 := by nlinarith [sq_abs a.bias,a.radius,sq_nonneg a.amp]
  have hp : (beam a e 1).psi i 0 = 0 := rfl
  have hp' : (beam a e 1).psi i 2 = 0 := rfl
  have eq : same (cross cut (beam a e) b 1) (beam a e 1) i := by simp [same,cross,evolve,join,hi]
  refine ⟨⟨Or.inl ?_,?_,?_,?_⟩,?_,?_⟩
  · rwa [eq.2]
  · simp [eq.2,r,a.offset]
  · simpa [eq.2,r] using hb
  · simp [eq.1,hp']
  · simp [size,eq.1,eq.2,en,hp]
  · rwa [W,eq.1,eq.2]

theorem front (a : Launch) (e : ℝ) (cut : ℤ) {b : ℕ → Q} (hb : Bath b)
    (n : ℕ) (i : CubicSite) (hi : depth i = cut + 2 * (n : ℤ)) :
    Live (cross cut (beam a e) b (n+1)) i ∧
    size (cross cut (beam a e) b (n+1)) i ≤ (1/20:ℝ)^n*|a.amp| := by
  induction n generalizing i with
  | zero =>
    obtain ⟨h,u,_⟩ := seed a e cut b i (by omega)
    exact ⟨h,by simp [u]⟩
  | succ n ih =>
    obtain ⟨h,sm⟩ := ih (back i) (by rw [retreat]; omega)
    have t : Arrival (cross cut (beam a e) b) b n i :=
      incoming (Wave.native_wave (mode a) e) hb.free hb.axis n i (by omega)
    obtain ⟨live,bound⟩ := transfer hb t h
    refine ⟨live,bound.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left sm (by norm_num)

end LightDeflection.Dynamic

end

/-! ## Hits -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (cut : ℤ) {b : ℕ → Q}

/-- History obtained by splicing the carrier to the chosen background. -/
def run (b : ℕ → Q) := cross cut (beam a e) b

theorem first (hb : Bath b) (i : CubicSite) (hi : depth i = cut + 2) :
    let q := run a e cut b
    (q 2).chi i 0 = gain*(beam a e 1).chi (back i) 0 ∧
    (q 2).psi i 0 = 0 ∧ (q 2).chi i 0 ≠ 0 ∧
    W (q 2) i 1 = (q 2).chi i 0 * (b 2).psi i 2 := by
  intro q
  have t : Arrival q b 0 i :=
    incoming (Wave.native_wave (mode a) e) hb.free hb.axis 0 i (by omega)
  have orig : same (q 1) (beam a e 1) (back i) := by
    simp [same,q,run,cross,evolve,join,retreat,hi]
  have hw : W (q 1) (back i) 1 = 0 :=
    (seed a e cut b (back i) (by rw [retreat]; omega)).2.2
  have v : (q 2).psi i 0 = 0 := by simpa [hw] using t.psi
  have h := (front a e cut hb 1 i (by omega)).1.signal
  refine ⟨?_,v,h.resolve_right (not_not.mpr v),?_⟩
  · simpa [hw,orig.2] using t.chi
  · simp [W,wedge,v,show (q 2).psi i 2 = _ from t.matter]

/-- The new matter component comes from the previous site's area and
the receiving regulator. Both phases are retained. -/
theorem second (hb : Bath b) (i : CubicSite) (hi : depth i = cut + 4) :
    let q := run a e cut b
    let j := back i
    let A := gain*(q 2).chi j 0
    (q 3).chi i 0 = A*(1+star ((b 2).psi i 2)*(b 2).psi j 2/361) ∧
    (q 3).psi i 0 = A*(-star ((b 2).chi i 2)*(b 2).psi j 2/361) ∧
    A ≠ 0 ∧ (q 3).psi i 0 ≠ 0 := by
  intro q j A
  have t : Arrival q b 1 i :=
    incoming (Wave.native_wave (mode a) e) hb.free hb.axis 1 i (by omega)
  obtain ⟨_,_,u,w⟩ := first a e cut hb j (by rw [show j=back i from rfl,retreat]; omega)
  have r : (b 2).chi i 2 ≠ 0 := norm_pos_iff.mp (by linarith [(hb.radius 2 i).1])
  have w' : W (q 2) (back i) 1 = (q 2).chi j 0 * (b 2).psi j 2 := w
  have v : (q 3).psi i 0 = A*(-star ((b 2).chi i 2)*(b 2).psi j 2/361) := by
    rw [show (q 3).psi i 0 = _ from t.psi,w']
    unfold A
    ring
  have lit : A ≠ 0 := mul_ne_zero gainNe u
  refine ⟨?_,v,lit,?_⟩
  · rw [show (q 3).chi i 0 = _ from t.chi,w']
    unfold A j
    ring
  · rw [v]
    simp [lit,r,hb.present]

theorem transmission :
    ∀ᶠ s : ℝ in 𝓝 0, let q := run a e cut (Stage2.history s)
      Stage1.FreelyEvolves Wave.tick q ∧
      (∀ i, depth i = cut+2 → (q 2).chi i 0 ≠ 0 ∧ (q 2).psi i 0 = 0) ∧
      (∀ i, depth i = cut+4 → (q 3).psi i 0 ≠ 0) ∧
      ∀ (n : ℕ) i, depth i = cut+2*(n:ℤ) →
        0 < size (q (n+1)) i ∧ size (q (n+1)) i ≤ (1/20:ℝ)^n*|a.amp| := by
  filter_upwards [environment] with s hs
  have hb := hs.1
  refine ⟨free _ _ _,fun i hi => ?_,fun i hi => (second a e cut hb i hi).2.2.2,?_⟩
  · have h := first a e cut hb i hi
    exact ⟨h.2.2.1,h.2.1⟩
  · intro n i hi
    obtain ⟨h,bd⟩ := front a e cut hb n i hi
    refine ⟨?_,bd⟩
    unfold size
    rcases h.signal with u | v
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr u) (norm_nonneg _)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr v)

end LightDeflection.Dynamic

end

/-! ## Packet -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Finite collection of lattice sites. -/
abbrev Patch := Finset CubicSite

/-- Zero matter and constant axial regulator of magnitude nineteen. -/
def vacuum : Q := ⟨fun _ => 0, fun _ => ![0,0,19]⟩

/-- Regulator carrier restricted to a finite patch, with vacuum outside. -/
def prepared (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) : Q :=
  ⟨fun _ => 0,fun i => if i ∈ A then (beam a e n).chi i else vacuum.chi i⟩

/-- Free history launched from two consecutive restricted carrier layers. -/
def source (a : Launch) (e : ℝ) (A : Patch) :=
  evolve Wave.tick (prepared a e A 0) (prepared a e A 1)

/-- Finite launch spliced to the point-source history at the depth cutoff. -/
def packet (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) :=
  cross c (source a e A) (Stage2.history s)

theorem launched (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) :
    Stage1.FreelyEvolves Wave.tick (packet a e A c s) := free _ _ _

theorem reverseSite (i : CubicSite) (d : C19Neighbor) :
    nb (nb i d) (c19Reverse d) = i := by
  funext j
  change i j + c19Coord j d + c19Coord j (c19Reverse d) = i j
  rw [c19_reverse_coord]
  ring

/-- Add the full stencil around every site in the patch. -/
def expand (A : Patch) := A ∪ A.biUnion fun i => Finset.univ.image (nb i)

/-- Finite support bound obtained by iterating stencil expansion. -/
def reach (A : Patch) : ℕ → Patch
  | 0 => A
  | n+1 => expand (reach A n)

theorem smaller {A : Patch} {i : CubicSite} (h : i ∉ expand A) : i ∉ A :=
  fun hi => h (Finset.mem_union_left _ hi)

theorem around {A : Patch} {i : CubicSite} (h : i ∉ expand A) (d : C19Neighbor) :
    nb i d ∉ A := by
  intro hj
  exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,hj,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,reverseSite i d⟩⟩))

theorem footprint {x y : ℕ → Q} {A : Patch}
    (hx : Stage1.FreelyEvolves Wave.tick x) (hy : Stage1.FreelyEvolves Wave.tick y)
    (start : ∀ i, i ∉ A → same (x 0) (y 0) i ∧ same (x 1) (y 1) i)
    (n : ℕ) (i : CubicSite) (h : i ∉ reach A n) :
    same (x n) (y n) i ∧ same (x (n+1)) (y (n+1)) i := by
  induction n generalizing i with
  | zero => exact start i h
  | succ n ih =>
    rw [reach] at h
    obtain ⟨u,v⟩ := ih i (smaller h)
    refine ⟨v,?_⟩
    rw [forced hx n,forced hy n]
    exact locality _ u v fun d => (ih _ (around h d)).2

theorem compact (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (h : i ∉ reach A n) :
    let x := packet a e A c s
    let y := packet a e ∅ c s
    same (x n) (y n) i ∧ same (x (n+1)) (y (n+1)) i := by
  apply footprint (launched _ _ _ _ _) (launched _ _ _ _ _) _ n i h
  intro j hj
  simp [same,packet,cross,join,source,evolve,prepared,hj]

theorem axialStep {x y : Q} (hx : ∀ i, axial x i) (hy : ∀ i, axial y i)
    (i : CubicSite) : axial (advance Wave.tick x y) i := by
  have hz : W y = 0 := funext fun j => axialArea (hy j)
  have dz : lap (0 : CubicSite → C3) i = 0 := by
    funext k
    simp [lap,scalarC19Laplacian]
  have u : lap y.chi i 0 = 0 := by
    simp [lap,scalarC19Laplacian,fun j => (hy j).1]
  have v : lap y.chi i 1 = 0 := by
    simp [lap,scalarC19Laplacian,fun j => (hy j).2.1]
  obtain ⟨a,b,c,d⟩ := hx i
  obtain ⟨f,g,h,k⟩ := hy i
  simp [axial,advance,advanceRow,kickC,kickP,c3Add,c3ScaleReal,adj,
    LeanDirac.c3Add, LeanDirac.c3ScaleReal, hz,dz,a,b,c,d,f,g,h,k,u,v]

theorem dark (a : Launch) (e : ℝ) (c : ℤ) (s : ℝ) (n : ℕ) :
    ∀ i, axial (packet a e ∅ c s n) i := by
  induction n using Nat.twoStepInduction with
  | zero | one =>
    intro i
    by_cases hi : depth i ≤ c
    · simp [axial,packet,cross,join,source,evolve,prepared,vacuum,hi]
    · simpa [packet,cross,join,source,evolve,hi,axial] using gravityAxial s _ i
  | more n h0 h1 =>
    rw [forced (launched a e ∅ c s) n]
    exact axialStep h0 h1

end LightDeflection.Dynamic

end

/-! ## Mirror -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Reflection about the impact line i₁−i₂ = b. The incoming phase depends
on i₁+i₂. The centered reflection reuses Gravity's exact kernel symmetry. -/
def mirror (b : ℤ) (i : CubicSite) : CubicSite := ![i 0,i 2+b,i 1-b]

theorem twice (b : ℤ) (i : CubicSite) : mirror b (mirror b i) = i := by
  funext k
  fin_cases k <;> simp [mirror]

theorem sameDepth (b : ℤ) (i : CubicSite) : depth (mirror b i) = depth i := by
  simp [depth,mirror]
  ring

/-- Permutation of direction labels under exchange of the transverse coordinates. -/
def turn : C19Neighbor → C19Neighbor :=
  ![0,1,4,5,2,3,10,11,12,13,6,7,8,9,14,16,15,17]

/-- Coordinate exchange as an involutive equivalence of stencil directions. -/
def flipDir : Equiv.Perm C19Neighbor :=
  ⟨turn,turn,by intro d; fin_cases d <;> rfl,by intro d; fin_cases d <;> rfl⟩

theorem keepWeight (d : C19Neighbor) : c19Weight (flipDir d) = c19Weight d := by
  fin_cases d <;> rfl

theorem mirroredNeighbor (b : ℤ) (i : CubicSite) (d : C19Neighbor) :
    mirror b (nb i d) = nb (mirror b i) (flipDir d) := by
  have e : c19Coord 0 (flipDir d) = c19Coord 0 d ∧
      c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
    revert d; decide
  have step (j : CubicSite) (m : C19Neighbor) (k : Fin 3) :
      nb j m k = j k + c19Coord k m := rfl
  funext k
  fin_cases k <;> simp [mirror,step,e.1,e.2.1,e.2.2] <;> ring

/-- Pull both vector fields back along the spatial reflection. -/
def viewed (b : ℤ) (x : Q) : Q := ⟨x.psi ∘ mirror b,x.chi ∘ mirror b⟩

theorem mirrorLap (b : ℤ) (f : CubicSite → C3) (i : CubicSite) :
    lap (f ∘ mirror b) i = lap f (mirror b i) := by
  funext k
  unfold lap scalarC19Laplacian
  apply Fintype.sum_equiv flipDir
  intro d
  simp only [Function.comp_apply,keepWeight,← show nb = infiniteGeometry.neighbor from rfl,
    mirroredNeighbor]

private theorem stateEq {x y : Q} (p : ∀ i, x.psi i = y.psi i)
    (c : ∀ i, x.chi i = y.chi i) : x = y := by
  exact congrArg₂ (fun a b => (⟨a,b⟩:Q)) (funext p) (funext c)

theorem mirrorAdvance (b : ℤ) (x y : Q) :
    advance Wave.tick (viewed b x) (viewed b y) = viewed b (advance Wave.tick x y) := by
  have w : W (viewed b y) = W y ∘ mirror b := rfl
  have hw (i : CubicSite) : lap (W (viewed b y)) i = lap (W y) (mirror b i) := by
    rw [w,mirrorLap]
  have hc (i : CubicSite) : lap (viewed b y).chi i = lap y.chi (mirror b i) := mirrorLap _ _ _
  apply stateEq <;> intro i
  · change advanceRow _ _ _ (kickP _ _ (lap (W (viewed b y)) i)) = _
    rw [hw]
    rfl
  · change advanceRow _ _ _ (kickC _ _ (lap (W (viewed b y)) i) (lap (viewed b y).chi i)) = _
    rw [hw,hc]
    rfl

/-- Image of a finite patch in the reflecting plane. -/
def reflected (b : ℤ) (A : Patch) := A.image (mirror b)

theorem flipMember (b : ℤ) (A : Patch) (i : CubicSite) :
    mirror b i ∈ reflected b A ↔ i ∈ A := by
  rw [reflected,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    rwa [← (Function.Involutive.injective (twice b)) e]
  · exact fun h => ⟨_,h,rfl⟩

theorem samePhase (a : Launch) (e : ℝ) (b : ℤ) (i : CubicSite) (n : ℕ) :
    (beam a e n).chi (mirror b i) = (beam a e n).chi i := by
  have h : LeanDirac.latticePhase (Wave.scale e direction) (mirror b i) =
      LeanDirac.latticePhase (Wave.scale e direction) i := by
    simp [LeanDirac.latticePhase,Wave.scale,direction,mirror,Fin.sum_univ_three]
    ring
  simp only [beam,Wave.history,h]

theorem gravityMirror {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0) (n : ℕ) :
    viewed b (Stage2.history s n) = Stage2.history s n := by
  have r (i : CubicSite) : rad s (mirror b i) = rad s i ∧ pop s (mirror b i) = pop s i := by
    rcases ok with rfl | rfl
    · have m : mirror 0 i = c19SwapSite 1 i := by
        funext k; fin_cases k <;> simp [mirror,c19SwapSite,c19AxisSwap]; rfl
      have h := c19_swap_laplacian 1 c19SliceKernel i
      have f : c19SliceKernel ∘ c19SwapSite 1 = c19SliceKernel := funext (c19_slice_kernel_swap 1)
      rw [f] at h
      simp only [rad,pop,m,c19_slice_kernel_swap,FlatClock.L,← h,and_self]
    · simp [rad,pop,Stage2.population,Stage2.radius]
  apply stateEq <;> intro i <;> simp only [viewed,Function.comp_apply,
      Stage2.history,Stage2.bodyHistory,
    V37WeakSourceBalance.rotatingLayers]
  · have eq := r i
    unfold rad pop at eq
    rw [eq.1,eq.2]
  · have eq := (r i).1
    unfold rad at eq
    rw [eq]

theorem packetMirror (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0) (n : ℕ) :
    packet a e A c s n = viewed b (packet a e (reflected b A) c s n) := by
  have init (m : ℕ) : join c (prepared a e A m) (Stage2.history s m) =
      viewed b (join c (prepared a e (reflected b A) m) (Stage2.history s m)) := by
    have h := gravityMirror ok m
    have hp (i : CubicSite) := congrFun (congrArg (fun x : Q => x.psi) h) i
    have hc (i : CubicSite) := congrFun (congrArg (fun x : Q => x.chi) h) i
    simp only [viewed,Function.comp_apply] at hp hc
    simp only [join,viewed,Function.comp_def,sameDepth,prepared,flipMember,samePhase,hp,hc,vacuum]
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more m u v =>
    rw [forced (launched a e A c s) m,forced (launched a e (reflected b A) c s) m,
      u,v,mirrorAdvance]

end LightDeflection.Dynamic

end

/-! ## Green Order -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Signed difference of the two coordinates in the launch plane. -/
def lateral (i : CubicSite) : ℤ := i 1-i 2
/-- Kernel value at a site minus its value at the reflected site. -/
def greenDiff (b : ℤ) (i : CubicSite) := c19SliceKernel i - c19SliceKernel (mirror b i)

theorem stepAt (i : CubicSite) (d : C19Neighbor) (k : Fin 3) :
    nb i d k = i k + c19Coord k d := rfl

theorem greenEquation {b : ℤ} (hb : 0 < b) (i : CubicSite) (hi : lateral i < b) :
    radialLaplacian infiniteGeometry (greenDiff b) i = if i = 0 then 1 else 0 := by
  have m : mirror b i ≠ 0 := by
    intro e
    have r : lateral (mirror b i) = 2*b-lateral i := by simp [lateral,mirror]; ring
    rw [e,show lateral 0 = 0 by rfl] at r
    omega
  have turnEq : radialLaplacian infiniteGeometry (c19SliceKernel ∘ mirror b) i =
      radialLaplacian infiniteGeometry c19SliceKernel (mirror b i) := by
    unfold radialLaplacian
    apply Fintype.sum_equiv flipDir
    intro d
    simp only [Function.comp_apply,normalizedWeight,keepWeight,
      ← show nb = infiniteGeometry.neighbor from rfl,mirroredNeighbor]
  rw [← c19_slice_kernel_fundamental i]
  have z := turnEq.trans (c19_slice_kernel_fundamental _)
  rw [ite_eq_right m] at z
  rw [← sub_zero (radialLaplacian infiniteGeometry c19SliceKernel i),← z]
  unfold radialLaplacian
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [greenDiff,Function.comp_apply]
  ring

private theorem crosses {b : ℤ} {i : CubicSite} (hi : lateral i < b)
    {d : C19Neighbor} (hd : b < lateral (nb i d)) : nb i d = mirror b i := by
  have r : c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
      (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) := by clear hd; revert d; decide
  simp only [lateral,stepAt] at hi hd
  have t : d = 16 := r.2 (by omega)
  subst d
  funext k
  fin_cases k <;> norm_num [mirror,stepAt,c19Coord, LeanDirac.c19Coord] <;> omega

private theorem closer (i : CubicSite) (hi : i ≠ 0) {b : ℤ}
    (hb : 0 < b) (h : lateral i < b) :
    ∃ d : C19Neighbor, lateral (nb i d) < b ∧
      (nb i d 0).natAbs+(nb i d 1).natAbs+(nb i d 2).natAbs <
        (i 0).natAbs+(i 1).natAbs+(i 2).natAbs := by
  have hn : ¬ (i 0=0 ∧ i 1=0 ∧ i 2=0) := by
    rintro ⟨u,v,w⟩; apply hi; funext k; fin_cases k <;> assumption
  unfold lateral at *
  by_cases a : i 0 > 0
  · exact ⟨1,by norm_num [stepAt,c19Coord, LeanDirac.c19Coord]; omega⟩
  by_cases a' : i 0 < 0
  · exact ⟨0,by norm_num [stepAt,c19Coord, LeanDirac.c19Coord]; omega⟩
  by_cases p : i 1 > 0
  · exact ⟨3,by norm_num [stepAt,c19Coord, LeanDirac.c19Coord]; omega⟩
  by_cases q : i 2 < 0
  · exact ⟨4,by norm_num [stepAt,c19Coord, LeanDirac.c19Coord]; omega⟩
  by_cases r : i 1 < 0
  · exact ⟨2,by norm_num [stepAt,c19Coord, LeanDirac.c19Coord]; omega⟩
  exact ⟨5,by norm_num [stepAt,c19Coord, LeanDirac.c19Coord]; omega⟩

/-- A nonpositive minimum in the open half space would propagate to
the pole. Edges crossing the boundary without touching it are mirrors. -/
private theorem noMin {b : ℤ} (hb : 0 < b) (i : CubicSite)
    (hi : lateral i < b) (neg : greenDiff b i ≤ 0)
    (low : ∀ j, lateral j < b → greenDiff b i ≤ greenDiff b j) : False := by
  have le (d : C19Neighbor) : greenDiff b i ≤ greenDiff b (nb i d) := by
    rcases lt_trichotomy (lateral (nb i d)) b with l|e|r
    · exact low _ l
    · have fixed : mirror b (nb i d) = nb i d := by
        unfold lateral at e
        funext k; fin_cases k <;> simp [mirror] <;> omega
      change greenDiff b i ≤ c19SliceKernel (nb i d)-c19SliceKernel (mirror b (nb i d))
      rw [fixed,sub_self]; exact neg
    · rw [crosses hi r,greenDiff,greenDiff,twice]
      unfold greenDiff at neg
      linarith
  have all (d : C19Neighbor) : 0 ≤ normalizedWeight d * (greenDiff b (nb i d)-greenDiff b i) :=
    mul_nonneg (by
      unfold normalizedWeight c19Weight LeanDirac.c19Weight; split <;> norm_num)
      (sub_nonneg.mpr (le d))
  have eq := greenEquation hb i hi
  have sum : (∑ d, normalizedWeight d * (greenDiff b (nb i d)-greenDiff b i)) =
      -(if i = 0 then 1 else 0) := by
    rw [← eq,radialLaplacian,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by unfold nb; ring
  by_cases origin : i = 0
  · rw [ite_eq_left origin] at sum
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun d _ => all d)]
  rw [ite_eq_right origin,neg_zero] at sum
  obtain ⟨d,inside,sm⟩ := closer i origin hb hi
  have ze := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => all d)).mp sum d (Finset.mem_univ _)
  have wt : 0 < normalizedWeight d := by
      unfold normalizedWeight c19Weight LeanDirac.c19Weight; split <;> norm_num
  have e := sub_eq_zero.mp ((mul_eq_zero.mp ze).resolve_left wt.ne')
  exact noMin hb (nb i d) inside (e.symm ▸ neg) (fun j hj => e.trans_le (low j hj))
termination_by (i 0).natAbs+(i 1).natAbs+(i 2).natAbs

theorem greenOrder {b : ℤ} (hb : 0 < b) (i : CubicSite) (hi : lateral i < b) :
    c19SliceKernel (mirror b i) < c19SliceKernel i := by
  have nonneg (j : CubicSite) (hj : lateral j < b) : 0 ≤ greenDiff b j := by
    by_contra! neg
    have m := (Function.Involutive.injective (twice b)).tendsto_cofinite
    have decay : Tendsto (greenDiff b) cofinite (𝓝 0) := by
      unfold greenDiff
      simpa [Function.comp_def] using Stage2.kernel_decay.sub (Stage2.kernel_decay.comp m)
    have small : Set.Finite {k : CubicSite | lateral k < b ∧ greenDiff b k ≤ greenDiff b j} := by
      have h := (Filter.eventually_cofinite.mp (decay.eventually (lt_mem_nhds neg)))
      exact h.subset fun k hk => not_lt.mpr hk.2
    obtain ⟨k,tmp,h⟩ := small.toFinset.exists_min_image (greenDiff b)
      ⟨j,small.mem_toFinset.mpr ⟨hj,le_rfl⟩⟩
    have hk := small.mem_toFinset.mp tmp
    apply noMin hb k hk.1 (hk.2.trans neg.le)
    intro l hl
    by_cases el : greenDiff b l ≤ greenDiff b j
    · exact h l (small.mem_toFinset.mpr ⟨hl,el⟩)
    · exact hk.2.trans (le_of_not_ge el)
  apply sub_pos.mp
  by_contra! h
  exact noMin hb i hi h (fun j hj => h.trans (nonneg j hj))

end LightDeflection.Dynamic

end

/-! ## Tip -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) {s : ℝ}

theorem packetCone (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : c + 2 * (n : ℤ) < depth i) :
    axial (packet a e A c s (n+1)) i := by
  have t : same (packet a e A c s (n+1)) (Stage2.history s (n+1)) i :=
    (cone (show Stage1.FreelyEvolves Wave.tick (source a e A) from free _ _ _)
      hb.free n i).2 hi
  rw [axial,t.1,t.2]
  exact hb.axis _ _

theorem atTip (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : depth i = c + 2 * ((n : ℤ) + 1)) :
    Arrival (packet a e A c s) (Stage2.history s) n i :=
  incoming (show Stage1.FreelyEvolves Wave.tick (source a e A) from free _ _ _)
    hb.free hb.axis n i hi

private theorem copySeed {x y : Q} {i : CubicSite} {r : ℝ}
    (h : same x y i) (l : Live y i) (u : size y i = r) : Live x i ∧ size x i ≤ r := by
  obtain ⟨a,b,c,d⟩ := l
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rwa [h.1,h.2]
  · rwa [h.2]
  · rwa [h.2]
  · rwa [h.1]
  · rw [size,h.1,h.2]
    exact u.le

theorem spot (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : depth i = c + 2 * (n : ℤ)) (lit : (back^[n]) i ∈ A) :
    Live (packet a e A c s (n+1)) i ∧
    size (packet a e A c s (n+1)) i ≤ (1/20:ℝ)^n*|a.amp| := by
  induction n generalizing i with
  | zero =>
    have hc : depth i = c := by omega
    have l : i ∈ A := lit
    obtain ⟨live,u,_⟩ := seed a e c (Stage2.history s) i hc
    have t : same (packet a e A c s 1) (run a e c (Stage2.history s) 1) i := by
      simp [same,packet,cross,run,source,evolve,join,hc,prepared,l]
      rfl
    rw [pow_zero,one_mul]
    exact copySeed t live u
  | succ n ih =>
    rw [Function.iterate_succ_apply] at lit
    obtain ⟨h,sm⟩ := ih (back i) (by rw [retreat]; omega) lit
    obtain ⟨live,bd⟩ := transfer hb (atTip a e A c hb n i (by omega)) h
    refine ⟨live,bd.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left sm (by norm_num)

theorem oldAxial (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : depth i = c + 2 * ((n : ℤ) + 1)) :
    axial (packet a e A c s n) i := by
  cases n with
  | zero =>
    have h : ¬ depth i ≤ c := by omega
    simpa [axial,packet,cross,evolve,join,h] using gravityAxial s 0 i
  | succ n => exact packetCone a e A c hb n i (by omega)

end LightDeflection.Dynamic

end
