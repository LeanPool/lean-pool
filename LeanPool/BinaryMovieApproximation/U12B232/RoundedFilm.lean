/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B232.TickClock
public import LeanPool.BinaryMovieApproximation.U12B229.MeasuredJ1

/-! Finite-coordinate rounded films converge pointwise in the
canonical J1 topology, not just in observations at fixed times. -/

@[expose] public section
namespace U12B232
open Set Filter MeasureTheory A62U12.Path U12B176 U12B206 U12B229
open scoped Topology
noncomputable section





/-- Equip the films under comparison with their native metric. -/
local instance : MetricSpace Film := nativeMetric
/-- Equip the films under comparison with the topology induced by the native metric. -/
local instance : TopologicalSpace Film := nativeTopology

theorem floor_step_regular {Y : Type*} (words : ℤ → Y) {h : ℝ} (hp : 0 < h) :
    stepRegular (fun t=>words ⌊t/h⌋) := by
  intro t
  let k : ℤ := ⌊t/h⌋
  have g := Int.floor_eq_iff.mp (show ⌊t/h⌋=k from rfl)
  have kl := (le_div_iff₀ hp).mp g.1
  have kr := (div_lt_iff₀ hp).mp g.2
  refine ⟨⟨((k:ℝ)+1)*h,kr,fun s ts sr=>?_⟩,?_⟩
  · have fs : ⌊s/h⌋=k := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hp).mpr (kl.trans ts),(div_lt_iff₀ hp).mpr sr⟩
    exact congrArg words fs
  · by_cases mid : (k:ℝ)*h<t
    · refine ⟨(k:ℝ)*h,mid,words k,fun s sl sr=>congrArg words (Int.floor_eq_iff.mpr ?_)⟩
      exact ⟨(le_div_iff₀ hp).mpr sl.le,(div_lt_iff₀ hp).mpr (sr.trans kr)⟩
    · have e : (k:ℝ)*h=t := kl.antisymm (le_of_not_gt mid)
      have lp : ((k:ℝ)-1)*h<t := by nlinarith
      refine ⟨((k:ℝ)-1)*h,lp,words (k-1),fun s sl sr=>congrArg words (Int.floor_eq_iff.mpr ?_)⟩
      push_cast
      rw [sub_add_cancel]
      exact ⟨(le_div_iff₀ hp).mpr sl.le,(div_lt_iff₀ hp).mpr (sr.trans_le e.ge)⟩

/-- Half-width of the expanding observation window at approximation level `n`. -/
def width (n : ℕ) : ℝ := n+1

/-- Lower integer tick at the negative boundary of the finite grid window. -/
def tickLo (n : ℕ) : ℤ := ⌊-width n / mesh n⌋
/-- Upper integer tick at the positive boundary of the finite grid window. -/
def tickHi (n : ℕ) : ℤ := ⌊width n / mesh n⌋

theorem ticks_ordered (n : ℕ) : tickLo n≤tickHi n :=
  Int.floor_mono ((div_le_div_iff_of_pos_right (mesh_pos n)).mpr
    (by linarith [show 0<width n by unfold width;positivity]))

/-- Finite integer index interval used by the grid approximation at level `n`. -/
abbrev GridIndex (n : ℕ) := ↥(Finset.Icc (tickLo n) (tickHi n))

/-- Clamp an integer site to the finite index interval at the specified approximation level. -/
def limitIndex (n : ℕ) (i : ℤ) : GridIndex n :=
  ⟨max (tickLo n) (min (tickHi n) i),
    Finset.mem_Icc.mpr ⟨le_max_left ..,max_le (ticks_ordered n) (min_le_left ..)⟩⟩

/-- Read the Boolean film at the grid time for a site of the finite window. -/
def fixedWord (n : ℕ) (f : Film) (i : GridIndex n) : Bool := f.val (mesh n*(i:ℤ))

/-- Decode finite samples by holding each grid value until the next tick and clamping outside
the window. -/
def gridDecode (n : ℕ) (x : GridIndex n → Bool) : Film :=
  ⟨fun t=>x (limitIndex n ⌊t/mesh n⌋),floor_step_regular (fun i=>x (limitIndex n i)) (mesh_pos n)⟩

/-- Approximate a film by sampling it on the finite grid and decoding the samples by holding
each value. -/
def rounded (n : ℕ) (f : Film) : Film := gridDecode n (fixedWord n f)

theorem rounded_read (n : ℕ) (f : Film) {t : ℝ} (l : -width n ≤ t) (u : t ≤ width n) :
    (rounded n f).val t=f.val (readTick (mesh n) t) := by
  have a : tickLo n≤⌊t/mesh n⌋ := Int.floor_mono ((div_le_div_iff_of_pos_right (mesh_pos n)).mpr l)
  have b : ⌊t/mesh n⌋≤tickHi n := Int.floor_mono ((div_le_div_iff_of_pos_right (mesh_pos n)).mpr u)
  change f.val (mesh n*((max (tickLo n) (min (tickHi n) ⌊t/mesh n⌋):ℤ):ℝ))=
    f.val (mesh n*((⌊t/mesh n⌋:ℤ):ℝ))
  rw [min_eq_right b,max_eq_right a]

theorem rounded_borel (n : ℕ) : @Measurable Film Film inferInstance (borel Film) (rounded n) := by
  have w : Measurable (fixedWord n) :=
    Measurable.of_eval fun i=>(measurable_pi_apply (mesh n*(i:ℤ))).comp measurable_subtypeVal
  let : MeasurableSpace Film := borel Film
  have d : Measurable (gridDecode n) := measurable_of_countable _
  exact d.comp w

theorem same_read_between {f : Film} {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (eq : ∀ u ∈ allJumps f a b, u ≤ s ↔ u ≤ t) :
    f.val t=f.val s := by
  by_contra h
  have ne : s≠t := fun e=>h (congrArg f.val e.symm)
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨u,hu,j⟩:=first_change_Ioc (f:=f) lt h
    have m : u∈allJumps f a b := ⟨⟨hs.1.trans_lt hu.1,hu.2.trans ht.2⟩,_,_,j⟩
    exact hu.1.not_ge ((eq u m).mpr hu.2)
  · obtain ⟨u,hu,j⟩:=first_change_Ioc (f:=f) gt (Ne.symm h)
    have m : u∈allJumps f a b := ⟨⟨ht.1.trans_lt hu.1,hu.2.trans hs.2⟩,_,_,j⟩
    exact hu.1.not_ge ((eq u m).mp hu.2)

theorem rounded_window (f : Film) {a b ε : ℝ} (ab : a < b) (ep : 0 < ε)
    (an : f ∉ breakAt a) (bn : f ∉ breakAt b) :
    ∀ᶠ n in atTop,rounded n f∈windowMatch f a b ε := by
  let S := (allJumps_finite f (a-1) (b+1)).toFinset
  have mem (t : ℝ) : t∈S↔t∈allJumps f (a-1) (b+1) := (allJumps_finite f (a-1) (b+1)).mem_toFinset
  have ha : a∉S := fun q=>an ((mem a).mp q).2
  have hb : b∉S := fun q=>bn ((mem b).mp q).2
  obtain ⟨δ,dp,clock⟩:=finite_tick_clock S ha hb ep
  have span : ∀ᶠ n in atTop,-width n≤a ∧ b≤width n := by
    obtain ⟨m,hm⟩:=exists_nat_gt (max (-a) b)
    refine eventually_atTop.mpr ⟨m,fun n hn=>?_⟩
    have le : (m:ℝ)≤n := by exact_mod_cast hn
    unfold width
    constructor <;> linarith [le_max_left (-a) b,le_max_right (-a) b]
  filter_upwards [mesh_lim.eventually (Iio_mem_nhds (lt_min dp zero_lt_one)),span] with n hn hspan
  have hp := mesh_pos n
  obtain ⟨c,ca,cb,close,all⟩:=clock (mesh n) hp ((lt_min_iff.mp hn).1)
  obtain ⟨r,hr⟩:=restrictClock c.strictMono c.continuous ab.le ca cb
  refine ⟨r,fun s=>⟨by simpa only [hr] using close s,?_⟩⟩
  have av : a≤c s := ca.ge.trans (c.monotone s.property.1)
  have vb : c s≤b := (c.monotone s.property.2).trans cb.le
  rw [hr s,rounded_read n f (hspan.1.trans av) (vb.trans hspan.2)]
  have bd := readTick_bounds hp (c s)
  refine same_read_between (a:=a-1) (b:=b+1) ⟨by linarith [s.property.1],by linarith [s.property.2]⟩
    ⟨by linarith [(lt_min_iff.mp hn).2,bd.1],by linarith [bd.2]⟩ (fun t tm=>?_)
  rw [readTick_iff hp (c s),←all t ((mem t).mpr tm),c.le_iff_le]

theorem rounded_converges (f : Film) : Tendsto (fun n=>rounded n f) atTop (𝓝 f) :=
  (native_canonical_J1 _ f).mpr fun _ _ _ ab ep an bn=>rounded_window f ab ep an bn

end
end U12B232
