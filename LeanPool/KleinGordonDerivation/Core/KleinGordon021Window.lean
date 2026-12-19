/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module
public import LeanPool.KleinGordonDerivation.Core.KleinGordon020SmallData
public import LeanPool.KleinGordonDerivation.Core.KleinGordon019LocalScale

/-! # A multi-layer material comparison on a single nonlinear history -/
@[expose] public section
namespace KleinGordonFormal.Window
open Shadow Filter Topology
noncomputable section

/-- Scale the launch pattern while keeping the initial radius uniform. -/
def seed (g : Profile) (b : ℝ) : Pair := ⟨fun i => b * g i, fun _ => 19⟩

/-- Matter value at a given site and layer of the repeated launch. -/
def sample (h : ℝ) (g : Profile) (x : Site) (b : ℝ) (n : ℕ) :=
  (run h (seed g b) (seed g b) n).p x

theorem legal (h : ℝ) (g : Profile) (b : ℝ) (n : ℕ) :
    let q := fun j => embed (run h (seed g b) (seed g b) j)
    nativeUpdate h (q n) (q (n+1)) (q (n+2)) := run_native _ _ _ _

/-- Scalar mode recurrence with two initial unit values. -/
def tone (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => (2 - d) * tone d (n + 1) - tone d n

/-- Continuation cannot have two consecutive zeros, even at a node. -/
theorem consecutive (d : ℝ) (n : ℕ) : 0 < (tone d n) ^ 2 + (tone d (n + 1)) ^ 2 := by
  induction n with
  | zero => norm_num [tone]
  | succ n ih =>
    change 0 < (tone d (n+1))^2 + (tone d (n+2))^2
    by_cases a : tone d (n+1) = 0
    · rw [a,tone,a]
      rw [a] at ih
      nlinarith
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)

private theorem scaled (u : Profile) (c : ℝ) (x : Site) :
    scalarForce chi0 (fun i => c * u i) x = c * scalarForce chi0 u x := by
  have aux (bs : List Bond) :
      (bs.map fun b => (b.weight : ℝ) * (c*u (shift x b) - c*u x)).sum =
      c * (bs.map fun b => (b.weight : ℝ) * (u (shift x b) - u x)).sum := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [scalarForce,aux,scalarForce]
  ring

/-- Agreement with an axial mode throughout a finite slab. -/
def matchesOn (g : Profile) (k : WaveVector) (n : ℕ) (x : Site) :=
  ∀ i : Site, x.1 - n ≤ i.1 → i.1 ≤ x.1 + n → g i = mode k 0 i

/-- The tangent at the station only needs the initial strip reachable
by C19. Neither patch needs a boundary prescription. -/
theorem local_tone (g : Profile) (k : WaveVector) (h b : ℝ) (n : ℕ)
    (x : Site) (a : matchesOn g k n x) :
    tangent h (seed g b) (seed g b) n x =
      (b * tone (h ^ 2 * nativeModeEnergySq chi0 k) n) * mode k 0 x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [tangent,seed,tone,a x (by simp) (by simp)]
  | one => simp [tangent,seed,tone,a x (by omega) (by omega)]
  | more n ih jh =>
    have left : matchesOn g k n x := fun i l u => a i (by omega) (by omega)
    have mid : matchesOn g k (n+1) x := fun i l u => a i (by omega) (by omega)
    have edge : ∀ t ∈ directedBonds, -1 ≤ t.offset.1 ∧ t.offset.1 ≤ 1 := by decide
    have side (t) (ht : t ∈ directedBonds) : matchesOn g k (n+1) (shift x t) := by
      have := edge t ht
      intro i l u
      simp only [shift] at l u
      exact a i (by omega) (by omega)
    let c := b*tone (h^2*nativeModeEnergySq chi0 k) (n+1)
    have force : scalarForce chi0 (tangent h (seed g b) (seed g b) (n+1)) x =
        scalarForce chi0 (fun i => c*mode k 0 i) x := by
      unfold scalarForce
      rw [jh x mid]
      have eq := List.map_congr_left (l := directedBonds)
        (f := fun t : Bond => (t.weight : ℝ)*(tangent h (seed g b) (seed g b) (n+1)
          (shift x t) - c*mode k 0 x))
        (g := fun t : Bond => (t.weight : ℝ)*(c*mode k 0 (shift x t) - c*mode k 0 x))
        (by intro t ht; rw [jh _ (side t ht)])
      rw [eq]
    rw [tangent,scalarNext,force,scaled,native_mode_force,ih x left,jh x mid,tone.eq_3]
    unfold c
    ring

theorem normalized_limit {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    {g : Profile} (unit : UniformBound g 1) (x : Site) (k : WaveVector) (n : ℕ)
    (a : matchesOn g k n x) (crest : mode k 0 x = 1) :
    Tendsto (fun b => sample h g x b n / b) (𝓝[>] 0)
      (𝓝 (tone (h ^ 2 * nativeModeEnergySq chi0 k) n)) := by
  have zero : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  cases n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    change 0 < b at hb
    simp [sample,run,seed,tone,a x (by simp) (by simp),crest,hb.ne']
  | succ n =>
    let C := Real.exp (72*(n*h))
    have bound : ∀ᶠ b in 𝓝[>] (0 : ℝ), b*C < 1 :=
      (zero.mul_const C).eventually (gt_mem_nhds (by simp))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun b => norm_nonneg _)
      (g := fun b => b^2*C^3) ?_ (by simpa using (zero.pow 2).mul_const (C^3))
    filter_upwards [self_mem_nhdsWithin,bound] with b hb smallB
    change 0 < b at hb
    have init : small h (seed g b) (seed g b) b := by
      have p : UniformBound (seed g b).p b := by
        intro i
        simp only [seed,abs_mul,abs_of_pos hb]
        simpa using mul_le_mul_of_nonneg_left (unit i) hb.le
      refine ⟨⟨p, ?_⟩, ?_⟩
      · intro i
        simp only [sub_self, zero_div, abs_zero]
        positivity
      · simp only [size, UniformBound, seed, sub_self, zero_div, abs_zero]
        exact ⟨fun _ => by positivity, fun _ => by positivity⟩
    have est := (launch_bound hh hs init n smallB.le).2.1 x
    change |sample h g x b (n+1) - tangent h (seed g b) (seed g b) (n+1) x| ≤
      (b*C)^3 at est
    rw [local_tone _ _ _ _ _ _ a,crest,mul_one] at est
    rw [Real.norm_eq_abs,div_sub' hb.ne',abs_div,abs_of_pos hb,div_le_iff₀ hb]
    convert est using 2
    ring

/-- Pair successive centered curvatures to avoid dividing by a single
sample at a zero crossing. Each window uses four actual sample values. -/
def power (y : ℕ → ℝ) (n : ℕ) := (y (n + 1)) ^ 2 + (y (n + 2)) ^ 2

/-- Power-weighted sum of two successive second differences. -/
def numerator (y : ℕ → ℝ) (n : ℕ) :=
  (2*y (n+1) - y n - y (n+2))*y (n+1) +
  (2*y (n+2) - y (n+1) - y (n+3))*y (n+2)

/-- Normalized two-window estimate of the mode coefficient. -/
def reading (y : ℕ → ℝ) (n : ℕ) := numerator y n / power y n

theorem cancel (y : ℕ → ℝ) (n : ℕ) {b : ℝ} (hb : b ≠ 0) :
    reading (fun j => y j / b) n = reading y n := by
  have num : numerator (fun j => y j / b) n = numerator y n / b^2 := by
    unfold numerator
    field_simp
  have den : power (fun j => y j / b) n = power y n / b^2 := by
    simp [power,div_pow,add_div]
  rw [reading,num,den,div_div_div_cancel_right₀ (pow_ne_zero 2 hb)]
  rfl

theorem tone_reading (d : ℝ) (n : ℕ) : reading (tone d) n = d := by
  have eq : numerator (tone d) n = d * power (tone d) n := by
    unfold numerator power
    rw [tone.eq_3 _ (n+1),tone.eq_3 _ n]
    ring
  rw [reading,eq]
  exact mul_div_cancel_right₀ _ (show 0 < power (tone d) n from consecutive d (n+1)).ne'

theorem station {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    {g : Profile} (unit : UniformBound g 1) (x : Site) (k : WaveVector) (n : ℕ)
    (a : matchesOn g k (n + 3) x) (crest : mode k 0 x = 1) :
    (∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < power (sample h g x b) n) ∧
    Tendsto (fun b => reading (sample h g x b) n) (𝓝[>] 0)
      (𝓝 (h ^ 2 * nativeModeEnergySq chi0 k)) := by
  let d := h^2*nativeModeEnergySq chi0 k
  let y := fun b j => sample h g x b j / b
  have t (j : ℕ) (hj : j ≤ n+3) :
      Tendsto (fun b => y b j) (𝓝[>] 0) (𝓝 (tone d j)) := by
    apply normalized_limit hh hs unit x k j _ crest
    exact fun i l u => a i (by omega) (by omega)
  have t0 := t n (by omega)
  have t1 := t (n+1) (by omega)
  have t2 := t (n+2) (by omega)
  have t3 := t (n+3) le_rfl
  have den : Tendsto (fun b => power (y b) n) (𝓝[>] 0) (𝓝 (power (tone d) n)) :=
    (t1.pow 2).add (t2.pow 2)
  have num : Tendsto (fun b => numerator (y b) n) (𝓝[>] 0) (𝓝 (numerator (tone d) n)) :=
    ((((t1.const_mul 2).sub t0).sub t2).mul t1).add ((((t2.const_mul 2).sub t1).sub t3).mul t2)
  have pos : 0 < power (tone d) n := consecutive d (n+1)
  constructor
  · filter_upwards [den.eventually (lt_mem_nhds pos),self_mem_nhdsWithin] with b ok hb
    change 0 < b at hb
    have eq : power (y b) n = power (sample h g x b) n / b^2 := by
      simp [power,y,div_pow,add_div]
    rw [eq] at ok
    exact (div_pos_iff_of_pos_right (by positivity : 0 < b^2)).mp ok
  · have lim : Tendsto (fun b => reading (y b) n) (𝓝[>] 0) (𝓝 (reading (tone d) n)) :=
      num.div den pos.ne'
    rw [tone_reading] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact cancel _ _ (show 0 < b from hb).ne'

/-- Mode and constant patches separated along the first axis. -/
def splitProfile (N : ℕ) (k : WaveVector) (x : Site) :=
  if x.1 ≤ (N : ℤ)+3 then mode k 0 x else 1

/-- Sampling site inside the constant patch. -/
def far (N : ℕ) : Site := (2 * (N : ℤ) + 7, 0, 0)

theorem rest : nativeModeEnergySq chi0 (0, 0, 0) = 361 := by
  have z (bs : List Bond) :
      (bs.map fun b => (b.weight : ℝ) * (1 - Real.cos (dotSite (0,0,0) b.offset))).sum = 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.map_cons,List.sum_cons,ih]; simp [dotSite]
  rw [nativeModeEnergySq,spaceSymbol,z]
  norm_num [square,chi0]

/-- The same launch works at every window through N. A nonzero common
step cancels in the limiting ratio. The proof also checks both local
powers and the reference reading before any division is interpreted. -/
theorem comparison {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (k : WaveVector) (N n : ℕ) (hn : n ≤ N) :
    let p := sample h (splitProfile N k) LocalScale.probeSite
    let r := sample h (splitProfile N k) (far N)
    (∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < power (p b) n ∧ 0 < power (r b) n ∧ 0 < reading (r b) n) ∧
    Tendsto (fun b => reading (p b) n / reading (r b) n)
      (𝓝[>] 0) (𝓝 (nativeModeEnergySq chi0 k / 361)) := by
  intro p r
  have unit : UniformBound (splitProfile N k) 1 := by
    intro i
    unfold splitProfile
    split
    · exact Real.abs_cos_le_one _
    · norm_num
  have l : matchesOn (splitProfile N k) k (n+3) LocalScale.probeSite := by
    intro i _ u
    simp only [LocalScale.probeSite] at u
    exact ite_eq_left (by omega)
  have m : matchesOn (splitProfile N k) (0,0,0) (n+3) (far N) := by
    intro i a _
    simp only [far] at a
    simp [splitProfile,show ¬i.1 ≤ (N : ℤ)+3 by omega,mode,dotSite]
  obtain ⟨lp,lt⟩ := station hh hs unit _ _ _ l (by simp [mode,dotSite,LocalScale.probeSite])
  obtain ⟨mp,mt⟩ := station hh hs unit _ _ _ m (by simp [mode,dotSite])
  rw [rest] at mt
  have pos : 0 < h^2*361 := by positivity
  refine ⟨lp.and (mp.and (mt.eventually (lt_mem_nhds pos))),?_⟩
  have ratio := lt.div mt pos.ne'
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hh.ne')] at ratio
  exact ratio

/-- Choose the launch once for the whole finite list of readings.
The amplitude may depend on the horizon and the desired accuracy. -/
theorem all_windows {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (k : WaveVector) (N : ℕ) {ε : ℝ} (tol : 0 < ε) :
    let p := sample h (splitProfile N k) LocalScale.probeSite
    let r := sample h (splitProfile N k) (far N)
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ n ≤ N,
      0 < power (p b) n ∧ 0 < power (r b) n ∧ 0 < reading (r b) n ∧
      |reading (p b) n / reading (r b) n - nativeModeEnergySq chi0 k / 361| < ε := by
  intro p r
  apply (eventually_all_finite (Set.finite_Iic N)).mpr
  intro n hn
  obtain ⟨ok,lim⟩ := comparison hh hs k N n hn
  filter_upwards [ok,Metric.tendsto_nhds.mp lim ε tol] with b good close
  rw [Real.dist_eq] at close
  exact ⟨good.1,good.2.1,good.2.2,close⟩

end
end KleinGordonFormal.Window
