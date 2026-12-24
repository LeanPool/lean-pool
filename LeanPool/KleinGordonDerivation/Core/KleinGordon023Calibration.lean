/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module
public import LeanPool.KleinGordonDerivation.Core.KleinGordon021Window

/-! # Independent spatial and temporal estimates on one coupled trajectory -/
@[expose] public section
namespace KleinGordonFormal.Calibration
open Shadow Window Filter Topology
noncomputable section

/-- The neighboring site need not be a crest or even have nonzero signal. -/
theorem offCenter {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    {g : Profile} (unit : UniformBound g 1) (x : Site) (k : WaveVector) (n : ℕ)
    (a : matchesOn g k n x) :
    Tendsto (fun b => sample h g x b n / b) (𝓝[>] 0)
      (𝓝 (tone (h ^ 2 * nativeModeEnergySq chi0 k) n * mode k 0 x)) := by
  have zero : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  cases n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    change 0 < b at hb
    simp [sample,run,seed,tone,a x (by simp) (by simp),hb.ne']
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
    rw [local_tone _ _ _ _ _ _ a] at est
    rw [Real.norm_eq_abs,div_sub' hb.ne',abs_div,abs_of_pos hb,div_le_iff₀ hb]
    convert est using 2 <;> ring

/-- Two-sample correlation normalized by the first trace power. -/
def correlation (y z : ℕ → ℝ) (n : ℕ) :=
  (y (n+1)*z (n+1) + y (n+2)*z (n+2)) / power y n

theorem rescale (y z : ℕ → ℝ) (n : ℕ) {b : ℝ} (hb : b ≠ 0) :
    correlation (fun j => y j / b) (fun j => z j / b) n = correlation y z n := by
  unfold correlation power
  simp only [div_pow, div_mul_div_comm, ← pow_two, ← add_div]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hb) _ _

/-- Response at the center of the mode patch. -/
def probe (h : ℝ) (N : ℕ) (k : WaveVector) :=
  sample h (splitProfile N k) LocalScale.probeSite

/-- Clock trace in the remote constant patch. -/
def clock (h : ℝ) (N : ℕ) (k : WaveVector) :=
  sample h (splitProfile N k) (far N)

/-- Correlation of the central probe with a shifted trace. -/
def cosReading (h : ℝ) (N : ℕ) (k : WaveVector) (n : ℕ) (b : ℝ) (x : Site) :=
  correlation (probe h N k b) (sample h (splitProfile N k) x b) n

private theorem unit (N : ℕ) (k : WaveVector) : UniformBound (splitProfile N k) 1 := by
  intro i
  unfold splitProfile
  split
  · exact Real.abs_cos_le_one _
  · norm_num

theorem spatialPhase {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (k : WaveVector) (N n : ℕ) (hn : n ≤ N) (x : Site) (hx : x.1 ≤ 1) :
    Tendsto (fun b => cosReading h N k n b x) (𝓝[>] 0) (𝓝 (Real.cos (dotSite k x))) := by
  let d := h^2*nativeModeEnergySq chi0 k
  have g (i : Site) (hi : i.1 ≤ 1) (p : ℕ) (hp : p ≤ n+2) :
      matchesOn (splitProfile N k) k p i := by
    intro y _ hy
    simp [splitProfile,show y.1 ≤ (N : ℤ)+3 by omega]
  have a (p) (hp : p ≤ n+2) := normalized_limit hh hs (unit N k) LocalScale.probeSite k p
    (g _ (by simp [LocalScale.probeSite]) p hp) (by simp [mode,dotSite,LocalScale.probeSite])
  have c (p) (hp : p ≤ n+2) := offCenter hh hs (unit N k) x k p (g x hx p hp)
  have m := a (n+1) (by omega)
  have l := a (n+2) le_rfl
  have t := ((m.mul (c (n+1) (by omega))).add (l.mul (c (n+2) le_rfl))).div
    ((m.pow 2).add (l.pow 2)) (consecutive d (n+1)).ne'
  have pos := consecutive d (n+1)
  have id : (tone d (n+1) * (tone d (n+1) * mode k 0 x) +
      tone d (n+2) * (tone d (n+2) * mode k 0 x)) /
      ((tone d (n+1))^2 + (tone d (n+2))^2) = Real.cos (dotSite k x) := by
    apply (div_eq_iff pos.ne').mpr
    simp [mode]
    ring
  rw [← id]
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact rescale (probe h N k b) (sample h (splitProfile N k) x b) n (ne_of_gt hb)

/-- Spatial estimate uses signed local samples alone. -/
def spatial (h : ℝ) (N : ℕ) (k : WaveVector) (n : ℕ) (b : ℝ) :=
  4 * (positiveBonds.map fun d =>
    (d.weight : ℝ) * (1 - cosReading h N k n b d.offset)).sum

/-- Temporal estimate uses two four-layer windows, with independent starts.
The factor 361 uses the native rest frequency squared. -/
def temporal (h : ℝ) (N : ℕ) (k : WaveVector) (n m : ℕ) (b : ℝ) :=
  361 * (reading (probe h N k b) n / reading (clock h N k b) m - 1)

theorem spatial_limit {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (k : WaveVector) (N n : ℕ) (hn : n ≤ N) :
    Tendsto (spatial h N k n) (𝓝[>] 0) (𝓝 (spaceSymbol k)) := by
  have aux (ds : List Bond) (hds : ∀ d ∈ ds, d.offset.1 ≤ 1) :
      Tendsto (fun b => (ds.map fun d =>
        (d.weight : ℝ) * (1 - cosReading h N k n b d.offset)).sum)
        (𝓝[>] 0) (𝓝 (ds.map fun d =>
          (d.weight : ℝ) * (1 - Real.cos (dotSite k d.offset))).sum) := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons,List.sum_cons]
      have t := spatialPhase hh hs k N n hn d.offset (hds d (by simp))
      exact ((tendsto_const_nhds.sub t).const_mul (d.weight : ℝ)).add
        (ih (fun y hy => hds y (by simp [hy])))
  exact (aux positiveBonds (by decide)).const_mul 4

theorem temporal_limit {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (k : WaveVector) (N n m : ℕ) (hn : n ≤ N) (hm : m ≤ N) :
    Tendsto (temporal h N k n m) (𝓝[>] 0) (𝓝 (spaceSymbol k)) := by
  have l : matchesOn (splitProfile N k) k (n+3) LocalScale.probeSite := by
    intro i _ u
    simp only [LocalScale.probeSite] at u
    simp [splitProfile, show i.1 ≤ (N : ℤ)+3 by omega]
  have r : matchesOn (splitProfile N k) (0,0,0) (m+3) (far N) := by
    intro i a _
    simp only [far] at a
    simp [splitProfile,show ¬i.1 ≤ (N : ℤ)+3 by omega,mode,dotSite]
  have p := (station hh hs (unit N k) _ _ _ l (by simp [mode,dotSite,LocalScale.probeSite])).2
  have c := (station hh hs (unit N k) _ _ _ r (by simp [mode,dotSite])).2
  rw [rest] at c
  have t := (((p.div c (by positivity)).sub_const 1).const_mul 361)
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hh.ne'),
    show 361 * (nativeModeEnergySq chi0 k / 361 - 1) = spaceSymbol k by
      norm_num [nativeModeEnergySq,chi0,square];ring] at t
  exact t

/-- Both routes agree at every pair of window starts in the finite horizon.
The four-sample denominators are positive on that very same launch. -/
theorem agreement {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (k : WaveVector) (N : ℕ) {ε : ℝ} (tol : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ n ≤ N, ∀ m ≤ N,
      0 < power (probe h N k b) n ∧ 0 < power (clock h N k b) m ∧
      0 < reading (clock h N k b) m ∧
      |spatial h N k n b - spaceSymbol k| < ε ∧
      |temporal h N k n m b - spaceSymbol k| < ε ∧
      |temporal h N k n m b - spatial h N k n b| < ε := by
  apply (eventually_all_finite (Set.finite_Iic N)).mpr
  intro n hn
  apply (eventually_all_finite (Set.finite_Iic N)).mpr
  intro m hm
  have s := spatial_limit hh hs k N n hn
  have t := temporal_limit hh hs k N n m hn hm
  filter_upwards [all_windows hh hs k N tol,Metric.tendsto_nhds.mp s (ε/2) (by positivity),
    Metric.tendsto_nhds.mp t (ε/2) (by positivity)] with b ok a c
  rw [Real.dist_eq] at a c
  exact ⟨(ok n hn).1,(ok m hm).2.1,(ok m hm).2.2.1,by linarith,by linarith,
    by linarith [abs_sub_le (temporal h N k n m b) (spaceSymbol k) (spatial h N k n b),
      abs_sub_comm (spatial h N k n b) (spaceSymbol k)]⟩

end
end KleinGordonFormal.Calibration
