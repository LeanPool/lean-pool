/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.PacketLimit
public import LeanPool.C19Wigner.Closure
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Exact matching of a finite band and its native periodic packet -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate C19Core.CoarseGraining Filter
open scoped Topology

namespace C19Wigner

noncomputable section

/-- A signed integer momentum label before reduction modulo the grid period. -/
abbrev IntegerMode := Fin 3 → ℤ

/-- The angular spacing of the real-coordinate chart for period L. -/
def gridSpacing (L : ℕ) : ℝ := 2 * Real.pi / L

/-- The native periodic label of a signed integer momentum or position. -/
def gridLabel (L : ℕ) (p : IntegerMode) : Site L := fun i => (p i : ZMod L)

/-- The real lift of a signed integer mode, with no modular reduction. -/
def realMode (p : IntegerMode) : LatticeMomentum := fun i => (p i : ℝ)

theorem gridSpacing_pos (L : ℕ) [NeZero L] : 0 < gridSpacing L :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))

/-- Negative labels use their actual signed real lift, even when the native
finite label is represented by a nonnegative residue. -/
theorem grid_character (L : ℕ) [NeZero L] (p x : IntegerMode) :
    torusChar L (gridLabel L p) (gridLabel L x) =
      unitPhase (gridSpacing L * ∑ i, (p i : ℝ) * (x i : ℝ)) := by
  change ZMod.stdAddChar (∑ i, (p i : ZMod L) * (x i : ZMod L)) = _
  have hz : ((∑ i, p i * x i : ℤ) : ZMod L) =
      ∑ i, (p i : ZMod L) * (x i : ZMod L) := by push_cast; rfl
  rw [← hz, ZMod.stdAddChar_coe]
  unfold unitPhase gridSpacing
  push_cast
  congr 1
  ring

theorem grid_modalRate (L : ℕ) [NeZero L] (p : IntegerMode) :
    modalRate L (gridLabel L p) = nativeRate (fun i => gridSpacing L * realMode p i) := by
  unfold modalRate nativeRate c19TransportSymbol
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  have hg : periodicC19Neighbor L 0 d = gridLabel L (fun i => c19Coord i d) := by
    funext i
    change 0 + (c19Coord i d : ZMod L) = _
    simp [gridLabel]
  have he := torusChar_neighbor L (gridLabel L p) 0 d
  rw [hg, AddChar.map_zero_eq_one, one_mul, grid_character] at he
  have hc : unitPhase (gridSpacing L * ∑ i, (p i : ℝ) * c19Coord i d) =
      c19Character (fun i => gridSpacing L * realMode p i) d := by
    unfold c19Character c19PhaseAngle unitPhase realMode
    rw [Finset.mul_sum]
    congr 2
    apply congrArg ((↑) : ℝ → ℂ)
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← he, hc]

/-- Every fixed finite signed band fits without aliasing once the grid
period exceeds all componentwise separations in that band. -/
theorem gridLabel_injective_of_width {ι : Type*} (p : ι → IntegerMode)
    (hp : Function.Injective p) (L : ℕ) (hw : ∀ i j d, |p i d - p j d| < (L : ℤ)) :
    Function.Injective (fun i => gridLabel L (p i)) := by
  intro i j h
  apply hp
  funext d
  have he := congrFun h d
  change (p i d : ZMod L) = (p j d : ZMod L) at he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 he
  by_contra hn
  have hne : p j d ≠ p i d := fun hh => hn hh.symm
  have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr hd)
  have hlt := hw i j d
  rw [abs_sub_comm] at hlt
  exact (not_lt_of_ge hle) hlt

variable {ι : Type*} [Fintype ι]

/-- Extend the finite list of amplitudes to the periodic grid by summing any coincident labels. -/
def insertBand (L : ℕ) (e : ι → Site L) (a : ι → ℂ) (k : Site L) : ℂ :=
  ∑ i, if k = e i then a i else 0

theorem sum_insertBand (L : ℕ) [NeZero L] (e : ι → Site L)
    (a : ι → ℂ) (f : Site L → ℂ) :
    ∑ k, f k * insertBand L e a k = ∑ i, f (e i) * a i := by
  classical
  simp_rw [insertBand, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- The spatial character of an endpoint pair in its doubled mean-momentum channel. -/
def channel (L : ℕ) [NeZero L] (x k p r : Site L) : ℂ :=
  if p + r = k+k then torusChar L (p-r) x else 0

theorem channel_norm_le (L : ℕ) [NeZero L] (x k p r : Site L) :
    ‖channel L x k p r‖ ≤ 1 := by
  unfold channel
  split <;> simp

theorem wigner_endpoint_sum (L : ℕ) [NeZero L] (ho : Odd L)
    (a : PacketMode L → ℂ) (j : Fin 2) (x k : Site L) :
    wigner L a j x k = ∑ p, ∑ r, channel L x k p r * (a (p,j) * conj (a (r,j))) := by
  classical
  let f (v : Site L × Site L) := channel L x k v.1 v.2 * (a (v.1,j) * conj (a (v.2,j)))
  change _ = ∑ p, ∑ r, f (p,r)
  rw [← Fintype.sum_prod_type f]
  have hf := Fintype.sum_equiv (endpoints L ho) (fun v => f ((endpoints L ho) v)) f (fun _ => rfl)
  rw [← hf, Fintype.sum_prod_type]
  unfold wigner coherence
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have ha (p : Site L) : (p+r)+(p-r) = p+p := by abel
  have hb (p : Site L) : (p+r)-(p-r) = r+r := by abel
  simp only [f, endpoints, Equiv.coe_fn_mk, channel, ha, hb,
    (doubling_injective L ho).eq_iff, ite_mul, zero_mul]
  simp

theorem wigner_insertBand (L : ℕ) [NeZero L] (ho : Odd L) (e : ι → Site L)
    (a : ι → ℂ) (j : Fin 2) (x k : Site L) :
    wigner L (fun m => insertBand L e a m.1) j x k =
      ∑ i, ∑ l, channel L x k (e i) (e l) * (a i * conj (a l)) := by
  classical
  rw [wigner_endpoint_sum L ho]
  simp_rw [show ∀ p r : Site L, channel L x k p r *
      (insertBand L e a p * conj (insertBand L e a r)) =
      (channel L x k p r * conj (insertBand L e a r)) * insertBand L e a p by
    intro p r; ring]
  rw [Finset.sum_comm]
  simp_rw [sum_insertBand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hc (r : Site L) : conj (insertBand L e a r) = insertBand L e (fun l => conj (a l)) r := by
    simp [insertBand, map_sum, apply_ite]
  simp_rw [hc, mul_right_comm _ _ (a i), sum_insertBand, mul_assoc]

/-- A native packet may use the same sparse band in both transverse components.
The bound applies independently to each component. -/
def gridPacket (L : ℕ) (p : ι → IntegerMode) (a : ι → ℂ) : PacketMode L → ℂ :=
  fun m => insertBand L (fun i => gridLabel L (p i)) a m.1

theorem modeAt_gridPacket (L : ℕ) (p : ι → IntegerMode) (a : ι → ℂ)
    (h : ℝ) (n : ℕ) (m : PacketMode L) :
    modeAt h (packetRates L) (gridPacket L p a) n m =
      insertBand L (fun i => gridLabel L (p i))
        (fun i => root L h (gridLabel L (p i)) ^ n * a i) m.1 := by
  unfold modeAt packetRates gridPacket insertBand root
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi <;> simp [hi]

theorem native_endpoint_power (L : ℕ) {h : ℝ} (hs : StableBand h)
    (p r : Site L) (n : ℕ) :
    root L h p ^ n * conj (root L h r ^ n) =
      unitPhase ((n : ℝ) * h * (frequency h (modalRate L p) - frequency h (modalRate L r))) := by
  rw [root_eq_exp L hs, root_eq_exp L hs, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_conj, ← Complex.exp_add]
  unfold unitPhase
  have hh (x : ℝ) : h * frequency h x = tickAngle h x := by
    unfold frequency
    field_simp [hs.1.ne']
  rw [mul_assoc, mul_sub, hh, hh]
  simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring

/-- Exact identification of the finite-band synthesis with the full native
Wigner readout from the same committed layers. -/
theorem native_grid_phasePacket (L : ℕ) [NeZero L] (ho : Odd L) {h : ℝ} (hs : StableBand h)
    (p : ι → IntegerMode) (a : ι → ℂ) (n : ℕ) (j : Fin 2) (x k : Site L) :
    wigner L (modeAt h (packetRates L) (gridPacket L p a) n) j x k =
      phasePacket a (fun i l => channel L x k (gridLabel L (p i)) (gridLabel L (p l)))
        (fun i => scaledRate h (gridSpacing L) (realMode (p i)))
        (slowTick h (gridSpacing L) n) := by
  have hf : modeAt h (packetRates L) (gridPacket L p a) n =
      fun m => insertBand L (fun i => gridLabel L (p i))
        (fun i => root L h (gridLabel L (p i)) ^ n * a i) m.1 := by
    funext m
    exact modeAt_gridPacket L p a h n m
  rw [hf]
  rw [wigner_insertBand L ho]
  unfold phasePacket
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_mul, ← starRingEnd_apply]
  rw [show ∀ u v b c d : ℂ, u * ((b*c)*(d*v)) = (u*(c*v))*(b*d) by intro u v b c d; ring,
    native_endpoint_power L hs, grid_modalRate, grid_modalRate]
  congr 2
  unfold scaledRate slowTick
  field_simp [(gridSpacing_pos L).ne']
  ring

/-- Whole finite-band comparison at every lattice site and Wigner channel,
uniformly up to slow time T. The right side is independent of x, k, and τ. -/
theorem native_wigner_packet_uniform (L : ℕ) [NeZero L] (ho : Odd L) {h : ℝ}
    (hs : StableBand h) (p : ι → IntegerMode) (a : ι → ℂ) (j : Fin 2) (x k : Site L)
    {τ T : ℝ} (ht : 0 ≤ τ) (hT : τ ≤ T) :
    ‖wigner L (modeAt h (packetRates L) (gridPacket L p a) (atTick h (gridSpacing L) τ)) j x k -
       phasePacket a (fun i l => channel L x k (gridLabel L (p i)) (gridLabel L (p l)))
         (fun i => limitRate h (realMode (p i))) τ‖ ≤
      T * bandError a (fun i => scaledRate h (gridSpacing L) (realMode (p i)))
          (fun i => limitRate h (realMode (p i))) +
        (h * gridSpacing L ^ 2) * bandTimeWeight a (fun i => limitRate h (realMode (p i))) := by
  rw [native_grid_phasePacket L ho hs]
  exact uniform_tick_packet_bound hs.1 (gridSpacing_pos L).ne' ht hT a _
    (fun i l => channel_norm_le L x k (gridLabel L (p i)) (gridLabel L (p l))) _

/-- The uniform bound tends to zero along the actual grid spacings. -/
theorem grid_packet_error_tendsto {h : ℝ} (hs : StableBand h) (p : ι → IntegerMode)
    (a : ι → ℂ) (T : ℝ) :
    Tendsto (fun L : ℕ =>
      T * bandError a (fun i => scaledRate h (gridSpacing L) (realMode (p i)))
          (fun i => limitRate h (realMode (p i))) +
        (h * gridSpacing L ^ 2) * bandTimeWeight a (fun i => limitRate h (realMode (p i))))
        atTop (𝓝 0) := by
  have hz : Tendsto gridSpacing atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hp : Tendsto gridSpacing atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have : NeZero L := ⟨by omega⟩
    exact (gridSpacing_pos L).ne'
  have hb := (bandError_tendsto hs a (fun i => realMode (p i))).comp hp
  have hε := hz.pow 2
  simpa using (tendsto_const_nhds.mul hb).add
    ((tendsto_const_nhds.mul hε).mul
      (tendsto_const_nhds (x := bandTimeWeight a (fun i => limitRate h (realMode (p i))))))

/-- For a fixed finite band the entire sampled Wigner packet approaches
the free phase-space streaming packet uniformly over the grid and slow
observation interval. The time sample is always a committed native tick. -/
theorem native_wigner_packet_converges {h : ℝ} (hs : StableBand h)
    (p : ι → IntegerMode) (a : ι → ℂ) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → Odd L →
      ∀ (j : Fin 2) (x k : Site L) (τ : ℝ), 0 ≤ τ → τ ≤ T →
        ‖wigner L (modeAt h (packetRates L) (gridPacket L p a)
            (atTick h (gridSpacing L) τ)) j x k -
          phasePacket a (fun i l => channel L x k (gridLabel L (p i)) (gridLabel L (p l)))
            (fun i => limitRate h (realMode (p i))) τ‖ < η := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 ((grid_packet_error_tendsto hs p a T).eventually (Iio_mem_nhds hη))
  exact ⟨N, fun L _ hL ho j x k τ ht hT =>
    (native_wigner_packet_uniform L ho hs p a j x k ht hT).trans_lt (hN L hL)⟩

/-- Doubled mean momentum labels avoid half-integer conventions on the real
torus. The actual mean momentum represented by `s` is `s/2`. -/
def continuumChannel (p r s : IntegerMode) (y : LatticeMomentum) : ℂ :=
  if p+r = s then unitPhase (momentumDot (realMode (p-r)) y) else 0

theorem unitPhase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x * unitPhase y := by
  simp only [unitPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The limiting packet is an exact shear in phase space. The plus sign in
the translated argument follows the native positive time exponent. -/
theorem continuum_packet_shear (h : ℝ) (p : ι → IntegerMode) (a : ι → ℂ)
    (s : IntegerMode) (y : LatticeMomentum) (t : ℝ) :
    phasePacket a (fun i j => continuumChannel (p i) (p j) s y)
        (fun i => limitRate h (realMode (p i))) t =
      ∑ i, ∑ j, continuumChannel (p i) (p j) s
        (fun d => y d + t * kineticCoefficient h * realMode s d) * (a i * star (a j)) := by
  classical
  unfold phasePacket
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold continuumChannel
  split_ifs with he
  · have hm (d : Fin 3) : realMode s d = realMode (p i) d + realMode (p j) d := by
      rw [← he]
      simp [realMode]
    have ha : momentumDot (realMode (p i - p j))
          (fun d => y d + t * kineticCoefficient h * realMode s d) =
        momentumDot (realMode (p i - p j)) y +
          t * (limitRate h (realMode (p i)) - limitRate h (realMode (p j))) := by
      unfold momentumDot limitRate momentumSq
      simp only [hm, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      simp only [realMode, Pi.sub_apply, Int.cast_sub]
      ring
    dsimp only
    rw [ite_eq_left he, ha, unitPhase_add]
    ring
  · simp [he]

/-- At grid points, the continuum channel and the native channel are the
same when the doubled mean label lies within the stated alias-free window. -/
theorem channel_eq_continuum (L : ℕ) [NeZero L] (ho : Odd L)
    (p r s x : IntegerMode) (hw : ∀ d, |p d + r d - s d| < (L : ℤ)) :
    channel L (gridLabel L x) (halve L ho (gridLabel L s)) (gridLabel L p) (gridLabel L r) =
      continuumChannel p r s (fun d => gridSpacing L * realMode x d) := by
  classical
  unfold channel continuumChannel
  rw [double_halve]
  have he : gridLabel L p + gridLabel L r = gridLabel L s ↔ p+r = s := by
    constructor
    · intro he
      funext d
      have h := congrFun he d
      change (p d : ZMod L) + (r d : ZMod L) = (s d : ZMod L) at h
      rw [← Int.cast_add] at h
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
      change p d + r d = s d
      by_contra hn
      have hne : s d ≠ p d + r d := fun hh => hn hh.symm
      have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr hd)
      exact (not_lt_of_ge hle) (by rw [abs_sub_comm]; exact hw d)
    · intro he
      rw [← he]
      funext d
      change _ = ((p d + r d : ℤ) : ZMod L)
      simp [gridLabel]
  simp only [he]
  split_ifs <;> try rfl
  rw [show gridLabel L p - gridLabel L r = gridLabel L (p-r) by
    funext d
    exact (Int.cast_sub (p d) (r d)).symm, grid_character]
  unfold momentumDot
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  unfold realMode
  ring

/-- The uniform estimate can be read directly against the translated
real-coordinate packet, using a doubled integer mean label. -/
theorem native_wigner_sampled_shear (L : ℕ) [NeZero L] (ho : Odd L) {h : ℝ}
    (hs : StableBand h) (p : ι → IntegerMode) (a : ι → ℂ) (j : Fin 2) (x s : IntegerMode)
    (hw : ∀ i l d, |p i d + p l d - s d| < (L : ℤ))
    {τ T : ℝ} (ht : 0 ≤ τ) (hT : τ ≤ T) :
    ‖wigner L (modeAt h (packetRates L) (gridPacket L p a) (atTick h (gridSpacing L) τ))
        j (gridLabel L x) (halve L ho (gridLabel L s)) -
      (∑ i, ∑ l, continuumChannel (p i) (p l) s
        (fun d => gridSpacing L * realMode x d + τ * kineticCoefficient h * realMode s d) *
          (a i * star (a l)))‖ ≤
      T * bandError a (fun i => scaledRate h (gridSpacing L) (realMode (p i)))
          (fun i => limitRate h (realMode (p i))) +
        (h * gridSpacing L ^ 2) * bandTimeWeight a (fun i => limitRate h (realMode (p i))) := by
  rw [← continuum_packet_shear]
  have hb := native_wigner_packet_uniform L ho hs p a j (gridLabel L x)
    (halve L ho (gridLabel L s)) ht hT
  simpa only [channel_eq_continuum L ho _ _ _ _ (hw _ _)] using hb

end
end C19Wigner
