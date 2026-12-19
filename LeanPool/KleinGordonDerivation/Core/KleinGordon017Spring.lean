/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module
public import LeanPool.KleinGordonDerivation.Core.KleinGordon003LatticeDispersion

/-! # Direct spring response in the transverse chi direction

Use the same two independent nilpotent variations as Stage 2. Keep both
directions of the spring and test against every component of the two fields.
-/
@[expose] public section
namespace KleinGordonFormal.Spring
noncomputable section
open TrivSqZeroExt

/-- Pure chi polarization along the second component. -/
def chiPolar (z : ℝ × ℝ) : Cell ℝ := ⟨C3.zero, ⟨(0, 0), z, (0, 0)⟩⟩

/-- Density-dependent coefficient of the radial restoring term. -/
def shiftSq (r : ℝ) := 3 * (square r - square chi0) ^ 5 / chi0 ^ 8

/-- Polarized acceleration including the local shift and directed spring. -/
def springForce (r : ℝ) (f : Site → ℝ) (x : Site) :=
  -shiftSq r * f x +
    2 * (directedBonds.map fun b => (b.weight : ℝ) * (f (shift x b) - f x)).sum

private def mixedCenter (r : ℝ) (z : ℝ × ℝ) (test : Cell ℝ) :
    Cell (Dual (Dual ℝ)) :=
  jetCell (jetCell (vacuumCell r) (chiPolar z)) (constantCell test)

private def mixedNeighbor (r : ℝ) (z : ℝ × ℝ) :
    Cell (Dual (Dual ℝ)) :=
  constantCell (jetCell (vacuumCell r) (chiPolar z))

private abbrev liftReal : ℝ →+* Dual (Dual ℝ) :=
  (inlHom (Dual ℝ) (Dual ℝ)).comp (inlHom ℝ ℝ)

private theorem onsite_tangent (r : ℝ) (z : ℝ × ℝ) (test : Cell ℝ) :
    (onsite liftReal (mixedCenter r z test)).snd.snd =
      shiftSq r * (z.1 * test.chi.b.1 + z.2 * test.chi.b.2) := by
  unfold shiftSq
  simp only [onsite, liftReal, chi0, one_div, mul_inv_rev, RingHom.comp_apply,
    inlHom_apply, inl_mul, rho, pairNorm, square, mixedCenter, jetCell, jetVec,
    C3.zip, vacuumCell, C3.zero, chiPolar, constantCell, Cell.zero, snd_add,
    snd_mul, fst_mul, fst_inl, snd_pow, fst_sub, fst_add, dual_pair_fst,
    Nat.pred_eq_sub_one, Nat.add_one_sub_one, snd_sub, dual_pair_snd, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, snd_inl, mul_zero,
    smul_zero, add_zero, sub_zero, nsmul_eq_mul, Nat.cast_ofNat, fst_pow,
    MulOpposite.op_pow, MulOpposite.op_sub, MulOpposite.op_add,
    MulOpposite.op_mul, MulOpposite.unop_add, MulOpposite.unop_mul, smul_add,
    MulOpposite.op_zero, zero_mul, MulOpposite.op_ofNat, sub_self,
    MulOpposite.unop_pow, MulOpposite.unop_sub, MulOpposite.unop_ofNat,
    zero_add, MulOpposite.op_inv, zero_smul]
  have hSix : (6 : Dual ℝ).snd = 0 := rfl
  have firstSix : (6 : Dual ℝ).fst = 6 := rfl
  rw [hSix, firstSix]
  ring

private theorem bond_tangent (r : ℝ) (b : Bond) (z w : ℝ × ℝ) (test : Cell ℝ) :
    (bondEnergy liftReal b (mixedCenter r z test) (mixedNeighbor r w)).snd.snd =
      0 := by
  simp [bondEnergy, liftReal, mixedCenter, mixedNeighbor, constantCell,
    jetCell, jetVec, C3.zip, C3.sub, vacuumCell, chiPolar, Cell.zero,
    C3.zero, square, rho, pairNorm, cross, cmul, csub, RingHom.comp_apply, chi0]

private theorem spring (r : ℝ) (b : Bond) (z w : ℝ × ℝ)
    (test : Cell ℝ) :
    (chiSpringEnergy liftReal b (mixedCenter r z test)
      (mixedNeighbor r w)).snd.snd =
      (b.weight : ℝ) * ((z.1 - w.1) * test.chi.b.1 + (z.2 - w.2) * test.chi.b.2) := by
  simp [chiSpringEnergy, liftReal, mixedCenter, mixedNeighbor, constantCell,
    jetCell, jetVec, C3.zip, C3.sub, vacuumCell, chiPolar, Cell.zero,
    C3.zero, square, rho, pairNorm, RingHom.comp_apply]
  ring

private theorem sum_force_pairing (bs : List Bond) (u : Site → ℝ × ℝ)
    (x : Site) (test : Cell ℝ) :
    (bs.map fun b => (2 * (b.weight : ℝ) *
      (((u x).1 - (u (shift x b)).1) * test.chi.b.1 +
        ((u x).2 - (u (shift x b)).2) * test.chi.b.2))).sum =
      -2 *
      ((bs.map fun b => (b.weight : ℝ) * ((u (shift x b)).1 - (u x).1)).sum * test.chi.b.1 +
       (bs.map fun b => (b.weight : ℝ) * ((u (shift x b)).2 - (u x).2)).sum * test.chi.b.2) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem spring_tangent (r : ℝ) (u : Site → ℝ × ℝ) :
    tangentAcceleration (fun _ => vacuumCell r) (chiPolar ∘ u)
      (fun x => chiPolar (springForce r (fun y => (u y).1) x,
        springForce r (fun y => (u y).2) x)) := by
  intro x test
  change cellPairing (chiPolar _) test =
    -(onsite liftReal (mixedCenter r (u x) test) +
      (directedBonds.map fun b =>
        bondEnergy liftReal b (mixedCenter r (u x) test) (mixedNeighbor r (u (shift x b))) +
        bondEnergy liftReal b (mixedNeighbor r (u (shift x b))) (mixedCenter r (u x) test) +
        chiSpringEnergy liftReal b (mixedCenter r (u x) test)
          (mixedNeighbor r (u (shift x b))) +
        chiSpringEnergy liftReal b (mixedNeighbor r (u (shift x b)))
          (mixedCenter r (u x) test)).sum).snd.snd
  simp only [TrivSqZeroExt.snd_add, snd_sum_eq, List.map_map, Function.comp_def,
    bondEnergy_swap _ _ (mixedNeighbor _ _), bond_tangent,
    chiSpringEnergy_swap _ _ (mixedNeighbor _ _), spring,
    onsite_tangent, add_zero, zero_add]
  simp only [← two_mul, ← mul_assoc]
  rw [sum_force_pairing]
  simp [cellPairing, chiPolar, C3.zero, springForce]
  ring

/-- Explicit next scalar layer of the centered tangent recurrence. -/
def springNext (r dt : ℝ) (prev cur : Site → ℝ) (x : Site) : ℝ :=
  2 * cur x - prev x + dt^2 * springForce r cur x

theorem spring_update (r dt : ℝ) (p q : Site → ℝ × ℝ) :
    tangentUpdate (fun _ => vacuumCell r) dt (chiPolar ∘ p) (chiPolar ∘ q)
      (fun x => chiPolar (springNext r dt (fun y => (p y).1) (fun y => (q y).1) x,
        springNext r dt (fun y => (p y).2) (fun y => (q y).2) x)) := by
  refine ⟨_, spring_tangent r q, ?_⟩
  intro x
  simp [centeredCell, chiPolar, C3.zero, C3.zip, springNext]

theorem spring_mode (r : ℝ) (k : WaveVector) (phase : ℝ) (s : Site) :
    springForce r (mode k phase) s = -(shiftSq r + spaceSymbol k) * mode k phase s := by
  have hm := native_mode_force chi0 k phase s
  norm_num [scalarForce, nativeModeEnergySq, square, chi0] at hm
  unfold springForce
  linear_combination hm

theorem residual (r dt omega : ℝ) (k : WaveVector) (phase : ℝ) (s : Site) :
    springNext r dt (mode k (phase + dt * omega)) (mode k phase) s -
        mode k (phase - dt * omega) s =
      (timeSymbol dt omega - dt ^ 2 * (shiftSq r + spaceSymbol k)) * mode k phase s := by
  have e := exact_mode_residual chi0 dt omega k phase s
  rw [scalarNext, native_mode_force] at e
  rw [springNext,spring_mode]
  linear_combination e

theorem spring_dispersion (r dt omega : ℝ) (k : WaveVector) :
    (∀ phase s, springNext r dt (mode k (phase + dt * omega)) (mode k phase) s =
      mode k (phase - dt * omega) s) ↔
      timeSymbol dt omega = dt ^ 2 * (shiftSq r + spaceSymbol k) := by
  constructor
  · intro h
    have hres := residual r dt omega k 0 (0, 0, 0)
    rw [h, sub_self] at hres
    simpa [mode, dotSite, sub_eq_zero] using hres.symm
  · intro h phase s
    apply sub_eq_zero.mp
    rw [residual, h, sub_self, zero_mul]

theorem symbol_bounds (k : WaveVector) : 0 ≤ spaceSymbol k ∧ spaceSymbol k ≤ 96 := by
  have aux (bs : List Bond) :
      let w := (bs.map fun b => (b.weight : ℝ) * (1 - Real.cos (dotSite k b.offset))).sum
      0 ≤ w ∧ w ≤ 2 * (bs.map fun b => (b.weight : ℝ)).sum := by
    induction bs with
    | nil => norm_num
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have lo := Real.cos_le_one (dotSite k b.offset)
      have hi := Real.neg_one_le_cos (dotSite k b.offset)
      constructor
      · exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr lo)) ih.1
      · rw [mul_add]
        refine add_le_add ?_ ih.2
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hw : (positiveBonds.map fun b => (b.weight : ℝ)).sum = 12 := by
    norm_num [positiveBonds]
  have e := aux positiveBonds
  dsimp only at e
  rw [hw] at e
  unfold spaceSymbol
  constructor <;> linarith [e.1,e.2]

theorem axial_symbol (k : ℝ) :
    spaceSymbol (0, 0, k) = 24 * (1 - Real.cos k) := by
  norm_num [spaceSymbol, positiveBonds, dotSite, Real.cos_neg]
  ring

theorem zero_stationary (dt : ℝ) :
    nativeUpdate dt (fun _ => vacuumCell 0) (fun _ => vacuumCell 0)
      (fun _ => vacuumCell 0) := by
  have onSite (test : Cell ℝ) :
      (onsite (inlHom ℝ ℝ) (jetCell (vacuumCell 0) test)).snd = 0 := by
    simp [onsite, jetCell, jetVec, C3.zip, vacuumCell, C3.zero, square, rho, pairNorm]
  have bond (b : Bond) (test : Cell ℝ) :
      (bondEnergy (inlHom ℝ ℝ) b (jetCell (vacuumCell 0) test)
        (constantCell (vacuumCell 0))).snd = 0 := by
    simp [bondEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,vacuumCell,
      Cell.zero,C3.zero,square,rho,pairNorm,cross,cmul,csub]
  have spring0 (b : Bond) (test : Cell ℝ) :
      (chiSpringEnergy (inlHom ℝ ℝ) b (jetCell (vacuumCell 0) test)
        (constantCell (vacuumCell 0))).snd = 0 := by
    simp [chiSpringEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,vacuumCell,
      Cell.zero,C3.zero,square,rho,pairNorm]
  refine ⟨fun _ => Cell.zero, ?_, ?_⟩
  · intro x test
    simp [cellPairing, Cell.zero, C3.zero, potentialVariation, incidentPotential,
      snd_sum_eq, List.map_map, Function.comp_def, onSite,
      bondEnergy_swap _ _ (constantCell _), bond,
      chiSpringEnergy_swap _ _ (constantCell _), spring0]
  · intro x
    simp [centeredCell, vacuumCell, Cell.zero, C3.zero, C3.zip]

theorem vacuum_waves (dt : ℝ) (k : WaveVector) (hd : 0 < dt)
    (hb : dt * Real.sqrt (spaceSymbol k) ≤ 2) :
    ∀ phase s, springNext chi0 dt
      (mode k (phase + dt * resolvedFrequency dt (spaceSymbol k))) (mode k phase) s =
      mode k (phase - dt * resolvedFrequency dt (spaceSymbol k)) s := by
  rw [spring_dispersion]
  simpa [shiftSq] using (resolved_exact dt _ hd (symbol_bounds k).1 hb).1

theorem zero_no_wave (dt omega : ℝ) (k : WaveVector) (hd : dt ≠ 0) :
    ¬ ∀ phase s, springNext 0 dt (mode k (phase + dt * omega)) (mode k phase) s =
      mode k (phase - dt * omega) s := by
  rw [spring_dispersion]
  have e : shiftSq 0 = -1083 := by norm_num [shiftSq,square,chi0]
  have neg : shiftSq 0 + spaceSymbol k < 0 := by linarith [(symbol_bounds k).2]
  exact ne_of_gt (lt_of_lt_of_le (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd) neg)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))))

/-- Two quadratures of an oscillatory chi tangent on the stationary vacuum. -/
theorem vacuum_step (dt : ℝ) (k : WaveVector) (hd : 0 < dt)
    (hb : dt * Real.sqrt (spaceSymbol k) ≤ 2) (p q : ℝ) :
    let a := dt * resolvedFrequency dt (spaceSymbol k)
    let field := fun t x => chiPolar (mode k (p+t) x, mode k (q+t) x)
    tangentUpdate (fun _ => vacuumCell chi0) dt (field a) (field 0) (field (-a)) := by
  have rule := vacuum_waves dt k hd hb
  simpa only [Function.comp_def, add_zero, ← sub_eq_add_neg, rule] using
    (spring_update chi0 dt
      (fun x => (mode k (p + dt * resolvedFrequency dt (spaceSymbol k)) x,
        mode k (q + dt * resolvedFrequency dt (spaceSymbol k)) x))
      (fun x => (mode k p x, mode k q x)))

end
end KleinGordonFormal.Spring
