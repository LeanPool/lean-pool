/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenCap
public import LeanPool.BoseHubbardRootIdentification.C143FreeSectorPropagator

/-! Literal root-drive block edges and the one-insertion support and norm bounds of Appendix B.2. -/

@[expose] public section

noncomputable section
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace AbPhLean.C143DrivenDomain
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors C143OccupationSectorSum
universe u
variable {V : Type u} [Fintype V]

/-- With the literal direct-sum representation, these are exactly the inputs below the total cap. -/
def supportedThrough (k : ℕ) (x : Hilbert V) : Prop :=
  ∀ n : Occupation V, k < total n → x n = 0

theorem supportedThrough_iff_sectors (k : ℕ) (x : Hilbert V) :
    supportedThrough k x ↔ ∀ m > k, sectorRepr x m = 0 := by
  constructor
  · intro h m hm
    apply WithLp.ofLp_injective
    funext n
    rw [sectorRepr_apply]
    exact h n.val (n.property.symm ▸ hm)
  · intro h n hn
    let p : Sector V (total n) := ⟨n, rfl⟩
    rw [← sectorRepr_apply x (total n) p, h _ hn]; rfl

theorem totalCap_eq_self_iff (k : ℕ) (x : Hilbert V) :
    totalCap k x = x ↔ supportedThrough k x := by
  constructor
  · intro h n hn
    have hc := congrArg (fun y : Hilbert V => y n) h
    simpa only [totalCap_apply, ite_eq_right (not_le_of_gt hn)] using hc.symm
  · intro h
    ext n
    by_cases hn : total n ≤ k
    · simp [hn]
    · simp [hn, h n (lt_of_not_ge hn)]

theorem halfNumberDomain_of_supportedThrough (k : ℕ) (x : Hilbert V)
    (h : supportedThrough k x) : HalfNumberDomain x := by
  have hc := halfNumberDomain_totalCap k x
  rwa [(totalCap_eq_self_iff k x).mpr h] at hc

theorem halfNumberDomain_sectorEmbed (n : ℕ) (x : SectorHilbert V n) :
    HalfNumberDomain (sectorEmbed n x) :=
  halfNumberDomain_embedCore (sectorCore n x)

private theorem creation_zero_of_lower (x : Hilbert V) (hx : HalfNumberDomain x)
    (a : Occupation V)
    (h : ∀ p : Occupation V, raiseEmb none p = a → x p = 0) :
    creationOnHalf none x hx a = 0 := by
  by_cases ha : a none = 0
  · exact creationOnHalf_zero none x hx a ha
  · let p := a - Finsupp.single none 1
    have hp : raiseEmb none p = a := Finsupp.sub_add_single_one_cancel ha
    rw [← hp, creationOnHalf_raise, h p hp, mul_zero]

private theorem creation_forbidden (m n : ℕ) (x : SectorHilbert V n) (hmn : m ≠ n + 1) :
    sectorRepr (creationOnHalf none (sectorEmbed n x)
      (halfNumberDomain_sectorEmbed n x)) m = 0 := by
  apply WithLp.ofLp_injective
  funext a
  rw [sectorRepr_apply]
  exact creation_zero_of_lower _ _ a.val fun p hp =>
    sectorEmbed_other x p (by
      have h := congrArg total hp
      rw [raiseEmb_apply, total_raise, a.property] at h
      omega)

private theorem annihilation_forbidden (m n : ℕ) (x : SectorHilbert V n) (hmn : m + 1 ≠ n) :
    sectorRepr (annihilationOnHalf none (sectorEmbed n x)
      (halfNumberDomain_sectorEmbed n x)) m = 0 := by
  apply WithLp.ofLp_injective
  funext a
  rw [sectorRepr_apply, annihilationOnHalf_apply,
    sectorEmbed_other x _ (by rw [raiseEmb_apply, total_raise, a.property]; exact hmn),
    mul_zero]
  rfl

private theorem halfWeight_sectorEmbed (n : ℕ) (x : SectorHilbert V n) :
    halfWeight (sectorEmbed n x) (halfNumberDomain_sectorEmbed n x) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • sectorEmbed n x := by
  ext a
  change (Real.sqrt (W a) : ℂ) * sectorEmbed n x a =
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * sectorEmbed n x a
  by_cases ha : total a = n
  · simp [W, ha]
  · rw [sectorEmbed_other x a ha, mul_zero, mul_zero]

private theorem annihilation_sectorEmbed_norm (n : ℕ) (x : SectorHilbert V n) :
    ‖annihilationOnHalf none (sectorEmbed n x) (halfNumberDomain_sectorEmbed n x)‖
      ≤ Real.sqrt (n : ℝ) * ‖x‖ := by
  let y : Hilbert V := (Real.sqrt (n : ℝ) : ℂ) • sectorEmbed n x
  have he : (fun a : Occupation V => (Real.sqrt (total a : ℝ) : ℂ) * sectorEmbed n x a) = ⇑y := by
    funext a
    change _ = (Real.sqrt (n : ℝ) : ℂ) * sectorEmbed n x a
    by_cases ha : total a = n
    · simp [ha]
    · rw [sectorEmbed_other x a ha, mul_zero, mul_zero]
  have hm :
      Memℓp (fun a : Occupation V => (Real.sqrt (total a : ℝ) : ℂ) * sectorEmbed n x a) 2 := by
    rw [he]
    exact lp.memℓp y
  have hnorm : ‖(⟨_, hm⟩ : Hilbert V)‖ = Real.sqrt (n : ℝ) * ‖x‖ := by
    have hy : (⟨_, hm⟩ : Hilbert V) = y := lp.ext he
    rw [hy, show y = (Real.sqrt (n : ℝ) : ℂ) • sectorEmbed n x from rfl, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      LinearIsometry.norm_map]
  exact (annihilationOnHalf_bound none _ _).trans_eq hnorm

private theorem creation_sectorEmbed_norm (n : ℕ) (x : SectorHilbert V n) :
    ‖creationOnHalf none (sectorEmbed n x) (halfNumberDomain_sectorEmbed n x)‖
      ≤ Real.sqrt ((n : ℝ) + 1) * ‖x‖ := by
  apply (creationOnHalf_bound none _ _).trans_eq
  rw [halfWeight_sectorEmbed, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), LinearIsometry.norm_map]

private theorem sector_norm_le (m : ℕ) (x : Hilbert V) : ‖sectorRepr x m‖ ≤ ‖x‖ := by
  calc
    _ ≤ ‖sectorRepr x‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ = _ := LinearIsometryEquiv.norm_map _ _

/-- The actual block P_m Vβ P_n, as an operator between the two exact sectors. -/
def driveSectorBlock (m n : ℕ) (β : ℂ) : SectorHilbert V n →L[ℂ] SectorHilbert V m :=
  (lp.evalCLM ℂ (SectorHilbert V) 2 m).comp
    ((sectorRepr (V := V)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((β • regularizedCreation none + (star β) • regularizedAnnihilation none).comp
        ((Real.sqrt ((n : ℝ) + 1) : ℂ) • (sectorEmbed n).toContinuousLinearMap)))

theorem driveSectorBlock_apply (m n : ℕ) (β : ℂ) (x : SectorHilbert V n) :
    driveSectorBlock m n β x =
      sectorRepr (driveOnHalf β (sectorEmbed n x) (halfNumberDomain_sectorEmbed n x)) m := by
  simp only [driveSectorBlock, ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, driveOnHalf, creationOnHalf, annihilationOnHalf, halfWeight_sectorEmbed]; rfl

private theorem driveSectorBlock_eq_add (m n : ℕ) (β : ℂ) (x : SectorHilbert V n) :
    driveSectorBlock m n β x =
      β • sectorRepr (creationOnHalf none (sectorEmbed n x) (halfNumberDomain_sectorEmbed n x)) m +
        (star β) • sectorRepr
          (annihilationOnHalf none (sectorEmbed n x) (halfNumberDomain_sectorEmbed n x)) m := by
  rw [driveSectorBlock_apply]
  simp only [driveOnHalf, map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply]

/-- All other blocks vanish exactly. -/
theorem driveSectorBlock_forbidden (m n : ℕ) (β : ℂ) (hup : m ≠ n + 1) (hdown : m + 1 ≠ n) :
    driveSectorBlock (V := V) m n β = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [driveSectorBlock_eq_add, creation_forbidden m n x hup, annihilation_forbidden m n x hdown]
  simp

/-- A raising block has the printed amplitude β. -/
theorem driveSectorBlock_up (n : ℕ) (β : ℂ) (x : SectorHilbert V n) :
    driveSectorBlock (n + 1) n β x =
      β • sectorRepr (creationOnHalf none (sectorEmbed n x)
        (halfNumberDomain_sectorEmbed n x)) (n + 1) := by
  rw [driveSectorBlock_eq_add, annihilation_forbidden _ _ x (by omega), smul_zero, add_zero]

/-- A lowering block has the conjugate amplitude. -/
theorem driveSectorBlock_down (m : ℕ) (β : ℂ) (x : SectorHilbert V (m + 1)) :
    driveSectorBlock m (m + 1) β x =
      (star β) • sectorRepr
        (annihilationOnHalf none (sectorEmbed (m + 1) x)
          (halfNumberDomain_sectorEmbed (m + 1) x)) m := by
  rw [driveSectorBlock_eq_add, creation_forbidden _ _ x (by omega), smul_zero, zero_add]

theorem norm_driveSectorBlock_le (m n : ℕ) (β : ℂ) :
    ‖driveSectorBlock (V := V) m n β‖ ≤ ‖β‖ * Real.sqrt (max m n : ℕ) := by
  apply (driveSectorBlock m n β).opNorm_le_bound (by positivity)
  intro x
  by_cases hup : m = n + 1
  · subst m
    rw [driveSectorBlock_up, norm_smul, max_eq_left (by omega : n ≤ n + 1),
      Nat.cast_add, Nat.cast_one,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sector_norm_le _ _).trans (creation_sectorEmbed_norm n x))
      (norm_nonneg β)
  · by_cases hdown : m + 1 = n
    · subst n
      rw [driveSectorBlock_down, norm_smul, norm_star,
        max_eq_right (by omega : m ≤ m + 1), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((sector_norm_le _ _).trans (annihilation_sectorEmbed_norm _ x))
        (norm_nonneg β)
    · rw [driveSectorBlock_forbidden m n β hup hdown, zero_apply, norm_zero]
      positivity

theorem driveOnHalf_supportedThrough (k : ℕ) (β : ℂ) (x : Hilbert V)
    (hx : HalfNumberDomain x) (hs : supportedThrough k x) :
    supportedThrough (k + 1) (driveOnHalf β x hx) := by
  intro a ha
  have hc : creationOnHalf none x hx a = 0 := creation_zero_of_lower x hx a fun p hp => by
    have h := congrArg total hp
    rw [raiseEmb_apply, total_raise] at h
    exact hs p (by omega)
  have hn : annihilationOnHalf none x hx a = 0 := by
    rw [annihilationOnHalf_apply, hs (raiseEmb none a) (by rw [raiseEmb_apply, total_raise]; omega),
      mul_zero]
  simp only [driveOnHalf, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    hc, hn, smul_zero, add_zero]

omit [Fintype V] in
private theorem occupationNorm_le_of_coord (x y : Hilbert V) (h : ∀ a, ‖x a‖ ≤ ‖y a‖) :
    ‖x‖ ≤ ‖y‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hx := (lp.memℓp x).summable h2
  have hy := (lp.memℓp y).summable h2
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2).mp
  rw [lp.norm_rpow_eq_tsum h2 x, lp.norm_rpow_eq_tsum h2 y]
  exact hx.tsum_le_tsum (fun a => by gcongr; exact h a) hy

private theorem halfWeight_supported_norm (k : ℕ) (x : Hilbert V)
    (hx : HalfNumberDomain x) (hs : supportedThrough k x) :
    ‖halfWeight x hx‖ ≤ Real.sqrt ((k : ℝ) + 1) * ‖x‖ := by
  let s := Real.sqrt ((k : ℝ) + 1)
  let y : Hilbert V := (s : ℂ) • x
  have hy : ‖halfWeight x hx‖ ≤ ‖y‖ := by
    apply occupationNorm_le_of_coord
    intro a
    change ‖(Real.sqrt (W a) : ℂ) * x a‖ ≤ ‖(s : ℂ) * x a‖
    by_cases hp : total a ≤ k
    · have hp' : (total a : ℝ) ≤ k := by exact_mod_cast hp
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (show W a ≤ (k : ℝ) + 1 from add_le_add_left hp' 1)) (norm_nonneg _)
    · rw [hs a (lt_of_not_ge hp), mul_zero, mul_zero]
  exact hy.trans_eq (by
    rw [show y = (s : ℂ) • x from rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)])

theorem norm_driveOnHalf_supported_le (k : ℕ) (β : ℂ) (x : Hilbert V)
    (hx : HalfNumberDomain x) (hs : supportedThrough k x) :
    ‖driveOnHalf β x hx‖ ≤ 2 * ‖β‖ * Real.sqrt ((k : ℝ) + 1) * ‖x‖ := by
  unfold driveOnHalf
  have h := halfWeight_supported_norm k x hx hs
  have hc := (creationOnHalf_bound none x hx).trans h
  have ha := (regularizedAnnihilation_bound none (halfWeight x hx)).trans h
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_star]
  exact (add_le_add (mul_le_mul_of_nonneg_left hc (norm_nonneg β))
    (mul_le_mul_of_nonneg_left ha (norm_nonneg β))).trans_eq (by ring)

theorem norm_totalCap_le (Q : ℕ) (x : Hilbert V) : ‖totalCap Q x‖ ≤ ‖x‖ := by
  apply occupationNorm_le_of_coord
  intro a
  rw [totalCap_apply]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (x a)

private theorem supportedThrough_totalCap (Q k : ℕ) (x : Hilbert V)
    (hs : supportedThrough k x) : supportedThrough k (totalCap Q x) := by
  intro a ha
  simp [totalCap_apply, hs a ha]

theorem cappedDrive_supportedThrough (Q k : ℕ) (β : ℂ) (x : Hilbert V)
    (hs : supportedThrough k x) : supportedThrough (k + 1) (cappedDrive Q β x) := by
  rw [cappedDrive_apply]
  exact supportedThrough_totalCap _ _ _
    (driveOnHalf_supportedThrough k β _ _ (supportedThrough_totalCap Q k x hs))

theorem norm_cappedDrive_supported_le (Q k : ℕ) (β : ℂ) (x : Hilbert V)
    (hs : supportedThrough k x) :
    ‖cappedDrive Q β x‖ ≤ 2 * ‖β‖ * Real.sqrt ((k : ℝ) + 1) * ‖x‖ := by
  rw [cappedDrive_apply]
  exact (norm_totalCap_le _ _).trans ((norm_driveOnHalf_supported_le k β _ _
    (supportedThrough_totalCap Q k x hs)).trans
      (mul_le_mul_of_nonneg_left (norm_totalCap_le Q x) (by positivity)))

/-- The common-space capped drive acts as the full drive before the next insertion reaches
the cap. -/
theorem cappedDrive_eq_driveOnHalf_of_supported (Q k : ℕ) (hk : k + 1 ≤ Q)
    (β : ℂ) (x : Hilbert V) (hx : HalfNumberDomain x) (hs : supportedThrough k x) :
    cappedDrive Q β x = driveOnHalf β x hx := by
  have hin : totalCap Q x = x :=
    (totalCap_eq_self_iff Q x).mpr (fun p hp => hs p (by omega))
  have he (y : Hilbert V) (hy : HalfNumberDomain y) (h : y = x) :
      driveOnHalf β y hy = driveOnHalf β x hx := by subst y; rfl
  rw [cappedDrive_apply, he _ _ hin]
  exact (totalCap_eq_self_iff Q _).mpr (fun p hp =>
    driveOnHalf_supportedThrough k β x hx hs p (by omega))

/-- Capping either removes a literal edge or leaves its kernel exactly unchanged. -/
theorem sectorRepr_cappedDrive_sectorEmbed (Q m n : ℕ) (β : ℂ) (x : SectorHilbert V n) :
    sectorRepr (cappedDrive Q β (sectorEmbed n x)) m =
      if m ≤ Q ∧ n ≤ Q then driveSectorBlock m n β x else 0 := by
  have hp (y : Hilbert V) :
      sectorRepr (totalCap Q y) m = if m ≤ Q then sectorRepr y m else 0 := by
    apply WithLp.ofLp_injective
    funext a
    by_cases hm : m ≤ Q <;> simp [hm, sectorRepr_apply, a.property]
  by_cases hn : n ≤ Q
  · have he : totalCap Q (sectorEmbed n x) = sectorEmbed n x :=
      (totalCap_eq_self_iff Q _).mpr (fun p h => sectorEmbed_other x p (by omega))
    have hdrive (y : Hilbert V) (hy : HalfNumberDomain y) (hh : y = sectorEmbed n x) :
        driveOnHalf β y hy =
          driveOnHalf β (sectorEmbed n x) (halfNumberDomain_sectorEmbed n x) := by
      subst y
      rfl
    rw [cappedDrive_apply, hdrive _ _ he, hp, ← driveSectorBlock_apply]
    simp [hn]
  · have he : totalCap Q (sectorEmbed n x) = 0 := by
      ext a
      by_cases ha : total a ≤ Q
      · rw [totalCap_apply, ite_eq_left ha, sectorEmbed_other x a (by omega)]; rfl
      · simp [ha]
    have hzero (y : Hilbert V) (hy : HalfNumberDomain y) (hh : y = 0) : driveOnHalf β y hy = 0 := by
      subst y
      have hhalf : halfWeight (0 : Hilbert V) hy = 0 := by
        ext a
        change _ * (0 : ℂ) = 0
        exact mul_zero _
      simp [driveOnHalf, creationOnHalf, annihilationOnHalf, hhalf]
    rw [cappedDrive_apply, hzero _ _ he, map_zero, map_zero]
    simp [hn]

open C143FreeSectorPropagator in
/-- Exact capped drive edge after left and right transport by the accepted free propagators. -/
theorem interactionPicture_cappedDrive_block (Q m n : ℕ) (G : SimpleGraph (Option V))
    (J U t : ℝ) (β : ℂ) (x : SectorHilbert V n) :
    sectorRepr (freePropagator G J U (-t)
      (cappedDrive Q β (freePropagator G J U t (sectorEmbed n x)))) m =
      if m ≤ Q ∧ n ≤ Q then
        sectorPropagator m G J U (-t)
          (driveSectorBlock m n β (sectorPropagator n G J U t x)) else 0 := by
  rw [interactionPicture_block, sectorRepr_cappedDrive_sectorEmbed]
  split_ifs <;> simp

open C143FreeSectorPropagator in
theorem freePropagator_supportedThrough (k : ℕ) (G : SimpleGraph (Option V))
    (J U t : ℝ) (x : Hilbert V) (hs : supportedThrough k x) :
    supportedThrough k (freePropagator G J U t x) := by
  apply (supportedThrough_iff_sectors _ _).mpr
  intro m hm
  rw [freePropagator_sectorRepr, (supportedThrough_iff_sectors _ _).mp hs m hm, map_zero]

open C143FreeSectorPropagator in
/-- The insertion used in the capped interaction picture obeys (B15)'s one-step
norm and support bounds for every cap, including caps below the current support bound. -/
theorem interactionPicture_cappedDrive_step (Q k : ℕ) (G : SimpleGraph (Option V))
    (J U t : ℝ) (β : ℂ) (x : Hilbert V) (hs : supportedThrough k x) :
    let y := freePropagator G J U (-t) (cappedDrive Q β (freePropagator G J U t x))
    supportedThrough (k + 1) y ∧
      ‖y‖ ≤ 2 * ‖β‖ * Real.sqrt ((k : ℝ) + 1) * ‖x‖ := by
  dsimp only
  have hfree := freePropagator_supportedThrough k G J U t x hs
  constructor
  · exact freePropagator_supportedThrough _ G J U (-t) _
      (cappedDrive_supportedThrough Q k β _ hfree)
  · rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using norm_cappedDrive_supported_le Q k β _ hfree

end AbPhLean.C143DrivenDomain
