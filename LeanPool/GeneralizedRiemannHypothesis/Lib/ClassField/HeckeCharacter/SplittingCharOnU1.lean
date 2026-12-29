/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.HeckeCharacter.CharacterConjugates
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.PairDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Local values of base change; weight, powers and algebraicity of the splitting
character. -/

@[expose] public section

namespace GRH

open NumberField Finset Valued Complex OneMemClass


attribute [local simp] RingHom.codRestrict coe_divStar star_singleAdele MulChar.one_apply chiAdelic
variable {E : Type*} [Field E] [CMType E] {w : FinPlace E} {μ : AutChar E} {e ψ}

lemma AutChar.HasWeight.of_weight_eq (h : μ.HasWeight e ψ) {e'} : e = e' → μ.HasWeight e' ψ :=
  (· ▸ h)

/-- Let μ have tame part ψ with ψ trivial at wBar; let x ∈ E_w^×, a local unit if wBar ≠ w, be
viewed as an idele at w. Then x/xBar has integral finite part, and μ(x/xBar) = ψ_w(x/xBar mod w). -/
lemma AutChar.HasWeight.exists_baseChange_finPart_locIdele (h : μ.HasWeight e ψ) (h' :
  ψ (star w) = 1) x (hx : w.IsSplit → v x.val = 1) : ∃ k, μ.baseChange.finPart (locIdele w x) =
  ψ w (reduceAt w ⟨(divStar (locFullIdele w x)).val.2, k⟩) := by
  have f y u : v ((locFullIdele w y).val.2 u) =
    ite (u = w) (v y.val) 1 := by aesop (add simp locFullIdele)
  suffices _ from ⟨this, (h.apply_eq _ this).trans (by
      rw [finprod_eq_single _ w ((and_forall_ne (star
    w)).1 ⟨by simp [*, -coe_divStar], ?_⟩)] <;> simp +contextual [reduceAt, locFullIdele, ← map_inv,
      ← one_def])⟩
  simp [mem_Ô, *, ← map_inv]; aesop

/-- Let μ have weight e and tame part ψ, and let w be a finite place with wBar ≠ w and ψ_{wBar}
trivial. Then the base change y ↦ μ(y/yBar), at a local unit x placed at w, equals ψ_w(x mod
w). -/
lemma AutChar.HasWeight.baseChange_finPart_locIdele (h : μ.HasWeight e ψ) (hw : w.IsSplit) (h' :
  ψ (star w) = 1) {x} (hx : v x.val = 1) :
  μ.baseChange.finPart (locIdele w x) = ψ w (IsLocalRing.residue _ ⟨x, hx.le⟩) := by
  simp [↓(h.exists_baseChange_finPart_locIdele ..).2, reduceAt, locFullIdele, ← map_inv, *, symm]

namespace WeilData

variable [WeilData E]

instance upsilonU1_hasWeight : upsilonU1.HasWeight (E := E) 1 1 :=
  ⟨by simp, fun _ h ↦ (υ_unit _ ⟨h, star_mem_Ô h⟩).trans (by simp)⟩

instance hasWeight_upsilonU1_zpow z :
  (upsilonU1 ^ z : AutChar E).HasWeight (fun _ ↦ z) 1 := by simpa using! upsilonU1_hasWeight.zpow z

instance hasWeight_upsilonU1_pow (n : ℕ) : (upsilonU1 ^ n : AutChar E).HasWeight (fun _ ↦ n) 1 :=
  hasWeight_upsilonU1_zpow n

instance _root_.GRH.AutChar.HasWeight.mul_upsilonU1_pow [h : μ.HasWeight e ψ] (n : ℕ) :
    (μ * upsilonU1 ^ n).HasWeight (n + e ·) ψ := by
  simpa [add_comm] using! h.mul (hasWeight_upsilonU1_pow n)

/-- The twist `rankTwist μ n` of μ by a power of υ restricted to U(1) has the weight of `μ` raised
by `⌊card n / 2⌋` and the tame part of `μ`. -/
instance _root_.GRH.AutChar.HasWeight.hasWeight_rankTwist [h : μ.HasWeight e ψ] {n} [Fintype n] :
    (GRH.rankTwist μ n).HasWeight ((Fintype.card n / 2 : ℕ) + e ·) ψ := h.mul_upsilonU1_pow _

/-- The base change x ↦ υ(x/xBar) of the restriction of the splitting character υ to U(1)(𝔸)
equals the Hecke character υ². -/
@[simp] lemma baseChange_upsilonU1 : upsilonU1.baseChange = υ (E := E) ^ 2 := by
  ext x : 2; simpa [sq, υ_star] using! congrArg υ.val (by bound : _ = x / star x)

variable {p} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (x : (𝔸f E)ˣ)

/-- For Weil data on E and a finite idele x, there are n > 0 and y ∈ E^× such that xⁿ and y have
the same valuation at every finite place and (υ(x)|x|^(−1/2))ⁿ = ∏_v Φ_v(yBar), over the
embeddings Φ_v of the CM type. -/
lemma exists_chiFin_pow_eq_prod : ∃ n > 0, ∃ y,
    (∀ w, v ((x ^ n).val w) = v ((principalIdele y).val w)) ∧
      chiFin x ^ n = ∏ v, Φ v (starRingEnd E y) := by
  obtain ⟨y, h⟩ := exists_valuation_eq_of_mem_sup (pow_classNumber_mem_principal_sup x)
  refine ⟨classNumber E, classNumber_pos E, y, ?_⟩
  rw [← map_pow, chiFin_congr, ← mul_one (∏ _, _), ← show chiAdelic
    (y.map toAdele.toMonoidHom) = 1 by simp [upsilon_toAdele, ideleAbs_toAdele]] <;>
      simp only [Units.val_pow_eq_pow_val, finAdele_pow_apply, map_pow, Units.coe_map,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        IsDedekindDomain.FiniteAdeleRing.algebraMap_apply,
        IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply,
        valuedCompletion_apply, WithVal.valued_toVal, Set.mem_empty_iff_false, not_false_eq_true,
        h, implies_true, chiFin, chiAdelic, ideleAbs, prod_pow, MonoidHom.coe_mk, OneHom.coe_mk,
        norm_nonneg, finprod_nonneg, Real.sqrt_mul', mem_univ, prod_nonneg,
        Real.sqrt_sq, ofReal_mul, ofReal_prod, mul_inv_rev, MonoidHom.coe_comp, Function.comp_apply,
        MonoidHom.inr_apply, Pi.one_apply, norm_one, ofReal_one, prod_const_one, inv_one, mul_one,
        @starRingEnd_apply E, map_star_complex, RCLike.star_def, toAdele_apply_snd,
        upsilon_eq_prod_mul_of_v_eq (x := y.map _) (principalIdele y), toAdele_apply_fst,
        prod_div_distrib, fieldEq]
  have normProduct : (∏ w, starRingEnd ℂ (Φ w (y : E))) * (∏ w, Φ w (y : E)) =
      (∏ w, (‖Φ w (y : E)‖ : ℂ)) ^ 2 := by
    rw [← prod_mul_distrib, ← Finset.prod_pow]
    exact prod_congr rfl fun w _ ↦ Complex.conj_mul' (Φ w (y : E))
  rw [mul_assoc, normProduct, mul_div_mul_right]
  · exact ⟨trivial, rfl⟩
  · apply pow_ne_zero
    exact Finset.prod_ne_zero_iff.2 fun w _ ↦
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ((map_ne_zero (Φ w)).2 (Units.ne_zero y)))

lemma norm_map_chiFin : ‖ι (chiFin x)‖ = ∏ v, ‖adeleExtension (weightEmbedding ι v)
  x.val‖ := have ⟨_, n, _, h, e⟩ := exists_chiFin_pow_eq_prod x
  (pow_left_inj₀ (by simp) (by positivity) n.ne').1 (by simp [*, ← prod_pow, ← norm_pow,
    ← map_pow, ← Units.val_pow_eq_pow_val, (norm_adeleExtension_eq_iff ..).2 (h _)])

end WeilData

end GRH
