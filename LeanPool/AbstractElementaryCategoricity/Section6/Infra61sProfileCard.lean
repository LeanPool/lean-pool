/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralParameterOrbits

/-!
- result: Lemma 6.1 (parameter orbits for a scheme), general working scheme
- step: there are at most χ profiles over at most χ parameter positions
- excerpt: aec.tex 3642 "There are at most χ profiles over at most χ parameters."; 2578 "If χ > b +
  σ and χ^σ = χ".
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_61s_profile_card {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {F : TermTemplate K S} (fs : F.FiniteSupport) {ι I : Type u} (P : Set I)
    {σ χ b : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hpow : χ ^ σ = χ) (hb : b + σ < χ)
    (hlab : #(Σ v, fs.Lab v) ≤ b) (hι : #ι ≤ σ) (hP : #P ≤ χ) :
    #(OrbProfile fs ι P) ≤ χ := by
  have hσχ : σ ≤ χ := le_add_self.trans hb.le
  have hχinf : ℵ₀ ≤ χ := hσ.trans hσχ
  have hχ0 : χ ≠ 0 := (aleph0_pos.trans_le hχinf).ne'
  -- functions from a set of size `≤ σ` into one of size `≤ χ`: at most `χ ^ σ = χ`
  have harr : ∀ {A B : Type u}, #A ≤ σ → #B ≤ χ → #(A → B) ≤ χ := by
    intro A B hA hB
    rw [mk_arrow, lift_id, lift_id]
    calc #B ^ #A ≤ χ ^ #A := power_le_power_right hB
      _ ≤ χ ^ σ := power_le_power_left hχ0 hA
      _ = χ := hpow
  have hpos : #(ι × ℕ) ≤ σ := by
    simp only [mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact mul_le_of_le hσ hι hσ
  have h2 : (2 : Cardinal.{u}) ≤ χ := (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hχinf
  have hcode : #(Option P × Bool) ≤ χ := by
    simp only [mk_prod, Cardinal.lift_uzero, mk_option, mk_fintype,
      Fintype.card_bool, Cardinal.lift_natCast]
    exact mul_le_of_le hχinf (add_le_of_le hχinf hP (one_le_aleph0.trans hχinf)) h2
  have hA : #(ι → Σ v, fs.Lab v) ≤ χ := harr hι (hlab.trans (le_self_add.trans hb.le))
  have hB : #(ι × ℕ → Option P × Bool) ≤ χ := harr hpos hcode
  have hbool : ∀ {A : Type u}, #A ≤ σ → #(A → Bool) ≤ χ := by
    intro A hA
    rw [mk_arrow]
    simp only [Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_uzero]
    calc (2 : Cardinal.{u}) ^ #A ≤ χ ^ #A := power_le_power_right h2
      _ ≤ χ ^ σ := power_le_power_left hχ0 hA
      _ = χ := hpow
  have hC : #(ι × ℕ → ι × ℕ → Bool) ≤ χ := harr hpos (hbool hpos)
  rw [mk_prod, lift_id, lift_id, mk_prod, lift_id, lift_id]
  exact mul_le_of_le hχinf hA (mul_le_of_le hχinf hB hC)

end
end AEC
