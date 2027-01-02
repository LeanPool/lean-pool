/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Protocols.Payload
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Recoding digits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open NumberField

variable {I : Type} [Fintype I]

theorem digit_tag {ι : K →+* F} {b : Band} {m : ℕ}
    {x : Desk P α} {f : α → ℤ}
    (t : PowerTag ι b m x (fun a => (f a : 𝓞 K))) (j : F →+* F) :
    PowerTag j b m x (fun a => (f a : 𝓞 F)) := by
  let v : F →ₐ[ℚ] F := RingHom.equivRatAlgHom F F j
  let e := AlgEquiv.ofBijective v ⟨v.injective,
    LinearMap.surjective_of_injective (f := v.toLinearMap) v.injective⟩
  let k := e.symm.toAlgHom.toRingHom.comp ι
  have eq : j.comp k = ι := RingHom.ext fun y => e.apply_symm_apply _
  simpa [Function.comp_def] using t.map k j eq

/-- The image of the finite set `B` of integers in `𝓞 K` under the cast. -/
def digits (K : Type) [Field K] [NumberField K] (B : Finset ℤ) :=
  B.map (⟨Int.cast,Int.cast_injective⟩ : ℤ ↪ 𝓞 K)

theorem dig_small (K : Type) [Field K] [NumberField K] {w : ℝ} {B : Finset ℤ}
    (h : ∀ z ∈ B, |(z : ℝ)| ≤ exp w) : Small w (digits K B) := by
  intro a ha σ
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp ha
  change ‖σ (z : K)‖ ≤ _
  rw [map_intCast]
  simpa using h z hz

omit [Fintype I] in
theorem recode [Finite I] [IsGalois ℚ K] [Laws P]
    {ι : K →+* F} {b : Band} {m : ℕ} {B : Finset ℤ}
    {x : Batch P K} (t : x.Tagged ι b m) (d : Uses (digits K B) x)
    (v : Basis I ℤ (𝓞 F)) :
    ∃ y : Batch P F, (∀ j, y.Tagged j b m) ∧
      (∀ a l i, v.repr (y.signal a l) i ∈ B) ∧
      y.e = dimℚ F * x.e ∧ y.h ≤ dimℚ F * x.h := by
  cases nonempty_fintype I
  choose f mem eq using show ∀ a l, ∃ z ∈ B, (z : 𝓞 K) = x.signal a l from
    fun a l => Finset.mem_map.mp (d a l)
  let Y (a : I → x.α) (l) := v.equivFun.symm (fun i => f (a i) l)
  have repr a l i : v.repr (Y a l) i = f (a i) l := by
    exact congrFun (v.equivFun.apply_symm_apply (fun i => f (a i) l)) i
  let z (_ : I) := x.desk
  let y : Batch.On P F x.I := ⟨_, Desk.pi z, Y, by
    intro a b h
    refine funext fun i => x.inj (funext fun l => ?_)
    rw [←eq,←eq,←repr a,←repr b,h]⟩
  have deg : Fintype.card I = finrank ℚ F := by rw [←finrank_eq_card_basis v,RingOfIntegers.rank]
  refine ⟨y.batch,?_,fun a l i => (repr a l i).symm ▸ mem _ _,?_,?_⟩
  · intro j l
    change PowerTag j b m (Desk.pi z) (fun a => Y a l)
    simp_rw [Y,Basis.equivFun_symm_apply,zsmul_eq_mul]
    refine PowerTag.sum (f := fun i a => _) (fun i _ => ?_)
    apply PowerTag.mul_const
    apply digit_tag (ι := ι)
    simp_rw [eq]
    exact (t l).carry ((Desk.carry_pi z i).comp (fun a => x.signal a l))
  · apply mul_left_cancel₀ (lane_pos x.I).ne'
    rw [lanes_e,mul_left_comm,lane_e]
    simpa [z,deg] using Desk.e_pi z
  · apply le_of_mul_le_mul_left _ (lane_pos x.I)
    rw [lanes_h,mul_left_comm,lane_h]
    simpa [z,deg] using Desk.ht_pi z

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
