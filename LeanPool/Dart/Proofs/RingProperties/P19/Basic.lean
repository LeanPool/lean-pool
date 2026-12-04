/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P91.Def

/-! ### Quasi-Frobenius rings and the dual (double-annihilator) condition

The facts below package the development of
`DartLean/Slop/QuasiFrobenius/QuasiFrobeniusSymmetry.lean` against DART's `PROP_000091` ("dual
ring",
`P91`: `l(r(L)) = L` for every left ideal `L`). They are the content of Lam,
*Lectures on Modules and Rings*, (15.1), and are shared verbatim by `T79` (`LOG_000079`) and
`T80` (`LOG_000080`), which differ only in the chain condition they put on the right-hand side. -/

@[expose] public section

namespace DartLean

universe u



/-- A left Noetherian, left self-injective ring is left Artinian. This is Faith's theorem
(`P19.isSemiprimaryRing_of_injective`, Lam (15.1)) followed by Hopkins–Levitzki
(`P19.isArtinianRing_of_isSemiprimaryRing`). It is Nicholson–Yousif Theorem 1.50, (3) ⟹ (2). -/
theorem isArtinianRing_of_P19 {R : Type u} [Ring R] (h : P19 R) : IsArtinianRing R :=
  have : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective h.1 h.2
  P19.isArtinianRing_of_isSemiprimaryRing h.1

/-- **A quasi-Frobenius ring is left dual**: `l(r(L)) = L` for *every* left ideal `L`.

This is the `lr(L) = L` half of Nicholson–Yousif Theorem 1.50 (5), and the forward half of both
`LOG_000079` and `LOG_000080`. The proof is assembled from
    `DartLean/Slop/QuasiFrobenius/QuasiFrobeniusSymmetry.lean`: the left Kasch
condition (`P19.exists_ne_zero_forall_mul_eq_zero`, i.e. every maximal left ideal has nonzero
right annihilator) feeds `P19.mem_of_forall_mul_eq_zero`, which is `l(r(L)) ⊆ L`; the reverse
inclusion is formal. -/
theorem P91_left_of_P19 {R : Type u} [Ring R] (h : P19 R) : P91.left R := by
  have hnoeth : IsNoetherianRing R := h.1
  have hinj : Module.Injective R R := h.2
  have hart : IsArtinianRing R := isArtinianRing_of_P19 h
  intro L
  ext b
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun hb => P19.mem_of_forall_mul_eq_zero hinj
      (fun m hm => P19.exists_ne_zero_forall_mul_eq_zero hinj m hm) hb,
    fun hb y hy => hy b hb⟩

/-- **A right Noetherian, left dual ring is left Artinian.** By `hL` the map `L ↦ r(L)` from
left ideals to right ideals is injective (it is undone by `l`), and it is antitone, hence
*strictly* antitone; so ACC on right ideals transports to DCC on left ideals.

This is the step that lets `LOG_000079` get away with a *one-sided* Noetherian hypothesis where
Nicholson–Yousif Theorem 1.50 (5) asks for two-sided: left Artinian gives left Noetherian back by
Hopkins–Levitzki, so the missing half of N&Y's hypothesis is redundant. It is exactly the
mirror image of `P19.isNoetherianRing_op_of_isArtinianRing`. -/
theorem isArtinianRing_of_P91_left {R : Type u} [Ring R] (hn : IsNoetherianRing Rᵐᵒᵖ)
    (hL : P91.left R) : IsArtinianRing R := by
  have : WellFoundedGT (Ideal Rᵐᵒᵖ) := hn.wellFoundedGT
  -- `r(L)`, as a right ideal of `R`, i.e. a left ideal of `Rᵐᵒᵖ`.
  let f : Ideal R → Ideal Rᵐᵒᵖ := fun L =>
    { carrier := {y : Rᵐᵒᵖ | ∀ b ∈ L, b * y.unop = 0}
      zero_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb => by
        have : (x + y).unop = x.unop + y.unop := rfl
        rw [this, mul_add, hx b hb, hy b hb, add_zero]
      smul_mem' := fun c x hx b hb => by
        have : (c • x : Rᵐᵒᵖ).unop = x.unop * c.unop := rfl
        rw [this, ← mul_assoc, hx b hb, zero_mul] }
  have hanti : StrictAnti f := by
    intro L₁ L₂ h
    refine lt_of_le_of_ne (fun y hy b hb => hy b (h.le hb)) fun heq => ?_
    obtain ⟨b, hbL₂, hbL₁⟩ := IsConcreteLE.exists_of_lt h
    refine hbL₁ ?_
    have hmem := hL L₁
    rw [← SetLike.mem_coe, ← hmem]
    intro y hy
    exact (heq.ge (show MulOpposite.op y ∈ f L₁ from fun x hx => hy x hx)) b hbL₂
  exact hanti.wellFoundedLT

/-- **Opposite-ring form of Lam (15.1), (3) ⟹ (1).** A left Noetherian ring that is dual on both
sides is quasi-Frobenius. This is the backward half of `LOG_000079` and `LOG_000080`. It uses
`P19.injective_of_dual`, which turns the two double-annihilator conditions into Baer's criterion
for `_R R` with no chain condition beyond `hn` and no injectivity input at all.

The two-sidedness of the dual hypothesis is essential — see the Björk-example discussion in
`DartLean/Slop/RingTheorems/T80.lean`. -/
theorem P19_of_isNoetherianRing_of_dual {R : Type u} [Ring R] (hn : IsNoetherianRing R)
    (hL : P91.left R) (hR : P91.right R) : P19 R := by
  have : IsNoetherianRing R := hn
  refine ⟨hn, P19.injective_of_dual (fun L b hb => ?_) (fun T b hb => ?_)⟩
  · have h := hL L
    rw [← SetLike.mem_coe, ← h]
    exact hb
  · have h := hR T
    rw [← SetLike.mem_coe, ← h]
    exact hb

end DartLean
