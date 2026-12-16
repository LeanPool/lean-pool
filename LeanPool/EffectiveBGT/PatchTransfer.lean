/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GateRank
public import LeanPool.EffectiveBGT.RankCentral
public import LeanPool.EffectiveBGT.PatchSeparated

/-! Compare the conjugation action in the cyclic development and the
subgroup in the ambient group. The two are images of a common group
of lifts. The comparison does not assume global injectivity. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Subgroup Local Local.Paths Gap.Small

variable {G H : Type} [Group G] [Group H] {K : Local.Budget} {A : Finset G}
  {R : Regular (Global.total G) A K} {ρ : ℝ} {N r : ℕ} (P : Patch R ρ H)

open Classical in
/-- Representatives in the generated subgroup for the image of the small patch ball. -/
def lifts (N : ℕ) := sect P.U (P.img (1 / N))

open Classical in
theorem lift_q (N : ℕ) : (span (P.lifts N)).map (QuotientGroup.mk' P.I) = span (P.T N) := by
  rw [← span_image]
  congr 1
  ext w
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    obtain ⟨x, hx, e⟩ := P.mem.mp (mem_sect.mp hy)
    exact P.mem_ball.mpr ⟨x, hx, by rw [q, e, P.send_apply y.property]⟩
  intro h
  obtain ⟨x, hx, rfl⟩ := P.mem_ball.mp h
  have a := P.member (P.within hx one_le)
  exact mem_image.mpr ⟨⟨_, a⟩, mem_sect.mpr (P.mem.mpr ⟨x, hx, rfl⟩), (P.send_apply a).symm⟩

variable (ψ : H →* G) (back : ∀ x ∈ R.inner (20 * ρ), ψ (P.f x) = x)
include back

open Classical in
theorem lift_g (N : ℕ) :
    (span (P.lifts N)).map (ψ.comp P.U.subtype) =
      span (innerSet P.h R ((1 / N) * ρ)) := by
  rw [← span_image]
  congr 1
  ext w
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    obtain ⟨x, hx, e⟩ := P.mem.mp (mem_sect.mp hy)
    change ψ y.val ∈ _
    rw [← e, back _ (P.big hx (one_le.trans (by norm_num)))]
    exact (mem_innerSet P.h R).mpr hx
  intro h
  have hx := (mem_innerSet P.h R).mp h
  have a := P.member (P.within hx one_le)
  exact mem_image.mpr ⟨⟨_, a⟩, mem_sect.mpr (P.mem.mpr ⟨w, hx, rfl⟩),
    back _ (P.big hx (one_le.trans (by norm_num)))⟩

open Classical in
theorem transfer (rank : RankLE (P.directions N) r)
    (cls : P.directions N ≤ upperCentralSeries (P.Action N) r) :
    let V := span (innerSet P.h R ((1 / N) * ρ))
    let I := (kernelBall P.h R).subgroupOf V
    ∃ _ : I.Normal, upperCentralSeries (V ⧸ I) (r + 1) = ⊤ ∧
      RankLE (⊤ : Subgroup ((V ⧸ I) ⧸ center (V ⧸ I))) r := by
  intro V I
  have bound : 1 / (N : ℝ) * ρ ≤ 1 / 100 := (mul_le_of_le_one_left P.pos.le one_le).trans
    (P.cap.trans (by norm_num))
  let : I.Normal := normal_subgroupOf_of_le_normalizer
    (ball_normal P.h R (by have := P.pos; positivity) bound)
  refine ⟨inferInstance, central_transfer (K := kernelBall P.h R)
    (P.lift_q N) (P.lift_g ψ back N) ?_ ?_ rank cls⟩
  · intro x _ hx
    have m : x.val ∈ P.img 0 := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨z, hz, e⟩ := P.mem.mp m
    change ψ x.val ∈ R.inner 0
    rw [← e, back _ (P.big hz (by norm_num))]
    rwa [zero_mul] at hz
  intro w e
  exact level_zero.mp ((QuotientGroup.eq_one_iff _).mp e)

end BGT.Layers.Patch
