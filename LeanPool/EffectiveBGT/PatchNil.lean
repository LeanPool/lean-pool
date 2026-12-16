/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchBall
public import LeanPool.EffectiveBGT.PatchStage

/-! The quotient of the developed patch has class bounded by
the height of the original chart tower. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Subgroup Local Local.Paths Local.Chart
open scoped Pointwise commutatorElement

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ : ℝ} {x y : G} {r : ℕ} {δ : ℝ}
  {g : Fin r → R.Class} {m : Fin r → ℝ} {S : ℕ → R.Class → Prop}
  (P : Patch R ρ H)

open Classical in
theorem backwards (hx : x ∈ R.inner (1 * ρ)) (hy : y ∈ R.inner (1 * ρ)) :
    let M := R.quotient P.h
    let π := R.pi P.h
    ∃ z ∈ R.inner (1 * ρ), P.q z = ⁅(P.q x)⁻¹, (P.q y)⁻¹⁆ ∧
      M.mul (M.total (π y) (π x)) (π z) (M.total (π x) (π y)) := by
  intro M π
  obtain ⟨z, hz, e⟩ := P.mem.mp (P.comm (R.inverse P.h hx) (R.inverse P.h hy) le_rfl le_rfl)
  rw [one_mul] at hz
  rw [P.inverse (P.big hx (by norm_num)), P.inverse (P.big hy (by norm_num))] at e
  obtain ⟨a, ae⟩ := P.prod hx hy (by norm_num : (1 : ℝ) + 2 * 1 ≤ 3) (by norm_num)
  obtain ⟨b, be⟩ := P.prod hy hx (by norm_num : (1 : ℝ) + 2 * 1 ≤ 3) (by norm_num)
  obtain ⟨c, ce⟩ := P.prod b hz (by norm_num : (3 : ℝ) + 2 * 1 ≤ 5) (by norm_num)
  have f : L.total (L.total y x) z = L.total x y := by
    apply P.inj (P.big c (by norm_num)) (P.big a (by norm_num))
    rw [ce, be, e, ae, commutatorElement_def]
    group
  have e1 : M.total (π x) (π y) = π (L.total x y) :=
    M.total_eq (R.descend P.h (P.small hx) (P.small hy)
      (R.mono (by linarith [P.cap]) a) (total_mul P.h hx.1.1 hy.1.1 (by decide)))
  have e2 : M.total (π y) (π x) = π (L.total y x) :=
    M.total_eq (R.descend P.h (P.small hy) (P.small hx)
      (R.mono (by linarith [P.cap]) b) (total_mul P.h hy.1.1 hx.1.1 (by decide)))
  refine ⟨z, hz,?_,?_⟩
  · rw [q, e, P.send_comm (P.U.inv_mem (P.member hx)) (P.U.inv_mem (P.member hy)),
      P.send_inv (P.member hx), P.send_inv (P.member hy)]
    rfl
  rw [e1, e2]
  exact R.descend P.h (R.mono (by linarith [P.cap]) b) (P.small hz)
    (R.mono (by linarith [P.cap]) a) (f ▸ total_mul P.h b.1.1 hz.1.1 (by decide))

open Classical in
theorem nil (T : Tower δ (R.chart P.h) g m S) (cut : δ ≤ 1 / 1000000)
    (enough : Chart.growth r * (10 * (1 * ρ)) ≤ δ) :
    upperCentralSeries P.W r = ⊤ := by
  have small {x} (hx : x ∈ R.inner (1 * ρ)) :
      Chart.growth r * (R.chart P.h).d (R.pi P.h x) ≤ δ := by
    change Chart.growth r * R.size _ ≤ _
    rw [R.size_pi P.h (P.small hx)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
      (growth_pos _).le).trans enough
  have step (i j : ℕ) (e : i + j = r) (x) (hx : x ∈ R.inner (1 * ρ))
      (l : S i (R.pi P.h x)) : P.q x ∈ upperCentralSeries P.W j := by
    induction j generalizing i x with
    | zero =>
      rw [Nat.add_zero] at e
      rw [e, T.bottom] at l
      change P.q x = 1
      rw [← P.q_one]
      exact (P.q_eq hx (R.unit P.h (by have := P.pos; positivity))).mpr l
    | succ j ih =>
      apply inv_mem_iff.mp
      apply generators P.gen
      intro v hv
      obtain ⟨y, hy, rfl⟩ := P.mem_ball.mp hv
      have hy' := R.inverse P.h hy
      obtain ⟨z, hz, eq, comm⟩ := P.backwards hx hy'
      rw [P.q_inv hy, _root_.inv_inv] at eq
      rw [← eq]
      exact ih (i + 1) (by omega) z hz (T.advance (by omega) l ((small hx).trans cut)
        ((small hy').trans cut) ((small hz).trans cut) comm)
  apply top_unique
  rw [← P.gen]
  apply (Subgroup.closure_le _).mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := P.mem_ball.mp hw
  exact step 0 _ (zero_add _) x hx (T.tiny (cut.trans (by norm_num)) _ (small hx))

end BGT.Layers.Patch
