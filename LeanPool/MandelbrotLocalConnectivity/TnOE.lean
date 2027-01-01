/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnOD

/-! # The tuning data, package O, V: the angles

Paper proof: `notes-review/TunPackages-proof.md`, O7.
**`Sys.angleTuning : AngleTuning T (RR T) Phi Rb`**, from `DHT` and `TuneRay`. For `y = 1/4` the
angle is `0` or `1`, since every other periodic ray lands at a root of a portrait (`Itf.pairs`).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co HRes q4 Tuned Kn)
open MLC.Prim (fill comp_snoc wordPeriod_snoc)
open MLC.Annul (wordPeriod_pos)
open MLC.Btt (Phi Rb Yb)

/-- binary words -/
lemma val_bin :
    ∀ x : List ℕ,
      (∀ b ∈ x, b = 0 ∨ b = 1) →
        (Sib.val 1 x = 0 ∧ x = List.replicate x.length 0) ∨
          (Sib.val 1 x + 1 = 2 ^ x.length ∧ x = List.replicate x.length 1) ∨
            (0 < Sib.val 1 x ∧ Sib.val 1 x + 1 < 2 ^ x.length)
  | [], _ => Or.inl ⟨rfl, rfl⟩
  | b :: x, h =>
    by
    have ih := val_bin x fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h0 : 0 < 2 ^ x.length := by positivity
    have h1 : x ≠ [] → 2 ≤ 2 ^ x.length := fun h2 => by
      simpa using Nat.pow_le_pow_right (n := 2) two_pos (List.length_pos_iff.2 h2)
    have e : 2 ^ (b :: x).length = 2 * 2 ^ x.length := by
      rw [List.length_cons, pow_succ, mul_comm]
    have e' : Sib.val 1 (b :: x) = b * 2 ^ x.length + Sib.val 1 x := by simp [Sib.val]
    rw [e, e', List.length_cons, List.replicate_succ, List.replicate_succ, List.cons.injEq,
      List.cons.injEq]
    by_cases hx : x = []
    · subst hx
      rcases h b List.mem_cons_self with rfl | rfl
      · exact Or.inl ⟨by simp [Sib.val], rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨by simp [Sib.val], rfl, rfl⟩)
    · have h1 := h1 hx
      rcases h b List.mem_cons_self with rfl | rfl
      · rcases ih with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl ⟨by omega, rfl, h3⟩
        · exact Or.inr (Or.inr (by constructor <;> omega))
        · exact Or.inr (Or.inr (by constructor <;> omega))
      · rcases ih with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inr (by constructor <;> omega))
        · exact Or.inr (Or.inl ⟨by omega, rfl, h3⟩)
        · exact Or.inr (Or.inr (by constructor <;> omega))

/-- a periodic ray that lands at `1/4` has the angle `0` or `1` -/
lemma quarter_ray {x : List ℕ} (hx : x ≠ []) (hb : ∀ b ∈ x, b = 0 ∨ b = 1)
    (h : PLands Phi (Sib.ang 1 x) (1 / 4)) :
    x = List.replicate x.length 0 ∨ x = List.replicate x.length 1 :=
  by
  rcases val_bin x hb with h1 | h1 | ⟨h1, h2⟩
  · exact Or.inl h1.2
  · exact Or.inr h1.2
  · exfalso
    have hL := List.length_pos_iff.2 hx
    have h3 : (1 : ℝ) < 2 ^ x.length := one_lt_pow₀ one_lt_two hL.ne'
    have h4 : (Sib.val 1 x : ℝ) + 1 < 2 ^ x.length := by exact_mod_cast h2
    have h5 : (0 : ℝ) < Sib.val 1 x := by exact_mod_cast h1
    have e : Sib.ang 1 x = Sib.val 1 x / (2 ^ x.length - 1) := by rw [Sib.ang, one_mul]
    have hp : (0 : ℝ) < 2 ^ x.length - 1 := by linarith
    have hF : Sib.ang 1 x ∈ Fx x.length := by
      rw [e]
      refine ⟨div_pos h5 hp, by rw [div_lt_one hp]; linarith, (Sib.val 1 x : ℤ), ?_⟩
      push_cast; field_simp; ring
    obtain ⟨r, -, h6, h7, -⟩ := itf.pairs cuspU (Near.schottky Uz.planeUnif) hL _ hF
    exact h6 (tendsto_nhds_unique h7 h)

lemma ang_replicate {n L A : ℕ} (hn : 0 < n) (hL : 0 < L) :
    Sib.ang n (List.replicate L A) = A / (2 ^ n - 1) :=
  by
  have h1 := Sib.val_replicate n A L
  have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  have h3 : (1 : ℝ) < 2 ^ (n * L) := one_lt_pow₀ one_lt_two (Nat.mul_pos hn hL).ne'
  rw [Sib.ang, List.length_replicate, div_eq_div_iff (by linarith) (by linarith)]
  exact h1

namespace Sys
variable {T : TuningData} {a a' : T.P → ℝ} (S : Sys T a a')
include S

theorem angleTuning (hT : Tun.DHT) (hR : Tun.TuneRay) : AngleTuning T (RR T) Phi Rb
    where
  tune v i _ z d A B hS hC x hx hb y
    hy := by
    set N := T.wordPeriod (v ++ [i]) with hN
    have hN0 : 0 < N := wordPeriod_pos _
    have P := itf.portrait hS.cyc (satPar_prim hS) (by have := hS.two_le; omega) hC
    rw [← wordPeriod_snoc, ← hN] at P
    obtain ⟨s, s', P', h, -⟩ := S.word hT v i
    obtain ⟨-, e1, e2⟩ := root_same P P'
    subst e1 e2
    by_cases hq : y = q4
    · have hL := List.length_pos_iff.2 hx
      subst hq
      rcases quarter_ray hx hb hy with e | e
      · rw [e, List.map_replicate, ite_eq_left rfl, ang_replicate hN0 hL]; exact P.lands
      · rw [e, List.map_replicate, ite_eq_right one_ne_zero, ang_replicate hN0 hL];
        exact P.lands'
    · obtain ⟨c, h1, h2, h3, h4⟩ := hR N A B _ P x hx hb y hy hq
      rw [← h.img] at h1
      obtain ⟨_, ⟨y', rfl⟩, rfl⟩ := h1
      have h5 : y' ≠ q4 := fun e => h2 (by rw [e]; rfl)
      rw [Tun.hres_unique hN0 h4 (h.cls y' (Or.inl h5))]; exact h3
  all q
    hq :=
    by
    have D : SatPar (Chart.cardioid (Chart.e (1 / q))) 1 q (Chart.e (1 / q) / 2) 1 :=
      ⟨by simpa using cardioid_cycle (Chart.e (1 / q)), Nat.coprime_one_left q, by omega,
        hq⟩
    obtain ⟨t, t', C⟩ := itf.mil_arc D
    have P := itf.portrait D.cyc (satPar_prim D) (by omega) C
    rw [one_mul] at P
    have hm : Max q t t' (Chart.cardioid (Chart.e (1 / q))) := fun m s s' u P₂ h =>
      by
      have h1 := h ⟨P.root_mem, Or.inl rfl⟩
      by_cases hr : Chart.cardioid (Chart.e (1 / q)) = u
      · subst hr; exact (root_same P P₂).1.symm
      · have h2 := Fbr.ren_repels (renorm_off P₂ h1 hr) one_pos P₂.two_le D.cyc.fix
        rw [D.cyc.mult, Chart.norm_e] at h2; exact absurd h2 (lt_irrefl _)
    obtain ⟨i, h1, rfl, rfl, h4⟩ := S.all _ _ _ _ P hm
    have hs : T.satellite i :=
      (S.sat i).2
        (by_contra fun h =>
          prim_root P h
            (PrimCopy.cardioid_closure
              (by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Chart.norm_e])))
    refine ⟨i, hs, cardioid_inj (Chart.norm_e _).le (Chart.norm_e _).le ?_⟩
    rw [← (S.rot i hs).2, h4]

end Sys

end MLC.Tn
