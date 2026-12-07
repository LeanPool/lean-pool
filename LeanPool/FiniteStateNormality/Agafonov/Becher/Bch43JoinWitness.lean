/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Agafonov/Becher/Bch43JoinWitness.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22PlainCompression
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch32OracleCode
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch41Join
public import LeanPool.FiniteStateNormality.Agafonov.Becher.EvenSelfSimilarNormal

/-!
# A normal join with dependent coordinates

Becher, Carton and Heiber, *Finite-state independence* (2018),
Theorem 4.3. The even subsequence of the normal even-self-similar
stream is computed by a unary transducer, so it has conditional
compression ratio zero relative to the original stream.
-/

@[expose] public section



namespace Agafonov.Becher

open scoped ENNReal

/-- Read every input position and emit exactly the even-position letters. -/
private def evenProjectionTransducer : Transducer 2 1 where
  size := 2
  start := 0
  mask := fun _ => Finset.univ
  step := fun p a =>
    if p.val = 0 then
      some (1, [a ⟨0, Finset.mem_univ _⟩])
    else
      some (0, [])
  mask_nonempty := by
    intro p a _
    exact ⟨0, Finset.mem_univ _⟩

/-- The expected configuration after reading a given number of letters. -/
private def evenProjectionConfig (x : ℕ → Fin 2) (t : ℕ) :
    Config evenProjectionTransducer :=
  ⟨⟨t % 2, Nat.mod_lt _ (by omega)⟩,
    fun _ => t,
    prefixList (fun n => x (2 * n)) ((t + 1) / 2)⟩

private theorem prefixList_succ (z : ℕ → Fin 2) (n : ℕ) :
    prefixList z (n + 1) = prefixList z n ++ [z n] := by
  simpa [prefixList] using (prefix_add z n 1)

/-- One step toggles the phase and emits precisely at even positions. -/
private theorem evenProjection_next (x : ℕ → Fin 2) (t : ℕ) :
    evenProjectionTransducer.next (input1 x) (evenProjectionConfig x t) =
      some (evenProjectionConfig x (t + 1)) := by
  have hlt : t % 2 < 2 := Nat.mod_lt t (by omega)
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
  simp only [Transducer.next, evenProjectionTransducer, evenProjectionConfig,
    input1, Finset.mem_univ, ite_true]
  rcases hmod with heven | hodd
  · have hnext : (t + 1) % 2 = 1 := by omega
    have hcount : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
    have hidx : 2 * ((t + 1) / 2) = t := by omega
    have hstate : (1 : Fin 2) =
        ⟨(t + 1) % 2, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      exact hnext.symm
    have hword :
        prefixList (fun n : ℕ => x (2 * n)) ((t + 1) / 2) ++ [x t] =
          prefixList (fun n : ℕ => x (2 * n)) ((t + 1 + 1) / 2) := by
      rw [hcount, prefixList_succ, hidx]
    rw [ite_eq_left heven, Option.map_some]
    apply congrArg some
    refine (Config.mk.injEq _ _ _ _ _ _).mpr ⟨hstate, rfl, hword⟩
  · have hnext : (t + 1) % 2 = 0 := by omega
    have hcount : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
    have hnot : ¬ t % 2 = 0 := by omega
    have hstate : (0 : Fin 2) =
        ⟨(t + 1) % 2, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      exact hnext.symm
    rw [ite_eq_right hnot, Option.map_some]
    apply congrArg some
    refine (Config.mk.injEq _ _ _ _ _ _).mpr ⟨hstate, rfl, ?_⟩
    change prefixList (fun n : ℕ => x (2 * n)) ((t + 1) / 2) ++ [] = _
    rw [List.append_nil, hcount]

/-- The configuration formula holds at every finite time. -/
private theorem evenProjection_config (x : ℕ → Fin 2) (t : ℕ) :
    evenProjectionTransducer.config (input1 x) t =
      some (evenProjectionConfig x t) := by
  induction t with
  | zero =>
      simp [Transducer.config, Transducer.init, evenProjectionConfig,
        evenProjectionTransducer, prefixList]
  | succ t ih =>
      rw [Transducer.config, ih, Option.bind_some]
      exact evenProjection_next x t

/-- The even-position stream is the output of a total accepting unary run. -/
private theorem evenProjection_computes (x : ℕ → Fin 2) :
    evenProjectionTransducer.Computes (input1 x) (fun n => x (2 * n)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t
      rw [evenProjection_config x t]
      rfl
    · intro j N
      refine ⟨N, evenProjectionConfig x N, evenProjection_config x N, ?_⟩
      change N ≤ N
      exact le_rfl
    · intro N
      refine ⟨2 * N, evenProjectionConfig x (2 * N),
        evenProjection_config x (2 * N), ?_⟩
      change N ≤
        (prefixList (fun n => x (2 * n)) ((2 * N + 1) / 2)).length
      rw [prefix_length]
      omega
  · intro t c hc
    have heq : c = evenProjectionConfig x t :=
      Option.some.inj (hc.symm.trans (evenProjection_config x t))
    subst c
    change prefixList (fun n => x (2 * n)) ((t + 1) / 2) =
      prefixList (fun n => x (2 * n))
        (prefixList (fun n => x (2 * n)) ((t + 1) / 2)).length
    rw [prefix_length]

/-- Theorem 4.3: normal streams with a normal join need not be finite-state independent. -/
theorem normal_join_not_independent : normalJoinNotIndependentStatement := by
  obtain ⟨x, hx, hself⟩ := exists_normal_even_self_similar
  let y : ℕ → Fin 2 := fun n => x (2 * n)
  have hjoin : join y x = x := by
    funext n
    by_cases heven : n % 2 = 0
    · have hindex : n = 2 * (n / 2) := by omega
      simpa [join, y, heven] using congrArg x hindex.symm
    · have hindex : n = 2 * (n / 2) + 1 := by omega
      have hfix := hself (n / 2)
      rw [← hindex] at hfix
      simpa [join, y, heven] using hfix.symm
  have hjoinNormal : IsNormal (join y x) := by
    rw [hjoin]
    exact hx
  have hy : IsNormal y :=
    isNormal_join_left (by decide : 0 < 2) hjoinNormal
  have hcomp := evenProjection_computes x
  have hcond : rhoCond y x = 0 :=
    conditional_zero 2 (by decide : 2 ≤ 2) evenProjectionTransducer x y hcomp
  have hrho : rho y = 1 :=
    normal_rho_eq_one (by decide : 2 ≤ 2) y hy
  have hnot : ¬ FSIndependent y x := by
    intro hind
    have h01 : (0 : ℝ≥0∞) = 1 :=
      hcond.symm.trans (hind.1.trans hrho)
    exact (by simp : (0 : ℝ≥0∞) ≠ 1) h01
  exact ⟨y, x, hy, hx, hjoinNormal, hnot⟩

end Agafonov.Becher
