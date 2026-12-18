/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.ClosureLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
# The closure tower inside an eligible subclass (`general_levelClosure`, cycle 102)

The paper's second paragraph of Convention 5.3: "For a fixed definable bound function, choose
successive members of T beyond all its values on the ordinals below the previous member, and take
their countable supremum. This gives arbitrarily large members of T strictly closed under that
bound." This is `infra78ClosedTower` (`ClosureLevel.lean`) with the successive members chosen in
`T` (an unbounded, countably-sup-closed class) instead of the next eligible level of `P`.
-/

@[expose] public section

universe u

open Cardinal

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The `ω`-tower of the closure level. -/
noncomputable def infra78ClosedTowerT (P : SingleModelData K) (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) :
    ℕ → Cardinal.{u}
  | 0 => Classical.choose (hunb (max κ (Order.succ (max (ls K) ℵ₀))))
  | n + 1 =>
      let prev := infra78ClosedTowerT P T hunb κ n
      Classical.choose (hunb (Order.succ (max
        (max ((2 : Cardinal.{u}) ^ prev ⊔ closureBound P.D.t P.g prev)
          (infra69PadRecursion prev (max (ls K) ℵ₀) prev (Order.succ prev).ord))
        (max (infra78HBound P prev) (ls K)))))

theorem infra_78_closedTowerT_mem (P : SingleModelData K) (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) (n : ℕ) :
    infra78ClosedTowerT P T hunb κ n ∈ T := by
  cases n with
  | zero => exact (Classical.choose_spec (hunb _)).2
  | succ n => exact (Classical.choose_spec (hunb _)).2

theorem infra_78_closedTowerT_zero_ge (P : SingleModelData K) (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) :
    max κ (Order.succ (max (ls K) ℵ₀)) ≤ infra78ClosedTowerT P T hunb κ 0 :=
  (Classical.choose_spec (hunb _)).1


theorem infra_78_closedTowerT_succ_gt (P : SingleModelData K) (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (κ : Cardinal.{u}) (n : ℕ) :
    max (max ((2 : Cardinal.{u}) ^ infra78ClosedTowerT P T hunb κ n ⊔
        closureBound P.D.t P.g (infra78ClosedTowerT P T hunb κ n))
      (infra69PadRecursion (infra78ClosedTowerT P T hunb κ n) (max (ls K) ℵ₀)
        (infra78ClosedTowerT P T hunb κ n) (Order.succ (infra78ClosedTowerT P T hunb κ n)).ord))
      (max (infra78HBound P (infra78ClosedTowerT P T hunb κ n))
        (ls K)) <
      infra78ClosedTowerT P T hunb κ (n + 1) :=
  Order.succ_le_iff.mp (Classical.choose_spec (hunb _)).1


/-- **The supremum of an admissible tower lies in the closure tail.** Any `ω`-tower in `T` whose
  steps
dominate the closure-tower step of `infra78ClosedTowerT` has its supremum in `closureTail P T`. -/
theorem infra_78_towerT_sup_mem_of (P : SingleModelData K) (T : Set Cardinal.{u})
    (hsup : CountablySupClosed T) (κ : Cardinal.{u}) (tower : ℕ → Cardinal.{u})
    (hmem : ∀ n, tower n ∈ T)
    (h0 : max κ (Order.succ (max (ls K) ℵ₀)) ≤ tower 0)
    (hgt : ∀ n, max (max ((2 : Cardinal.{u}) ^ tower n ⊔ closureBound P.D.t P.g (tower n))
      (infra69PadRecursion (tower n) (max (ls K) ℵ₀) (tower n) (Order.succ (tower n)).ord))
      (max (infra78HBound P (tower n)) (ls K)) < tower (n + 1)) :
    κ ≤ (⨆ n, tower n) ∧ (⨆ n, tower n) ∈ General.closureTail P T := by
  have hsm : StrictMono tower := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    refine ((cantor _).trans_le ?_).trans (hgt n)
    exact le_sup_left.trans ((le_max_left _ _).trans (le_max_left _ _))
  let b : Cardinal.{u} := max (ls K) ℵ₀
  let t := P.D.t
  let g := P.g
  let μ : Cardinal.{u} := ⨆ n, tower n
  have hle : ∀ n, tower n ≤ μ := fun n => le_ciSup (f := tower) bddAbove_of_small n
  have h0' : max κ (Order.succ (max (ls K) ℵ₀)) ≤ μ :=
    h0.trans (hle 0)
  have hμge : κ ≤ μ := le_trans (le_max_left _ _) h0'
  have hinf : ℵ₀ ≤ μ :=
    le_trans (le_max_right (ls K) ℵ₀)
      (le_trans (le_of_lt (Order.lt_succ (max (ls K) ℵ₀)))
        (le_trans (le_max_right κ _) h0'))
  have hbelow : ∀ x, x < μ → ∃ n, x < tower n := fun x hx =>
    (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hx
  have hSL : μ.IsStrongLimit := by
    refine ⟨(aleph0_pos.trans_le hinf).ne', fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hbelow x hx
    have h2 : (2 : Cardinal.{u}) ^ tower n < tower (n + 1) :=
      lt_of_le_of_lt (le_sup_left.trans ((le_max_left _ _).trans (le_max_left _ _))) (hgt n)
    exact (power_le_power_left two_ne_zero (le_of_lt hn)).trans_lt (h2.trans_le (hle (n + 1)))
  have hcof : Ordinal.cof μ.ord = ℵ₀ := by
    rw [Ordinal.iSup_ord]
    exact cof_iSup_nat_of_strictMono (fun n => (tower n).ord)
      fun i j hij => ord_lt_ord.mpr (hsm hij)
  have hworking : IsWorkingLevel μ := ⟨hinf, hSL, hcof⟩
  have hclosedFun : IsClosurePoint {t, g} μ := by
    refine ⟨hworking, fun u hu => ⟨fun θ _ hθμ => ?_⟩⟩
    obtain ⟨n, hn⟩ := hbelow θ hθμ
    have hbound : t θ ⊔ g θ ≤ closureBound t g (tower n) := le_closureBound t g (le_of_lt hn)
    have hstep : closureBound t g (tower n) < μ :=
      ((le_sup_right.trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt
        (hgt n)).trans_le (hle (n + 1))
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact (le_sup_left.trans hbound).trans_lt hstep
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      exact (le_sup_right.trans hbound).trans_lt hstep
  have hls : ls K < μ := by
    refine (Order.lt_succ (ls K)).trans_le ?_
    refine le_trans ?_ h0'
    exact le_trans (Order.succ_le_succ (le_max_left (ls K) ℵ₀)) (le_max_right κ _)
  have hel : μ ∈ P.eligible := ⟨hclosedFun, hls⟩
  have hrec : ∀ σ, ℵ₀ ≤ σ → σ < μ → ∀ β₀, β₀ < μ →
      infra69PadRecursionClosed σ b β₀ μ := by
    intro σ hσinf hσμ β₀ hβ
    obtain ⟨nσ, hnσ⟩ := hbelow σ hσμ
    obtain ⟨nβ, hnβ⟩ := hbelow β₀ hβ
    let N := max nσ nβ
    have hσN : σ ≤ tower N :=
      (le_of_lt hnσ).trans (hsm.monotone (le_max_left nσ nβ))
    have hβN : β₀ ≤ tower N :=
      (le_of_lt hnβ).trans (hsm.monotone (le_max_right nσ nβ))
    have hord : (Order.succ σ).ord ≤ (Order.succ (tower N)).ord :=
      ord_le_ord.mpr (Order.succ_le_succ hσN)
    have hle' : infra69PadRecursion σ b β₀ (Order.succ σ).ord ≤
        infra69PadRecursion (tower N) b (tower N) (Order.succ (tower N)).ord := by
      refine le_trans (infra_615_pad_mono_arg hσN _) ?_
      refine le_trans (infra_69_pad_recursion_mono_start hβN _) ?_
      exact infra_69_pad_recursion_mono _ _ _ hord
    exact hle'.trans_lt (((le_max_right _ _).trans (le_max_left _ _)).trans_lt
      ((hgt N).trans_le (hle (N + 1))))
  have hμT : μ ∈ T :=
    hsup.sup tower (hmem)
      hsm
  refine ⟨hμge, hμT, ?_, ?_⟩
  · intro σ hσ hσμ
    refine ⟨⟨hel, fun β₀ hβ => hrec σ hσ hσμ β₀ hβ⟩, ?_⟩
    obtain ⟨n, hn⟩ := hbelow σ hσμ
    have hh : infra73H P σ < tower (n + 1) :=
      ((infra_78_le_hBound P hn.le).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt
        (hgt n)
    have hσ1 : σ < tower (n + 1) := hn.trans (hsm (Nat.lt_succ_self n))
    have hmax : max σ (infra73H P σ) < μ := (max_lt hσ1 hh).trans_le (hle (n + 1))
    exact Order.succ_le_of_lt hmax
  · intro θ hθ
    obtain ⟨n, hn⟩ := hbelow θ hθ
    exact ⟨tower n, hmem n, hn,
      (hsm (Nat.lt_succ_self n)).trans_le (hle (n + 1))⟩


/-- **The supremum of the closure tower lies in both closure tails (proved).** The tower step
dominates the `infra615Tower` step (it contains `2^x ⊔ closureBound t g x` and the profile
recursion at `x`), so the same supremum is in `infra78ClosedTail P` and in
`infra615Closed P`: no closure of either set under `ω`-suprema is assumed. -/
theorem infra_78_closedTowerT_sup_mem (P : SingleModelData K) (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (hsup : CountablySupClosed T)
    (κ : Cardinal.{u}) :
    κ ≤ (⨆ n, infra78ClosedTowerT P T hunb κ n) ∧
      (⨆ n, infra78ClosedTowerT P T hunb κ n) ∈ General.closureTail P T :=
  infra_78_towerT_sup_mem_of P T hsup κ _ (infra_78_closedTowerT_mem P T hunb κ)
    (infra_78_closedTowerT_zero_ge P T hunb κ) (infra_78_closedTowerT_succ_gt P T hunb κ)

/-- The bound of `g` below `x`: `⨆ σ < x, g σ`. -/
noncomputable def gBelow (g : Cardinal.{u} → Cardinal.{u}) (x : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ σ : Set.Iio x, g σ

theorem le_gBelow (g : Cardinal.{u} → Cardinal.{u}) {x σ : Cardinal.{u}} (h : σ < x) :
    g σ ≤ gBelow g x :=
  le_ciSup (f := fun σ : Set.Iio x => g σ) bddAbove_of_small ⟨σ, h⟩

/-- The closure tower with the extra requirement that each step is beyond all values of `g` below
  the
previous member (Convention 5.3: "choose successive members of T beyond all its values on the
ordinals
below the previous member"). -/
noncomputable def generalClosedTowerG (P : SingleModelData K) (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (g : Cardinal.{u} → Cardinal.{u})
    (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => Classical.choose (hunb (max κ (Order.succ (max (ls K) ℵ₀))))
  | n + 1 =>
      let prev := generalClosedTowerG P T hunb g κ n
      Classical.choose (hunb (Order.succ (max (max
        (max ((2 : Cardinal.{u}) ^ prev ⊔ closureBound P.D.t P.g prev)
          (infra69PadRecursion prev (max (ls K) ℵ₀) prev (Order.succ prev).ord))
        (max (infra78HBound P prev) (ls K))) (gBelow g prev))))

/-- **Closure of the tail under a bound.** For every bound `g` the closure tail `closureTail P T`
has arbitrarily large members above `ℵ₀` closed under `g`: the supremum of `generalClosedTowerG`.
-/
theorem general_closedTail_under (P : SingleModelData K) (T : Set Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) (hsup : CountablySupClosed T)
    (g : Cardinal.{u} → Cardinal.{u}) (κ : Cardinal.{u}) :
    ∃ μ, κ ≤ μ ∧ μ ∈ General.closureTail P T ∧ ℵ₀ < μ ∧
      ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ := by
  let tower := generalClosedTowerG P T hunb g κ
  have hmem : ∀ n, tower n ∈ T := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hunb _)).2
    | succ n => exact (Classical.choose_spec (hunb _)).2
  have h0 : max κ (Order.succ (max (ls K) ℵ₀)) ≤ tower 0 := (Classical.choose_spec (hunb _)).1
  have hgt' : ∀ n, max (max (max ((2 : Cardinal.{u}) ^ tower n ⊔ closureBound P.D.t P.g (tower n))
      (infra69PadRecursion (tower n) (max (ls K) ℵ₀) (tower n) (Order.succ (tower n)).ord))
      (max (infra78HBound P (tower n)) (ls K))) (gBelow g (tower n)) < tower (n + 1) :=
    fun n => Order.succ_le_iff.mp (Classical.choose_spec (hunb _)).1
  have hgt : ∀ n, max (max ((2 : Cardinal.{u}) ^ tower n ⊔ closureBound P.D.t P.g (tower n))
      (infra69PadRecursion (tower n) (max (ls K) ℵ₀) (tower n) (Order.succ (tower n)).ord))
      (max (infra78HBound P (tower n)) (ls K)) < tower (n + 1) :=
    fun n => lt_of_le_of_lt (le_max_left _ _) (hgt' n)
  obtain ⟨hκ, hcl⟩ := infra_78_towerT_sup_mem_of P T hsup κ tower hmem h0 hgt
  have hsm : StrictMono tower := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    refine ((cantor _).trans_le ?_).trans (hgt n)
    exact le_sup_left.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hle : ∀ n, tower n ≤ ⨆ n, tower n := fun n => le_ciSup (f := tower) bddAbove_of_small n
  refine ⟨_, hκ, hcl, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (h0.trans (hle 0))
    exact lt_of_le_of_lt (le_max_right (ls K) ℵ₀) ((Order.lt_succ _).trans_le (le_max_right _ _))
  · intro σ _ hσ
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hσ
    exact ((le_gBelow g hn).trans_lt (lt_of_le_of_lt (le_max_right _ _) (hgt' n))).trans_le
      (hle (n + 1))

/-- Levels of a closure tail strictly above `ℵ₀` and closed under a bound `g`. -/
abbrev testingClosed {S : SystemShape.{u}} {W : WorkingScheme K S} {T : Set Cardinal.{u}}
    (C : General.LevelClosure W T) (g : Cardinal.{u} → Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ ∈ C.tail ∧ ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ}

theorem testingClosed_mem_eligible {T : Set Cardinal.{u}}
    (C : General.LevelClosure W T) (g : Cardinal.{u} → Cardinal.{u})
    {μ : Cardinal.{u}} (hμ : μ ∈ testingClosed C g) : μ ∈ C.P.eligible := by
  have htail : μ ∈ infra73TailSet C.P ℵ₀ := hμ.1.2.1 ℵ₀ (le_refl ℵ₀) hμ.2.1
  exact htail.1.1

/-- A strictly increasing sequence of `g`-closed closure-tail levels has its supremum in the
same class. Each level is already a closure point, so the supremum is a closure point, stays
recursion-closed below itself, and remains closed under `g`. -/
theorem testingClosed_countablySupClosed {S : SystemShape.{u}} {W : WorkingScheme K S}
    {T : Set Cardinal.{u}} (C : General.LevelClosure W T) (hsup : CountablySupClosed T)
    (g : Cardinal.{u} → Cardinal.{u}) : CountablySupClosed (testingClosed C g) where
  sup f hf hstrict := by
    change (⨆ n, f n) ∈ testingClosed C g
    let P := C.P
    let μ : Cardinal.{u} := ⨆ n, f n
    have hle (n : ℕ) : f n ≤ μ := le_ciSup (f := f) bddAbove_of_small n
    have hbelow {θ : Cardinal.{u}} (hθ : θ < μ) : ∃ n, θ < f n :=
      (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hθ
    have hlt (n : ℕ) : f n < μ :=
      (hstrict (Nat.lt_succ_self n)).trans_le (hle (n + 1))
    have hel (n : ℕ) : f n ∈ P.eligible := testingClosed_mem_eligible C g (hf n)
    have hinf : ℵ₀ ≤ μ := (P.aleph0_le (hel 0)).trans (hle 0)
    have hworking : IsWorkingLevel μ := by
      refine ⟨hinf, ⟨(aleph0_pos.trans_le hinf).ne', ?_⟩, ?_⟩
      · intro θ hθ
        obtain ⟨n, hn⟩ := hbelow hθ
        exact ((hel n).1.working.strongLimit.isStrongPrelimit hn).trans_le (hle n)
      · rw [Ordinal.iSup_ord]
        exact cof_iSup_nat_of_strictMono _ (fun _ _ h => ord_lt_ord.mpr (hstrict h))
    have hclosedFun : IsClosurePoint {P.D.t, P.g} μ := by
      refine ⟨hworking, fun u hu => ⟨fun θ hθinf hθμ => ?_⟩⟩
      obtain ⟨n, hn⟩ := hbelow hθμ
      exact (((hel n).1.closed u hu).below θ hθinf hn).trans_le (hle n)
    have hls : ls K < μ := lt_trans (hel 0).2 (hlt 0)
    have hPel : μ ∈ P.eligible := ⟨hclosedFun, hls⟩
    have hμT : μ ∈ T := hsup.sup f (fun n => (hf n).1.1) hstrict
    refine ⟨⟨hμT, ?_, ?_⟩, lt_of_lt_of_le (hf 0).2.1 (hle 0), ?_⟩
    · intro σ hσ hσμ
      obtain ⟨nσ, hnσ⟩ := hbelow hσμ
      refine ⟨⟨hPel, fun β₀ hβ => ?_⟩, ?_⟩
      · obtain ⟨nβ, hnβ⟩ := hbelow hβ
        let N := max nσ nβ
        have hσN : σ < f N :=
          hnσ.trans_le (StrictMono.monotone hstrict (le_max_left nσ nβ))
        have hβN : β₀ < f N :=
          hnβ.trans_le (StrictMono.monotone hstrict (le_max_right nσ nβ))
        have hTN : f N ∈ infra73TailSet P σ := (hf N).1.2.1 σ hσ hσN
        have hpad : infra69PadRecursion σ (max (ls K) ℵ₀) β₀ (Order.succ σ).ord < f N := by
          simpa [infra69PadRecursionClosed] using hTN.1.2 β₀ hβN
        exact hpad.trans_le (hle N)
      · have hT : f nσ ∈ infra73TailSet P σ := (hf nσ).1.2.1 σ hσ hnσ
        exact hT.2.trans (hle nσ)
    · intro θ hθ
      obtain ⟨n, hn⟩ := hbelow hθ
      exact ⟨f n, (hf n).1.1, hn, hlt n⟩
    · intro σ hσ hσμ
      obtain ⟨n, hn⟩ := hbelow hσμ
      exact ((hf n).2.2 σ hσ hn).trans_le (hle n)

end AEC
