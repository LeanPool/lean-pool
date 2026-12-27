/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdD
public import LeanPool.MandelbrotLocalConnectivity.WrC
public import LeanPool.MandelbrotLocalConnectivity.TnBC
public import LeanPool.MandelbrotLocalConnectivity.TnCB
public import LeanPool.MandelbrotLocalConnectivity.WrA

/-!
# The top theorem without the theorem of Yoccoz at parabolic, Misiurewicz and indifferent parameters

The chain of `MLC/WrB.lean`, `MLC/WrC.lean` once more, with a countable exceptional set in the
place of the field `yoccoz` of `Wr.Out`.
* `Out₀`: `Wr.Out` without `yoccoz`; `sizes₀`, `dich₀`, `reduction₀`: the proofs of `Wr.sizes`,
  `Wr.dich`, `Wr.reduction`, with `Bd.lcAt_of_countable` at the leaf;
* `Core`, `Ren`: **the two open inputs**, the nonrenormalizable and the finitely renormalizable
  parameters in `Mrep` (all cycles repel, infinite critical orbit);
* `yoc_countable`: with these, `M` is locally connected at all parameters that are not infinitely
  renormalizable, outside a countable set;
* **`mlc_two`**: the top theorem from the two inputs; `mlc_yoc`: from Hubbard's statement for
  parameters in `Mrep` only. -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Bd
open MLC.Fib MLC.StarRot MLC.Wr
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit
open MLC.Tun (Po Co Tuned)
open MLC.LitRen (SameOrb)
open MLC.Tn (Sys TT)

/-- `Wr.Out` without the field `yoccoz` -/
structure Out₀ (T : TuningData) : Prop where
  tuning : TuningFacts T
  ren : LitRen T
  level_mem : ∀ c l, T.Itin c l → ∀ n, 1 ≤ n → T.lvlPeriod l n ∈ renPeriods c
  fiber : ∀ c l, T.Itin c l → (∀ c', T.Itin c' l → c' = c) → LCAt c
  /-- [Jas26a, Theorem 1.1] -/
  primitive :
    ∃ C : ℝ,
      ∀ w i,
        ¬T.satellite i →
          ∀ ψ,
            Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) →
              ∀ x ∈ T.copy (w ++ [i]), ‖(x : ℂ) - T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖
  /-- [Jas26b, Theorems 1.2, 1.3] at weak records -/
  record : ∃ (rot : T.P → ℝ) (θ C : ℝ) (p₀ : ℕ), 0 < θ ∧ θ < 1 ∧ RecordW T rot θ C p₀

lemma renPeriods_infinite₀ {T : TuningData} (O : Out₀ T) {c : M} {l : ℕ → T.P}
    (hl : T.Itin c l) : (renPeriods c).Infinite :=
  (Set.infinite_range_of_injective
        ((lvl_mono l).injective.comp (add_left_injective 1))).mono
    (by rintro _ ⟨n, rfl⟩; exact O.level_mem c l hl (n + 1) (by omega))

/-- **There is a number `b` such that a nest is eventually satellite with relative periods `≤ b`,
or it shrinks to a point.** [Jas26a, Theorem 1.1] for infinitely many primitive levels, [Jas26b,
Theorems 1.2, 1.3] at weak records for the others. -/
theorem dich₀ {T : TuningData} (O : Out₀ T) : ∃ b, ∀ l : ℕ → T.P, (∃ r, ∀ n, r ≤ n → T.satellite
    (l n) ∧ T.period (l n) ≤ b) ∨ ∀ c c', T.Itin c l → T.Itin c' l → c' = c := by
  obtain ⟨rot, θ, C, p₀, h0, h1, hrec⟩ := O.record
  have Sz : SizeClaims T rot := ⟨O.primitive, θ, C, p₀, h0, h1, fun l hl n hn hp hr => hrec l hl n
      hn hp fun k hk => (hr k hk).le⟩
  refine ⟨p₀, fun l => ?_⟩
  by_cases hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)
  · exact .inr fun c c' hl hc' => unique_of_small (shrink_primitive O.tuning Sz hp) hl hc'
  simp only [not_frequently, not_not, eventually_atTop] at hp
  obtain ⟨r, hr⟩ := hp
  -- it is enough to treat a tail of the nest
  have tail : ∀ s, (∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre (fun k => l (s + k)) n), ∀ y ∈ T.copy (T.pre
      (fun k => l (s + k)) n), ‖(x : ℂ) - y‖ ≤ ε) → ∀ c c', T.Itin c l → T.Itin c' l → c' = c :=
      fun s h c c' hl hc' => by
    obtain ⟨d, rfl, hd⟩ := shift s hl
    obtain ⟨d', rfl, hd'⟩ := shift s hc'
    rw [unique_of_small h hd hd']
  by_cases hb : ∃ b, ∀ k, T.period (l (r + k)) ≤ b
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨Q, m, h1, h2⟩ := exists_limsup hb
    rcases le_or_gt Q p₀ with hQ | hQ
    · refine .inl ⟨r + m, fun n hn => ⟨hr _ (by omega), ?_⟩⟩
      have := h1 (n - r) (by omega)
      rw [show r + (n - r) = n by omega] at this
      exact this.trans hQ
    · refine .inr (tail (r + m) (shrink_weak O.tuning h0 hrec (fun n => hr _ (by omega))
        fun N => ?_))
      obtain ⟨n, hn, hn'⟩ := frequently_atTop.1 h2 (m + N)
      have e : r + m + (n - m) = r + n := by omega
      refine ⟨n - m, by omega, ?_, fun k _ => ?_⟩
      · simp only [e, hn']; omega
      · simp only [e, hn']; rw [add_assoc]; exact h1 _ (by omega)
  · push Not at hb
    exact .inr (tail r (shrink_satellite O.tuning Sz (fun n => hr _ (by omega)) hb))

/-- **The sharp form.** There is a number `b` such that
* a parameter that is infinitely renormalizable, but not eventually satellite with relative
  periods `≤ b`, is alone in its small copies (no hypothesis is used here);
* `M` is locally connected if `DLSat b` holds;
* `M` is locally connected if `DLFib b` holds. -/
theorem reduction₀ {T : TuningData} {a a' : T.P → ℝ} (S : Sys T a a') (hT : Tun.DHT)
    (O : Out₀ T) (hY : ∃ E : Set M, E.Countable ∧ ∀ c ∉ E, ¬T.InfRen c → LCAt c) :
    ∃ b,
      (∀ c c' : M,
          (renPeriods c).Infinite →
            (¬∃ N, SatFrom N c ∧ FeigFrom N b (renPeriods c)) → SameCopies c c' → c' = c) ∧
        (DLSat b → LocallyConnectedSpace M) ∧ (DLFib b → LocallyConnectedSpace M) :=
  by
  obtain ⟨b, hb⟩ := dich₀ O
  have key :
    ∀ c l r,
      T.Itin c l →
        (∀ n, r ≤ n → T.satellite (l n) ∧ T.period (l n) ≤ b) →
          ∃ N, SatFrom N c ∧ FeigFrom N b (renPeriods c) :=
    fun c l r hl hr =>
    by
    refine
      ⟨T.lvlPeriod l r + 1, satFrom_of S hT O.ren hl fun n hn => (hr n hn).1, fun m hm hN =>
        ?_⟩
    exact feigFrom_of (O.level_mem c l hl) (fun n hn => (hr n hn).2) m hm (by omega)
  refine ⟨b, fun c c' hR hN hs => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, hl⟩ := (infRen_of O.ren hR).exists_itin T
    rcases hb l with ⟨r, hr⟩ | hu
    · exact absurd (key c l r hl hr) hN
    · exact hu c c' hl ((sameCopies_iff S hT O.ren hl).1 hs)
  · obtain ⟨E, hE, hY⟩ := hY
    refine locallyConnected_of_forall (Bd.lcAt_of_countable Btt.conn_M hE fun c hcE => ?_)
    by_cases hc : T.InfRen c
    swap; · exact hY c hcE hc
    obtain ⟨l, hl⟩ := hc.exists_itin T
    rcases hb l with ⟨r, hr⟩ | hu
    · obtain ⟨N, h1, h2⟩ := key c l r hl hr
      exact h c N (renPeriods_infinite₀ O hl) h1 h2
    · exact O.fiber c l hl fun c' hc' => hu c c' hl hc'
  · obtain ⟨E, hE, hY⟩ := hY
    refine locallyConnected_of_forall (Bd.lcAt_of_countable Btt.conn_M hE fun c hcE => ?_)
    by_cases hc : T.InfRen c
    swap; · exact hY c hcE hc
    obtain ⟨l, hl⟩ := hc.exists_itin T
    rcases hb l with ⟨r, hr⟩ | hu
    · refine O.fiber c l hl fun c' hc' => ?_
      obtain ⟨d, rfl, hd⟩ := shift r hl
      obtain ⟨d', rfl, hd'⟩ := shift r hc'
      rw [h d d' (satFrom_zero S hT O.ren hd fun n => (hr _ (by omega)).1)
          (T.feigType_of_bounded (O.level_mem d _ hd) (fun n => (hr _ (by omega)).2)
            fun m hm => hm.1.le)
          ((sameCopies_iff S hT O.ren hd).2 hd')]
    · exact O.fiber c l hl fun c' hc' => hu c c' hl hc'

/-! ## The parameters that are not infinitely renormalizable -/

/--
**OPEN INPUT 1**: `M` is locally connected at the nonrenormalizable parameters all of whose cycles
repel, with infinite critical orbit. A part of [Hub93, Theorem III].
-/
def Core : Prop :=
  ∀ d : M, (d : ℂ) ∈ Mrep → (∀ p, ¬Renorm d p) → LCAt d

/--
**OPEN INPUT 2**: the same for the parameters that are renormalizable, but not infinitely. A part
of [Hub93, Theorem III].
-/
def Ren : Prop :=
  ∀ c : M, (c : ℂ) ∈ Mrep → (∃ p, Renorm c p) → (renPeriods c).Finite → LCAt c

/-- finitely many words give finitely many periods -/
lemma finite_of {T : TuningData} (L : LitRen T) {c : M} (hc : ¬T.InfRen c) :
    (renPeriods c).Finite :=
  by
  refine ((not_infinite.1 hc).image T.wordPeriod).subset fun p hp => ?_
  obtain ⟨u, y, -, h1, h2⟩ := ren_copy L hp
  exact ⟨u, ⟨y, Subtype.ext h2⟩, h1⟩

/-- the converse, for inputs that are proved in terms of `T` -/
lemma not_inf {T : TuningData} (O : Out₀ T) {c : M} (hc : (renPeriods c).Finite) :
    ¬T.InfRen c := fun h => by
  obtain ⟨l, hl⟩ := h.exists_itin T
  exact renPeriods_infinite₀ O hl hc

/--
**The hypothesis of `reduction₀`.** Parabolic and Misiurewicz parameters are countable, attracting
ones are interior points, the irrationally indifferent ones are in `cik_irr`.
-/
theorem yoc_countable {T : TuningData} (L : LitRen T) (h1 : Core) (h2 : Ren) :
    ∃ E : Set M, E.Countable ∧ ∀ c ∉ E, ¬T.InfRen c → LCAt c :=
  by
  obtain ⟨E, hE, h⟩ := off_countable
  refine ⟨E, hE, fun c hc hr => ?_⟩
  by_cases hm : (c : ℂ) ∈ Mrep
  swap; · exact h c hc hm
  by_cases hp : ∃ p, Renorm c p
  · exact h2 c hm hp (finite_of L hr)
  · exact h1 c hm (not_exists.1 hp)

open MLC.HC MLC.Tun

end MLC.Bd
