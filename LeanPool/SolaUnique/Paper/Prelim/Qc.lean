/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.EMetricSpace.Lipschitz

import LeanPool.SolaUnique.Paper.Prelim.Qc.WholePrecise
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.QeSubsequence
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities

/-!
# Quasi continuous representatives (`lem:qc`)

The standing assumptions on `Ω`
are hypotheses of the clauses about `Ω` only; the whole-space clause and the
clauses on an open set `Q` do not involve `Ω`. Representatives on `closure Ω` are `IsQuasiRepOn`
with the carrier `closure Ω` of `Problem.neumann`; whole-space ones are `IsQuasiContinuousRep`,
and (q1) has the form of `lem_qc.whole_precise`. On an open set `Q`, a quasi continuous
representative of `w ∈ W^{1,p}_loc(Q)` is a function quasi continuous on `Q` and equal to `w`
a.e. in `Q`. Every clause quantifies over every representative; in (q3) the subsequence is
chosen before the representatives. Convergence in `W^{1,p}_loc(Q)` is convergence of the
functions and of the gradients in `L^p(V)` for every open `V` with compact closure in `Q`.
In (q4) `F(w)` and `w v` are Sobolev functions again (Lemma `lem:chain`), which the paper uses
silently. The vanishing clause holds without boundedness (by truncation); the product rule assumes
`w, v ∈ L^∞(Ω)`, resp. `w, v ∈ L^∞_loc(Q)` (bounded on every open `V` with compact closure in
`Q`), and the bound `|w̃| ≤ ‖w‖_∞` assumes only `w ∈ L^∞`.
-/

public section

open Filter MeasureTheory TopologicalSpace Topology

namespace PLaplace.Paper

/-- `lem:qc`: (q1) whole-space representatives and Lebesgue points,
(q2) representatives on `closure Ω` and on open sets, (q3) quasi-everywhere convergent
subsequences, (q4) the algebra of representatives. -/
theorem lem_qc {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    -- (q1)
    (∀ w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
      (∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w f ∧
        ∀ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w g →
          QuasiEverywhereOn p Set.univ (fun x => f x = g x)) ∧
      (∀ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w g →
        QuasiEverywhereOn p Set.univ (fun x => Tendsto
          (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - g x|)
          (𝓝[>] 0) (𝓝 0)))) ∧
    -- (q2) on `closure Ω`
    (∀ (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      (∀ w : SobolevSpace Ω p,
        ∃ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f ∧
          ∀ g : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w g →
            QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => f x = g x)) ∧
      (∀ (w : SobolevSpace Ω p) (g : (Fin n → ℝ) → ℝ),
        ContinuousOn g (closure (Ω : Set (Fin n → ℝ))) →
        g =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => f x = g x))) ∧
    -- (q2) on an open set `Q`
    (∀ (Q : Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) w G →
      ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f ∧
        f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w ∧
        ∀ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) g →
          g =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => f x = g x)) ∧
    -- (q3) on `closure Ω`
    (∀ (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∀ (w : SobolevSpace Ω p) (u : ℕ → SobolevSpace Ω p), Tendsto u atTop (𝓝 w) →
        ∃ k : ℕ → ℕ, StrictMono k ∧
          ∀ (f : (Fin n → ℝ) → ℝ) (a : ℕ → (Fin n → ℝ) → ℝ),
            IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f →
            (∀ j, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL (u j) (a j)) →
            QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
              (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x)))) ∧
    -- (q3) on an open set `Q`
    (∀ (Q : Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
        (u : ℕ → (Fin n → ℝ) → ℝ) (Gs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) w G →
      (∀ j, MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (u j) (Gs j)) →
      (∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
        closure (V : Set (Fin n → ℝ)) ⊆ Q →
        Tendsto (fun j => eLpNorm (u j - w) (ENNReal.ofReal p)
          (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (Gs j - G) (ENNReal.ofReal p)
          (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0)) →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ (f : (Fin n → ℝ) → ℝ) (a : ℕ → (Fin n → ℝ) → ℝ),
          IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
          f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
          (∀ j, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (a j)) →
          (∀ j, a j =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] u j) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
            (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x)))) ∧
    -- (q4) on `closure Ω`
    (∀ (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∀ (w v : SobolevSpace Ω p) (fw fv : (Fin n → ℝ) → ℝ),
        IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w fw →
        IsQuasiRepOn p Problem.neumann Ω hΩb hΩL v fv →
        (∀ fs : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL (w + v) fs →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => fs x = fw x + fv x)) ∧
        (∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
          (∃ Fw : SobolevSpace Ω p,
            Fw.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x))) ∧
          ∀ (Fw : SobolevSpace Ω p),
            Fw.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x)) →
          ∀ fF : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL Fw fF →
            QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => fF x = F (fw x))) ∧
        (MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          (∃ wv : SobolevSpace Ω p,
            wv.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              (fun x => w.value x * v.value x)) ∧
          ∀ (wv : SobolevSpace Ω p),
            wv.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => w.value x * v.value x) →
            ∀ fwv : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL wv fwv →
              QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
                (fun x => fwv x = fw x * fv x)) ∧
        (MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
            (fun x => |fw x| ≤
              (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal)) ∧
        ((∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 < v.value x → w.value x = 0) →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => 0 < fv x → fw x = 0))) ∧
    -- (q4) on an open set `Q`
    (∀ (Q : Opens (Fin n → ℝ)) (w v : (Fin n → ℝ) → ℝ) (Gw Gv : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) w Gw →
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) v Gv →
      ∀ fw fv : (Fin n → ℝ) → ℝ,
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fw →
        fw =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fv →
        fv =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v →
      (∀ fs : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fs →
        fs =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => w x + v x) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fs x = fw x + fv x)) ∧
      (∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
        (∃ G : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => F (w x)) G) ∧
        ∀ fF : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fF →
          fF =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => F (w x)) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fF x = F (fw x))) ∧
      ((∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
          closure (V : Set (Fin n → ℝ)) ⊆ Q → MemLp w ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
        (∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
          closure (V : Set (Fin n → ℝ)) ⊆ Q → MemLp v ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
        (∃ G : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => w x * v x) G) ∧
        ∀ fwv : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fwv →
          fwv =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => w x * v x) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fwv x = fw x * fv x)) ∧
      (MemLp w ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
          (fun x => |fw x| ≤ (eLpNorm w ⊤ (volume.restrict (Q : Set (Fin n → ℝ)))).toReal)) ∧
      ((∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), 0 < v x → w x = 0) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => 0 < fv x → fw x = 0))) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  obtain ⟨hClosure, hLocal⟩ := lem_qc.closure_representative (n := n) p hp hpn
  obtain ⟨hSubClosure, hSubLocal⟩ := lem_qc.qe_subsequence (n := n) p hp hpn
  obtain ⟨hAlgClosure, hAlgLocal⟩ := lem_qc.identities (n := n) p hp hpn
  exact ⟨lem_qc.whole_precise hp hpn, hClosure, hLocal, hSubClosure, hSubLocal, hAlgClosure,
      hAlgLocal⟩

end PLaplace.Paper

end
