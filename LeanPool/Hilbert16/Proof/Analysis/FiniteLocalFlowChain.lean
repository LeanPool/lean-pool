/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.ContinuousOn

/-!
# Gluing a finite chain of local solution maps

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2, item 4; DAG node `G09D_FiniteLocalFlowChain`.
This is an explicit expansion of the finite-time ODE argument underlying regular transitions.
The local solution maps are supplied data. The construction uses finite compositions and
uniqueness on open overlaps, and does not assume an existing global flow or semigroup law.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

private theorem glue_local_flows
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ) {r : ℝ} (hr : 0 < r)
    (hgap : ∀ i : Fin N, τ i.succ - τ i.castSucc < r)
    (W Ω : Set E) (hW : IsOpen W) (X : E → E) (k : ℕ∞)
    (P : Fin (N + 1) → ℝ → E → E)
    (hPsmooth : ∀ i, ContDiffOn ℝ k (fun p : ℝ × E ↦ P i p.1 p.2)
      (Ioo (τ i - r) (τ i + r) ×ˢ W))
    (hPrange : ∀ i t, t ∈ Ioo (τ i - r) (τ i + r) → ∀ x ∈ W, P i t x ∈ Ω)
    (hPode : ∀ i t, t ∈ Ioo (τ i - r) (τ i + r) → ∀ x ∈ W,
      HasDerivAt (fun s ↦ P i s x) (X (P i t x)) t)
    (hadj : ∀ (i : Fin N) (x : E), x ∈ W →
      EqOn (fun t ↦ P i.castSucc t x) (fun t ↦ P i.succ t x)
        (Ioo (τ i.castSucc - r) (τ i.castSucc + r) ∩ Ioo (τ i.succ - r) (τ i.succ + r))) :
    let J : Set ℝ := Ioo (τ 0 - r) (τ (Fin.last N) + r)
    ∃ Ψ : ℝ → E → E,
      J = ⋃ i, Ioo (τ i - r) (τ i + r) ∧
      ContDiffOn ℝ k (fun p : ℝ × E ↦ Ψ p.1 p.2) (J ×ˢ W) ∧
      (∀ t ∈ J, ∀ x ∈ W, Ψ t x ∈ Ω) ∧
      (∀ t ∈ J, ∀ x ∈ W, HasDerivAt (fun s ↦ Ψ s x) (X (Ψ t x)) t) ∧
      ∀ i t, t ∈ Ioo (τ i - r) (τ i + r) → ∀ x ∈ W, Ψ t x = P i t x := by
  classical
  intro J
  let T (i : Fin (N + 1)) : Set ℝ := Ioo (τ i - r) (τ i + r)
  -- Equal strip radii propagate adjacent agreement across all intermediate indices.
  have hbetween (i j l : Fin (N + 1)) (hil : i ≤ l) (hlj : l ≤ j)
      {t : ℝ} (hti : t ∈ T i) (htj : t ∈ T j) : t ∈ T l := by
    have ha := hτ.monotone hil
    have hb := hτ.monotone hlj
    rcases hti with ⟨hti₁, hti₂⟩
    rcases htj with ⟨htj₁, htj₂⟩
    exact ⟨(sub_le_sub_right hb r).trans_lt htj₁, hti₂.trans_le (add_le_add_left ha r)⟩
  have hordered : ∀ j i, i ≤ j → ∀ t, t ∈ T i → t ∈ T j →
      ∀ x ∈ W, P i t x = P j t x := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro i hi t hti htj x hx
      have hi0 : i = 0 := le_antisymm hi (Fin.zero_le i)
      subst i
      rfl
    | succ j ih =>
      intro i hij t hti htj x hx
      by_cases he : i = j.succ
      · subst i; rfl
      · have hi : i ≤ j.castSucc := by
          have hj : j.succ.val = j.castSucc.val + 1 := rfl
          omega
        have ht : t ∈ T j.castSucc :=
          hbetween i j.succ j.castSucc hi Fin.castSucc_lt_succ.le hti htj
        exact (ih i hi t hti ht x hx).trans (hadj j x hx ⟨ht, htj⟩)
  have hagree (i j) (t) (hti : t ∈ T i) (htj : t ∈ T j) (x) (hx : x ∈ W) :
      P i t x = P j t x := by
    rcases le_total i j with hij | hji
    · exact hordered j i hij t hti htj x hx
    · exact (hordered i j hji t htj hti x hx).symm
  have hcover : ∀ j, ∀ t ∈ Ioo (τ 0 - r) (τ j + r), ∃ i, i ≤ j ∧ t ∈ T i := by
    intro j
    induction j using Fin.induction with
    | zero => exact fun t ht ↦ ⟨0, le_rfl, ht⟩
    | succ j ih =>
      intro t ht
      by_cases hlt : t < τ j.castSucc + r
      · obtain ⟨i, hi, hti⟩ := ih t ⟨ht.1, hlt⟩
        exact ⟨i, hi.trans Fin.castSucc_lt_succ.le, hti⟩
      · refine ⟨j.succ, le_rfl, ?_, ht.2⟩
        change τ j.succ - r < t
        linarith [hgap j, le_of_not_gt hlt, hr]
  have hunion : J = ⋃ i, T i := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, _, hi⟩ := hcover (Fin.last N) t ht
      exact mem_iUnion.mpr ⟨i, hi⟩
    · intro ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      have ha := hτ.monotone (Fin.zero_le i)
      have hb := hτ.monotone (Fin.le_last i)
      rcases hi with ⟨hi₁, hi₂⟩
      constructor <;> linarith
  -- Select any containing strip; overlap equality makes this choice locally immaterial.
  let Ψ (t : ℝ) (x : E) : E :=
    if ht : ∃ i, t ∈ T i then P ht.choose t x else 0
  have hformula (i) (t) (ht : t ∈ T i) (x) (hx : x ∈ W) : Ψ t x = P i t x := by
    have he : ∃ j, t ∈ T j := ⟨i, ht⟩
    dsimp [Ψ]
    rw [dite_eq_left he]
    exact hagree _ i t he.choose_spec ht x hx
  have hJs (t) (ht : t ∈ J) : ∃ i, t ∈ T i := by
    rw [hunion] at ht
    exact mem_iUnion.mp ht
  have hΨsmooth : ContDiffOn ℝ k (fun p : ℝ × E ↦ Ψ p.1 p.2) (J ×ˢ W) := by
    intro p hp
    obtain ⟨i, hi⟩ := hJs p.1 hp.1
    have hopen : IsOpen (T i ×ˢ W) := isOpen_Ioo.prod hW
    have hn := hopen.mem_nhds (show p ∈ T i ×ˢ W from ⟨hi, hp.2⟩)
    apply ContDiffAt.contDiffWithinAt
    apply ((hPsmooth i).contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    exact hformula i q.1 hq.1 q.2 hq.2
  refine ⟨Ψ, hunion, hΨsmooth, ?_, ?_, hformula⟩
  · intro t ht x hx
    obtain ⟨i, hi⟩ := hJs t ht
    rw [hformula i t hi x hx]
    exact hPrange i t hi x hx
  · intro t ht x hx
    obtain ⟨i, hi⟩ := hJs t ht
    rw [hformula i t hi x hx]
    apply HasFDerivAt.congr_of_eventuallyEq (hPode i t hi x hx)
    filter_upwards [isOpen_Ioo.mem_nhds hi] with s hs
    exact hformula i s hs x hx

private theorem finiteLocalFlowEndpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (X : E → E)
    (k : ℕ∞)
    (N : ℕ) (τ : Fin (N + 1) → ℝ) (m : Fin (N + 1))
    (hτ : StrictMono τ) (r : ℝ) (hr : 0 < r)
    (hgap : ∀ i : Fin N, τ i.succ - τ i.castSucc < r)
    (U : Fin (N + 1) → Set E) (z : Fin (N + 1) → E)
    (φ : Fin (N + 1) → ℝ → E → E)
    (hlocal : ∀ i,
      IsOpen (U i) ∧ z i ∈ U i ∧ U i ⊆ Ω ∧
      ContDiffOn ℝ k (fun p : ℝ × E ↦ φ i p.1 p.2) (Ioo (-r) r ×ˢ U i) ∧
      (∀ x ∈ U i, φ i 0 x = x) ∧
      (∀ t ∈ Ioo (-r) r, ∀ x ∈ U i, φ i t x ∈ Ω) ∧
      (∀ t ∈ Ioo (-r) r, ∀ x ∈ U i,
        HasDerivAt (fun s ↦ φ i s x) (X (φ i t x)) t))
    (hforward : ∀ i : Fin N,
      φ i.castSucc (τ i.succ - τ i.castSucc) (z i.castSucc) = z i.succ)
    (hbackward : ∀ i : Fin N,
      φ i.succ (τ i.castSucc - τ i.succ) (z i.succ) = z i.castSucc) :
    ∃ (W : Set E) (F : Fin (N + 1) → E → E),
      IsOpen W ∧ z m ∈ W ∧ W ⊆ U m ∧
      (∀ i, ContDiffOn ℝ k (F i) W ∧ MapsTo (F i) W (U i) ∧ F i (z m) = z i) ∧
      F m = id ∧
      (∀ i : Fin N, m ≤ i.castSucc → ∀ x : E,
        F i.succ x = φ i.castSucc (τ i.succ - τ i.castSucc) (F i.castSucc x)) ∧
      (∀ i : Fin N, i.succ ≤ m → ∀ x : E,
        F i.castSucc x = φ i.succ (τ i.castSucc - τ i.succ) (F i.succ x)) := by
  classical
  -- Build endpoint maps on individual legal neighborhoods, then take their finite intersection.
  let Good (f : E → E) (i : Fin (N + 1)) : Prop :=
    ∃ V : Set E, IsOpen V ∧ z m ∈ V ∧ ContDiffOn ℝ k f V ∧
      MapsTo f V (U i) ∧ f (z m) = z i
  have hbase : Good id m :=
    ⟨U m, (hlocal m).1, (hlocal m).2.1, contDiffOn_id, fun _ hx ↦ hx, rfl⟩
  have hstep (i j : Fin (N + 1)) (d : ℝ) (hd : d ∈ Ioo (-r) r)
      (hz : φ i d (z i) = z j) (f : E → E) (hf : Good f i) :
      Good (fun x ↦ φ i d (f x)) j := by
    obtain ⟨V, hV, hzV, hfV, hfU, hfz⟩ := hf
    have hg : ContDiffOn ℝ k (fun x ↦ φ i d (f x)) V :=
      (hlocal i).2.2.2.1.comp (contDiffOn_const.prodMk hfV) (fun x hx ↦ ⟨hd, hfU hx⟩)
    refine ⟨V ∩ (fun x ↦ φ i d (f x)) ⁻¹' U j,
      hg.continuousOn.isOpen_inter_preimage hV (hlocal j).1,
      ⟨hzV, ?_⟩, hg.mono inter_subset_left, fun _ hx ↦ hx.2, ?_⟩
    · simpa [hfz, hz] using (hlocal j).2.1
    · simpa only [hfz] using hz
  have hpos (i : Fin N) : τ i.castSucc < τ i.succ := hτ (by simp)
  have hdelta (i : Fin N) : τ i.succ - τ i.castSucc ∈ Ioo (-r) r :=
    ⟨by have := hpos i; linarith, hgap i⟩
  have hnegdelta (i : Fin N) : τ i.castSucc - τ i.succ ∈ Ioo (-r) r := by
    have := hpos i
    have := hgap i
    constructor <;> linarith
  let A : Fin (N + 1) → E → E := Fin.induction id
    (fun i f ↦ if i.succ ≤ m then id
      else fun x ↦ φ i.castSucc (τ i.succ - τ i.castSucc) (f x))
  let B : Fin (N + 1) → E → E := Fin.reverseInduction id
    (fun i f ↦ if m ≤ i.castSucc then id
      else fun x ↦ φ i.succ (τ i.castSucc - τ i.succ) (f x))
  have hAm : A m = id := by
    cases m using Fin.cases with
    | zero => simp [A]
    | succ i => simp [A]
  have hBm : B m = id := by
    cases m using Fin.lastCases with
    | last => simp [B]
    | cast i => simp [B]
  have hA : ∀ i, m ≤ i → Good (A i) i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro hm
      have hm0 : m = 0 := le_antisymm hm (Fin.zero_le m)
      subst m
      simpa [A] using hbase
    | succ i ih =>
      intro hm
      by_cases heq : i.succ = m
      · simpa [heq, hAm] using hbase
      · have hmi : m ≤ i.castSucc := by
          have hi : i.succ.val = i.castSucc.val + 1 := rfl
          omega
        have hnot : ¬ i.succ ≤ m := by
          have hi : i.succ.val = i.castSucc.val + 1 := rfl
          omega
        simpa [A, hnot] using
          hstep i.castSucc i.succ _ (hdelta i) (hforward i) (A i.castSucc) (ih hmi)
  have hB : ∀ i, i ≤ m → Good (B i) i := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      intro hm
      have hml : m = Fin.last N := le_antisymm (Fin.le_last m) hm
      subst m
      simpa [B] using hbase
    | cast i ih =>
      intro hm
      by_cases heq : i.castSucc = m
      · simpa [heq, hBm] using hbase
      · have him : i.succ ≤ m := by
          have hi : i.succ.val = i.castSucc.val + 1 := rfl
          omega
        have hnot : ¬ m ≤ i.castSucc := by
          have hi : i.succ.val = i.castSucc.val + 1 := rfl
          omega
        simpa [B, hnot] using
          hstep i.succ i.castSucc _ (hnegdelta i) (hbackward i) (B i.succ) (ih him)
  let F : Fin (N + 1) → E → E := fun i ↦ if m ≤ i then A i else B i
  have hFgood (i) : Good (F i) i := by
    dsimp [F]
    split_ifs with h
    · exact hA i h
    · exact hB i (le_of_not_ge h)
  choose V hV hzV hFV hFU hFz using hFgood
  let W : Set E := U m ∩ ⋂ i, V i
  have hW : IsOpen W := (hlocal m).1.inter (isOpen_iInter_of_finite hV)
  have hzm : z m ∈ W := ⟨(hlocal m).2.1, mem_iInter.mpr hzV⟩
  have hWV (i) : W ⊆ V i := fun _ hx ↦ mem_iInter.mp hx.2 i
  have hF (i) : ContDiffOn ℝ k (F i) W ∧ MapsTo (F i) W (U i) ∧ F i (z m) = z i :=
    ⟨(hFV i).mono (hWV i), fun _ hx ↦ hFU i (hWV i hx), hFz i⟩
  have hFm : F m = id := by simp [F, hAm]
  have hFr (i : Fin N) (hm : m ≤ i.castSucc) (x : E) :
      F i.succ x = φ i.castSucc (τ i.succ - τ i.castSucc) (F i.castSucc x) := by
    have hm' : m ≤ i.succ := by
      have hi : i.succ.val = i.castSucc.val + 1 := rfl
      omega
    have hn : ¬ i.succ ≤ m := by
      have hi : i.succ.val = i.castSucc.val + 1 := rfl
      omega
    simp [F, hm, hm', A, hn]
  have hFl (i : Fin N) (hm : i.succ ≤ m) (x : E) :
      F i.castSucc x = φ i.succ (τ i.castSucc - τ i.succ) (F i.succ x) := by
    have hn : ¬ m ≤ i.castSucc := by
      have hi : i.succ.val = i.castSucc.val + 1 := rfl
      omega
    have hFs : F i.succ = B i.succ := by
      by_cases heq : i.succ = m
      · rw [heq, hFm, hBm]
      · have hn' : ¬ m ≤ i.succ := by
          have hi : i.succ.val = i.castSucc.val + 1 := rfl
          omega
        simp [F, hn']
    simp [F, hn, B, hFs]
  exact ⟨W, F, hW, hzm, inter_subset_left, hF, hFm, hFr, hFl⟩

/-- A finite chain of compatible local `Cᵏ` solution maps gives a jointly `Cᵏ` solution map
on the union of its time strips and one common open initial-state neighborhood.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2, item 4. This is the agent-written expansion recorded in
`G09D_FiniteLocalFlowChain` of an argument omitted from the manuscript.

The maps are total functions, with regularity, range and ODE hypotheses restricted to
`(-r,r) × U i`. The reference states `z i` need not be distinct. The starting index `m`
is arbitrary, including either endpoint. The two endpoint recurrences in the conclusion
express finite composition in the forward and backward directions from `F m = id`.
No invariant neighborhood, inverse-flow identity or regularity outside the stated sets
is assumed. The order `k : ℕ∞` includes every positive finite order and smoothness.

Proof:
1. Work with the supplied total representatives. Identity, constants, projections, time
   translations and fixed-state insertions are smooth: they are affine, their first
   derivatives are constant linear maps and their higher derivatives vanish. Restrict
   these maps to the open sets on which the local flows have their stated properties.
2. Start the forward construction with `V = U m` and `F m = id`. Its invariant is that
   `V` is open, contains `z m`, and every constructed `F j` is `Cᵏ` on `V`, maps `V`
   into `U j`, takes `z m` to `z j`, and satisfies the previous forward recurrences.
   For an adjacent pair after `m`, put `δ = τ (i+1) - τ i`. Strict increase and the
   gap bound give `0 < δ < r`. Pairing and composition yield the `Cᵏ` endpoint map
   `G x = φ i δ (F i x)` on `V`, with legal arguments in `(-r,r) × U i`.
   Forward compatibility gives `G (z m) = z (i+1) ∈ U (i+1)`. Since `G` is continuous
   on `V`, `ContinuousOn.isOpen_inter_preimage` shows that
   `V' = V ∩ G ⁻¹' U (i+1)` is open. It contains `z m`. Define `F (i+1) = G` and
   restrict all earlier assertions to `V'`. Finite induction constructs through `N`.
3. Keep these maps and their final domain, then construct backward from `m` to `0`.
   At a step with `F (i+1)` already constructed, the negative gap
   `δ = τ i - τ (i+1)` belongs to `(-r,0)`. Define
   `G x = φ (i+1) δ (F (i+1) x)`. Pairing and composition again give `Cᵏ` regularity,
   and backward compatibility gives `G (z m) = z i ∈ U i`. Replace `V` by the open
   set `V ∩ G ⁻¹' U i`, set `F i = G`, and restrict all old assertions. This retains
   every forward recurrence as well. At the end let `W = V`. It is open, contains
   `z m`, lies in `U m`, and all endpoint maps have the asserted regularity, ranges,
   reference values and recurrences. Each endpoint is a finite composition of supplied
   time slices. The domain restriction uses continuity on `V`, not of total extensions.
4. Put `J i = (τ i-r,τ i+r)` and `P i t x = φ i (t-τ i) (F i x)`.
   On the open product `J i × W`, the pair `(t-τ i,F i x)` lies in `(-r,r) × U i`.
   Compose `F i` with the second projection, pair with the affine first coordinate,
   and compose with `φ i` using `ContDiffOn.comp` and `ContDiffOn.prodMk`.
   Thus `P i` is jointly `Cᵏ` there and takes values in `Ω`. Its center value is
   `P i (τ i) x = F i x`, by the local initial identity.
5. Fix `x ∈ W`. The supplied derivative of `s ↦ φ i s (F i x)` at `t-τ i`, followed
   by `HasDerivAt.comp_sub_const`, gives derivative `X (P i t x)` at every `t ∈ J i`.
   Composing the jointly regular strip map with `t ↦ (t,x)` also gives `Cᵏ`, hence
   continuity, of this path on `J i`. These assertions restrict to every overlap.
6. For each adjacent pair, the open interval `J i ∩ J (i+1)` contains both centers,
   because their positive distance is less than `r`. For `i ≥ m`, the forward
   recurrence makes the paths agree at `τ (i+1)`; for `i < m`, the backward recurrence
   makes them agree at `τ i`. Apply `continuousEndpointUniqueness` on this
   order-connected overlap, for each fixed `x ∈ W`. Both paths are continuous, stay
   in `Ω`, and solve the same `C¹` field there. They therefore agree throughout the
   overlap, not merely at the joining center.
7. Suppose `i ≤ j` and `t ∈ J i ∩ J j`. For every intermediate index `l`,
   `τ l-r ≤ τ j-r < t` and `t < τ i+r ≤ τ l+r`, so `t ∈ J l`.
   Transitivity of adjacent overlap equalities gives `P i t x = P j t x`.
   Exchange `i,j` for the other order. Equal radii and increasing centers are exactly
   what make this argument work; no solution is evaluated outside its time strip.
8. Induct on `j` to prove that the union of strips from `0` through `j` is
   `(τ 0-r,τ j+r)`. The base is immediate. In the successor step the new interval
   has larger endpoints and `τ (j+1)-r < τ j < τ j+r`. A point in the proposed union
   interval either lies below `τ j+r`, hence in the old union, or is at least that
   value, hence strictly above `τ (j+1)-r` and in the new strip. The reverse inclusion
   follows from monotonicity. This proves the displayed union identity, including
   `N = 0`. Denote the union by `J`.
9. For `t ∈ J` and `x ∈ W`, choose the least index whose strip contains `t`, and
   define `Ψ t x` by that strip formula; set it to zero outside `J × W`.
   This is total data. Every other strip containing `t` agrees with the chosen one
   by step 7, so all displayed strip formulas hold throughout their open products.
   In particular `Ψ` takes values in `Ω` on `J × W`.
10. At `(t,x) ∈ J × W`, select a strip containing `t`. Its product with `W` is an
    open neighborhood on which `Ψ` equals the jointly `Cᵏ` map `P i`.
    Use `ContDiffOn.contDiffAt` and `ContDiffAt.congr_of_eventuallyEq` to transfer
    regularity at `(t,x)`, then restrict to `J × W`. This proves joint `Cᵏ` there
    also for `k = ∞`, on the same already constructed `W`. For the time derivative
    at fixed `x`, equality on the open interval `J i` transfers the derivative from
    step 5 via `HasFDerivAt.congr_of_eventuallyEq`: `HasDerivAt` is the same assertion
    with derivative `toSpanSingleton ℝ (X (P i t x))`. Equality at `t` identifies
    this with `X (Ψ t x)`. Finally the `m`-strip at `τ m` gives `Ψ (τ m) x = x`.
    When `N = 0`, both endpoint inductions are empty and the construction is the
    single translated local flow on `W = U 0`; if `m` is an endpoint only one
    direction has steps. Stationary paths and zero-dimensional state spaces require
    no change. The two outer time endpoints remain excluded.
-/
theorem finiteLocalFlowChain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (X : E → E) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (k : ℕ∞) (_hk : 1 ≤ k)
    (N : ℕ) (τ : Fin (N + 1) → ℝ) (m : Fin (N + 1))
    (hτ : StrictMono τ) (r : ℝ) (hr : 0 < r)
    (hgap : ∀ i : Fin N, τ i.succ - τ i.castSucc < r)
    (U : Fin (N + 1) → Set E) (z : Fin (N + 1) → E)
    (φ : Fin (N + 1) → ℝ → E → E)
    (hlocal : ∀ i,
      IsOpen (U i) ∧ z i ∈ U i ∧ U i ⊆ Ω ∧
      ContDiffOn ℝ k (fun p : ℝ × E ↦ φ i p.1 p.2) (Ioo (-r) r ×ˢ U i) ∧
      (∀ x ∈ U i, φ i 0 x = x) ∧
      (∀ t ∈ Ioo (-r) r, ∀ x ∈ U i, φ i t x ∈ Ω) ∧
      (∀ t ∈ Ioo (-r) r, ∀ x ∈ U i,
        HasDerivAt (fun s ↦ φ i s x) (X (φ i t x)) t))
    (hforward : ∀ i : Fin N,
      φ i.castSucc (τ i.succ - τ i.castSucc) (z i.castSucc) = z i.succ)
    (hbackward : ∀ i : Fin N,
      φ i.succ (τ i.castSucc - τ i.succ) (z i.succ) = z i.castSucc) :
    ∃ (W : Set E) (F : Fin (N + 1) → E → E) (Ψ : ℝ → E → E),
      let J : Set ℝ := Ioo (τ 0 - r) (τ (Fin.last N) + r)
      IsOpen W ∧ z m ∈ W ∧ W ⊆ U m ∧
      (∀ i, ContDiffOn ℝ k (F i) W ∧ MapsTo (F i) W (U i) ∧ F i (z m) = z i) ∧
      (∀ x ∈ W, F m x = x) ∧
      (∀ i : Fin N, m ≤ i.castSucc → ∀ x ∈ W,
        F i.succ x = φ i.castSucc (τ i.succ - τ i.castSucc) (F i.castSucc x)) ∧
      (∀ i : Fin N, i.succ ≤ m → ∀ x ∈ W,
        F i.castSucc x = φ i.succ (τ i.castSucc - τ i.succ) (F i.succ x)) ∧
      J = ⋃ i, Ioo (τ i - r) (τ i + r) ∧
      ContDiffOn ℝ k (fun p : ℝ × E ↦ Ψ p.1 p.2) (J ×ˢ W) ∧
      (∀ x ∈ W, Ψ (τ m) x = x) ∧
      (∀ t ∈ J, ∀ x ∈ W, Ψ t x ∈ Ω) ∧
      (∀ t ∈ J, ∀ x ∈ W, HasDerivAt (fun s ↦ Ψ s x) (X (Ψ t x)) t) ∧
      (∀ i, ∀ t ∈ Ioo (τ i - r) (τ i + r), ∀ x ∈ W,
        Ψ t x = φ i (t - τ i) (F i x)) := by
  classical
  obtain ⟨W, F, hW, hzm, hWU, hF, hFm, hFr, hFl⟩ :=
    finiteLocalFlowEndpoints Ω X k N τ m hτ r hr hgap U z φ hlocal hforward hbackward
  have hpos (i : Fin N) : τ i.castSucc < τ i.succ := hτ (by simp)
  -- Translate the local flows and prove adjacent overlap equality by ODE uniqueness.
  let T (i : Fin (N + 1)) : Set ℝ := Ioo (τ i - r) (τ i + r)
  let P (i : Fin (N + 1)) (t : ℝ) (x : E) := φ i (t - τ i) (F i x)
  have hshift (i) {t : ℝ} (ht : t ∈ T i) : t - τ i ∈ Ioo (-r) r := by
    rcases ht with ⟨ha, hb⟩
    constructor <;> linarith
  have hPsmooth (i) : ContDiffOn ℝ k (fun p : ℝ × E ↦ P i p.1 p.2) (T i ×ˢ W) :=
    (hlocal i).2.2.2.1.comp
      ((contDiffOn_fst.sub contDiffOn_const).prodMk
        ((hF i).1.comp contDiffOn_snd (fun p (hp : p ∈ T i ×ˢ W) ↦ hp.2)))
      (fun p (hp : p ∈ T i ×ˢ W) ↦ ⟨hshift i hp.1, (hF i).2.1 hp.2⟩)
  have hPrange (i) (t) (ht : t ∈ T i) (x) (hx : x ∈ W) : P i t x ∈ Ω :=
    (hlocal i).2.2.2.2.2.1 _ (hshift i ht) _ ((hF i).2.1 hx)
  have hPode (i) (t) (ht : t ∈ T i) (x) (hx : x ∈ W) :
      HasDerivAt (fun s ↦ P i s x) (X (P i t x)) t :=
    HasDerivAt.comp_sub_const t (τ i)
      ((hlocal i).2.2.2.2.2.2 _ (hshift i ht) _ ((hF i).2.1 hx))
  -- The supplied ODE derivatives already give continuity along each time strip.
  have hPcont (i) (x) (hx : x ∈ W) : ContinuousOn (fun t ↦ P i t x) (T i) :=
    fun t ht ↦ (hPode i t ht x hx).continuousAt.continuousWithinAt
  have hPcenter (i) (x) (hx : x ∈ W) : P i (τ i) x = F i x := by
    dsimp [P]
    rw [sub_self]
    exact (hlocal i).2.2.2.2.1 _ ((hF i).2.1 hx)
  have hcenter (i) : τ i ∈ T i := ⟨by linarith, by linarith⟩
  have hadj (i : Fin N) (x) (hx : x ∈ W) :
      EqOn (fun t ↦ P i.castSucc t x) (fun t ↦ P i.succ t x)
        (T i.castSucc ∩ T i.succ) := by
    have hc : τ i.castSucc ∈ T i.castSucc ∩ T i.succ := by
      refine ⟨hcenter _, ?_⟩
      have := hpos i
      have := hgap i
      constructor <;> linarith
    have hs : τ i.succ ∈ T i.castSucc ∩ T i.succ := by
      refine ⟨?_, hcenter _⟩
      have := hpos i
      have := hgap i
      constructor <;> linarith
    have unique (c : ℝ) (hc : c ∈ T i.castSucc ∩ T i.succ)
        (he : P i.castSucc c x = P i.succ c x) :=
      continuousEndpointUniqueness Ω X hΩ hX (T i.castSucc ∩ T i.succ)
        (ordConnected_Ioo.inter ordConnected_Ioo) c hc
        (fun t ↦ P i.castSucc t x) (fun t ↦ P i.succ t x)
        ((hPcont _ x hx).mono inter_subset_left)
        ((hPcont _ x hx).mono inter_subset_right)
        (fun t ht ↦ hPrange _ t ht.1 x hx) (fun t ht ↦ hPrange _ t ht.2 x hx)
        (fun t ht ↦ hPode _ t (interior_subset ht).1 x hx)
        (fun t ht ↦ hPode _ t (interior_subset ht).2 x hx) he
    by_cases hm : m ≤ i.castSucc
    · apply unique _ hs
      rw [hPcenter _ x hx]
      exact (hFr i hm x).symm
    · apply unique _ hc
      rw [hPcenter _ x hx]
      exact hFl i (by have hi : i.succ.val = i.castSucc.val + 1 := rfl; omega) x
  obtain ⟨Ψ, hunion, hΨsmooth, hΨrange, hΨode, hformula⟩ :=
    glue_local_flows τ hτ hr hgap W Ω hW X k P hPsmooth hPrange hPode hadj
  refine ⟨W, F, Ψ, hW, hzm, hWU, hF,
    (fun x _ ↦ congrFun hFm x), (fun i hi x _ ↦ hFr i hi x),
    (fun i hi x _ ↦ hFl i hi x), hunion, hΨsmooth, ?_, hΨrange, hΨode, hformula⟩
  intro x hx
  rw [hformula m (τ m) (hcenter m) x hx, hPcenter m x hx]
  exact congrFun hFm x

end Hilbert16
