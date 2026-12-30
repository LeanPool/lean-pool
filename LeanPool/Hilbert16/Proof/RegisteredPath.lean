/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.RegisteredPathDynamics
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The registered three-block path

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.1, lines 291–303,
and §3.3, lines 330–348 and 375–378. DAG node `C06_RegisteredPath`.

The labels `0,1,2 : Fin 3` represent plus, star and minus. Their numerical frequencies
are `1,θ,-1`; labels remain distinct even when two numerical frequencies coincide.
The theorem keeps the full step list separate from registration. It includes the first
return as a real step, omits its registration, and adds no return to the final block.

The explicit list and registration expressions are the ones already used in
`Paper.FoldingBudget`. They are local bindings here so this upstream theorem can be
used by that module without a cyclic import or a duplicate public path definition.
The scalar flow is evaluation of the existing `ExactPowerFlows.word`.
-/

@[expose] public section

namespace Hilbert16.RegisteredPath

open scoped BigOperators

private theorem padded_telescope (f : ℕ → ℝ) (j : ℕ) :
    ((List.range j).map (fun k ↦ f (k + 1) - if k = 0 then 0 else f k)).sum =
      if j = 0 then 0 else f j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
    simp only [Nat.succ_ne_zero, ite_false]
    ring

/-- Registration, phase enumeration, cumulative first variation and exact block folding.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 336–348;
the phase coefficients appear at lines 291–303 and terminal folding at lines 375–378.
This is the statement of DAG node `C06_RegisteredPath`.

Only `b 1,...,b N`, `c 1,...,c N` and the corresponding entries of `α,β` are read.
`b₀,c₀` explicitly pad the two lists with zero at index zero. The outer coefficient
function `γ` assigns `γ0`, then the `α` entries, then `γminus`, then the `β` entries.
It is indexed by registered visits, not by distinct coordinate values.

`s` is the complete list of `(label,increment)` pairs in traversal order. `C j r` is
the sum of increments with label `r` among the first `j` steps. `reg` skips only time
`N+1`, and the phase function uses the three separate coordinates of `C`.
The first conclusion block is independent of the later choice of differentiable maps.

In the calculus block, `B r` and `χ` are Mathlib open partial homeomorphisms with C¹
forward and inverse maps on their respective domains. Their common source `U` is
open because it is the source of `χ`. Allowing any positive open `U` includes the
source's positive open interval. Positive derivatives are explicit hypotheses, as in
the source. All data are fixed while the scalar parameter `η` varies.

`F` is the conjugate flow with the source's minus sign on the increment. `run` evaluates
a list in traversal order, `D j` evaluates the first `j` steps, and `E j` conjugates it
by the fixed `χ`. `Allowed` checks the source chart, the positive flow domain and the
target chart of the inverse. `Legal` checks this at each actual intermediate input.
`G` is the sum of inserted fields evaluated at the original point; `Gt` is its transport
by `χ′`. The final neighborhood clause gives legality and folding on the same open set.
It asserts no uniform Taylor bound or invariance of a fixed compact interval.

Proof (expanded from the source's path construction and chain-rule calculation):

1. The first block has `N` difference steps and one return, the middle block has one
   step, and the last block has `N` steps. Hence `s.length = 2*N+2 = Q`. The first
   difference uses zero, independently of the unused value `b 0`; likewise for `c`.
2. For `j≤N`, adding the next difference changes `b₀ (j-1)` to `b j` and leaves the
   other two coordinates zero. Adding `-b N` at time `N+1` returns all coordinates
   to zero. The next step adds only `δ` in the star coordinate. The last block
   telescopes in the minus coordinate. This gives the three displayed state clauses.
3. The successive gaps of `reg` are one, except the gap from `N` to `N+2`, which
   is two. Thus `reg` is strictly increasing, starts at zero and ends at `Q` when
   its input is `P`. Its image on `0,...,P` is exactly `0,...,Q` with `N+1` removed.
   There are `P+1=Q` registered visits and `P` adjacent transitions. No distinctness
   of the coordinate values is needed for these counts.
4. Partition the registered visits into the initial one, the first `N`, the middle
   one and the final `N`. Substituting their states in the phase function gives
   respectively `0`, `b k*exp(t)`, `δ*exp(θ*t)`, and
   `δ*exp(θ*t)+c k*exp(-t)`. Apply `exp(0)=1` and the assigned coefficients to obtain
   the displayed phase sum. Repeated states keep their separate terms and weights.
5. At `(η,x)=(0,x)` with `x∈U`, each flow has positive radicand `B r x^(m+1)` and
   is identity. Its output belongs to the open target of `B r`; applying the inverse
   returns `x`. Continuity and openness give neighborhoods on which these domain
   conditions persist. Induct over the finitely many prefixes, all identity at zero,
   and intersect the resulting neighborhoods. Include also every folded partial-sum
   flow that will be used below, and require its output to lie in the inverse chart.
   Shrink to a product `(-ε,ε) × W` with `x∈W⊆U`. All raw and folded formulas are
   then legal there, and the prefix outputs stay in `U`, so `χ` is also defined.
6. If a moving input `y(η)` has `y(0)=x`, `y′(0)=a`, then `B r ∘ y` has derivative
   `(B r)′(x)*a`. The moving-input clause of C05 with coefficient `-d` shows that
   the flow output has derivative `(B r)′(x)*a-d*(B r x)^(-m)`. Differentiating the
   local inverse identity gives `(B r)⁻¹′(B r x)=1/(B r)′(x)`. Applying the scalar
   chain rule once more gives derivative `a-d*v r x` for the conjugated step.
7. The empty prefix has parameter derivative zero. At parameter zero every prefix
   equals the identity. Apply step 6 recursively with the preceding prefix as the
   moving input: the derivative is `-∑ d_s*v_(label_s)(x) = -G j x`. Grouping this
   finite sum by its three labels, or inducting on the next label, gives
   `G j x = ∑ r, C j r*v r x`.
8. For `z=χ(x)`, the input `χ⁻¹(z)=x` is independent of `η`. Therefore the scalar
   chain rule gives derivative `-χ′(x)*G j x` for `E j` and the zero-parameter map
   is identity on the target of `χ`. The definition of `Gt` gives the equivalent
   formula at arbitrary `z` in that target. Dividing its value at `χ(x)` by the
   positive `χ(x)` gives the displayed normalized identity. There is no parameter
   derivative factor from `χ⁻¹`.
9. The exact coefficient-addition law of C05 applies to the same-label flows on
   the verified local domains. The first block telescopes to `F 0 (b₀ j)`; its
   return is `F 0 (-b N) ∘ F 0 (b N) = id`. The middle step leaves `F 1 δ`.
   The final block telescopes only within label `2`, leaving `F 2 (c₀ k) ∘ F 1 δ`
   in that order. No commutation of different labels is used. This proves the
   folding clauses on the same neighborhood as legality.

For `N=1`, registration reads `0,1,3,4`; for `N=49` it has 100 visits and 99 gaps.
Zero increments, zero outer coefficients and repeated values are permitted. When `θ=1`
the labels still remain separate. If `δ=0`, the registered middle origin keeps its
coefficient and is distinct as a visit from the earlier unregistered return.
-/
theorem registered_path (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (_hθ : 0 < θ)
    (b c α β : ℕ → ℝ) (δ γ0 γminus : ℝ) :
    let Q := 2 * N + 2
    let P := 2 * N + 1
    let b₀ := fun i : ℕ ↦ if i = 0 then (0 : ℝ) else b i
    let c₀ := fun i : ℕ ↦ if i = 0 then (0 : ℝ) else c i
    let s : List (Fin 3 × ℝ) :=
      (List.range N).map (fun k ↦ (0, b (k + 1) - b₀ k)) ++
      [(0, -b N), (1, δ)] ++
      (List.range N).map (fun k ↦ (2, c (k + 1) - c₀ k))
    let C := fun (j : ℕ) (r : Fin 3) ↦
      ((s.take j).map (fun a ↦ if a.1 = r then a.2 else 0)).sum
    let reg := fun i : ℕ ↦ if i ≤ N then i else i + 1
    let γ := fun i : ℕ ↦
      if i = 0 then γ0 else if i ≤ N then α i else
        if i = N + 1 then γminus else β (i - (N + 1))
    let phase := fun (a : Fin 3 → ℝ) t ↦
      a 0 * Real.exp t + a 1 * Real.exp (θ * t) + a 2 * Real.exp (-t)
    s.length = Q ∧
    (∀ j ≤ N, C j 0 = b₀ j ∧ C j 1 = 0 ∧ C j 2 = 0) ∧
    (∀ r : Fin 3, C (N + 1) r = 0) ∧
    (∀ k ≤ N, C (N + 2 + k) 0 = 0 ∧ C (N + 2 + k) 1 = δ ∧
      C (N + 2 + k) 2 = c₀ k) ∧
    StrictMono reg ∧ reg 0 = 0 ∧ reg P = Q ∧
    (Finset.range (P + 1)).image reg = (Finset.range (Q + 1)).erase (N + 1) ∧
    ((Finset.range (P + 1)).image reg).card = Q ∧
    (∀ i < P, reg (i + 1) - reg i = if i = N then 2 else 1) ∧
    (∀ t : ℝ, (∑ i ∈ Finset.range (P + 1), γ i * Real.exp (phase (C (reg i)) t)) =
      γ0 + (∑ k ∈ Finset.range N, α (k + 1) * Real.exp (b (k + 1) * Real.exp t)) +
      γminus * Real.exp (δ * Real.exp (θ * t)) +
      ∑ k ∈ Finset.range N, β (k + 1) *
        Real.exp (δ * Real.exp (θ * t) + c (k + 1) * Real.exp (-t))) ∧
    (∀ (m : ℕ), 1 ≤ m →
      ∀ (B : Fin 3 → OpenPartialHomeomorph ℝ ℝ) (χ : OpenPartialHomeomorph ℝ ℝ)
        (U : Set ℝ), U ⊆ Set.Ioi 0 →
        (∀ r, (B r).source = U ∧ (B r).target ⊆ Set.Ioi 0 ∧
          ContDiffOn ℝ 1 (fun x ↦ B r x) U ∧
          ContDiffOn ℝ 1 (fun y ↦ (B r).symm y) (B r).target ∧
          ∀ x ∈ U, 0 < deriv (fun y ↦ B r y) x) →
        χ.source = U → χ.target ⊆ Set.Ioi 0 →
        ContDiffOn ℝ 1 (fun x ↦ χ x) U →
        ContDiffOn ℝ 1 (fun z ↦ χ.symm z) χ.target →
        (∀ x ∈ U, 0 < deriv (fun y ↦ χ y) x) →
      let Ψ := fun κ η x ↦ (ExactPowerFlows.word m κ η).eval x
      let F := fun (r : Fin 3) d η x ↦ (B r).symm (Ψ (-d) η (B r x))
      let run := fun η (a : List (Fin 3 × ℝ)) x ↦
        a.foldl (fun y step ↦ F step.1 step.2 η y) x
      let D := fun j η x ↦ run η (s.take j) x
      let E := fun j η z ↦ χ (D j η (χ.symm z))
      let v := fun (r : Fin 3) x ↦
        Real.rpow (B r x) (-(m : ℝ)) / deriv (fun y ↦ B r y) x
      let G := fun j x ↦ ((s.take j).map (fun a ↦ a.2 * v a.1 x)).sum
      let Gt := fun j z ↦ deriv (fun y ↦ χ y) (χ.symm z) * G j (χ.symm z)
      let Allowed := fun (r : Fin 3) d η x ↦ x ∈ (B r).source ∧
        B r x ∈ ExactPowerFlows.domain m (-d) η ∧ Ψ (-d) η (B r x) ∈ (B r).target
      let Legal := fun η (a : List (Fin 3 × ℝ)) x ↦
        ∀ k : Fin a.length,
          Allowed (a.get k).1 (a.get k).2 η (run η (a.take k.val) x)
      (∀ j ≤ Q, ∀ x ∈ U,
        D j 0 x = x ∧ G j x = ∑ r : Fin 3, C j r * v r x ∧
        HasDerivAt (fun η ↦ D j η x) (-G j x) 0 ∧
        Gt j (χ x) = deriv (fun y ↦ χ y) x * G j x ∧
        Gt j (χ x) / χ x = (deriv (fun y ↦ χ y) x / χ x) * G j x) ∧
      (∀ j ≤ Q, ∀ z ∈ χ.target,
        E j 0 z = z ∧ HasDerivAt (fun η ↦ E j η z) (-Gt j z) 0) ∧
      (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ,
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ η : ℝ, |η| < ε → ∀ y ∈ W,
          Legal η s y ∧ (∀ j ≤ Q, D j η y ∈ U) ∧
          (∀ j ≤ N, Allowed 0 (b₀ j) η y ∧ D j η y = F 0 (b₀ j) η y) ∧
          D (N + 1) η y = y ∧
          (∀ k ≤ N, Allowed 1 δ η y ∧ Allowed 2 (c₀ k) η (F 1 δ η y) ∧
            D (N + 2 + k) η y = F 2 (c₀ k) η (F 1 δ η y)))) := by
  classical
  intro Q P b₀ c₀ s C reg γ phase
  have hlen : s.length = Q := by
    dsimp [s, Q]
    simp only [List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
    omega
  have hreg : StrictMono reg := by
    intro i j hij
    dsimp [reg]
    split_ifs <;> omega
  have hzero : reg 0 = 0 := by simp [reg]
  have hend : reg P = Q := by simp [reg, P, Q]; omega
  have himage : (Finset.range (P + 1)).image reg =
      (Finset.range (Q + 1)).erase (N + 1) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      dsimp [reg, P, Q] at *
      split_ifs <;> omega
    · rintro ⟨hne, hj⟩
      by_cases hjN : j ≤ N
      · exact ⟨j, by dsimp [P]; omega, by simp [reg, hjN]⟩
      · refine ⟨j - 1, ?_, ?_⟩
        · dsimp [P, Q] at *; omega
        · have hjN' : ¬j - 1 ≤ N := by omega
          simp only [reg, ite_eq_right_iff.mpr (fun h ↦ (hjN' h).elim)]
          omega
  have hcard : ((Finset.range (P + 1)).image reg).card = Q := by
    rw [Finset.card_image_of_injective _ hreg.injective, Finset.card_range]
  have hgap : ∀ i < P, reg (i + 1) - reg i = if i = N then 2 else 1 := by
    intro i hi
    dsimp [reg]
    split_ifs <;> omega
  have hfirst (j : ℕ) (hj : j ≤ N) : s.take j =
      (List.range j).map (fun k ↦ ((0 : Fin 3), b (k + 1) - b₀ k)) := by
    simp [s, List.take_append, ← List.map_take, List.take_range,
      Nat.min_eq_left hj, Nat.sub_eq_zero_of_le hj]
  have hreturn : s.take (N + 1) =
      (List.range N).map (fun k ↦ ((0 : Fin 3), b (k + 1) - b₀ k)) ++
        [(0, -b N)] := by
    simp [s, List.take_append, ← List.map_take, List.take_range]
  have hlast (k : ℕ) (hk : k ≤ N) : s.take (N + 2 + k) =
      (List.range N).map (fun i ↦ ((0 : Fin 3), b (i + 1) - b₀ i)) ++
      [(0, -b N), (1, δ)] ++
      (List.range k).map (fun i ↦ ((2 : Fin 3), c (i + 1) - c₀ i)) := by
    dsimp [s]
    rw [List.take_append, List.take_of_length_le (by simp)]
    simp [← List.map_take, List.take_range, Nat.min_eq_left hk]
  have hcoords :
      (∀ j ≤ N, C j 0 = b₀ j ∧ C j 1 = 0 ∧ C j 2 = 0) ∧
      (∀ r : Fin 3, C (N + 1) r = 0) ∧
      (∀ k ≤ N, C (N + 2 + k) 0 = 0 ∧ C (N + 2 + k) 1 = δ ∧
        C (N + 2 + k) 2 = c₀ k) := by
    have hN0 : N ≠ 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      simp only [C, hfirst j hj]
      simp [List.map_map, Function.comp_def, b₀, padded_telescope]
    · intro r
      simp only [C, hreturn]
      fin_cases r <;> simp [List.map_append, List.sum_append, List.map_map,
        Function.comp_def, b₀, padded_telescope, hN0]
    · intro k hk
      simp only [C, hlast k hk]
      simp [List.map_append, List.sum_append, List.map_map, Function.comp_def, b₀, c₀,
        padded_telescope, hN0]
  have hphase : ∀ t : ℝ,
      (∑ i ∈ Finset.range (P + 1), γ i * Real.exp (phase (C (reg i)) t)) =
      γ0 + (∑ k ∈ Finset.range N, α (k + 1) * Real.exp (b (k + 1) * Real.exp t)) +
      γminus * Real.exp (δ * Real.exp (θ * t)) +
      ∑ k ∈ Finset.range N, β (k + 1) *
        Real.exp (δ * Real.exp (θ * t) + c (k + 1) * Real.exp (-t)) := by
    intro t
    let f := fun i ↦ γ i * Real.exp (phase (C (reg i)) t)
    have hsplit : (∑ i ∈ Finset.range (P + 1), f i) =
        f 0 + (∑ k ∈ Finset.range N, f (k + 1)) + f (N + 1) +
          ∑ k ∈ Finset.range N, f (N + 2 + k) := by
      have hsize : P + 1 = (N + 1) + (N + 1) := by dsimp [P]; omega
      rw [hsize, Finset.sum_range_add, Finset.sum_range_succ', Finset.sum_range_succ']
      have hshift (k : ℕ) : N + 1 + (k + 1) = N + 2 + k := by omega
      simp only [hshift, Nat.add_zero]
      ring
    have hfzero : f 0 = γ0 := by
      obtain ⟨h0, h1, h2⟩ := hcoords.1 0 (Nat.zero_le N)
      simp [f, γ, hzero, phase, h0, h1, h2, b₀]
    have hffirst (k : ℕ) (hk : k < N) :
        f (k + 1) = α (k + 1) * Real.exp (b (k + 1) * Real.exp t) := by
      have hk1 : k + 1 ≤ N := by omega
      obtain ⟨h0, h1, h2⟩ := hcoords.1 (k + 1) hk1
      simp [f, γ, reg, hk1, phase, h0, h1, h2, b₀]
    have hfmiddle : f (N + 1) = γminus * Real.exp (δ * Real.exp (θ * t)) := by
      obtain ⟨h0, h1, h2⟩ := hcoords.2.2 0 (Nat.zero_le N)
      simp only [Nat.add_zero] at h0 h1 h2
      simp [f, γ, reg, phase, h0, h1, h2, c₀]
    have hflast (k : ℕ) (hk : k < N) : f (N + 2 + k) = β (k + 1) *
        Real.exp (δ * Real.exp (θ * t) + c (k + 1) * Real.exp (-t)) := by
      have hk1 : k + 1 ≤ N := by omega
      have hiN : ¬N + 2 + k ≤ N := by omega
      have him : N + 2 + k ≠ N + 1 := by omega
      have hsub : N + 2 + k - (N + 1) = k + 1 := by omega
      have hshift : N + 2 + k + 1 = N + 2 + (k + 1) := by omega
      obtain ⟨h0, h1, h2⟩ := hcoords.2.2 (k + 1) hk1
      simp [f, γ, reg, hiN, him, hsub, hshift, phase, h0, h1, h2, c₀]
    have hsfirst : (∑ k ∈ Finset.range N, f (k + 1)) =
        ∑ k ∈ Finset.range N, α (k + 1) * Real.exp (b (k + 1) * Real.exp t) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hffirst k (Finset.mem_range.mp hk)
    have hslast : (∑ k ∈ Finset.range N, f (N + 2 + k)) =
        ∑ k ∈ Finset.range N, β (k + 1) *
          Real.exp (δ * Real.exp (θ * t) + c (k + 1) * Real.exp (-t)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hflast k (Finset.mem_range.mp hk)
    change (∑ i ∈ Finset.range (P + 1), f i) = _
    rw [hsplit, hfzero, hfmiddle, hsfirst, hslast]
  refine ⟨hlen, hcoords.1, hcoords.2.1, hcoords.2.2, hreg, hzero, hend, himage,
    hcard, hgap, hphase, ?_⟩
  exact path_dynamics N hN b c δ

end Hilbert16.RegisteredPath
