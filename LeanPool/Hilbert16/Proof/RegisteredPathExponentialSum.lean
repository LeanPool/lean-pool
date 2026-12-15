/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.RegisteredPath

/-! # The registered phase as a sum over the literal path
Source: §3.3, lines 336–348. Grouping increments by their three labels identifies
the literal prefix sum with the coordinate version of `registered_path`.
-/

@[expose] public section

namespace Hilbert16.RegisteredPath
open scoped BigOperators

/-- The registered exponential sum evaluated from raw path prefixes.
Proof: group every prefix by labels 0,1,2, then use the exact phase enumeration in
`registered_path`. Labels are kept distinct even when their frequencies coincide. -/
theorem registered_exponential_sum (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hθ : 0 < θ)
    (b c α β : ℕ → ℝ) (δ γ0 γminus : ℝ) :
    let s : List (Fin 3 × ℝ) :=
      (List.range N).map (fun k ↦ (0, b (k + 1) - if k = 0 then 0 else b k)) ++
      [(0, -b N), (1, δ)] ++
      (List.range N).map (fun k ↦ (2, c (k + 1) - if k = 0 then 0 else c k))
    let reg := fun i : ℕ ↦ if i ≤ N then i else i + 1
    let outer := fun i : ℕ ↦ if i = 0 then γ0 else if i ≤ N then α i else
      if i = N + 1 then γminus else β (i - (N + 1))
    let freq := fun r : Fin 3 ↦ if r = 0 then (1 : ℝ) else if r = 1 then θ else -1
    ∀ u : ℝ,
      (∑ i ∈ Finset.range (2 * N + 2), outer i * Real.exp
        (((s.take (reg i)).map (fun t ↦ t.2 * Real.exp (freq t.1 * u))).sum)) =
      γ0 + (∑ k ∈ Finset.range N, α (k + 1) * Real.exp (b (k + 1) * Real.exp u)) +
      γminus * Real.exp (δ * Real.exp (θ * u)) +
      ∑ k ∈ Finset.range N, β (k + 1) *
        Real.exp (δ * Real.exp (θ * u) + c (k + 1) * Real.exp (-u)) := by
  intro s reg outer freq u
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hphase, _⟩ :=
    registered_path N hN θ hθ b c α β δ γ0 γminus
  have hgroup (l : List (Fin 3 × ℝ)) :
      (l.map (fun t ↦ t.2 * Real.exp (freq t.1 * u))).sum =
      (l.map (fun t ↦ if t.1 = 0 then t.2 else 0)).sum * Real.exp u +
      (l.map (fun t ↦ if t.1 = 1 then t.2 else 0)).sum * Real.exp (θ * u) +
      (l.map (fun t ↦ if t.1 = 2 then t.2 else 0)).sum * Real.exp (-u) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rcases t with ⟨r, v⟩
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      fin_cases r <;> norm_num [freq] <;> ring
  simp_rw [hgroup]
  exact hphase u

end Hilbert16.RegisteredPath
