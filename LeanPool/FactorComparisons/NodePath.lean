/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.NodeDigits

/-!
# Realizing a path with a single query

A path records successively longer low-digit residues. All of its nodes are realized by one
query, including the length threshold at each level. No terminal condition is needed.
-/

@[expose] public section

namespace MarkerExact

/-- Each successive node is joined to its predecessor by an admissible edge. -/
def route (k : Nat) (v : Node) : List Node → Prop
  | [] => True
  | w :: ws => edge k v w ∧ route k w ws

/-- Evaluate the successive nodes through level s. -/
def trace (k s a b n : Nat) : List Node :=
  (List.range s).map fun j => state (k^(j+1)) a b n

variable {k M L a b n : Nat}

theorem trace_length (k s a b n : Nat) : (trace k s a b n).length = s := by
  simp [trace]

theorem trace_succ (k s a b n : Nat) : trace k (s+1) a b n =
    trace k s a b n ++ [state (k^s*k) a b n] := by
  simp [trace, List.range_succ, Nat.pow_succ]

theorem state_one (a b : Nat) (hn : 0 < n) : state 1 a b n = initial := by
  have h : 1 ≤ n := hn
  simp [state, track, initial, h, Nat.mod_one]

private def endpoint (v : Node) : List Node → Node
  | [] => v
  | w :: ws => endpoint w ws

private theorem endpoint_append (v : Node) (ws : List Node) (w : Node) :
    endpoint v (ws ++ [w]) = w := by
  induction ws generalizing v with
  | nil => rfl
  | cons x xs ih => exact ih x

private theorem route_append (k : Nat) (v : Node) (ws : List Node) (w : Node) :
    route k v (ws ++ [w]) ↔ route k v ws ∧ edge k (endpoint v ws) w := by
  induction ws generalizing v with
  | nil => simp [route, endpoint]
  | cons x xs ih => simp only [List.cons_append, route, ih, endpoint, and_assoc]

private theorem endpoint_trace (k s a b : Nat) (hn : 0 < n) :
    endpoint initial (trace k s a b n) = state (k^s) a b n := by
  cases s with
  | zero => exact (state_one a b hn).symm
  | succ s => rw [trace_succ, endpoint_append, Nat.pow_succ]

/-- Each genuine positive-length query defines a path from the initial node. -/
theorem trace_route (hk : 2 ≤ k) (s a b : Nat) (hn : 0 < n) :
    route k initial (trace k s a b n) := by
  induction s with
  | zero => exact True.intro
  | succ s ih =>
    rw [trace_succ, route_append, endpoint_trace k s a b hn]
    exact ⟨ih, state_edge (Nat.pow_pos (by omega : 0 < k)) hk a b n⟩

/-- Preserving three residues and a length flag at M preserves all fields
at every divisor of M. When the lengths are both below M they even agree. -/
private theorem state_below {A B N : Nat} (hM : 1 ≤ M)
    (ha : A%M = a%M) (hb : B%M = b%M) (hn : N%M = n%M)
    (hf : decide (M ≤ N) = decide (M ≤ n)) (div : L ∣ M) :
    state L A B N = state L a b n := by
  have down {x y : Nat} (e : x%M = y%M) : x%L = y%L := by
    simpa only [Nat.mod_mod_of_dvd _ div] using congrArg (· % L) e
  have cut : L ≤ N ↔ L ≤ n := by
    have eq := decide_eq_decide.mp hf
    have le := Nat.le_of_dvd hM div
    by_cases big : M ≤ N
    · omega
    rw [Nat.mod_eq_of_lt (by omega : N < M), Nat.mod_eq_of_lt (by omega : n < M)] at hn
    rw [hn]
  have sum {x y : Nat} (e : x%L = y%L) : (x+N)%L = (y+n)%L := by
    rw [Nat.add_mod x N L, Nat.add_mod y n L, e, down hn]
  simp only [state, track, down ha, down hb, down hn, sum (down ha), sum (down hb),
    decide_eq_decide.mpr cut]

private def put (M x d : Nat) : Nat := x%M + M*d

private theorem put_mod (M x d : Nat) : put M x d % M = x%M := by
  rw [put, Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem put_div (hM : 1 ≤ M) (x d : Nat) : put M x d / M = d := by
  rw [put, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (Nat.mod_lt x hM), Nat.zero_add]

/-- Append a new most significant digit to the old residues. For the
length, the next flag contributes one extra multiple of M*k. -/
private theorem add_level {w : Node} (hk : 2 ≤ k) (hM : 1 ≤ M) (hn : 0 < n)
    (step : edge k (state M a b n) w) :
    ∃ A B N : Nat, 0 < N ∧
      (∀ L, L ∣ M → state L A B N = state L a b n) ∧ state (M*k) A B N = w := by
  obtain ⟨u, hu, v, hv, e, he, f, back, last⟩ := step
  let d := if f then e+k else e
  let A := put M a u
  let B := put M b v
  let N := put M n d
  have dx : A / M % k = u := by unfold A; rw [put_div hM, Nat.mod_eq_of_lt hu]
  have dy : B / M % k = v := by unfold B; rw [put_div hM, Nat.mod_eq_of_lt hv]
  have dz : N / M % k = e := by
    unfold N
    rw [put_div hM]
    cases f <;> simp [d, Nat.add_mod_right, Nat.mod_eq_of_lt he]
  have top : decide (M*k ≤ N) = f := by
    have div : d < k ↔ N < M*k := by
      rw [← put_div hM n d, Nat.div_lt_iff_lt_mul hM, Nat.mul_comm k M]
    cases f <;> simp [d] at div ⊢ <;> omega
  have flag : decide (M ≤ N) = decide (M ≤ n) := by
    change (state M A B N).future = (state M a b n).future
    rw [state_future hM hk A B N, dz, top, back]
  have keep : ∀ L, L ∣ M → state L A B N = state L a b n :=
    fun _ div => state_below hM (put_mod M a u) (put_mod M b v) (put_mod M n d) flag div
  have positive : 0 < N := by
    have h := congrArg Node.future (keep 1 (Nat.one_dvd M))
    have e : 1 ≤ N ↔ 1 ≤ n := decide_eq_decide.mp h
    exact e.mpr hn
  refine ⟨A, B, N, positive, keep, ?_⟩
  rw [state_step hM hk, dx, dy, dz, top, keep M (Nat.dvd_refl _), last]

-- Reverse induction in Std, without a Mathlib import.
private theorem append_induction {P : List Node → Prop} (ws : List Node)
    (nil : P []) (step : ∀ vs w, P vs → P (vs ++ [w])) : P ws := by
  have go (xs : List Node) : P xs.reverse := by
    induction xs with
    | nil => exact nil
    | cons w vs ih => simpa only [List.reverse_cons] using step vs.reverse w ih
  simpa only [List.reverse_reverse] using go ws.reverse

private theorem build_route (hk : 2 ≤ k) (ws : List Node) :
    route k initial ws → ∃ a b n : Nat, 0 < n ∧ trace k ws.length a b n = ws := by
  induction ws using append_induction with
  | nil => exact fun _ => ⟨0, 0, 1, Nat.zero_lt_one, rfl⟩
  | step vs w ih =>
    rw [route_append]
    rintro ⟨before, edgeNext⟩
    obtain ⟨a, b, n, hn, old⟩ := ih before
    have ep := endpoint_trace k vs.length a b hn
    rw [old] at ep
    rw [ep] at edgeNext
    obtain ⟨A, B, N, pos, keep, last⟩ :=
      add_level hk (Nat.pow_pos (by omega : 0 < k)) hn edgeNext
    have same : trace k vs.length A B N = trace k vs.length a b n := by
      apply List.map_congr_left
      intro j hj
      exact keep _ (Nat.pow_dvd_pow k (List.mem_range.mp hj))
    exact ⟨A, B, N, pos, by rw [List.length_append, List.length_singleton,
      trace_succ, same, old, last]⟩

/-- Every finite path is realized by one query of positive length. -/
theorem realizable {k : Nat} (hk : 2 ≤ k) (ws : List Node) :
    route k initial ws ↔ ∃ a b n : Nat, 0 < n ∧ trace k ws.length a b n = ws := by
  refine ⟨build_route hk ws, ?_⟩
  rintro ⟨a, b, n, hn, eq⟩
  exact eq ▸ trace_route hk ws.length a b hn

end MarkerExact
