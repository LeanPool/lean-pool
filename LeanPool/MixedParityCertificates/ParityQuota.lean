/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityRaw

/-!
# Per-pair quotas on expansions of a complete split graph

The input identities are arbitrary. Only their unordered endpoints matter.
The first d vertices form the clique under a supplied vertex labelling.
An input may contain loops. Tests fail the retained identities of one pair,
leaving every other pair untouched.
-/

@[expose] public section
namespace ParityQuota

open ParityForcing ParityModel ParityLayerBound

variable {V E : Type} {r d w f a b y n : Nat}
  {num : V → Nat} {src dst : E → V} {out : List E}

/-- One orientation per nonloop pair in the split support. -/
def Pair (r d a b : Nat) : Prop := a < d ∧ a < b ∧ b < r

/-- The edge has endpoint numbers a and b in either order. -/
def Hit (num : V → Nat) (src dst : E → V) (e : E) (a b : Nat) : Prop :=
  (num (src e) = a ∧ num (dst e) = b) ∨ (num (src e) = b ∧ num (dst e) = a)

/-- Original output identities, in either storage orientation. -/
def kept (num : V → Nat) (src dst : E → V) (out : List E) (a b : Nat) : List E :=
  out.filter (fun e => decide ((num (src e) = a ∧ num (dst e) = b) ∨
    (num (src e) = b ∧ num (dst e) = a)))

theorem mem_kept {e : E} :
    e ∈ kept num src dst out a b ↔ e ∈ out ∧ Hit num src dst e a b := by
  simp [kept, Hit]

/-- The lower multiplicity assumption only supplies w distinct identities
on each pair. No common multiplicity or bound on extra copies is required. -/
structure Expansion (num : V → Nat) (src dst : E → V) (r d w : Nat) : Prop where
  /-- The clique has at least two vertices. -/
  two : 2 ≤ d
  /-- The clique size does not exceed the order. -/
  order : d ≤ r
  /-- The lower bound on each bundle size is positive. -/
  positive : 0 < w
  /-- Every vertex number lies below the order. -/
  bound : ∀ v, num v < r
  /-- Different vertices have different numbers. -/
  inj : ∀ u v, num u = num v → u = v
  /-- Every number below the order is used. -/
  onto : ∀ i, i < r → ∃ v, num v = i
  /-- There are finitely many edge identities. -/
  finite : ParityRaw.FiniteEdges E
  /-- Each edge between different vertex numbers has at least one endpoint in the clique. -/
  support : ∀ e, num (src e) ≠ num (dst e) → num (src e) < d ∨ num (dst e) < d
  /-- Each required pair has at least w distinct edge identities. -/
  many : ∀ a b, Pair r d a b → ∃ es : List E, es.Nodup ∧ w ≤ es.length ∧
    ∀ e, e ∈ es → Hit num src dst e a b

/-! ## A local obstruction independent of the number of extra copies -/

section Obstruction

variable {G S F : Graph} {X : VSet} {s t u v : Nat} {vs : List Nat}

private theorem clean_step (prev : Path r S X F s u vs n)
    (edge : Step r S X F u v) (fresh : v ∉ vs) :
    Step r (fun c => S c ∧ c.lo ≠ c.hi) X F u v := by
  have last : u ∈ vs := by cases prev <;> simp
  have ne : u ≠ v := fun eq => fresh (eq ▸ last)
  obtain ⟨c, present, live, ends⟩ := edge.edge
  refine ⟨edge.src, edge.dst, c, ⟨present, ?_⟩, live, ends⟩
  unfold Ends at ends
  omega

private theorem clean_path (path : Path r S X F s t vs n) :
    Path r (fun c => S c ∧ c.lo ≠ c.hi) X F s t vs n := by
  induction path with
  | start ok => exact .start ok
  | snoc prev edge fresh ih => exact .snoc ih (clean_step prev edge fresh) fresh

private theorem allowed_step (cert : Certificate r f G S)
    (support : ∀ c, G c → c.lo ≠ c.hi → c.lo < d ∨ c.hi < d)
    (removed : ∀ c, S c → Ends c a y → F c)
    (edge : Step r (fun c => S c ∧ c.lo ≠ c.hi) X F u v) :
    u ≠ v ∧ (u < d ∨ v < d) ∧ ¬ ((u = a ∧ v = y) ∨ (u = y ∧ v = a)) := by
  obtain ⟨c, ⟨hc, ne⟩, live, ends⟩ := edge.edge
  have permitted := support c (cert.sub c hc) ne
  have forbidden : ¬ Ends c a y := fun h => live (removed c hc h)
  unfold Ends at ends forbidden
  omega

private theorem legal (hd : d ≤ r) (ha : a < d) (hb : b < d) (ne : a ≠ b)
    (budget : d-2 + (w-1) ≤ f) (subset : ∀ c, F c → G c) (small : AtMost F (w-1)) :
    Legal r f G (offPair d a b) F :=
  ⟨fun _ h => Nat.lt_of_lt_of_le h.1.1 hd, subset,
    d-2, w-1, budget, vertex_slots ha hb ne, small⟩

/-- If all retained copies on a support pair can be failed for w-1
units, then every input copy on that pair must fail as well. -/
theorem force_pair (cert : Certificate r f G S)
    (two : 2 ≤ d) (hd : d ≤ r) (budget : d-2 + (w-1) ≤ f)
    (support : ∀ c, G c → c.lo ≠ c.hi → c.lo < d ∨ c.hi < d)
    (complete : ∀ x z, Pair r d x z → ∃ c, G c ∧ Ends c x z)
    (pair : Pair r d a y) (small : AtMost F (w-1))
    (failed : ∀ c, F c → G c ∧ Ends c a y)
    (removed : ∀ c, S c → Ends c a y → F c) :
    ∀ c, G c → Ends c a y → F c := by
  intro e he inc
  apply Classical.byContradiction
  intro survives
  obtain ⟨ha, lt, hy⟩ := pair
  have sub : ∀ c, F c → G c := fun c h => (failed c h).1
  by_cases clique : y < d
  · have liveA : Alive r (offPair d a y) a := ⟨by omega, fun h => h.1.2 rfl⟩
    have liveY : Alive r (offPair d a y) y := ⟨hy, fun h => h.2 rfl⟩
    have cost := legal hd ha clique (by omega) budget sub small
    have step : Step r G (offPair d a y) F a y := ⟨liveA, liveY, e, he, survives, inc⟩
    have fresh : y ∉ [a] := by simp [show y ≠ a by omega]
    have query : HasParity r G (offPair d a y) F a y 1 :=
      ⟨[y,a], 1, .snoc (.start liveA) step fresh, rfl⟩
    obtain ⟨_, _, path, odd⟩ := (cert.preserve _ _ cost a y liveA liveY 1).mp query
    have cut (x z : Nat) (edge : Step r (fun c => S c ∧ c.lo ≠ c.hi)
        (offPair d a y) F x z) : side d x + side d z = 1 := by
      have ok := allowed_step cert support removed edge
      have hx := edge.src.2
      have hz := edge.dst.2
      unfold offPair at hx hz
      unfold side
      split <;> split <;> omega
    have eq := (clean_path path).parity_of_cut ha cut
    rw [odd] at eq
    simp [side, clique] at eq
  · obtain ⟨b, hb, ne⟩ : ∃ b, b < d ∧ a ≠ b := by
      by_cases z : a = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, z⟩
    have liveA : Alive r (offPair d a b) a := ⟨by omega, fun h => h.1.2 rfl⟩
    have liveB : Alive r (offPair d a b) b := ⟨by omega, fun h => h.2 rfl⟩
    have liveY : Alive r (offPair d a b) y := ⟨hy, fun h => clique h.1.1⟩
    have cost := legal hd ha hb ne budget sub small
    obtain ⟨c, hc, joins⟩ : ∃ c, G c ∧ Ends c b a := by
      by_cases less : b < a
      · exact complete b a ⟨hb, less, by omega⟩
      · obtain ⟨c, hc, ab⟩ := complete a b ⟨ha, by omega, by omega⟩
        exact ⟨c, hc, Or.elim ab Or.inr Or.inl⟩
    have ok : ¬ F c := by
      intro h
      have wrong := (failed c h).2
      unfold Ends at joins wrong
      omega
    have first : Step r G (offPair d a b) F b a := ⟨liveB, liveA, c, hc, ok, joins⟩
    have last : Step r G (offPair d a b) F a y := ⟨liveA, liveY, e, he, survives, inc⟩
    have freshA : a ∉ [b] := by simp [ne]
    have freshY : y ∉ [a,b] := by simp [show y ≠ a by omega, show y ≠ b by omega]
    have query : HasParity r G (offPair d a b) F b y 0 :=
      ⟨[y,a,b], 2, .snoc (.snoc (.start liveB) first freshA) last freshY, rfl⟩
    obtain ⟨_, _, path, even⟩ := (cert.preserve _ _ cost b y liveB liveY 0).mp query
    have only (x : Nat) (edge : Step r (fun c => S c ∧ c.lo ≠ c.hi)
        (offPair d a b) F x y) : x = b := by
      have okStep := allowed_step cert support removed edge
      have hx := edge.src.2
      unfold offPair at hx
      omega
    have one := (clean_path path).one_of_last (by omega) only
    omega

end Obstruction

/-! ## Pulling the failure test back to original edge identities -/

theorem Expansion.represent (A : Expansion num src dst r d w) :
    ∃ M : Network V E r, M.src = src ∧ M.dst = dst ∧ M.num = num := by
  obtain ⟨es, _, full⟩ := A.finite
  have small : AtMost (fun _ : E => True) es.length :=
    slots_of_list (xs := es) (fun e => ⟨fun _ => trivial, fun _ => full e⟩) (Nat.le_refl _)
  exact Network.encode src dst num A.bound A.inj A.onto ⟨_, small⟩

theorem Expansion.vertices (A : Expansion num src dst r d w) : ParityRaw.Order V r := by
  obtain ⟨M, _⟩ := A.represent
  exact ParityRaw.vertices M

/-- Every certificate meets the quota. This theorem does not assume
optimality of d, minimality of the certificate, or an upper cap. -/
theorem Expansion.necessary (A : Expansion num src dst r d w)
    (budget : d-2 + (w-1) ≤ f) (good : ParityRaw.Good src dst f out)
    (pair : Pair r d a b) :
    w ≤ (kept num src dst out a b).length := by
  obtain ⟨M, left, right, labels⟩ := A.represent
  have cert : Certificate r f M.input (fun c => c ∈ out.map M.code) := by
    apply (M.list_iff out).mp
    apply (ParityRaw.good_iff M).mp
    rw [left, right]
    exact good
  have ends (e : E) (x z : Nat) : Ends (M.code e) x z ↔ Hit num src dst e x z := by
    unfold Ends Hit
    rw [M.lo, M.hi, labels, left, right]
  have support (c : Copy) (h : M.input c) (ne : c.lo ≠ c.hi) :
      c.lo < d ∨ c.hi < d := by
    obtain ⟨e, _, rfl⟩ := h
    rw [M.lo, M.hi, labels, left, right] at ne ⊢
    exact A.support e ne
  have complete (x z : Nat) (p : Pair r d x z) :
      ∃ c, M.input c ∧ Ends c x z := by
    obtain ⟨es, _, len, hit⟩ := A.many x z p
    cases es with
    | nil =>
      have pos := A.positive
      rw [List.length_nil] at len
      omega
    | cons e es =>
      exact ⟨M.code e, ⟨e, trivial, rfl⟩, (ends e x z).mpr (hit e (by simp))⟩
  let test := kept num src dst out a b
  change w ≤ test.length
  by_cases enough : w ≤ test.length
  · exact enough
  let F : Graph := fun c => c ∈ test.map M.code
  have small : AtMost F (w-1) :=
    slots_of_list (xs := test.map M.code) (fun _ => Iff.rfl)
      (by rw [List.length_map]; omega)
  have failed (c : Copy) (h : F c) : M.input c ∧ Ends c a b := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨e, trivial, rfl⟩, (ends e a b).mpr (mem_kept.mp he).2⟩
  have removed (c : Copy) (h : c ∈ out.map M.code) (inc : Ends c a b) : F c := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    have member : e ∈ test := mem_kept.mpr ⟨he, (ends e a b).mp inc⟩
    exact List.mem_map.mpr ⟨e, member, rfl⟩
  have all := force_pair cert A.two A.order budget support complete pair small failed removed
  obtain ⟨es, nd, len, group⟩ := A.many a b pair
  have sub : es ⊆ test := by
    intro e he
    have h := all (M.code e) ⟨e, trivial, rfl⟩ ((ends e a b).mpr (group e he))
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp h
    exact M.einj u e eq ▸ hu
  exact Nat.le_trans len (nd.length_le_of_subset sub)

/-! ## Summing the disjoint per-pair requirements -/

private theorem filtered (pick : E → Bool) (nd : out.Nodup) :
    (out.filter pick).Nodup := by
  induction out with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => fresh (List.mem_filter.mp h).1, ih rest⟩
    · exact ih rest

theorem kept_nodup (nd : out.Nodup) : (kept num src dst out a b).Nodup := by
  unfold kept
  exact filtered _ nd

private theorem unique_pair {c z : Copy} {e : E}
    (hc : splitGraph r d 1 c) (hz : splitGraph r d 1 z)
    (one : Hit num src dst e c.lo c.hi) (other : Hit num src dst e z.lo z.hi) :
    c = z := by
  have lt := hc.2.1
  have lt' := hz.2.1
  have same : Ends z c.lo c.hi := by
    unfold Hit at one other
    unfold Ends
    omega
  have tc := hc.2.2.2
  have tz := hz.2.2.2
  exact copy_unique hc hz (.inl ⟨rfl, rfl⟩) same (by omega)

private theorem pack {cs : List Copy}
    (nd : out.Nodup) (distinct : cs.Nodup)
    (valid : ∀ c, c ∈ cs → splitGraph r d 1 c)
    (quota : ∀ x z, Pair r d x z → w ≤ (kept num src dst out x z).length) :
    ∃ xs : List E, xs.Nodup ∧ xs ⊆ out ∧
      (∀ e, e ∈ xs → ∃ c : Copy, c ∈ cs ∧ Hit num src dst e c.lo c.hi) ∧
      w*cs.length ≤ xs.length ∧
      (xs.length ≤ w*cs.length → ∀ c, c ∈ cs → (kept num src dst out c.lo c.hi).length = w) := by
  induction cs with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have hc := valid c (by simp)
    have old (z : Copy) (hz : z ∈ cs) := valid z (List.mem_cons_of_mem _ hz)
    obtain ⟨ys, ny, sub, cover, lower, exactTail⟩ := ih rest old
    let first := kept num src dst out c.lo c.hi
    have many : w ≤ first.length := quota c.lo c.hi ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have nf : first.Nodup := kept_nodup nd
    have combined : (first ++ ys).Nodup := by
      refine List.nodup_append.mpr ⟨nf, ny, ?_⟩
      intro e he u hu eq
      subst u
      obtain ⟨z, hz, hit⟩ := cover e hu
      have same := unique_pair hc (old z hz) (mem_kept.mp he).2 hit
      exact fresh (same.symm ▸ hz)
    have size : w*(c :: cs).length = w*cs.length + w := by
      rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    refine ⟨first ++ ys, combined, ?_, ?_, ?_, ?_⟩
    · intro e h
      rcases List.mem_append.mp h with left | right
      · exact (mem_kept.mp left).1
      · exact sub right
    · intro e h
      rcases List.mem_append.mp h with left | right
      · exact ⟨c, by simp, (mem_kept.mp left).2⟩
      · obtain ⟨z, hz, hit⟩ := cover e right
        exact ⟨z, List.mem_cons_of_mem _ hz, hit⟩
    · rw [List.length_append, size]
      omega
    · intro upper z hz
      rw [List.length_append, size] at upper
      rcases List.mem_cons.mp hz with eq | tail
      · subst z
        change first.length = w
        omega
      · exact exactTail (by omega) z tail

/-- A size bound in the reverse direction forces equality on every
individual support pair. The auxiliary list has one key per pair. -/
theorem Expansion.estimate (A : Expansion num src dst r d w)
    (budget : d-2 + (w-1) ≤ f) (nd : out.Nodup) (good : ParityRaw.Good src dst f out) :
    w * volume r d ≤ out.length ∧
    (out.length ≤ w * volume r d →
      ∀ x z, Pair r d x z → (kept num src dst out x z).length = w) := by
  have legal (c : Copy) (hc : c ∈ identities r 1 d) : splitGraph r d 1 c :=
    mem_identities.mp hc
  have quota (x z : Nat) (p : Pair r d x z) : w ≤ (kept num src dst out x z).length :=
    A.necessary budget good p
  obtain ⟨xs, nx, sub, _, size, eq⟩ := pack nd (identities_nodup r 1 d) legal quota
  have count : (identities r 1 d).length = volume r d :=
    (identities_length 1 A.order).trans (Nat.one_mul _)
  rw [count] at size eq
  have le := nx.length_le_of_subset sub
  refine ⟨Nat.le_trans size le, ?_⟩
  intro upper x z pair
  have member : (⟨x,z,0⟩ : Copy) ∈ identities r 1 d :=
    mem_identities.mpr ⟨pair.1, pair.2.1, pair.2.2, Nat.zero_lt_succ 0⟩
  exact eq (Nat.le_trans le upper) _ member

theorem Expansion.lower (A : Expansion num src dst r d w)
    (budget : d-2 + (w-1) ≤ f) {k : Nat} (fits : ParityRaw.Fits src dst f k) :
    w * volume r d ≤ k := by
  obtain ⟨_, nd, good, len⟩ := fits
  exact Nat.le_trans (A.estimate budget nd good).1 len

/-! ## Exact thresholds and the identity counts of every minimum output -/

/-- A repetition-free certificate of smallest possible length. -/
def Minimum (src dst : E → V) (f : Nat) (out : List E) : Prop :=
  out.Nodup ∧ ParityRaw.Good src dst f out ∧
    ∀ k, ParityRaw.Fits src dst f k → out.length ≤ k

/-- The uniform threshold is attained and fixes the counts of all minimum certificates. -/
structure Rigid (num : V → Nat) (src dst : E → V) (r d w f : Nat) : Prop where
  /-- A budget fits exactly when it can supply w edges per support pair. -/
  threshold : ∀ k, ParityRaw.Fits src dst f k ↔ w * volume r d ≤ k
  /-- There exists a certificate of minimum length. -/
  attained : ∃ out, Minimum src dst f out
  /-- Every minimum uses exactly w identities per support pair and no loops. -/
  counts : ∀ out, Minimum src dst f out →
    out.length = w * volume r d ∧
    (∀ e, e ∈ out → src e ≠ dst e) ∧
    ∀ x z, Pair r d x z → (kept num src dst out x z).length = w

theorem Expansion.rigidity (A : Expansion num src dst r d w)
    (budget : d-2 + (w-1) ≤ f) (upper : ParityRaw.Fits src dst f (w * volume r d)) :
    Rigid num src dst r d w f := by
  obtain ⟨ds, nd, good, len⟩ := upper
  constructor
  · intro k
    exact ⟨A.lower budget, fun h => ⟨ds, nd, good, Nat.le_trans len h⟩⟩
  · exact ⟨ds, nd, good, fun _ h => Nat.le_trans len (A.lower budget h)⟩
  · rintro out ⟨unique, cert, minimum⟩
    have bound := minimum (w * volume r d) ⟨ds, nd, good, len⟩
    obtain ⟨lower, exactPairs⟩ := A.estimate budget unique cert
    exact ⟨Nat.le_antisymm bound lower,
      ParityRaw.minimum_no_loops A.vertices A.finite cert minimum, exactPairs bound⟩

/-- In the original vertex and identity types, without sorting the two
queried vertices or choosing an orientation of any parallel copy. -/
theorem Rigid.packet (H : Rigid num src dst r d w f)
    (A : Expansion num src dst r d w) (minimum : Minimum src dst f out)
    {u v : V} (ne : u ≠ v) (join : num u < d ∨ num v < d) :
    ∃ es : List E, es.Nodup ∧
      (∀ e, e ∈ es ↔ e ∈ out ∧ ParityRaw.Joins src dst e u v) ∧ es.length = w := by
  let x := min (num u) (num v)
  let z := max (num u) (num v)
  have pair : Pair r d x z := by
    have diff : num u ≠ num v := fun eq => ne (A.inj u v eq)
    have left := A.bound u
    have right := A.bound v
    unfold Pair x z
    omega
  refine ⟨kept num src dst out x z, kept_nodup minimum.1, ?_,
    (H.counts out minimum).2.2 x z pair⟩
  intro e
  rw [mem_kept]
  have same (s t : V) : num s = num t ↔ s = t := ⟨A.inj s t, congrArg num⟩
  have equiv : Hit num src dst e x z ↔ ParityRaw.Joins src dst e u v := by
    unfold Hit ParityRaw.Joins x z
    rw [← same (src e) u, ← same (dst e) v, ← same (src e) v, ← same (dst e) u]
    omega
  rw [equiv]

/-- At any maximizing d of the finite-cap problem, every minimum
certificate retains exactly the specified weight on each support pair. -/
theorem capped_join {μ : Nat}
    (A : Expansion num src dst r d (totalWeight f μ d))
    (legal : d ≤ f+2) (cap : ParityRaw.Cap src dst μ)
    (maximal : ParitySharp.value r f μ = totalWeight f μ d * volume r d) :
    Rigid num src dst r d (totalWeight f μ d) f := by
  have budget : d-2 + (totalWeight f μ d-1) ≤ f := by
    have two := A.two
    unfold totalWeight
    omega
  apply A.rigidity budget
  exact (ParityRaw.uniform_iff r f μ _).mpr (Nat.le_of_eq maximal)
    V E src dst A.vertices A.finite cap

/-- The parameter record from any explicit or existential choice of a
maximizer also works. It supplies both the budget and the sharp value. -/
theorem Expansion.of_choice {μ : Nat} (A : Expansion num src dst r d w)
    (choice : ParitySharp.Choice r f μ d w) (cap : ParityRaw.Cap src dst μ) :
    Rigid num src dst r d w f := by
  apply A.rigidity choice.budget
  exact (ParityRaw.uniform_iff r f μ _).mpr (Nat.le_of_eq choice.attained)
    V E src dst A.vertices A.finite cap

/-- With no upper multiplicity bound the required count is f+3-d. -/
theorem uncapped_join (A : Expansion num src dst r d (f+3-d))
    (legal : d ≤ f+2)
    (maximal : optimum r (f+2) (fun i => f+3-i) = (f+3-d) * volume r d) :
    Rigid num src dst r d (f+3-d) f := by
  have budget : d-2 + ((f+3-d)-1) ≤ f := by
    have two := A.two
    omega
  apply A.rigidity budget
  exact (ParityRaw.uncapped_iff r f _).mpr (Nat.le_of_eq maximal)
    V E src dst A.vertices A.finite

end ParityQuota
end
