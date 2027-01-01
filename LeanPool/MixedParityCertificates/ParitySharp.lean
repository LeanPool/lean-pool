/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityForcing
public import LeanPool.MixedParityCertificates.ParityLayerBound

/-!
# One graph realizing the mixed-failure lower bound

The numerical maximum is attained at one clique size. We use the same
graph, list of distinct identities and mixed-failure budget for every
certificate and every proposed output length. The graph construction and
the numerical upper bound on layer data are separate results.
-/

@[expose] public section
namespace ParitySharp
open ParityForcing ParityLayerBound

/-- The common numerical target of the layer bound and the graph example. -/
def value (r f μ : Nat) : Nat := optimum r (f+2) (totalWeight f μ)

/-- The parameters of a maximizing complete split multigraph. -/
structure Choice (r f μ d m : Nat) : Prop where
  /-- The chosen clique has at least two vertices. -/
  two : 2 ≤ d
  /-- The clique size is at most the graph order. -/
  order : d ≤ r
  /-- The clique size is at most the failure budget plus two. -/
  range : d ≤ f+2
  /-- The multiplicity m is the minimum of the copy cap and f + 3 - d. -/
  copies : m = min μ (f+3-d)
  /-- The chosen multiplicity is positive. -/
  positive : 0 < m
  /-- The chosen multiplicity does not exceed the copy cap. -/
  capped : m ≤ μ
  /-- The sum of d - 2 and m - 1 is at most the failure budget f. -/
  budget : d-2 + (m-1) ≤ f
  /-- The chosen multiplicity times the split graph volume equals the target value. -/
  attained : value r f μ = m * (d*r-d*(d+1)/2)
  /-- No admissible clique size gives a larger weighted volume than the chosen size. -/
  maximal : ∀ i, 2 ≤ i → i ≤ min (f+2) r →
    min μ (f+3-i) * (i*r-i*(i+1)/2) ≤ m * (d*r-d*(d+1)/2)

/-- An actual list of identities printed by some certificate.
Repetitions need not be forbidden to obtain the lower bound. -/
def Fits (r f : Nat) (G : Graph) (k : Nat) : Prop :=
  ∃ S : Graph, Certificate r f G S ∧
    ∃ out : List Copy, (∀ c, c ∈ out ↔ S c) ∧ out.length ≤ k

/-- Realization at a prescribed value z on the r vertices 0 through r-1.
The path assertion concerns all pairs and is vacuous at order zero. -/
structure Realizes (r f μ z : Nat) (G : Graph) (es : List Copy) : Prop where
  /-- Each graph copy has strictly increasing endpoints below r. -/
  endpoints : ∀ c, G c → c.lo < c.hi ∧ c.hi < r
  /-- Each unordered endpoint pair supports at most the prescribed number of copies. -/
  cap : ∀ x y, AtMost (fun c => G c ∧ Ends c x y) μ
  /-- Without failures, every pair of vertices admits a path of length at most two. -/
  short : ∀ s t, s < r → t < r → ∃ vs n,
    Path r G (fun _ => False) (fun _ => False) s t vs n ∧ n ≤ 2
  /-- The list es contains no repeated copy identity. -/
  nodup : es.Nodup
  /-- A copy occurs in es exactly when it belongs to G. -/
  listed : ∀ c, c ∈ es ↔ G c
  /-- The list es has length z. -/
  length_eq : es.length = z
  /-- Each copy is forced at budget f by some parity query with distinct endpoints. -/
  test : ∀ c, G c → ∃ a b p : Nat, a ≠ b ∧ p < 2 ∧ ForcesAt r f G c a b p
  /-- The graph G is a certificate for itself at budget f. -/
  cert : Certificate r f G G
  /-- Every certificate for G at budget f equals G. -/
  full : ∀ S, Certificate r f G S → S = G
  /-- Every list covering all copies of a certificate for G at budget f has length at least z. -/
  lower : ∀ S, Certificate r f G S → ∀ out : List Copy,
    (∀ c, S c → c ∈ out) → z ≤ out.length

variable {r f μ d m z : Nat} {G : Graph} {es : List Copy}

/-- No choice of d or m is supplied by the caller. -/
theorem choose_peak (hr : 2 ≤ r) (hμ : 0 < μ) (f : Nat) :
    ∃ d m, Choice r f μ d m := by
  let g := fun i => totalWeight f μ i * volume r i
  obtain ⟨i, lo, hi, eq⟩ :=
    peak_attained g (D := min (f+2) r) (by omega)
  refine ⟨i, totalWeight f μ i, ?_⟩
  constructor
  · exact lo
  · omega
  · omega
  · rfl
  · unfold totalWeight
    omega
  · unfold totalWeight
    omega
  · unfold totalWeight
    omega
  · exact eq
  · intro j hj top
    change g j ≤ g i
    rw [← eq]
    exact le_peak g hj top

/-- Each unordered pair has an injective copy-label map into the cap. -/
theorem split_cap (r d : Nat) (bd : m ≤ μ) (x y : Nat) :
    AtMost (fun c => splitGraph r d m c ∧ Ends c x y) μ := by
  refine ⟨Copy.tag, ?_, ?_⟩
  · intro c hc
    exact Nat.lt_of_lt_of_le hc.1.2.2.2 bd
  · intro c e hc he tag
    exact copy_unique hc.1 he.1 hc.2 he.2 tag

/-- The test already works at the sum of the two explicit slot counts,
even if the prescribed total budget is larger. -/
theorem Choice.test_cost (h : Choice r f μ d m) {c : Copy}
    (hc : splitGraph r d m c) :
    ∃ a b p : Nat, a ≠ b ∧ p < 2 ∧
      ForcesAt r (d-2 + (m-1)) (splitGraph r d m) c a b p :=
  force_every h.two h.order (Nat.le_refl _) hc

/-- An ordered pair supports exactly the labels below m if its endpoints
are distinct, in range, and at least one lies in the clique. -/
theorem Choice.labels (h : Choice r f μ d m) (x y j : Nat) :
    (∃ e, splitGraph r d m e ∧ e.tag = j ∧ Ends e x y) ↔
    x < r ∧ y < r ∧ x ≠ y ∧ (x < d ∨ y < d) ∧ j < min μ (f+3-d) := by
  rw [copy_exists_iff, h.copies]

theorem Choice.realizes (h : Choice r f μ d m) :
    Realizes r f μ (value r f μ) (splitGraph r d m) (identities r m d) := by
  constructor
  · exact fun _ hc => ⟨hc.2.1, hc.2.2.1⟩
  · exact split_cap r d h.capped
  · exact fun _ _ hs ht =>
      connected (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h.two) h.order h.positive hs ht
  · exact identities_nodup r m d
  · exact fun _ => mem_identities
  · exact (identities_length m h.order).trans h.attained.symm
  · exact fun _ hc => force_every h.two h.order h.budget hc
  · exact self_certificate _ _ _
  · exact fun _ cert => cert.full h.two h.order h.budget
  · intro S cert out covers
    rw [h.attained]
    exact cert.lower_bound h.two h.order h.budget out covers

/-- One d and one m give the numerical maximum, the instance, and
the forced size of all certificate lists for that instance. -/
theorem split_attains (hr : 2 ≤ r) (hμ : 0 < μ) (f : Nat) :
    ∃ d m, Choice r f μ d m ∧
      Realizes r f μ (value r f μ) (splitGraph r d m) (identities r m d) := by
  obtain ⟨a, b, h⟩ := choose_peak hr hμ f
  exact ⟨a, b, h, h.realizes⟩

/-- The trivial orders have a single empty list. Every surviving pair
in the failure-free graph is an equal-end query. -/
theorem small_attains (small : r < 2) (f μ : Nat) :
    Realizes r f μ (value r f μ) (splitGraph r 0 0) [] := by
  have zero : value r f μ = 0 :=
    optimum_empty (r := r) (K := f+2) (totalWeight f μ) (by omega)
  have none (c : Copy) (hc : splitGraph r 0 0 c) : False := by
    have bad := hc.1
    omega
  rw [zero]
  constructor
  · exact fun c hc => False.elim (none c hc)
  · exact split_cap r 0 (Nat.zero_le μ)
  · intro s t hs ht
    have eq : s = t := by omega
    subst t
    exact ⟨[s], 0, .start ⟨hs,id⟩, Nat.zero_le _⟩
  · exact List.nodup_nil
  · intro c
    constructor
    · intro mem
      simp at mem
    · exact fun hc => False.elim (none c hc)
  · rfl
  · exact fun c hc => False.elim (none c hc)
  · exact self_certificate _ _ _
  · intro S cert
    funext c
    exact propext ⟨cert.sub c, fun hc => False.elim (none c hc)⟩
  · exact fun _ _ _ _ => Nat.zero_le _

/-- The least achievable output length on this graph is exactly z.
The reverse implication always uses the very same list es. -/
theorem Realizes.fits_iff (h : Realizes r f μ z G es) (k : Nat) :
    Fits r f G k ↔ z ≤ k := by
  constructor
  · rintro ⟨S, cert, out, incl, budget⟩
    exact Nat.le_trans (h.lower S cert out (fun c hc => (incl c).mpr hc)) budget
  · intro budget
    refine ⟨G,h.cert,es,h.listed,?_⟩
    rw [h.length_eq]
    exact budget

/-- General graph lower bound, including r = 0 and r = 1. The existential
graph and edge list are outside the quantifier over all output budgets. -/
theorem sharp (r f : Nat) (hμ : 0 < μ) :
    ∃ (G : Graph) (es : List Copy), Realizes r f μ (value r f μ) G es ∧
      ∀ k, Fits r f G k ↔ value r f μ ≤ k := by
  by_cases small : r < 2
  · have h := small_attains small f μ
    exact ⟨splitGraph r 0 0, [], h, h.fits_iff⟩
  · obtain ⟨a,b,_,h⟩ := split_attains (r := r) (by omega) hμ f
    exact ⟨splitGraph r a b, identities r b a, h, h.fits_iff⟩

/-- Any uniform list bound on these labelled multigraphs must majorize
the numerical maximum. Only the order, cap, and short paths are needed
as input promises for the graph family. -/
theorem uniform_lower {k : Nat} (hμ : 0 < μ)
    (all : ∀ G : Graph, (∀ c, G c → c.lo < c.hi ∧ c.hi < r) →
      (∀ x y, AtMost (fun c => G c ∧ Ends c x y) μ) →
      (∀ s t, s < r → t < r → ∃ vs n,
        Path r G (fun _ => False) (fun _ => False) s t vs n ∧ n ≤ 2) →
      Fits r f G k) :
    value r f μ ≤ k := by
  obtain ⟨H,_,h,fit⟩ := sharp r f hμ
  exact (fit k).mp (all H h.endpoints h.cap h.short)

/-- Simple supports have the upper endpoint of the interval as a maximizer. -/
theorem simple (r f : Nat) :
    ∃ (G : Graph) (es : List Copy),
      Realizes r f 1 (volume r (min (f+2) r)) G es ∧
      ∀ k, Fits r f G k ↔ volume r (min (f+2) r) ≤ k := by
  have h := sharp (μ := 1) r f (by omega)
  simpa only [value, simple_value] using h

private theorem peak_agrees (g h : Nat → Nat) (same : ∀ i, 2 ≤ i → g i = h i)
    (D : Nat) : peak g D = peak h D := by
  induction D with
  | zero => rfl
  | succ n ih =>
    by_cases lo : 2 ≤ n+1
    · simp only [peak, ite_eq_left lo, ih, same (n+1) lo]
    · simp only [peak, ite_eq_right lo]

/-- The f+1 cap and the unbounded weight give identical maxima, including
the empty interval. Values at 0 and 1 are deliberately irrelevant. -/
theorem uncapped_value (r f : Nat) :
    value r f (f+1) = optimum r (f+2) (fun i => f+3-i) := by
  unfold value optimum
  apply peak_agrees
  intro i lo
  rw [uncapped f lo]

/-- With no prescribed multiplicity cap, f+1 copies per pair suffice
for a lower-bound instance. At the chosen d the multiplicity is f+3-d. -/
theorem uncapped_graph (hr : 2 ≤ r) (f : Nat) :
    ∃ d, 2 ≤ d ∧ d ≤ min (f+2) r ∧
      Realizes r f (f+1) (optimum r (f+2) (fun i => f+3-i))
        (splitGraph r d (f+3-d)) (identities r (f+3-d) d) ∧
      d-2 + ((f+3-d)-1) = f := by
  obtain ⟨a,b,h,g⟩ := split_attains (μ := f+1) hr (by omega) f
  have eq : b = f+3-a := h.copies.trans (uncapped f h.two)
  have lo := h.two
  have hi := h.order
  have hf := h.range
  rw [eq, uncapped_value] at g
  exact ⟨a,lo,by omega,g,by omega⟩

end ParitySharp
end
