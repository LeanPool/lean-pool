/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Init
/-! # Rook–Shrikhande finite ingredients for the conditional path coefficient -/
@[expose] public section
namespace C173.Call05

/-- Rook adjacency on encoded vertices `4*x+y`. -/
def rookAdj (i j : Nat) : Bool :=
  i != j && (i/4 == j/4 || i%4 == j%4)

/-- Shrikhande Cayley adjacency with offsets `±(1,0), ±(0,1), ±(1,1)`. -/
def shrikhandeAdj (i j : Nat) : Bool :=
  let dx := (i/4+4-j/4)%4
  let dy := (i%4+4-j%4)%4
  (dx == 1 && dy == 0) || (dx == 3 && dy == 0) ||
  (dx == 0 && dy == 1) || (dx == 0 && dy == 3) ||
  (dx == 1 && dy == 1) || (dx == 3 && dy == 3)

 /-- The 16 physical sites of either graph. -/
def verts := List.range 16
/-- Degree computed over the physical sites. -/
def rowDeg (adj : Nat → Nat → Bool) (i : Nat) : Nat :=
  (verts.filter (adj i)).length
/-- Number of length-two walks between the encoded sites. -/
def pairNbrs (adj : Nat → Nat → Bool) (i j : Nat) : Nat :=
  (verts.filter fun k => adj i k && adj k j).length

/-- The complete row and common-neighbor check for the two printed graphs.
In matrix language this gives `A J = 6 J` and `A² = 4 I + 2 J`. -/
def goodAdj (adj : Nat → Nat → Bool) : Bool :=
  verts.all fun i =>
    !adj i i && rowDeg adj i == 6 && verts.all fun j =>
      adj i j == adj j i && pairNbrs adj i j == (if i == j then 6 else 2)

/-- Both actual 16-vertex adjacency tables satisfy the same Boolean
certificate of the strongly regular relations. -/
theorem spectral_inputs : goodAdj rookAdj = true ∧ goodAdj shrikhandeAdj = true := by
  decide

/-- Obtain the pointwise graph relations from a checked table: every entry
has the symmetry, diagonal, degree and common-neighbor values used in (C1). -/
theorem spectral_entries {adj : Nat → Nat → Bool} (h : goodAdj adj = true)
    {i j : Nat} (hi : i < 16) (hj : j < 16) :
    adj i i = false ∧ rowDeg adj i = 6 ∧ adj i j = adj j i ∧
      pairNbrs adj i j = (if i == j then 6 else 2) := by
  have hi' : i ∈ verts := List.mem_range.mpr hi
  have hj' : j ∈ verts := List.mem_range.mpr hj
  simp only [goodAdj, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hd,hr⟩,hp⟩ := h i hi'
  obtain ⟨hs,hc⟩ := hp j hj'
  exact ⟨by cases h : adj i i <;> simp_all, beq_iff_eq.mp hr, beq_iff_eq.mp hs, beq_iff_eq.mp hc⟩

/-- The number of labeled maps from (K_4). All six constraints are imposed
directly; no comparison with increasing tuples is assumed. -/
def labeledK4 (adj : Nat → Nat → Bool) : Nat :=
  (verts.flatMap fun a =>
    (verts.filter (adj a)).flatMap fun b =>
    (verts.filter fun c => adj a c && adj b c).map fun c =>
    (verts.filter fun d => adj a d && adj b d && adj c d).length).foldl (· + ·) 0

/-- Labeled homomorphism counts, calculated on the actual Rook and
Shrikhande adjacency predicates. -/
theorem labeled_clique_difference :
    labeledK4 rookAdj = 192 ∧ labeledK4 shrikhandeAdj = 0 := by
  decide +kernel

/-- A t-vertex label can carry at most one edge copy beyond the three
mandatory clique incidences. Edge order: 01, 02, 03, 12, 13, 23. -/
def quarticCapacity (x : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a,b,c,d,e,f) := x
  a+b+c ≤ 1 && a+d+e ≤ 1 && b+d+f ≤ 1 && c+e+f ≤ 1

/-- Extra edge copies allowed by one residual slot per vertex. -/
def quarticExtensions : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  (List.range 2).flatMap fun a => (List.range 2).flatMap fun b =>
  (List.range 2).flatMap fun c => (List.range 2).flatMap fun d =>
  (List.range 2).flatMap fun e =>
  ((List.range 2).map fun f => (a,b,c,d,e,f)).filter quarticCapacity

/-- Native matching readback for D6: one plain clique, six single doubled
edges, and the three ways of doubling a pair of disjoint edges. -/
theorem exact_matching_list : quarticExtensions =
    [(0,0,0,0,0,0),
     (0,0,0,0,0,1), (0,0,0,0,1,0), (0,0,0,1,0,0),
     (0,0,1,0,0,0), (0,0,1,1,0,0),
     (0,1,0,0,0,0), (0,1,0,0,1,0),
     (1,0,0,0,0,0), (1,0,0,0,0,1)] := by decide

/-- Any nonnegative copy tuple with the four quartic capacities belongs to
the certified matching list. In particular, no edge admits a third copy. -/
theorem capacity_mem_extensions {a b c d e f : Nat}
    (h : quarticCapacity (a,b,c,d,e,f) = true) :
    (a,b,c,d,e,f) ∈ quarticExtensions := by
  simp only [quarticCapacity, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have ha : a < 2 := by omega
  have hb : b < 2 := by omega
  have hc : c < 2 := by omega
  have hd : d < 2 := by omega
  have he : e < 2 := by omega
  have hf : f < 2 := by omega
  simp only [quarticExtensions, List.mem_flatMap, List.mem_filter, List.mem_map,
    List.mem_range]
  exact ⟨a,ha,b,hb,c,hc,d,hd,e,he,⟨f,hf,rfl⟩,by
    simp only [quarticCapacity, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩⟩

section CovarianceAlgebra
variable {R : Type} [Lean.Grind.CommRing R]

/-- Covariance from the two scaled dark projectors, with the published
coefficients read back after multiplying by 16. Here i and a are the
identity and adjacency entries, respectively. -/
theorem covariance_entry_scaled (plus minus i a : R) :
    plus * (8*i + 4*a - 2) + minus * (8*i - 4*a + 1) =
      8*(plus + minus)*i + 4*(plus - minus)*a + (minus - 2*plus) := by
  grind

/-- The coefficient selected by asking for at least one adjacency edge
from two Wick contractions of the same center pair. -/
theorem doubled_edge_coefficient (b c half : R) (hh : 2 * half = 1) :
    half * (c+b)^2 - half * c^2 = c*b + half*b^2 := by
  have hc := congrArg (fun t : R => t * (c*b)) hh
  grind

/-- At any order, observed numerator equals observed normalized density
times the initial denominator. With equality at orders 0 through 3 and
both constant coefficients one, the order-four contrast is precisely
numerator contrast minus Gibbs-denominator contrast. The equations in
hR and hS are the order-four product rule; constants are reduced. -/
theorem fourth_gibbs_normalization (nR nS rR rS dR dS lower : R)
    (hR : nR = rR + lower + dR) (hS : nS = rS + lower + dS) :
    rR-rS = (nR-nS) - (dR-dS) := by
  grind

end CovarianceAlgebra

end C173.Call05
