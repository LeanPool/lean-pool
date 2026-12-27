/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.SigmaGeometry.Basic

/-!
# Sigma geometry: the 19-site shell count

The live route to the candidate `xi^2 = 6 / 19` is a count: `6` face
neighbours among `19` sites. This module makes that count explicit and
machine-checked. The site set is the centre plus the face shell
(squared norm `1`, six directions: three axes times two signs) plus
the edge shell (squared norm `2`, twelve directions: three choices of
the zero coordinate times four sign pairs). The eight corners of the
`3 x 3 x 3` cube (squared norm `3`) are excluded, and `19 = 27 - 8`.

Fence: exhibiting the count does not derive the candidate. The action
weights the face shell by `2` per site and the edge shell by `1`, so
the weighted face share is `12 / 24 = 1 / 2`, not `6 / 19`. Which
normalization the energy uses is the un-derived step, characterized
in `Normalization.lean`. Nothing here derives sigma.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Integer lattice direction. -/
abbrev Vec : Type := Int × Int × Int

/-- Squared Euclidean norm of a lattice direction. -/
@[expose] def normSq (v : Vec) : Int :=
  v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2

/-- Opposite direction. -/
@[expose] def negVec (v : Vec) : Vec := (-v.1, -v.2.1, -v.2.2)

/-- The six face directions: three axes, two signs each. -/
@[expose] def faceDirs : List Vec :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

/-- The twelve edge directions: three choices of zero coordinate,
four sign pairs for the remaining coordinates. -/
@[expose] def edgeDirs : List Vec :=
  [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
   (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]

/-- The eight corner directions of the `3 x 3 x 3` cube, excluded
from the 19-site set. -/
@[expose] def cornerDirs : List Vec :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
   (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]

/-- Neighbour shell: face plus edge directions. -/
@[expose] def shellDirs : List Vec := faceDirs ++ edgeDirs

/-- The 19 sites: centre plus neighbour shell. -/
@[expose] def siteDirs : List Vec := (0, 0, 0) :: shellDirs

theorem faceDirs_length : faceDirs.length = 6 := rfl

theorem edgeDirs_length : edgeDirs.length = 12 := rfl

theorem cornerDirs_length : cornerDirs.length = 8 := rfl

theorem shellDirs_length : shellDirs.length = 18 := rfl

theorem siteDirs_length : siteDirs.length = 19 := rfl

/-- The count decomposition in one line: `19 = 1 + 6 + 12`. -/
theorem site_count_decomposition : (19 : Nat) = 1 + 6 + 12 := rfl

/-- And against the full cube: `19 = 27 - 8`, centre, face and edge
shells kept, corners excluded. -/
theorem site_count_vs_cube : (19 : Nat) = 27 - 8 := rfl

theorem faceDirs_nodup : faceDirs.Nodup := by decide

theorem edgeDirs_nodup : edgeDirs.Nodup := by decide

theorem cornerDirs_nodup : cornerDirs.Nodup := by decide

theorem shellDirs_nodup : shellDirs.Nodup := by decide

theorem siteDirs_nodup : siteDirs.Nodup := by decide

/-- Every face direction has squared norm `1`. -/
theorem face_normSq (v : Vec) (hv : v ∈ faceDirs) : normSq v = 1 := by
  simp [faceDirs] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- Every edge direction has squared norm `2`. -/
theorem edge_normSq (v : Vec) (hv : v ∈ edgeDirs) : normSq v = 2 := by
  simp [edgeDirs] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- Every corner direction has squared norm `3`. -/
theorem corner_normSq (v : Vec) (hv : v ∈ cornerDirs) :
    normSq v = 3 := by
  simp [cornerDirs] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem centre_normSq : normSq (0, 0, 0) = 0 := rfl

/-- Face and edge shells are disjoint, seen through the norm:
a direction cannot have squared norm both `1` and `2`. -/
theorem face_edge_disjoint (v : Vec) (hv : v ∈ faceDirs) :
    v ∉ edgeDirs := by
  intro he
  have h1 := face_normSq v hv
  have h2 := edge_normSq v he
  omega

theorem face_corner_disjoint (v : Vec) (hv : v ∈ faceDirs) :
    v ∉ cornerDirs := by
  intro he
  have h1 := face_normSq v hv
  have h2 := corner_normSq v he
  omega

theorem edge_corner_disjoint (v : Vec) (hv : v ∈ edgeDirs) :
    v ∉ cornerDirs := by
  intro he
  have h1 := edge_normSq v hv
  have h2 := corner_normSq v he
  omega

theorem centre_not_in_shell : (0, 0, 0) ∉ shellDirs := by decide

/-- Shell membership is exactly face or edge membership. -/
theorem mem_shellDirs {v : Vec} :
    v ∈ shellDirs ↔ v ∈ faceDirs ∨ v ∈ edgeDirs := by
  simp [shellDirs]

theorem mem_siteDirs {v : Vec} :
    v ∈ siteDirs ↔ v = (0, 0, 0) ∨ v ∈ faceDirs ∨ v ∈ edgeDirs := by
  simp [siteDirs, shellDirs]

/-- Every site has squared norm at most `2`: no corner is a site. -/
theorem site_normSq_le_two (v : Vec) (hv : v ∈ siteDirs) :
    normSq v ≤ 2 := by
  rw [mem_siteDirs] at hv
  rcases hv with rfl | hv | hv
  · decide
  · rw [face_normSq v hv]; omega
  · rw [edge_normSq v hv]; omega

/-! ## Opposite pairing

The shells are centrally symmetric: negation is an involution with
no fixed point on the shell, so shell directions come in opposite
pairs. The face shell is `3` opposite pairs (the axes), the edge
shell `6` opposite pairs. -/

theorem negVec_negVec (v : Vec) : negVec (negVec v) = v := by
  obtain ⟨a, b, c⟩ := v
  simp [negVec]

theorem negVec_injective {u v : Vec} (h : negVec u = negVec v) :
    u = v := by
  have h2 := congrArg negVec h
  rwa [negVec_negVec, negVec_negVec] at h2

theorem normSq_negVec (v : Vec) : normSq (negVec v) = normSq v := by
  obtain ⟨a, b, c⟩ := v
  simp [negVec, normSq]
  grind

theorem negVec_mem_faceDirs (v : Vec) (hv : v ∈ faceDirs) :
    negVec v ∈ faceDirs := by
  simp [faceDirs] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem negVec_mem_edgeDirs (v : Vec) (hv : v ∈ edgeDirs) :
    negVec v ∈ edgeDirs := by
  simp [edgeDirs] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem negVec_mem_shellDirs (v : Vec) (hv : v ∈ shellDirs) :
    negVec v ∈ shellDirs := by
  rw [mem_shellDirs] at hv ⊢
  rcases hv with hv | hv
  · exact Or.inl (negVec_mem_faceDirs v hv)
  · exact Or.inr (negVec_mem_edgeDirs v hv)

theorem negVec_eq_self_iff (v : Vec) :
    negVec v = v ↔ v = (0, 0, 0) := by
  obtain ⟨a, b, c⟩ := v
  constructor
  · intro h
    have h1 : -a = a := congrArg Prod.fst h
    have h2 : -b = b := congrArg (fun w : Vec => w.2.1) h
    have h3 : -c = c := congrArg (fun w : Vec => w.2.2) h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hb; subst hc; rfl
  · intro h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : b = 0 := congrArg (fun w : Vec => w.2.1) h
    have hc : c = 0 := congrArg (fun w : Vec => w.2.2) h
    subst ha; subst hb; subst hc; rfl

/-- No shell direction is its own opposite: only the centre is. -/
theorem shell_ne_negVec (v : Vec) (hv : v ∈ shellDirs) :
    negVec v ≠ v := by
  rw [mem_shellDirs] at hv
  rcases hv with hv | hv
  · have h := face_normSq v hv
    intro he
    have h0 : v = (0, 0, 0) := (negVec_eq_self_iff v).mp he
    rw [h0] at h
    exact absurd h (by decide)
  · have h := edge_normSq v hv
    intro he
    have h0 : v = (0, 0, 0) := (negVec_eq_self_iff v).mp he
    rw [h0] at h
    exact absurd h (by decide)


/-! ## Count fractions

The candidate is the face count fraction. The other shells have
their own exact fractions, and the three sum to `1`, as any
partition of the site set must. -/

theorem face_count_fraction :
    (faceDirs.length : Rat) / siteDirs.length = 6 / 19 := by
  rw [faceDirs_length, siteDirs_length]; grind

theorem edge_count_fraction :
    (edgeDirs.length : Rat) / siteDirs.length = 12 / 19 := by
  rw [edgeDirs_length, siteDirs_length]; grind

theorem centre_count_fraction :
    (1 : Rat) / siteDirs.length = 1 / 19 := by
  rw [siteDirs_length]; grind

theorem count_fractions_sum_one :
    (6 : Rat) / 19 + 12 / 19 + 1 / 19 = 1 := by grind

/-- Non-face sites are `13` of `19`: the complement of the candidate
count fraction. -/
theorem nonface_count_fraction :
    (13 : Rat) / 19 = 1 - 6 / 19 := by grind

theorem face_count_fraction_eq_candidate :
    (faceDirs.length : Rat) / siteDirs.length = xiSqCandidate := by
  rw [face_count_fraction]
  simp [xiSqCandidate]

/-- The edge count is exactly twice the face count, and the site
count is one more than three times the face count. These relations
are what make `6 / 19` and the weighted share `1 / 2` differ. -/
theorem edge_twice_face : edgeDirs.length = 2 * faceDirs.length := rfl

theorem sites_eq_three_face_plus_one :
    siteDirs.length = 3 * faceDirs.length + 1 := rfl

/-! ## Action weights on the shells

The action on record weights a face site by `2` and an edge site by
`1`; the centre carries weight `0` in the neighbour sum. The weight
is a function of the shell, read off the squared norm. -/

/-- Neighbour-sum weight by shell: face `2`, edge `1`, else `0`. -/
@[expose] def shellWeight (v : Vec) : Rat :=
  if normSq v = 1 then 2 else if normSq v = 2 then 1 else 0

theorem shellWeight_face (v : Vec) (hv : v ∈ faceDirs) :
    shellWeight v = 2 := by
  simp [shellWeight, face_normSq v hv]

theorem shellWeight_edge (v : Vec) (hv : v ∈ edgeDirs) :
    shellWeight v = 1 := by
  simp [shellWeight, edge_normSq v hv]

theorem shellWeight_centre : shellWeight (0, 0, 0) = 0 := by
  simp [shellWeight, normSq]

theorem shellWeight_corner (v : Vec) (hv : v ∈ cornerDirs) :
    shellWeight v = 0 := by
  simp [shellWeight, corner_normSq v hv]

theorem shellWeight_nonneg (v : Vec) : 0 ≤ shellWeight v := by
  unfold shellWeight
  by_cases h1 : normSq v = 1 <;> by_cases h2 : normSq v = 2 <;>
    simp only [h1, h2, ↓reduceIte] <;> grind

theorem shellWeight_le_two (v : Vec) : shellWeight v ≤ 2 := by
  unfold shellWeight
  by_cases h1 : normSq v = 1 <;> by_cases h2 : normSq v = 2 <;>
    simp only [h1, h2, ↓reduceIte] <;> grind

/-- Sum of a rational-valued function over a list of sites. -/
@[expose] def sumOver (f : Vec → Rat) : List Vec → Rat
  | [] => 0
  | v :: vs => f v + sumOver f vs

theorem sumOver_nil (f : Vec → Rat) : sumOver f [] = 0 := rfl

theorem sumOver_cons (f : Vec → Rat) (v : Vec) (vs : List Vec) :
    sumOver f (v :: vs) = f v + sumOver f vs := rfl

theorem sumOver_append (f : Vec → Rat) (xs ys : List Vec) :
    sumOver f (xs ++ ys) = sumOver f xs + sumOver f ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumOver]; grind
  | cons v vs ih => simp only [List.cons_append, sumOver, ih]; grind

/-- A constant summand sums to count times constant. -/
theorem sumOver_const (c : Rat) (xs : List Vec) :
    sumOver (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => simp [sumOver]
  | cons v vs ih =>
    simp [sumOver, ih, List.length_cons]
    grind

/-- Pointwise-equal summands have equal sums on the same list. -/
theorem sumOver_congr {f g : Vec → Rat} {xs : List Vec}
    (h : ∀ v ∈ xs, f v = g v) : sumOver f xs = sumOver g xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [sumOver]
    rw [h v (by simp), ih (fun w hw => h w (by simp [hw]))]

theorem sumOver_nonneg {f : Vec → Rat} {xs : List Vec}
    (h : ∀ v ∈ xs, 0 ≤ f v) : 0 ≤ sumOver f xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons v vs ih =>
    simp only [sumOver]
    have h1 := h v (by simp)
    have h2 := ih (fun w hw => h w (by simp [hw]))
    grind

theorem sumOver_le_sumOver {f g : Vec → Rat} {xs : List Vec}
    (h : ∀ v ∈ xs, f v ≤ g v) : sumOver f xs ≤ sumOver g xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons v vs ih =>
    simp only [sumOver]
    have h1 := h v (by simp)
    have h2 := ih (fun w hw => h w (by simp [hw]))
    grind

/-- Weighted face sum: `6` sites at weight `2` give `12`, the face
weighted sum on record. -/
theorem face_weight_sum : sumOver shellWeight faceDirs = 12 := by
  rw [sumOver_congr (g := fun _ => 2)
    (fun v hv => shellWeight_face v hv), sumOver_const,
    faceDirs_length]
  grind

/-- Weighted edge sum: `12` sites at weight `1` give `12`, the edge
weighted sum on record. -/
theorem edge_weight_sum : sumOver shellWeight edgeDirs = 12 := by
  rw [sumOver_congr (g := fun _ => 1)
    (fun v hv => shellWeight_edge v hv), sumOver_const,
    edgeDirs_length]
  grind

theorem shell_weight_sum : sumOver shellWeight shellDirs = 24 := by
  simp [shellDirs, sumOver_append, face_weight_sum, edge_weight_sum]
  grind

/-- Total neighbour weight over all sites is `24`; the centre adds
nothing. This `24`, not the site count `19`, is the denominator the
weighted normalization uses. -/
theorem site_weight_sum : sumOver shellWeight siteDirs = 24 := by
  simp only [siteDirs, sumOver, shellWeight_centre, shell_weight_sum]
  grind

/-- Weighted face share is `12 / 24 = 1 / 2`. -/
theorem weighted_face_share :
    sumOver shellWeight faceDirs / sumOver shellWeight siteDirs
      = 1 / 2 := by
  rw [face_weight_sum, site_weight_sum]; grind

/-- The normalization gap, exact: count share `6 / 19` differs from
weighted share `1 / 2`. Any derivation of the candidate from geometry
must justify using the count denominator `19` for an energy that the
action weights to total `24`. -/
theorem geometry_normalization_gap :
    (6 : Rat) / 19 ≠ 12 / 24 ∧ (12 : Rat) / 24 = 1 / 2 := by
  constructor <;> grind

theorem count_share_lt_weighted_share :
    (6 : Rat) / 19 < 1 / 2 := by grind

/-- Mean site weight is `24 / 19`, strictly between the edge weight
`1` and the face weight `2`. The face weight exceeds the mean, which
is exactly why the weighted share exceeds the count share; the
general characterization is in `Normalization.lean`. -/
theorem mean_site_weight :
    sumOver shellWeight siteDirs / siteDirs.length = 24 / 19 := by
  rw [site_weight_sum, siteDirs_length]; grind

theorem mean_weight_between_shell_weights :
    (1 : Rat) < 24 / 19 ∧ (24 : Rat) / 19 < 2 := by
  constructor <;> grind

end

end LeanPool.SigmaGeometry
