/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Data.Set.Card
public import LeanPool.Hilbert16.Topology.ContinuousGraphArc
public import LeanPool.Hilbert16.Topology.RelativeComponent
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Connected components of a continuous graph contour with finitely many marks

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom` (3),
lines 186–191, and §2.3, lines 217–222.
DAG node: `G01T_MarkedGraphComponents`.

The source contour is the union of a continuous roof and its bottom segment. Removing finitely
many ordered roof points, including both tips, leaves one bottom component and one roof component
between each pair of consecutive marks. Components use Mathlib's `connectedComponentIn`.
All sets and the traversal are explicit local bindings; no extra data definition is introduced.
The proof fills in the source's omitted topological argument for the same contour.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set

private theorem exists_mem_gap {a b z : ℝ} {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hxa : x 0 = a) (hxb : x (Fin.last m) = b) (hm : 1 ≤ m)
    (hz : z ∈ Ioo a b) (hn : ∀ j, z ≠ x j) :
    ∃ i : Fin m, z ∈ Ioo (x i.castSucc) (x i.succ) := by
  let s := Finset.univ.filter (fun j : Fin (m + 1) ↦ x j < z)
  have hs : s.Nonempty := ⟨(⟨0, hm⟩ : Fin m).castSucc, by
    change (0 : Fin (m + 1)) ∈ s
    simp [s, hxa, hz.1]⟩
  let j := s.max' hs
  have hj : x j < z := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hjm : j.val < m := by
    by_contra h
    have he : j = Fin.last m := Fin.ext (by
      change j.val = m
      have := j.isLt
      omega)
    rw [he, hxb] at hj
    exact (not_lt_of_ge hz.2.le) hj
  let i : Fin m := ⟨j.val, hjm⟩
  have he : i.castSucc = j := Fin.ext rfl
  refine ⟨i, ?_, ?_⟩
  · simpa only [he] using hj
  · have hle : z ≤ x i.succ := by
      by_contra h
      have hmem : i.succ ∈ s := by simp [s, lt_of_not_ge h]
      have hmj := Finset.le_max' s i.succ hmem
      change i.succ ≤ j at hmj
      have := Fin.le_iff_val_le_val.mp hmj
      dsimp [i] at this
      omega
    exact lt_of_le_of_ne hle (hn _)

private theorem markedGraphParameterization {a b c : ℝ} {m : ℕ} (r : ℝ → ℝ)
    (hab : a < b) (hb : r b = c) (x : Fin (m + 1) → ℝ) (hx : StrictMono x)
    (hxa : x 0 = a) (hxb : x (Fin.last m) = b) :
    let B : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ p.2 = c}
    let A : Fin m → Set (ℝ × ℝ) := fun i ↦
      {p | p.1 ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.2 = r p.1}
    let γ : ℝ → ℝ × ℝ := fun t ↦
      if t ≤ 1 / 2 then (a + 2 * (b - a) * t, c)
      else (b - 2 * (b - a) * (t - 1 / 2), r (b - 2 * (b - a) * (t - 1 / 2)))
    let τ : Fin (m + 1) → ℝ := fun j ↦ 1 / 2 + (b - x j) / (2 * (b - a))
    τ 0 = 1 ∧ τ (Fin.last m) = 1 / 2 ∧ StrictAnti τ ∧
      γ '' Ioo 0 (1 / 2) = B ∧
      (∀ i, γ '' Ioo (τ i.succ) (τ i.castSucc) = A i) ∧
      ∀ j, γ (τ j) = (x j, r (x j)) := by
  intro B A γ τ
  have hbounds (j : Fin (m + 1)) : x j ≤ b := by
    simpa only [hxb] using hx.monotone (Fin.le_last j)
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hd : 0 < 2 * (b - a) := by linarith
  have htaumul (j) : 2 * (b - a) * (τ j - 1 / 2) = b - x j := by
    dsimp [τ]
    field_simp [hba]
    ring
  have htau0 : τ 0 = 1 := by
    dsimp [τ]
    rw [hxa]
    field_simp [hba]
    ring
  have htaum : τ (Fin.last m) = 1 / 2 := by simp [τ, hxb]
  have htauanti : StrictAnti τ := by
    intro i j hij
    exact add_lt_add_right ((div_lt_div_iff_of_pos_right hd).mpr
      (sub_lt_sub_left (hx hij) b)) _
  have htaulower (j) : 1 / 2 ≤ τ j := by
    dsimp [τ]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hbounds j)) hd.le)
  have hsolve (z : ℝ) :
      b - 2 * (b - a) * (1 / 2 + (b - z) / (2 * (b - a)) - 1 / 2) = z := by
    field_simp [hba]
    ring
  have hbottomImage : γ '' Ioo 0 (1 / 2) = B := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      dsimp [γ]
      rw [ite_eq_left ht.2.le]
      exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
    · intro hp
      let t := (p.1 - a) / (2 * (b - a))
      have ht : t ∈ Ioo 0 (1 / 2) := by
        refine ⟨div_pos (sub_pos.mpr hp.1.1) hd, ?_⟩
        exact (div_lt_iff₀ hd).mpr (by linarith [hp.1.2])
      refine ⟨t, ht, ?_⟩
      dsimp [γ]
      rw [ite_eq_left ht.2.le]
      apply Prod.ext
      · dsimp [t]
        field_simp [hba]
        ring
      · exact hp.2.symm
  have harcImage (i : Fin m) : γ '' Ioo (τ i.succ) (τ i.castSucc) = A i := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 1 / 2 < t := (htaulower _).trans_lt ht.1
      dsimp [γ]
      rw [ite_eq_right (not_le_of_gt ht')]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · have h := mul_lt_mul_of_pos_left ht.2 hd
        nlinarith [htaumul i.castSucc]
      · have h := mul_lt_mul_of_pos_left ht.1 hd
        nlinarith [htaumul i.succ]
    · intro hp
      let t := 1 / 2 + (b - p.1) / (2 * (b - a))
      have ht : t ∈ Ioo (τ i.succ) (τ i.castSucc) := by
        constructor
        · exact add_lt_add_right ((div_lt_div_iff_of_pos_right hd).mpr
            (sub_lt_sub_left hp.1.2 b)) _
        · exact add_lt_add_right ((div_lt_div_iff_of_pos_right hd).mpr
            (sub_lt_sub_left hp.1.1 b)) _
      have ht' : 1 / 2 < t := (htaulower _).trans_lt ht.1
      refine ⟨t, ht, ?_⟩
      dsimp [γ]
      rw [ite_eq_right (not_le_of_gt ht')]
      rw [show b - 2 * (b - a) * (t - 1 / 2) = p.1 from hsolve p.1]
      exact Prod.ext rfl hp.2.symm
  have hmarks (j) : γ (τ j) = (x j, r (x j)) := by
    by_cases hj : x j = b
    · have ht : τ j = 1 / 2 := by simp [τ, hj]
      rw [ht]
      dsimp [γ]
      rw [ite_eq_left le_rfl, hj, hb]
      congr 1
      ring
    · have ht : 1 / 2 < τ j := by
        dsimp [τ]
        exact lt_add_of_pos_right _ (div_pos
          (sub_pos.mpr (lt_of_le_of_ne (hbounds j) hj)) hd)
      dsimp [γ]
      rw [ite_eq_right (not_le_of_gt ht)]
      change (b - 2 * (b - a) * (τ j - 1 / 2), r (b - 2 * (b - a) * (τ j - 1 / 2))) = _
      rw [show b - 2 * (b - a) * (τ j - 1 / 2) = x j from hsolve (x j)]
  exact ⟨htau0, htaum, htauanti, hbottomImage, harcImage, hmarks⟩

private theorem markedGraphPiecesClopen {m : ℕ} {D B : Set (ℝ × ℝ)}
    {A : Fin m → Set (ℝ × ℝ)}
    (hpart : D = B ∪ ⋃ i, A i) (hdisB : Disjoint B (⋃ i, A i))
    (hdisA : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hBclosed : IsClosed {p : D | p.val ∈ B})
    (hAclosed : ∀ i, IsClosed {p : D | p.val ∈ A i}) :
    IsClopen {p : D | p.val ∈ B} ∧ (∀ i, IsClopen {p : D | p.val ∈ A i}) := by
  classical
  have hBopen : IsClopen {p : D | p.val ∈ B} := by
    refine ⟨hBclosed, ?_⟩
    have heq : {p : D | p.val ∈ B}ᶜ = ⋃ i, {p : D | p.val ∈ A i} := by
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hn
        have hp := hpart.subset p.property
        exact mem_iUnion.mp (hp.resolve_left hn)
      · rintro ⟨i, hi⟩ hb'
        exact disjoint_left.mp hdisB hb' (mem_iUnion.mpr ⟨i, hi⟩)
    exact isClosed_compl_iff.mp (heq ▸ isClosed_iUnion_of_finite hAclosed)
  have hAopen (i : Fin m) : IsClopen {p : D | p.val ∈ A i} := by
    refine ⟨hAclosed i, ?_⟩
    have heq : {p : D | p.val ∈ A i}ᶜ =
        {p : D | p.val ∈ B} ∪ ⋃ j : {j : Fin m // j ≠ i}, {p : D | p.val ∈ A j.val} := by
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, mem_union, mem_iUnion]
      constructor
      · intro hn
        have hp := hpart.subset p.property
        rcases hp with hp | hp
        · exact Or.inl hp
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
          exact Or.inr ⟨⟨j, by rintro rfl; exact hn hj⟩, hj⟩
      · rintro (hp | ⟨j, hj⟩) hi
        · exact disjoint_left.mp hdisB hp (mem_iUnion.mpr ⟨i, hi⟩)
        · exact disjoint_left.mp (hdisA j.property) hj hi
    exact isClosed_compl_iff.mp (heq ▸
      hBclosed.union (isClosed_iUnion_of_finite fun j ↦ hAclosed j.val))
  exact ⟨hBopen, hAopen⟩

/-- Classify the actual connected components after deleting finitely many marked roof points.

Source: §2.1, Lemma `lem:geom` (3), lines 186–191; §2.3, lines 217–222.
DAG node: `G01T_MarkedGraphComponents`.

The roof is a total real function with continuity assumed only on `[a,b]`. The strictly increasing
list `x : Fin (m+1) → ℝ` has both tips as endpoints. Arc `i : Fin m` runs between `i.castSucc`
and `i.succ`; these endpoints are distinct by strict monotonicity, as are the bottom tips by `hab`.
`IsConnected` includes nonemptiness. Relative clopenness is taken in the subtype `D`.
The component range uses only basepoints in `D`, excluding the empty component assigned to an
outside basepoint. The explicit loop and decreasing marked times describe the cyclic order.

Proof (agent-written expansion of the omitted source argument):
1. Set up injective graph maps and the ordered intervals. Write g(z)=(z,r(z)), h(z)=(z,c),
I_i=(x_i,x_{i+1}), and J_i=[x_i,x_{i+1}]. Strict ordering gives a≤x_i<x_{i+1}≤b, so I_i⊆(a,b) and
J_i⊆[a,b]. Both maps are injective by their first coordinate. The restrictions of g to J_i and of
h to [a,b] are continuous: each coordinate is the identity, the given continuous roof restricted
to a smaller set, or a constant. Thus A_i=g(I_i) and B=h((a,b)). All endpoint vertices are g(x_j);
the tips are g(a)=h(a) and g(b)=h(b). For an interior mark 0<j<m, r(x_j)>c, so g(x_j) is not
h(x_j).

2. Prove the exhaustive pairwise-disjoint partition. A bottom point belongs to D exactly when its
abscissa is in (a,b): the two tips are removed, and no internal marked graph vertex has height c.
A graph point in D has abscissa z∈(a,b) unequal to every x_j. The finite nonempty set of indices j
with x_j<z has a greatest element i (it contains 0). Since z<x_m=b, i<m. If x_{i+1}<z, maximality
fails, and equality is excluded by z being unmarked; hence x_i<z<x_{i+1}. Conversely every z in
such an interval is unmarked: for j≤i one has x_j≤x_i<z, and for j≥i+1 one has z<x_{i+1}≤x_j. Thus
D=B∪⋃_{i<m} A_i. For i<j, x_{i+1}≤x_j, so no abscissa lies in both I_i and I_j. Also r(z)>c
throughout every I_i, separating each A_i from B. This proves all containments and disjointness,
including bottom points directly below internal marks.

3. Establish nonempty connectedness of every piece. For u<v among the relevant endpoint pairs,
isConnected_Ioo gives connectedness and preconnectedness of (u,v). Apply M_C05_PreconnectedImage
to g on each I_i and to h on (a,b), using the restricted continuity from step 1. This proves
preconnectedness of each image. Their nonemptiness can be witnessed explicitly by
g((x_i+x_{i+1})/2) and h((a+b)/2), since the midpoint lies strictly between distinct endpoints.
Together these facts give IsConnected A_i and IsConnected B.

4. Compute the ambient closures exactly. Fix one pair u<v and use f=g for a roof arc or f=h for
the bottom. M_G01T_OpenIntervalClosure gives closure(Ioo u v)=Icc u v, since u≠v.
M_G01T_CompactRealInterval makes that closure compact. Step 1 supplies ContinuousOn f (Icc u v);
ℝ×ℝ is Hausdorff. M_G01T_CompactClosureImage therefore gives closure(f(Ioo u v))=f(Icc u v). For
f=g this is precisely graph(r|[x_i,x_{i+1}]); for f=h it is [a,b]×{c}. This uses no continuity of
r outside [a,b].

5. Identify the two missing endpoints of each closure. With f,u,v as in step 4, injectivity of the
first coordinate implies f(z)∈f(Ioo u v) exactly when u<z<v. The points of Icc u v outside Ioo u v
are exactly u and v, hence closure(f(Ioo u v)) minus f(Ioo u v) is {f(u),f(v)}. They are distinct
because u<v. For a roof piece they are consecutive marked graph vertices; for the bottom they are
(a,c),(b,c), equal to the two marked tips. Thus every point of closure E outside E belongs to V,
for every listed piece E. Since E⊆D by step 2, it follows that closure E∩D=E.

6. Prove relative closedness and openness by a finite partition. Let E be one of the finitely many
pieces, and let E_D={q:D | q.val∈E}. By step 5 it equals {q:D | q.val∈closure E}. As the inverse
image of an ambient closed set under the subtype inclusion, this set is closed in the induced
topology on D. The complement of E_D in D is the union of the other pieces, by step 2. This is a
finite union of relatively closed sets, hence closed: its complement is a finite intersection of
open complements. Therefore E_D is open as well as closed. This elementary topology argument
proves relative clopenness; it does not assert any planar arc is ambient open or assume a uniform
positive separation between arcs.

7. Identify the actual component at every basepoint. Fix any piece E and any p∈E. Step 2 gives E⊆D
and hp:p∈D. Step 3 and M_G01T_PreconnectedSubsetComponentIn give E⊆connectedComponentIn D p.
Conversely, step 6 makes E_D clopen in D and ⟨p,hp⟩ lies in E_D. Apply
M_G01T_ClopenComponentSubset in the topological space D to obtain connectedComponent ⟨p,hp⟩⊆E_D.
M_G01T_ComponentInSubtype expresses connectedComponentIn D p as the image of this component under
D→ℝ×ℝ. Its image is contained in E because every point of E_D has underlying point in E. Combining
inclusions gives connectedComponentIn D p=E for every p∈E, for B and for each A_i.

8. Show the exact finite range and count m+1. Let C={connectedComponentIn D p | p∈D}. Every p∈D
belongs to one piece by step 2, so step 7 gives C⊆{B}∪{A_i | i<m}. Conversely, the midpoint
basepoints from step 3 lie in D and their components are those pieces by step 7, giving equality.
The map from Option(Fin m) to C sending none to B and some i to A_i is surjective. It is injective
because the pieces are nonempty and pairwise disjoint: if two images were equal, a midpoint point
in one would belong to both, contradicting disjointness. Thus C is finite and has exactly 1+m=m+1
elements. Equivalently, in the installed parent interface, C=insert B (range A), C.Finite and
C.ncard=m+1. No basepoints outside D are included.

9. Give explicit parameter intervals for the prescribed cyclic order. Put d=b−a>0 and define
γ(t)=(a+2dt,c) for t≤1/2 and γ(t)=(b−2d(t−1/2),r(b−2d(t−1/2))) for t>1/2. For each mark set
τ_j=1/2+(b−x_j)/(2d). Then τ_0=1, τ_m=1/2, and τ is strictly decreasing because x is strictly
increasing and 2d>0. Direct substitution gives γ(τ_j)=g(x_j); for j=m the first branch is used and
agrees because r(b)=c. The image γ((0,1/2)) is B, with inverse parameter (z−a)/(2d). For every i,
γ((τ_{i+1},τ_i))=A_i: on that open parameter interval t>1/2 and the roof abscissa runs strictly
from x_{i+1} down to x_i; for any z∈I_i its inverse parameter is 1/2+(b−z)/(2d). Thus increasing
parameter visits B,A_{m−1},…,A_0 and returns to γ(1)=γ(0)=(a,c). This justifies the cyclic order
by explicit images rather than by naming the pieces alone. For m=1 the two open pieces share both
removed endpoints, without being the same piece.

For `m=1`, the two open pieces share both tips but remain disjoint. An internal marked graph point
removes no point from the bottom, and an unmarked roof extremum remains inside its arc. No roof
smoothness, monotonicity, or uniform positive gap near the tips is assumed. The sole proof
placeholder belongs to this named theorem; no defining data is postponed.
-/
theorem markedGraphComponents (a b c : ℝ) (r : ℝ → ℝ) (hab : a < b)
    (hr : ContinuousOn r (Icc a b)) (ha : r a = c) (hb : r b = c)
    (hpos : ∀ z ∈ Ioo a b, c < r z) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin (m + 1) → ℝ) (hx : StrictMono x) (hxa : x 0 = a)
    (hxb : x (Fin.last m) = b) :
    let Γ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ (p.2 = c ∨ p.2 = r p.1)}
    let V : Set (ℝ × ℝ) := range fun j ↦ (x j, r (x j))
    let D : Set (ℝ × ℝ) := Γ \ V
    let B : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ p.2 = c}
    let A : Fin m → Set (ℝ × ℝ) := fun i ↦
      {p | p.1 ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.2 = r p.1}
    let components : Set (Set (ℝ × ℝ)) :=
      range fun p : D ↦ connectedComponentIn D p.val
    let γ : ℝ → ℝ × ℝ := fun t ↦
      if t ≤ 1 / 2 then (a + 2 * (b - a) * t, c)
      else (b - 2 * (b - a) * (t - 1 / 2), r (b - 2 * (b - a) * (t - 1 / 2)))
    let τ : Fin (m + 1) → ℝ := fun j ↦ 1 / 2 + (b - x j) / (2 * (b - a))
    D = B ∪ ⋃ i, A i ∧
      IsConnected B ∧ (∀ i, IsConnected (A i)) ∧
      Disjoint B (⋃ i, A i) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      closure B = {p | p.1 ∈ Icc a b ∧ p.2 = c} ∧
      (∀ i, closure (A i) =
        {p | p.1 ∈ Icc (x i.castSucc) (x i.succ) ∧ p.2 = r p.1}) ∧
      closure B \ B = {(a, c), (b, c)} ∧
      (∀ i, closure (A i) \ A i =
        {(x i.castSucc, r (x i.castSucc)), (x i.succ, r (x i.succ))}) ∧
      IsClopen {p : D | p.val ∈ B} ∧ (∀ i, IsClopen {p : D | p.val ∈ A i}) ∧
      (∀ p ∈ B, connectedComponentIn D p = B) ∧
      (∀ i, ∀ p ∈ A i, connectedComponentIn D p = A i) ∧
      components = insert B (range A) ∧ components.Finite ∧ components.ncard = m + 1 ∧
      τ 0 = 1 ∧ τ (Fin.last m) = 1 / 2 ∧ StrictAnti τ ∧
      γ '' Ioo 0 (1 / 2) = B ∧
      (∀ i, γ '' Ioo (τ i.succ) (τ i.castSucc) = A i) ∧
      ∀ j, γ (τ j) = (x j, r (x j)) := by
  classical
  intro Γ V D B A components γ τ
  have hbounds (j : Fin (m + 1)) : a ≤ x j ∧ x j ≤ b := by
    constructor
    · simpa only [hxa] using hx.monotone (Fin.zero_le j)
    · simpa only [hxb] using hx.monotone (Fin.le_last j)
  have hstep (i : Fin m) : x i.castSucc < x i.succ := hx (Fin.castSucc_lt_succ)
  have hsub (i : Fin m) : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b :=
    fun _ hz ↦ ⟨(hbounds _).1.trans hz.1, hz.2.trans (hbounds _).2⟩
  have hinside (i : Fin m) {z : ℝ} (hz : z ∈ Ioo (x i.castSucc) (x i.succ)) :
      z ∈ Ioo a b := ⟨(hbounds _).1.trans_lt hz.1, hz.2.trans_le (hbounds _).2⟩
  have hno (i : Fin m) {z : ℝ} (hz : z ∈ Ioo (x i.castSucc) (x i.succ))
      (j : Fin (m + 1)) : z ≠ x j := by
    by_cases hj : j ≤ i.castSucc
    · exact (lt_of_le_of_lt (hx.monotone hj) hz.1).ne.symm
    · have hij : i.succ ≤ j := by
        simpa only [Fin.le_iff_val_le_val, Fin.val_succ] using
          (show i.val + 1 ≤ j.val by
            simp only [Fin.le_iff_val_le_val, Fin.val_castSucc] at hj
            omega)
      exact (lt_of_lt_of_le hz.2 (hx.monotone hij)).ne
  have hBD : B ⊆ D := by
    intro p hp
    refine ⟨⟨⟨hp.1.1.le, hp.1.2.le⟩, Or.inl hp.2⟩, ?_⟩
    rintro ⟨j, hj⟩
    have hxj := congrArg Prod.fst hj
    have hyj := congrArg Prod.snd hj
    have h := hpos p.1 hp.1
    dsimp at hxj hyj
    rw [hxj, hp.2] at hyj
    exact h.ne' hyj
  have hAD (i : Fin m) : A i ⊆ D := by
    intro p hp
    refine ⟨⟨hsub i ⟨hp.1.1.le, hp.1.2.le⟩, Or.inr hp.2⟩, ?_⟩
    rintro ⟨j, hj⟩
    exact hno i hp.1 j (congrArg Prod.fst hj).symm
  have hpart : D = B ∪ ⋃ i, A i := by
    apply Subset.antisymm
    · intro p hp
      have hbase : p.1 ∈ Ioo a b := by
        have hl : p.1 ≠ a := by
          intro he
          apply hp.2
          refine ⟨0, Prod.ext (hxa.trans he.symm) ?_⟩
          rcases hp.1.2 with hy | hy <;> simpa [hxa, ha, he] using hy.symm
        have hu : p.1 ≠ b := by
          intro he
          apply hp.2
          refine ⟨Fin.last m, Prod.ext (hxb.trans he.symm) ?_⟩
          rcases hp.1.2 with hy | hy <;> simpa [hxb, hb, he] using hy.symm
        exact ⟨lt_of_le_of_ne hp.1.1.1 hl.symm, lt_of_le_of_ne hp.1.1.2 hu⟩
      rcases hp.1.2 with hy | hy
      · exact Or.inl ⟨hbase, hy⟩
      · have hn (j : Fin (m + 1)) : p.1 ≠ x j := by
          intro he
          exact hp.2 ⟨j, Prod.ext he.symm (by simpa only [he] using hy.symm)⟩
        obtain ⟨i, hi⟩ := exists_mem_gap x hxa hxb hm hbase hn
        exact Or.inr (mem_iUnion.mpr ⟨i, hi, hy⟩)
    · exact union_subset hBD (iUnion_subset hAD)
  have hdisB : Disjoint B (⋃ i, A i) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    exact (hpos _ (hinside i hi.1)).ne (hp.2.symm.trans hi.2)
  have hdisA : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hi hj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hs : i.succ ≤ j.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        exact hij
      exact (not_lt_of_ge (hx.monotone hs)) (hj.1.1.trans hi.1.2)
    · have hs : j.succ ≤ i.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        exact hji
      exact (not_lt_of_ge (hx.monotone hs)) (hi.1.1.trans hj.1.2)
  obtain ⟨hBc, hBcl, hBend⟩ := continuousGraphArc a b (fun _ ↦ c) hab continuousOn_const
  have hArc (i : Fin m) := continuousGraphArc (x i.castSucc) (x i.succ) r
    (hstep i) (hr.mono (hsub i))
  have hAc (i : Fin m) : IsConnected (A i) := (hArc i).1
  have hAcl (i : Fin m) : closure (A i) =
      {p | p.1 ∈ Icc (x i.castSucc) (x i.succ) ∧ p.2 = r p.1} := (hArc i).2.1
  have hAend (i : Fin m) : closure (A i) \ A i =
      {(x i.castSucc, r (x i.castSucc)), (x i.succ, r (x i.succ))} := (hArc i).2.2
  have hclosed (E : Set (ℝ × ℝ)) (hend : closure E \ E ⊆ V) :
      IsClosed {p : D | p.val ∈ E} := by
    have heq : {p : D | p.val ∈ E} = {p : D | p.val ∈ closure E} := by
      ext p
      constructor
      · exact fun hp ↦ subset_closure hp
      · intro hp
        by_contra hn
        exact p.property.2 (hend ⟨hp, hn⟩)
    rw [heq]
    exact isClosed_closure.preimage continuous_subtypeVal
  have hBclosed : IsClosed {p : D | p.val ∈ B} := by
    apply hclosed
    rw [hBend]
    intro p hp
    rcases hp with hp | hp
    · subst p
      exact ⟨0, by simp [hxa, ha]⟩
    · have he : p = (b, c) := hp
      subst p
      exact ⟨Fin.last m, by simp [hxb, hb]⟩
  have hAclosed (i : Fin m) : IsClosed {p : D | p.val ∈ A i} := by
    apply hclosed
    rw [hAend]
    intro p hp
    rcases hp with hp | hp
    · subst p
      exact ⟨i.castSucc, rfl⟩
    · have he : p = (x i.succ, r (x i.succ)) := hp
      subst p
      exact ⟨i.succ, rfl⟩
  obtain ⟨hBopen, hAopen⟩ := markedGraphPiecesClopen hpart hdisB hdisA hBclosed hAclosed
  have hBcomp (p) (hp : p ∈ B) : connectedComponentIn D p = B :=
    componentIn_eq_of_isConnected_isClopen hBD hBc hBopen hp
  have hAcomp (i) (p) (hp : p ∈ A i) : connectedComponentIn D p = A i :=
    componentIn_eq_of_isConnected_isClopen (hAD i) (hAc i) (hAopen i) hp
  have hcomp : components = insert B (range A) := by
    apply Subset.antisymm
    · rintro E ⟨p, rfl⟩
      have hp := hpart.subset p.property
      rcases hp with hp | hp
      · exact Or.inl (hBcomp p.val hp)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact Or.inr ⟨i, (hAcomp i p.val hi).symm⟩
    · intro E hE
      rcases hE with hE | ⟨i, rfl⟩
      · subst E
        obtain ⟨p, hp⟩ := hBc.nonempty
        exact ⟨⟨p, hBD hp⟩, hBcomp p hp⟩
      · obtain ⟨p, hp⟩ := (hAc i).nonempty
        exact ⟨⟨p, hAD i hp⟩, hAcomp i p hp⟩
  have hAinj : Function.Injective A := by
    intro i j he
    by_contra hn
    obtain ⟨p, hp⟩ := (hAc i).nonempty
    exact disjoint_left.mp (hdisA hn) hp (he ▸ hp)
  have hBnot : B ∉ range A := by
    rintro ⟨i, hi⟩
    obtain ⟨p, hp⟩ := hBc.nonempty
    exact disjoint_left.mp hdisB hp (mem_iUnion.mpr ⟨i, hi.symm ▸ hp⟩)
  have hfinite : components.Finite := hcomp ▸ (finite_range A).insert B
  have hcard : components.ncard = m + 1 := by
    rw [hcomp, ncard_insert_of_notMem hBnot, ncard_range_of_injective hAinj]
    simp
  obtain ⟨htau0, htaum, htauanti, hbottomImage, harcImage, hmarks⟩ :=
    markedGraphParameterization r hab hb x hx hxa hxb
  exact ⟨hpart, hBc, hAc, hdisB, hdisA, hBcl, hAcl, hBend, hAend,
    hBopen, hAopen, hBcomp, hAcomp, hcomp, hfinite, hcard, htau0, htaum,
    htauanti, hbottomImage, harcImage, hmarks⟩

end Hilbert16
