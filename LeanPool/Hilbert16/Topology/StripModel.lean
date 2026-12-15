/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A strip below a continuous roof

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom` (3),
lines 186–191. DAG node: `G01T_StripModel`.

This is the explicit topological model used in `G01T_GraphStripTopology`. The source asserts
that its host domain has this topology; the node supplies the omitted graph-strip argument.
Only continuity of the roof on the closed horizontal interval is assumed. The rectangular
homeomorphism is used on the open strip; its forward extension to the closed rectangle
collapses the two vertical sides to the tips and is used only for compactness and closure.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set

/-- The open strip below a continuous roof, its explicit homeomorphism, closure and frontier.

Source: §2.1, Lemma `lem:geom` (3), lines 186–191 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G01T_StripModel`; agent-written expansion of the omitted topological argument.

The roof is a total function only for convenient notation. Its values outside `[a,b]` do
not occur in any hypothesis about regularity or in the sets. No smoothness, monotonicity,
or uniform positive gap is required. The homeomorphism and its inverse have the displayed
formulas on the open subtypes. The inverse is never applied at the two tips.
The boundary predicate is exactly the union of the roof graph over `[a,b]` and the bottom
segment `[a,b] × {c}`, written in the form used by `Hilbert16.graphStripTopology`.

Proof:

1. Nonnegative roof gap on the closed interval and a point in the strip. Put h(x)=r(x)−c. If
a≤x≤b, either x is an endpoint, where h=0, or a<x<b, where h>0 by hypothesis. Thus h≥0 on [a,b].
The horizontal midpoint x*=(a+b)/2 belongs to (a,b); y*=(c+r(x*))/2 satisfies c<y*<r(x*). Hence
(x*,y*)∈U and U is nonempty. Define the total forward map Φ:ℝ²→ℝ² by Φ(x,t)=(x,c+t h(x)); only its
restrictions to Q and R will require continuity.

2. Use continuity on an open slab to prove ambient openness. Let S={(x,y):a<x<b}; it is open as
the inverse image of the open real interval (a,b) by the continuous first projection. By
ContinuousRestriction, r restricted to [a,b] is continuous. The map S→[a,b] sending a point to its
first coordinate is continuous: its coordinate is the first projection composed with subtype
inclusion, and its membership proof uses a<x<b. Thus p↦r(p.1) is continuous on the subtype S, as
are the second projection and the constant c. OpenLt makes the two sets {p:S | c<p.2} and {p:S |
p.2<r(p.1)} open. Their intersection is open in S, and its image under the subtype inclusion is
exactly U. OpenSubtypeMap makes that image open in ℝ². All uses of the roof are restricted to
[a,b]; no continuity of its total extension elsewhere is used.

3. Check the maps, inverse identities and the exact homeomorphism. For (x,t)∈Q, h(x)>0 and 0<t<1
imply 0<t h(x)<h(x); hence Φ(x,t)∈U. Conversely for (x,y)∈U, 0<y−c<h(x) gives 0<(y−c)/h(x)<1, so
Ψ(x,y)=(x,(y−c)/h(x)) belongs to Q. The first coordinate of each composite is x; the second
coordinates simplify by h(x)≠0 to (c+t h(x)−c)/h(x)=t and c+((y−c)/h(x))h(x)=y. The restricted
roof is continuous by ContinuousRestriction and composition with the first coordinate. Constants,
projections, subtraction, multiplication and pairing give ContinuousOn Φ Q; the same arithmetic
gives continuity on U of y−c and h(x). ContinuousOnDiv applies because h(x)>0 on U, giving
continuity there of the second coordinate of Ψ. ContinuousRestriction and the subtype topology
turn these into continuity of Φ:Q→U and Ψ:U→Q. Insert the two maps, the two inverse identities and
the two continuity proofs into the definition of Homeomorph. This constructs the homeomorphism
with the exact requested formulas; there is no choice of an unspecified equivalence and no
extension of Ψ to the tips.

4. Identify the image of the closed rectangle without dividing at a tip. Put R=[a,b]×[0,1]. If
(x,t)∈R, h(x)≥0 and 0≤t≤1 give c≤c+t h(x)≤c+h(x)=r(x), hence Φ(x,t)∈K. Conversely, let (x,y)∈K. If
h(x)>0, set t=(y−c)/h(x); its numerator lies between 0 and h(x), so t∈[0,1] and Φ(x,t)=(x,y). If
h(x)=0, the inequalities c≤y≤r(x)=c force y=c; choose t=0. These two cases exhaust h(x)≥0.
Therefore Φ(R)=K. Step 3 gives Φ(Q)=U by the same inverse construction. Also U⊆K follows by
weakening its strict inequalities.

5. Compactness using the continuous range on the rectangle subtype. The map R→[a,b] given by the
first coordinate is continuous. Composing with the continuous restriction of r and using
continuous arithmetic proves continuity of f:R→ℝ², f(p)=Φ(p). Equivalently ContinuousRestriction
gives ContinuousOn Φ R. CompactRectangle proves IsCompact R, and CompactSubtype supplies
CompactSpace R. CompactRange applied to f makes range f compact in ℝ². By step 4, range f=Φ(R)=K,
so K is compact. This uses no injectivity of Φ on R: its two vertical sides collapse to (a,c) and
(b,c).

6. Closedness and boundedness. The standard product real plane is Hausdorff and a metric space.
Apply CompactClosed to the compact set K to obtain closedness, and CompactBounded to obtain its
metric boundedness. Since U⊆K from step 4, U is bounded as well: any bound valid for all points in
K also holds for points in U.

7. Compute the closure, including both collapsed tips. From a<b and 0<1 obtain a≠b and 0≠1.
OpenIntervalClosure applied twice and G01Q_ClosureProd yield closure Q=[a,b]×[0,1]=R. Step 5
supplies ContinuousOn Φ R, so ContinuousImageClosure gives Φ(closure Q)⊆closure(Φ(Q)). By steps
3–4 this is K⊆closure U. Conversely step 6 gives that K is closed and step 4 gives U⊆K; by the
defining minimality of closure, closure U⊆K. Hence closure U=K. In particular the tips are limits
of interior points even when h tends to zero arbitrarily fast; no lower bound on h near the
endpoints was introduced.

8. Identify the frontier as exactly the roof and closed bottom. Step 2 and OpenFrontier give
frontier U=closure U\U=K\U by step 7. If (x,y)∈K\U and a<x<b, then c≤y≤r(x) but not both c<y and
y<r(x), hence y=c or y=r(x) by linear order. If x is not in (a,b), the condition a≤x≤b implies x=a
or x=b; the endpoint equalities force y=c=r(x). Thus every point of K\U lies in Γ. Conversely for
any x∈[a,b], h(x)≥0 from step 1 shows both (x,c) and (x,r(x)) belong to K; neither lies in U since
each fails one of its strict vertical inequalities. Therefore Γ⊆K\U, proving frontier U=Γ. This
also checks the tips counted in both graph and bottom introduce no extra boundary components.
-/
theorem stripModel (a b c : ℝ) (r : ℝ → ℝ) (hab : a < b)
    (hr : ContinuousOn r (Icc a b)) (ha : r a = c) (hb : r b = c)
    (hpos : ∀ z ∈ Ioo a b, c < r z) :
    let U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < r p.1}
    let Q : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (0 : ℝ) 1
    let K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ c ≤ p.2 ∧ p.2 ≤ r p.1}
    let Γ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ (p.2 = c ∨ p.2 = r p.1)}
    U.Nonempty ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      (∃ e : Q ≃ₜ U,
        (∀ p : Q, (e p : ℝ × ℝ) = (p.val.1, c + p.val.2 * (r p.val.1 - c))) ∧
        (∀ p : U, (e.symm p : ℝ × ℝ) = (p.val.1, (p.val.2 - c) / (r p.val.1 - c)))) ∧
      IsCompact K ∧ closure U = K ∧ frontier U = Γ := by
  intro U Q K Γ
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, c + p.2 * (r p.1 - c))
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, (p.2 - c) / (r p.1 - c))
  have hnonneg : ∀ x ∈ Icc a b, c ≤ r x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · simp [← h, ha]
    rcases eq_or_lt_of_le hx.2 with h' | h'
    · simp [h', hb]
    exact (hpos x ⟨h, h'⟩).le
  have hgap : ∀ x ∈ Ioo a b, 0 < r x - c := fun x hx ↦ sub_pos.mpr (hpos x hx)
  have hΦQ : MapsTo Φ Q U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hg := hgap x hx
    change x ∈ Ioo a b ∧ c < c + t * (r x - c) ∧ c + t * (r x - c) < r x
    exact ⟨hx, by nlinarith [mul_pos ht.1 hg], by nlinarith [mul_lt_mul_of_pos_right ht.2 hg]⟩
  have hΨU : MapsTo Ψ U Q := by
    rintro ⟨x, y⟩ ⟨hx, hy, hyr⟩
    change x ∈ Ioo a b ∧ 0 < (y - c) / (r x - c) ∧ (y - c) / (r x - c) < 1
    exact ⟨hx, div_pos (sub_pos.mpr hy) (hgap x hx),
      (div_lt_one (hgap x hx)).mpr (by linarith)⟩
  have hleft : ∀ p ∈ Q, Ψ (Φ p) = p := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    dsimp [Φ, Ψ]
    congr 1
    field_simp [ne_of_gt (hgap x hx)]
    ring
  have hright : ∀ p ∈ U, Φ (Ψ p) = p := by
    rintro ⟨x, y⟩ ⟨hx, hy, hyr⟩
    dsimp [Φ, Ψ]
    congr 1
    rw [div_mul_cancel₀ _ (ne_of_gt (hgap x hx))]
    ring
  have hroofR : ContinuousOn (fun p : ℝ × ℝ ↦ r p.1) R :=
    hr.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hΦR : ContinuousOn Φ R :=
    continuous_fst.continuousOn.prodMk
      (continuous_const.continuousOn.add
        (continuous_snd.continuousOn.mul (hroofR.sub continuous_const.continuousOn)))
  have hQR : Q ⊆ R := fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hroofU : ContinuousOn (fun p : ℝ × ℝ ↦ r p.1) U :=
    hr.comp continuous_fst.continuousOn (fun _ hp ↦ ⟨hp.1.1.le, hp.1.2.le⟩)
  have hΨcont : ContinuousOn Ψ U :=
    continuous_fst.continuousOn.prodMk
      ((continuous_snd.continuousOn.sub continuous_const.continuousOn).div
        (hroofU.sub continuous_const.continuousOn) (fun p hp ↦ ne_of_gt (hgap p.1 hp.1)))
  let e : Q ≃ₜ U :=
    { toFun := fun p ↦ ⟨Φ p, hΦQ p.property⟩
      invFun := fun p ↦ ⟨Ψ p, hΨU p.property⟩
      left_inv := fun p ↦ Subtype.ext (hleft p p.property)
      right_inv := fun p ↦ Subtype.ext (hright p p.property)
      continuous_toFun := (hΦR.mono hQR).domRestrict.subtype_mk _
      continuous_invFun := hΨcont.domRestrict.subtype_mk _ }
  have himageQ : Φ '' Q = U := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact hΦQ hp
    · intro p hp
      exact ⟨Ψ p, hΨU hp, hright p hp⟩
  have hΦRmap : MapsTo Φ R K := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hg := hnonneg x hx
    change x ∈ Icc a b ∧ c ≤ c + t * (r x - c) ∧ c + t * (r x - c) ≤ r x
    exact ⟨hx, by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hg)],
      by nlinarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hg)]⟩
  have himageR : Φ '' R = K := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact hΦRmap hp
    · rintro ⟨x, y⟩ ⟨hx, hy, hyr⟩
      rcases eq_or_lt_of_le (hnonneg x hx) with hg | hg
      · have hyc : y = c := by linarith
        refine ⟨(x, 0), ⟨hx, by constructor <;> norm_num⟩, ?_⟩
        simp [Φ, hyc]
      · refine ⟨(x, (y - c) / (r x - c)), ⟨hx, ?_⟩, ?_⟩
        · exact ⟨div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hg.le),
            (div_le_one (sub_pos.mpr hg)).mpr (by linarith)⟩
        · dsimp [Φ]
          rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hg))]
          congr 1
          ring
  have hcompactR : IsCompact R := by
    simpa only [Icc_prod_eq] using
      (isCompact_Icc : IsCompact (Icc (a, (0 : ℝ)) (b, (1 : ℝ))))
  have hcompactK : IsCompact K := by
    have : CompactSpace R := isCompact_iff_compactSpace.mp hcompactR
    rw [← himageR, image_eq_range]
    exact isCompact_range hΦR.domRestrict
  have hUK : U ⊆ K := fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩
  have hclosureQ : closure Q = R := by
    dsimp [Q, R]
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  have hclosureU : closure U = K := by
    apply Subset.antisymm (closure_minimal hUK hcompactK.isClosed)
    rw [← himageR, ← hclosureQ, ← himageQ]
    exact (hclosureQ ▸ hΦR : ContinuousOn Φ (closure Q)).image_closure
  have hopenU : IsOpen U := by
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b}
    have hopenS : IsOpen S := isOpen_Ioo.preimage continuous_fst
    have hroofS : Continuous (fun p : S ↦ r p.val.1) :=
      (hr.comp continuous_fst.continuousOn (fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩) :
        ContinuousOn (fun p : ℝ × ℝ ↦ r p.1) S).domRestrict
    have hopen : IsOpen {p : S | c < p.val.2 ∧ p.val.2 < r p.val.1} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) hroofS)
    have heq : (Subtype.val : S → ℝ × ℝ) ''
        {p : S | c < p.val.2 ∧ p.val.2 < r p.val.1} = U := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
      · intro hp
        exact ⟨⟨p, hp.1⟩, hp.2, rfl⟩
    rw [← heq]
    exact hopenS.isOpenMap_subtype_val _ hopen
  have hfrontier : frontier U = Γ := by
    rw [hopenU.frontier_eq, hclosureU]
    ext p
    change (p ∈ K ∧ p ∉ U) ↔ p.1 ∈ Icc a b ∧ (p.2 = c ∨ p.2 = r p.1)
    constructor
    · rintro ⟨⟨hx, hy, hyr⟩, hout⟩
      refine ⟨hx, ?_⟩
      by_cases hxa : p.1 = a
      · left
        rw [hxa, ha] at hyr
        exact le_antisymm hyr hy
      by_cases hxb : p.1 = b
      · left
        rw [hxb, hb] at hyr
        exact le_antisymm hyr hy
      have hxi : p.1 ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
      by_cases hyc : p.2 = c
      · exact Or.inl hyc
      right
      by_contra hyrne
      exact hout ⟨hxi, lt_of_le_of_ne hy (Ne.symm hyc), lt_of_le_of_ne hyr hyrne⟩
    · rintro ⟨hx, hy | hy⟩
      · refine ⟨⟨hx, hy.ge, ?_⟩, ?_⟩
        · rw [hy]
          exact hnonneg p.1 hx
        · intro hp
          exact (ne_of_gt hp.2.1) hy
      · refine ⟨⟨hx, ?_, hy.le⟩, ?_⟩
        · rw [hy]
          exact hnonneg p.1 hx
        · intro hp
          exact (ne_of_lt hp.2.2) hy
  refine ⟨?_, hopenU, hcompactK.isBounded.subset hUK, ⟨e, ?_, ?_⟩,
    hcompactK, hclosureU, hfrontier⟩
  · have hx : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hy := hpos _ hx
    exact ⟨((a + b) / 2, (c + r ((a + b) / 2)) / 2), hx, by linarith, by linarith⟩
  · intro p
    rfl
  · intro p
    rfl

end Hilbert16
