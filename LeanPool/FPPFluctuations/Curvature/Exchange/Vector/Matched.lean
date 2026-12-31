/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Matched
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Translation
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency

/-! Agreement of site vectors for assignments with matching arrays and the same interior weights. -/

public section

open Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem vector_midpoint_shift (a b : ℤ) (e : Edge 1) :
    edgeMidpoint (edgeShift (vtx a b) e) =
      ((edgeMidpoint e).1 + (a : ℝ), (edgeMidpoint e).2 + (b : ℝ)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change ((((x.1 + a + (y.1 + a) : ℤ) : ℝ) / 2),
        (((x.2 0 + b + (y.2 0 + b) : ℤ) : ℝ) / 2)) =
      ((((x.1 + y.1 : ℤ) : ℝ) / 2) + a, (((x.2 0 + y.2 0 : ℤ) : ℝ) / 2) + b)
    apply Prod.ext <;> push_cast <;> ring

private theorem vector_edgeShift_add (a b c d : ℤ) (e : Edge 1) :
    edgeShift (vtx a b) (edgeShift (vtx c d) e) = edgeShift (vtx (c + a) (d + b)) e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    apply Subtype.ext
    change s((x + vtx c d) + vtx a b, (y + vtx c d) + vtx a b) =
      s(x + vtx (c + a) (d + b), y + vtx (c + a) (d + b))
    simp only [add_assoc]
    rfl

private theorem vector_midpoint_bounds {L : ℕ} (hL : 1 ≤ L) {e : Edge 1} {i : ℤ}
    (hi : InLayer L i e) :
    ((i * L : ℤ) : ℝ) ≤ (edgeMidpoint e).1 ∧
      (edgeMidpoint e).1 ≤ ((((i + 1) * L : ℤ)) : ℝ) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    have hadj : (latticeGraph 1).Adj u v := he
    have hu := (FPPLattice.latticeGraph_adj_iff u v).mp hadj
    have habs : |u.1 - v.1| ≤ 1 := by
      have := abs_nonneg (vtxY u - vtxY v)
      omega
    obtain ⟨huv, hvu⟩ := abs_le.mp habs
    have hdiv : min u.1 v.1 / (L : ℤ) = i := hi.2
    have hLpos : (0 : ℤ) < L := by omega
    rw [Int.ediv_eq_iff_of_pos hLpos] at hdiv
    have hbounds (x : ℤ) (hx : x = u.1 ∨ x = v.1) :
        i * (L : ℤ) ≤ x ∧ x ≤ (i + 1) * (L : ℤ) := by
      rw [add_mul, one_mul]
      rcases hx with rfl | rfl <;> omega
    obtain ⟨hu₁, hu₂⟩ := hbounds u.1 (Or.inl rfl)
    obtain ⟨hv₁, hv₂⟩ := hbounds v.1 (Or.inr rfl)
    have hsum₁ : 2 * (i * (L : ℤ)) ≤ u.1 + v.1 := by omega
    have hsum₂ : u.1 + v.1 ≤ 2 * ((i + 1) * (L : ℤ)) := by omega
    change _ ≤ (((u.1 + v.1 : ℤ) : ℝ) / 2) ∧ (((u.1 + v.1 : ℤ) : ℝ) / 2) ≤ _
    exact ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show i * (L : ℤ) * 2 ≤ _ by omega)),
      (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show _ ≤ (i + 1) * (L : ℤ) * 2 by omega))⟩

private theorem vector_inRegion_time {L d m i c₁ c₂ : ℕ} {κ : OptionKind}
    (hL : 1 ≤ L) (hc₁ : c₁ ≤ i) (hc₂ : i + 1 ≤ c₂)
    (W : OptionWalk L d m i κ) {E : Set (Edge 1)} (hW : W.InRegion c₁ c₂ E) :
    W.InRegion c₁ c₂ (E ∩ {e | ((c₁ : ℝ) * L) ≤ (edgeMidpoint e).1 ∧
      (edgeMidpoint e).1 ≤ (c₂ : ℝ) * L}) := by
  have bounds {e : Edge 1} (hne : ¬ IsJoiningVertical L e)
      (hlo : (c₁ : ℤ) ≤ layerOf L e) (hhi : layerOf L e < (c₂ : ℤ)) :
      ((c₁ : ℝ) * L) ≤ (edgeMidpoint e).1 ∧ (edgeMidpoint e).1 ≤ (c₂ : ℝ) * L := by
    have hm := vector_midpoint_bounds hL ⟨hne, rfl⟩
    have hlow : (c₁ : ℝ) ≤ (layerOf L e : ℝ) := by exact_mod_cast hlo
    have hhigh : (layerOf L e : ℝ) + 1 ≤ (c₂ : ℝ) := by
      exact_mod_cast (show layerOf L e + 1 ≤ (c₂ : ℤ) by omega)
    push_cast at hm
    exact ⟨(mul_le_mul_of_nonneg_right hlow (by positivity)).trans hm.1,
      hm.2.trans (mul_le_mul_of_nonneg_right hhigh (by positivity))⟩
  refine ⟨fun e he h => ⟨hW.1 e he h, ?_⟩, fun e he => ⟨hW.2.1 e he, ?_⟩,
    fun e he h => ⟨hW.2.2 e he h, ?_⟩⟩
  · obtain ⟨hne, _, hlt⟩ := W.pre_layered.1 e he
    exact bounds hne h (by omega)
  · obtain ⟨hne, hlo, hhi⟩ := W.mid_layered.1 e he
    exact bounds hne (by omega) (by omega)
  · obtain ⟨hne, hlo, _⟩ := W.post_layered.1 e he
    exact bounds hne (by omega) h

private theorem vector_assignment_agree {S : Set RCoord} (a : Vertex 1) (f : Bool) (z : PairSample)
    {c : RCoord} (hc : c ∈ S) :
    assignment S a true f z (coordShift a c) = assignment S a false f z c := by
  classical
  cases f <;> simp [assignment, sampleOf, regionSwap, regionSwapPerm,
    regionSwapFun, hc]

private theorem vector_modLayer_agree (L : ℕ) (hL : 1 ≤ L) (t : ℝ) (d : ℕ) (i j s : ℤ)
    (z : ℤ) (ω ω' aux aux' : Config 1) (e : Edge 1)
    (hp : ω' (edgeShift (vtx ((j - i) * L) s) e) = ω e)
    (ha : aux' (edgeShift (vtx ((j - i) * L) s) e) = aux e)
    (hpup : ω' (edgeShift (vtx ((j - i) * L) s) (edgeShift (vtx 0 d) e)) =
      ω (edgeShift (vtx 0 d) e)) :
    modLayer L t d j (((z + s : ℤ) : ℝ) : EReal) ω' aux' (edgeShift (vtx ((j - i) * L) s) e) =
      modLayer L t d i ((z : ℝ) : EReal) ω aux e := by
  let a := vtx ((j - i) * L) s
  let g : Config 1 := fun e => ω' (edgeShift a e)
  let gaux : Config 1 := fun e => aux' (edgeShift a e)
  have heq := modLayer_edgeShift L hL t d i (j - i) s ((z : ℝ) : EReal) g gaux e
  have hinv (x : Edge 1) :
      edgeShift a (edgeShift (vtx (-((j - i) * L)) (-s)) x) = x := by
    rw [show a = vtx ((j - i) * L) s from rfl, vector_edgeShift_add, neg_add_cancel, neg_add_cancel]
    obtain ⟨u, hu⟩ := x
    induction u using Sym2.ind with
    | mk v w =>
      apply Subtype.ext
      change s(v + vtx 0 0, w + vtx 0 0) = s(v, w)
      simp only [show vtx 0 0 = 0 from rfl, add_zero]
  have hg : (fun x => g (edgeShift (vtx (-((j - i) * L)) (-s)) x)) = ω' :=
    funext fun x => congrArg ω' (hinv x)
  have hga : (fun x => gaux (edgeShift (vtx (-((j - i) * L)) (-s)) x)) = aux' :=
    funext fun x => congrArg aux' (hinv x)
  rw [hg, hga, show i + (j - i) = j by omega, ← EReal.coe_add, ← Int.cast_add] at heq
  rw [heq]
  classical
  simp only [modLayer]
  split
  · split
    · exact hpup
    · split
      · exact ha
      · exact hp
  · exact hp

private theorem vector_region_mono {L d m i c₁ c₂ : ℕ} {κ : OptionKind}
    {W : OptionWalk L d m i κ} {E E' : Set (Edge 1)} (hW : W.InRegion c₁ c₂ E)
    (hEE' : E ⊆ E') : W.InRegion c₁ c₂ E' :=
  ⟨fun e he h => hEE' (hW.1 e he h), fun e he => hEE' (hW.2.1 e he),
    fun e he h => hEE' (hW.2.2 e he h)⟩

private theorem vector_time_bound {L q : ℕ} {r : ℝ} (o : Site) (d : ℕ) {e : Edge 1}
    (hq : q ≤ o.1) (hqL : (q : ℝ) * L ≤ r)
    (h : ((o.1 - q : ℕ) : ℝ) * L ≤ (edgeMidpoint e).1 ∧
      (edgeMidpoint e).1 ≤ ((o.1 + q : ℕ) : ℝ) * L) :
    |(edgeMidpoint e).1 - ((siteVertex L d o).1 : ℝ)| ≤ r := by
  simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_sub hq] at h
  simp only [Nat.cast_add] at h
  exact abs_le.mpr ⟨by linarith only [sub_mul (o.1 : ℝ) q L, h.1, hqL],
    by linarith only [add_mul (o.1 : ℝ) q L, h.2, hqL]⟩

private theorem vector_time_translate (L d : ℕ) (o ō : Site) (e : Edge 1) :
    (edgeMidpoint (edgeShift (siteShift L d o ō) e)).1 - ((siteVertex L d ō).1 : ℝ) =
      (edgeMidpoint e).1 - ((siteVertex L d o).1 : ℝ) := by
  rw [siteShift, vector_midpoint_shift]
  simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
  ring

/-- Assignments with the same second index on the success event have identical site vectors
once the cuts are interior and the shifted layer weights fit inside the swap region. -/
theorem pairVector_eq_of_matched_assignments (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ)
    (pr : LayerProblem) (D h b : ℝ) (o ō : Site) (r : ℕ)
    (hL : 1 ≤ k ^ 19) (hd : 1 ≤ respShift μ k t) (hD : 1 ≤ D)
    (hbL : 0 < lagWindow μ t B₀ (k ^ 20) (k ^ 19))
    (hgrp : ∀ J, (pr.grp J).Nonempty)
    (hgrp' : ∀ J, ((refProblem μ t (h₀ / 100) k).grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y')
    (hsp' : ∀ y ∈ (refProblem μ t (h₀ / 100) k).grp .A,
      ∀ y' ∈ (refProblem μ t (h₀ / 100) k).grp .B, y < y')
    (hcell : ∀ y ∈ siteCell (respShift μ k t) o.2, |(y : ℝ)| ≤ ((k ^ 20 : ℕ) : ℝ) ^ 3)
    (hcell' : ∀ y ∈ siteCell (respShift μ k t) ō.2, |(y : ℝ)| ≤ ((k ^ 20 : ℕ) : ℝ) ^ 3)
    (hq₂ : 2 ≤ ⌊h * r / (k ^ 19 : ℕ)⌋₊)
    (hqo : ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ o.1) (hqo' : ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ ō.1)
    (hqm : o.1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ pr.m)
    (hqm' : ō.1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ (refProblem μ t (h₀ / 100) k).m)
    (hqL : (⌊h * r / (k ^ 19 : ℕ)⌋₊ : ℝ) * (k ^ 19 : ℕ) ≤ r)
    (hdW : (respShift μ k t : ℝ) ≤ scaleW μ r t / 2)
    (z : PairSample) (hJ : z ∈ successTest μ t k h₀ B₀ pr D h b o ō r)
    (f : Bool) :
    let S := swapRegion μ t k D o r
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    (∀ e : Bool, ∀ J : Cls, ∃! W : FullWalk (k ^ 19) (pairProblem pr
      (refProblem μ t (h₀ / 100) k) e).m, IsLexOptimal μ t (k ^ 19)
        (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (assignment S a e f z) W) →
    (∀ e : Bool, ∀ x, 1 ≤ secondaryField (assignment S a e f z) x) →
    pairVector μ t k h₀ B₀ pr o ō false (assignment S a false f z) =
      pairVector μ t k h₀ B₀ pr o ō true (assignment S a true f z) := by
  dsimp only
  intro huniq hsec
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let q : ℕ := ⌊h * r / (L : ℕ)⌋₊
  let W := scaleW μ r t
  let a := siteShift L d o ō
  let S := swapRegion μ t k D o r
  let ω := assignment S a false f z
  let ω' := assignment S a true f z
  let pr' := refProblem μ t (h₀ / 100) k
  let E₀ : Set (Edge 1) := {e | |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D / 2 * W}
  -- Between the window cuts, confinement can be restricted to the longitudinal swap interval.
  let E : Set (Edge 1) := E₀ ∩ {e | |(edgeMidpoint e).1 - ((siteVertex L d o).1 : ℝ)| ≤ r}
  let W₁ := windowHeights t L d o r h b W (-1)
  let W₂ := windowHeights t L d o r h b W 1
  change 1 ≤ L at hL
  change 2 ≤ q at hq₂
  change q ≤ o.1 at hqo
  change q ≤ ō.1 at hqo'
  change o.1 + q ≤ pr.m at hqm
  change ō.1 + q ≤ pr'.m at hqm'
  change (q : ℝ) * L ≤ r at hqL
  change (d : ℝ) ≤ W / 2 at hdW
  obtain ⟨hConf, hArr, hCont, _⟩ := hJ
  have hc : ShortConfined μ t L d pr (lagWindow μ t B₀ (k ^ 20) L) o (o.1 - q)
      (o.1 + q) W₁ W₂ E₀ ω := by
    simpa only [pairProblem, pairSite, Bool.false_eq_true, ite_false, Int.add_zero, image_id',
    image_id,
      Equiv.coe_refl] using! hConf false f
  have hc' : ShortConfined μ t L d pr' (lagWindow μ t B₀ (k ^ 20) L) ō (ō.1 - q)
      (ō.1 + q) ((· + (ō.2 - o.2) * d) '' W₁) ((· + (ō.2 - o.2) * d) '' W₂)
      (edgeShift a '' E₀) ω' := hConf true f
  have hcE : ShortConfined μ t L d pr (lagWindow μ t B₀ (k ^ 20) L) o (o.1 - q)
      (o.1 + q) W₁ W₂ E ω := by
    intro J κ hκ w hw
    obtain ⟨h₁, h₂, he⟩ := hc J κ hκ w hw
    refine ⟨h₁, h₂, vector_region_mono (vector_inRegion_time hL (by omega) (by omega) w he) ?_⟩
    exact fun e he => ⟨he.1, vector_time_bound o d hqo hqL he.2⟩
  have hcE' : ShortConfined μ t L d pr' (lagWindow μ t B₀ (k ^ 20) L) ō (ō.1 - q)
      (ō.1 + q) ((· + (ō.2 - o.2) * d) '' W₁) ((· + (ō.2 - o.2) * d) '' W₂)
      (edgeShift a '' E) ω' := by
    intro J κ hκ w hw
    obtain ⟨h₁, h₂, he⟩ := hc' J κ hκ w hw
    refine ⟨h₁, h₂, vector_region_mono (vector_inRegion_time hL (by omega) (by omega) w he) ?_⟩
    rintro e ⟨⟨x, hx, rfl⟩, htime⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hm := vector_time_bound ō d hqo' hqL htime
    rwa [vector_time_translate L d o ō x] at hm
  have hW : 0 ≤ W := sq_nonneg _
  have hS (kind : WeightKind) {e : Edge 1} (he : e ∈ E) : (kind, e) ∈ S := by
    change |(edgeMidpoint e).1 - ((siteVertex L d o).1 : ℝ)| ≤ 1 * (r : ℝ) ∧
       |relHeight t (siteVertex L d o) (edgeMidpoint e)| ≤ D * W
    rw [one_mul]
    have hb : |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D / 2 * W := he.1
    exact ⟨he.2, hb.le.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hW, hW])⟩
  -- The modified layer may read a primary weight one vertical displacement above an edge.
  have hSUp {e : Edge 1} (he : e ∈ E) :
      (WeightKind.primary, edgeShift (vtx 0 d) e) ∈ S := by
    change |(edgeMidpoint (edgeShift (vtx 0 d) e)).1 - ((siteVertex L d o).1 : ℝ)| ≤ 1 * r ∧
      |relHeight t (siteVertex L d o) (edgeMidpoint (edgeShift (vtx 0 d) e))| ≤ D * W
    rw [vector_midpoint_shift]
    simp only [Int.cast_zero, add_zero, one_mul, Int.cast_natCast]
    refine ⟨he.2, ?_⟩
    have heq : relHeight t (siteVertex L d o) ((edgeMidpoint e).1, (edgeMidpoint e).2 + d) =
        relHeight t (siteVertex L d o) (edgeMidpoint e) + d := by
      unfold relHeight
      ring
    rw [heq]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (show 0 ≤ (d : ℝ) by positivity)]
    have hb := he.1
    change |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D / 2 * W at hb
    nlinarith only [hdW, hb, mul_nonneg (sub_nonneg.mpr hD) hW]
  have hmatch (kind : WeightKind) {e : Edge 1} (he : (kind, e) ∈ S) :
      ω' (kind, edgeShift a e) = ω (kind, e) := vector_assignment_agree a f z he
  have hmod (e : Edge 1) (he : e ∈ E) (_ : InLayer L o.1 e) (y : ℤ)
      (_ : y ∈ siteCell d o.2) :
      modLayer L t d ō.1 (((y + (ō.2 - o.2) * d : ℤ) : ℝ) : EReal) (primaryField ω')
        (auxField ω') (edgeShift a e) =
      modLayer L t d o.1 ((y : ℝ) : EReal) (primaryField ω) (auxField ω) e :=
    vector_modLayer_agree L hL t d o.1 ō.1 ((ō.2 - o.2) * d) y
      (primaryField ω) (primaryField ω') (auxField ω) (auxField ω') e
      (hmatch .primary (hS .primary he)) (hmatch .auxiliary (hS .auxiliary he))
      (hmatch .primary (hSUp he))
  have hArr' : ∀ J : Cls,
      ArraysMatchOn W₁ (arrival μ t L pr J (primaryField ω) (o.1 - q))
        (fun y => arrival μ t L pr' J (primaryField ω') (ō.1 - q) (y + (ō.2 - o.2) * d)) ∧
      ArraysMatchOn W₁ (secArrival μ t L pr J ω (o.1 - q))
        (fun y => secArrival μ t L pr' J ω' (ō.1 - q) (y + (ō.2 - o.2) * d)) := by
    intro J
    simpa only [pairProblem, pairSite, Bool.false_eq_true, ite_false, ite_true, Int.add_zero] using!
    hArr f J
  have hCont' :
      ArraysMatchOn W₂ (continuation μ t L pr (primaryField ω) (o.1 + q))
        (fun y => continuation μ t L pr' (primaryField ω') (ō.1 + q) (y + (ō.2 - o.2) * d)) ∧
      ArraysMatchOn W₂ (secContinuation μ t L pr ω (o.1 + q))
        (fun y => secContinuation μ t L pr' ω' (ō.1 + q) (y + (ō.2 - o.2) * d)) := by
    simpa only [pairProblem, pairSite, Bool.false_eq_true, ite_false, ite_true, Int.add_zero] using!
    hCont f
  choose A hA using fun J => (hArr' J).1
  choose B hB using fun J => (hArr' J).2
  obtain ⟨C, hC₀⟩ := hCont'.1
  obtain ⟨D', hD'⟩ := hCont'.2
  obtain ⟨_, hx, hxa, hy⟩ :=
    siteVector_eq_of_matched μ t L d (k ^ 20) _ hbL hd pr pr' hgrp hgrp' hsp hsp' ω ω' o ō
      (by omega) (by omega) hcell hcell' (o.1 - q) (o.1 + q) (ō.1 - q) (ō.1 + q)
      (by omega) (by omega) hqm (by omega) (by omega) hqm' W₁ W₂ E hcE hcE'
      (fun e he => hmatch .primary (hS .primary he))
      (fun e he => hmatch .secondary (hS .secondary he)) hmod A C hA hC₀ B D' hB hD'
      (huniq false) (huniq true) (hsec false) (hsec true)
  simp only [pairVector, pairProblem, pairSite, Bool.false_eq_true, ite_true, ite_false, siteLambda]
  change (siteX μ t L d (k ^ 20) pr _ ω o, siteXabs μ t L d (k ^ 20) pr _ ω o,
    siteY μ t L d pr ω o, siteXabs μ t L d (k ^ 20) pr _ ω o + siteY μ t L d pr ω o) =
    (siteX μ t L d (k ^ 20) pr' _ ω' ō, siteXabs μ t L d (k ^ 20) pr' _ ω' ō,
    siteY μ t L d pr' ω' ō, siteXabs μ t L d (k ^ 20) pr' _ ω' ō + siteY μ t L d pr' ω' ō)
  rw [hx, hxa, hy]

end FPPCurvature
