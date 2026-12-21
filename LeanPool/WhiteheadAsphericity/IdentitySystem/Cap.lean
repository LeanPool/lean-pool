/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.MarkedOps
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Alignment

/-!
# Capping two opposite occurrences of one generator

Adapted from the uncolored surgery in OAI.KervaireRibbon.OuterRibbon.cap,
nodup_remove_pair and circle_cap (OpenAI, Apache 2.0). Both deleted darts
become isolated. All disks keep their row, orientation and parametrization.
-/

@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open Equiv Equiv.Perm OAI.KervaireRibbon

variable {G : Type*} [Group G] {m : ℕ} {D : Type} {rows : Fin m → Row G m}

private lemma remove_pair (pre post : List D) (x y : D) (hn : (pre ++ x :: y :: post).Nodup) :
    x ≠ y ∧ (pre++post).Nodup ∧ ∀ z ∈ pre++post, z ≠ x ∧ z ≠ y := by
  obtain ⟨hp, hq, hdis⟩ := List.nodup_append.mp hn
  obtain ⟨hx, hy, hpost⟩ := by simpa only [List.nodup_cons] using hq
  have hxy : x ≠ y := fun h => hx (by simp [h])
  refine ⟨hxy, List.nodup_append.mpr ⟨hp, hpost, fun a ha b hb => hdis a ha b (by simp [hb])⟩, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hh | hh
  · exact ⟨hdis z hh x (by simp), hdis z hh y (by simp)⟩
  · exact ⟨fun h => hx (by simp [← h, hh]), fun h => hy (h ▸ hh)⟩

private lemma cap_circle [DecidableEq D] (σ : Perm D) (o : D) (pre post : List D) (x y : D)
    (hc : Circle σ o (pre ++ x :: y :: post)) (hxy : x ≠ y)
    (hno : ∀ z ∈ o::(pre++post), z ≠ x ∧ z ≠ y) :
    Circle (erase (erase σ x) y) o (pre++post) := by
  let L := o::pre
  have hne : L ≠ [] := List.cons_ne_nil _ _
  let d := L.getLast hne
  let pr := L.dropLast
  have he : pr++[d] = o::pre := List.dropLast_concat_getLast hne
  have hcat (q : List D) : pr++d::q = o::(pre++q) := by
    calc
      _ = (pr++[d])++q := by simp only [List.append_assoc, List.cons_append, List.nil_append]
      _ = _ := by rw [he]; rfl
  have hchain : (pr++d::x::y::(post++[o])).IsChain (fun a b => σ a = b) := by
    change (o::((pre ++ x :: y :: post)++[o])).IsChain _ at hc
    simpa only [hcat, List.append_assoc, List.cons_append, List.nil_append] using hc
  have hh := chain_cap σ pr (post++[o]) hchain hxy (by
    intro z hz
    apply hno z
    have hh : z ∈ (pr++[d])++post++[o] := by simpa using hz
    rw [he] at hh
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hh ⊢
    tauto)
  change (o::((pre++post)++[o])).IsChain _
  simpa only [hcat, List.append_assoc, List.cons_append, List.nil_append] using hh

/-- The only global input to a cap is rigidity of a closed component. -/
theorem capGeometry (h : OneCorner rows) : CapGeometry rows := by
  intro D V _ _ _ M pre post x y hl hsx hc hcx hpair
  have hn := M.nodup
  have hcircle := M.circle
  rw [hl] at hn hcircle
  obtain ⟨hxy, hn', hno⟩ := remove_pair (M.marker::pre) post x y (by simpa using hn)
  change ∀ z ∈ M.marker::(pre++post), z ≠ x ∧ z ≠ y at hno
  have ho := hno M.marker (by simp)
  have xmem : x ∈ M.outer := by simp [hl]
  have ymem : y ∈ M.outer := by simp [hl]
  have cycle := circle_cycles M.ribbon.σ M.marker M.outer M.circle
  have hox := (cycle x).mpr (List.mem_cons_of_mem _ xmem)
  have hsy : M.ribbon.σ y ≠ x := by
    intro hh
    exact (sameCycle_two M.ribbon.σ hsx hh hox.symm).elim ho.1 ho.2
  have hnonfixed (d : D) (hd : d ∈ M.outer) : M.ribbon.θ d ≠ d := by
    intro hh
    have ht := M.ribbon.opposite d
    rw [hh] at ht
    rcases M.unit d hd with h | h <;> omega
  have hx := hnonfixed x xmem
  have hy := hnonfixed y ymem
  have hdisj (a) : ¬ M.ribbon.σ.SameCycle (M.atlas.disk a) x := by
    intro hh
    exact M.disjoint a ((cycle _).mp (hox.trans hh.symm))
  obtain ⟨v, hv, hvxy⟩ := M.capAlignment h hxy hsx hsy hx hy hc hpair hcx hdisj
    (fun d hd => ((cycle d).mpr hd).symm.trans hox)
  let σ' := erase (erase M.ribbon.σ x) y
  let θ' := suppress M.ribbon.θ x y
  let t' := capSign M.ribbon.sign x y
  let r : Ribbon G m D := {
    σ := σ', θ := θ', color := M.ribbon.color, sign := t', coeff := corner σ' θ' v
    involutive := suppress_involutive_all M.ribbon.θ M.ribbon.involutive hxy hx hy
    sameColor := suppress_color M.ribbon.θ M.ribbon.involutive M.ribbon.color
      M.ribbon.sameColor hxy hx hy hc
    opposite := suppress_sign M.ribbon.θ M.ribbon.involutive M.ribbon.sign
      M.ribbon.opposite hxy hx hy hpair }
  have hcv : corner M.ribbon.σ M.ribbon.θ v x = 1 := (hv x).symm.trans hcx
  have hcorner (d : D) (hdx : d ≠ x) (hdy : d ≠ y) :
      r.coeff d = if M.ribbon.σ d = x then M.ribbon.coeff d * M.ribbon.coeff y
        else M.ribbon.coeff d := by
    simp only [hv]
    exact corner_cap M.ribbon.σ M.ribbon.θ M.ribbon.involutive v hxy hsx hx hy hcv hvxy hdx hdy
  have hne (a) : M.atlas.disk a ≠ x ∧ M.atlas.disk a ≠ y :=
    ⟨fun he => M.disjoint a (by rw [he]; simp [xmem]),
     fun he => M.disjoint a (by rw [he]; simp [ymem])⟩
  have hnex (a) : M.ribbon.σ (M.atlas.disk a) ≠ x := by
    intro he
    apply hdisj a
    rw [← he]
    exact SameCycle.rfl.apply_right
  have hnext (a) : r.σ (M.atlas.disk a) = M.ribbon.σ (M.atlas.disk a) :=
    (cap_vertex_other M.ribbon.σ hxy hsx (hne a).1 (hne a).2).trans (ite_eq_right (hnex a))
  let b : DiskAtlas rows V r := {
    row := M.atlas.row, orient := M.atlas.orient, polarity := M.atlas.polarity
    disk := M.atlas.disk
    next := fun w i => (hnext ⟨w, i⟩).trans (M.atlas.next w i)
    color := M.atlas.color
    sign := fun w i => (capSign_other M.ribbon.sign (hne ⟨w, i⟩).1 (hne ⟨w, i⟩).2).trans
      (M.atlas.sign w i)
    corner := by
      intro w i
      rw [hcorner _ (hne _).1 (hne _).2, ite_eq_right (hnex _)]
      exact M.atlas.corner w i }
  have hfix := suppress_fixed_all M.ribbon.θ M.ribbon.involutive hxy hx hy
  have hσx : σ' x = x := by
    dsimp only [σ']
    rw [erase_apply _ _ _ hxy, erase_fixed, ite_eq_right hxy]
  have hσy : σ' y = y := erase_fixed _ _
  have unchanged (d : D) (hdx : d ≠ x) (hdy : d ≠ y) (hf : M.ribbon.θ d = d) : θ' d = d := by
    have hne' (z : D) (hz : d ≠ z) : d ≠ M.ribbon.θ z := by
      intro he
      have hh := congrArg M.ribbon.θ he
      rw [hf, M.ribbon.involutive] at hh
      exact hz hh
    exact (suppress_other M.ribbon.θ M.ribbon.involutive hdx hdy
      (hne' x hdx) (hne' y hdy)).trans hf
  let N : MarkedDiagram rows D V := {
    ribbon := r, atlas := b, marker := M.marker, outer := pre++post
    fixed := unchanged M.marker ho.1 ho.2 M.fixed
    nodup := hn'
    circle := cap_circle M.ribbon.σ M.marker pre post x y hcircle hxy hno
    unit := by
      intro d hd
      have hnd := hno d (List.mem_cons_of_mem _ hd)
      change capSign M.ribbon.sign x y d = 1 ∨ capSign M.ribbon.sign x y d = -1
      rw [capSign_other M.ribbon.sign hnd.1 hnd.2]
      exact M.unit d (by rcases List.mem_append.mp hd with h | h <;> simp [hl, h])
    disjoint := by
      intro a ha
      change M.atlas.disk a ∈ M.marker::(pre++post) at ha
      apply M.disjoint a
      rw [hl]
      rcases List.mem_cons.mp ha with ha | ha
      · exact List.mem_cons.mpr (Or.inl ha)
      · rcases List.mem_append.mp ha with ha | ha <;> simp [ha]
    cover := by
      intro d
      by_cases hdx : d = x
      · subst d; exact Or.inr (Or.inr ⟨hσx, hfix.1⟩)
      by_cases hdy : d = y
      · subst d; exact Or.inr (Or.inr ⟨hσy, hfix.2⟩)
      rcases M.cover d with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl (by
          simpa only [hl, List.mem_cons, List.mem_append, hdx, hdy, false_or] using hh))
      · refine Or.inr (Or.inr ⟨?_, unchanged d hdx hdy hh.2⟩)
        change σ' d = d
        dsimp only [σ']
        rw [cap_vertex_other M.ribbon.σ hxy hsx hdx hdy, hh.1, ite_eq_right hdx]
    planar := r.planar_iff.mpr (planar_cap M.ribbon.σ M.ribbon.θ M.ribbon.involutive
      hxy hsx hsy hx hy (M.ribbon.planar_iff.mp M.planar))
    potential := v
    corners := fun _ => rfl }
  exact ⟨N, rfl, rfl, rfl, fun z hz =>
    capSign_other M.ribbon.sign (hno z hz).1 (hno z hz).2,
    fun z hz => hcorner z (hno z hz).1 (hno z hz).2⟩

end IdentitySystem.Diagrams
