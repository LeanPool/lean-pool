/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.ChoiceDefs

/-!
# Balogh's spaces: constructing the system of complete neighbourhoods

Given served stages `ξs γ` (`γ < κ`), we build a system `NbhdSystem κ ξs` of complete
neighbourhoods `V_γ(x)` with Balogh's properties (N-1) and (N-2).

1. For (N-1) alone, complete the neighbourhood with `t¹ = {ξs γ}` and `t²`, `K` empty (`seed`).
2. For (N-2), recurse on the column `β`. Let `T_β` be the set of stages used by the final
   neighbourhoods of the points of the columns of `A0_β` below `β`. When `T_β` can be enumerated
   by `κ` as `⟨θ_γ : γ < κ⟩` (which is the case if the triple of `β` is valid and `A0_β` lies
   below `β`: then `T_β` has at most `κ · ℵ₁ · κ · ℵ₀ = κ` members and is nonempty), the `γ`th
   neighbourhood of `(β, μ)` is a completion of the seed with `θ_γ` added (`insertStage`);
   otherwise it is the seed.

Since the neighbourhoods of points of `A_β` are fixed before column `β` is reached, the stages
referred to in (N-2) are exactly those of `T_β`.

## Main results

* `exists_nbhdSystem`: for `ℵ₁ ≤ κ` and served stages `ξs`, a system of complete neighbourhoods
  with (N-1) and (N-2) exists.

The construction is Balogh's; the organisation of the recursion (a single well-founded recursion
on the column, with values `Omega1 → Kap κ → NbhdData κ`) is ours, in the manner of
`TopologyByExample.OpenProblems.Solutions.TbeOp0381.Choice`. Nothing here is claimed as new.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, §3 (the neighbourhoods `V_γ(x)` with (N-1) and (N-2)).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Cardinal

namespace TopologyByExample.Morita.Balogh

namespace Choice

variable {κ : Cardinal.{0}}

open Classical in
/-- A complete valid extension of `d` at `x` using the stage `θ`, when `d` is valid at `x` and
`θ` is served; otherwise `d` itself. -/
def insertStage (x : Pt κ) (d : NbhdData κ) (θ : Stage κ) : NbhdData κ :=
  if h : d.Valid x ∧ Served θ then (exists_complete_insert h.1 h.2).choose else d

theorem insertStage_spec {x : Pt κ} {d : NbhdData κ} (hd : d.Valid x) (hc : d.Complete x)
    (θ : Stage κ) :
    (insertStage x d θ).Valid x ∧ (insertStage x d θ).Complete x ∧ d.Le (insertStage x d θ) := by
  unfold insertStage
  split_ifs with h
  · obtain ⟨h1, h2, -, h4⟩ := (exists_complete_insert h.1 h.2).choose_spec
    exact ⟨h1, h4, h2⟩
  · exact ⟨hd, hc, NbhdData.Le.refl d⟩

theorem mem_insertStage {x : Pt κ} {d : NbhdData κ} (hd : d.Valid x) {θ : Stage κ}
    (hθ : Served θ) : θ ∈ (insertStage x d θ).t1 := by
  unfold insertStage
  split_ifs with h
  · exact (exists_complete_insert h.1 h.2).choose_spec.2.2.1
  · exact absurd ⟨hd, hθ⟩ h

variable (ξs : Kap κ → Stage κ)

open Classical in
/-- Step 1: a complete valid datum at `x` using `ξs γ` (the empty datum if `ξs γ` is not
served). -/
def seed (γ : Kap κ) (x : Pt κ) : NbhdData κ :=
  if h : Served (ξs γ) then (exists_complete_mem x h).choose else NbhdData.empty

variable {ξs}

theorem seed_spec (hξ : ∀ γ, Served (ξs γ)) (γ : Kap κ) (x : Pt κ) :
    (seed ξs γ x).Valid x ∧ (seed ξs γ x).Complete x ∧ ξs γ ∈ (seed ξs γ x).t1 := by
  unfold seed
  split_ifs with h
  · exact (exists_complete_mem x h).choose_spec
  · exact absurd (hξ γ) h

variable (ξs)

/-- The stages used, at the earlier columns of `A0_β`, by the neighbourhoods `IH`. -/
def usedBelow (β : Col κ) (IH : ∀ α, α < β → Omega1 → Kap κ → NbhdData κ) : Set (Stage κ) :=
  {θ | ∃ α, ∃ h : α < β, α ∈ (ctrl κ β).A0 ∧ ∃ μ γ, θ ∈ (IH α h μ γ).t1}

/-- An enumeration by `κ` of the stages `T`, by served stages. -/
def Enumerates (T : Set (Stage κ)) (f : Kap κ → Stage κ) : Prop :=
  (∀ θ ∈ T, ∃ γ, f γ = θ) ∧ ∀ γ, Served (f γ)

open Classical in
/-- Step 2, at the column `β`: the neighbourhoods of the points `(β, μ)`, given those of the
earlier columns. -/
def nbhdStep (β : Col κ) (IH : ∀ α, α < β → Omega1 → Kap κ → NbhdData κ) :
    Omega1 → Kap κ → NbhdData κ :=
  if h : ∃ f, Enumerates (usedBelow β IH) f then
    fun μ γ ↦ insertStage (β, μ) (seed ξs γ (β, μ)) (h.choose γ)
  else fun μ γ ↦ seed ξs γ (β, μ)

/-- The final neighbourhoods, column by column. -/
def nbhdCol : Col κ → Omega1 → Kap κ → NbhdData κ :=
  wellFounded_lt.fix (nbhdStep ξs)

theorem nbhdCol_eq (β : Col κ) : nbhdCol ξs β = nbhdStep ξs β fun α _ ↦ nbhdCol ξs α := by
  rw [nbhdCol, WellFounded.fix_eq]

variable {ξs}

theorem nbhdCol_spec (hξ : ∀ γ, Served (ξs γ)) (β : Col κ) (μ : Omega1) (γ : Kap κ) :
    (nbhdCol ξs β μ γ).Valid (β, μ) ∧ (nbhdCol ξs β μ γ).Complete (β, μ) ∧
      ξs γ ∈ (nbhdCol ξs β μ γ).t1 := by
  obtain ⟨hv, hc, hm⟩ := seed_spec hξ γ (β, μ)
  rw [nbhdCol_eq]
  unfold nbhdStep
  split_ifs with h
  · obtain ⟨hv', hc', hle⟩ := insertStage_spec hv hc (h.choose γ)
    exact ⟨hv', hc', hle.t1 hm⟩
  · exact ⟨hv, hc, hm⟩

/-- When the triple of `β` is valid and lies below `β`, the stages used at the earlier columns
of `A0_β` can be enumerated by `κ`, provided some stage is used there. -/
theorem exists_enumerates (hκ : ℵ₁ ≤ κ) (hξ : ∀ γ, Served (ξs γ)) {β : Col κ}
    (hβ : (ctrl κ β).Valid) {θ₀ : Stage κ}
    (hθ₀ : θ₀ ∈ usedBelow β fun α _ ↦ nbhdCol ξs α) :
    ∃ f, Enumerates (usedBelow β fun α _ ↦ nbhdCol ξs α) f := by
  set T := usedBelow β fun α _ ↦ nbhdCol ξs α
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_aleph 1 |>.trans hκ
  have hsub : T ⊆ ⋃ i : (ctrl κ β).A0 × Omega1 × Kap κ,
      ((nbhdCol ξs i.1 i.2.1 i.2.2).t1 : Set (Stage κ)) := by
    intro θ hθ'
    obtain ⟨α, _, hα, μ, γ, hθ⟩ := hθ'
    exact mem_iUnion.2 ⟨(⟨α, hα⟩, μ, γ), hθ⟩
  have hcard : #T ≤ #(Kap κ) := by
    refine (mk_le_mk_of_subset hsub).trans ((mk_iUnion_le _).trans ?_)
    have hfin : (⨆ i : (ctrl κ β).A0 × Omega1 × Kap κ,
        #((nbhdCol ξs i.1 i.2.1 i.2.2).t1 : Set (Stage κ))) ≤ ℵ₀ :=
      ciSup_le' fun i ↦ (Finset.finite_toSet _).mk_lt_aleph0.le
    have hι : #((ctrl κ β).A0 × Omega1 × Kap κ) ≤ κ := by
      simp only [mk_prod, lift_id, mk_ord_toType, hβ.card_A0]
      calc κ * (ℵ₁ * κ) ≤ κ * (κ * κ) := by gcongr
        _ = κ := by rw [mul_eq_self hκ0, mul_eq_self hκ0]
    rw [mk_ord_toType]
    calc _ ≤ κ * ℵ₀ := mul_le_mul' hι hfin
      _ = κ := mul_aleph0_eq hκ0
  obtain ⟨g⟩ := hcard
  have : Nonempty T := ⟨⟨θ₀, hθ₀⟩⟩
  refine ⟨fun γ ↦ (Function.invFun g γ).val, fun θ hθ ↦ ?_, fun γ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := Function.invFun_surjective g.injective ⟨θ, hθ⟩
    exact ⟨γ, congrArg Subtype.val hγ⟩
  · obtain ⟨α, _, _, μ, γ', hθ⟩ := (Function.invFun g γ).property
    exact (nbhdCol_spec hξ α μ γ').1.t1_served _ hθ

end Choice

open Choice

/-- **The system of complete neighbourhoods** (Balogh, §3): for `ℵ₁ ≤ κ` and served stages
`ξs γ`, there are complete neighbourhoods `V_γ(x)` with (N-1) and (N-2). The neighbourhoods of
the column `β` are built after those of all earlier columns; when the triple of `β` is valid and
lies below `β`, they absorb the (at most `κ`) stages used at the points of `A_β`. -/
theorem exists_nbhdSystem {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ) (ξs : Kap κ → Stage κ)
    (hξ : ∀ γ, Served (ξs γ)) : Nonempty (NbhdSystem κ ξs) := by
  refine ⟨⟨fun γ x ↦ nbhdCol ξs x.1 x.2 γ, fun γ x ↦ (nbhdCol_spec hξ x.1 x.2 γ).1,
    fun γ x ↦ (nbhdCol_spec hξ x.1 x.2 γ).2.1, fun γ x ↦ (nbhdCol_spec hξ x.1 x.2 γ).2.2, ?_⟩⟩
  intro β hβ hlt x hx γ θ hθ μ
  have hT : θ ∈ usedBelow β fun α _ ↦ nbhdCol ξs α := ⟨x.1, hlt _ hx, hx, x.2, γ, hθ⟩
  have hex := exists_enumerates hκ hξ hβ hT
  simp only
  rw [nbhdCol_eq]
  unfold nbhdStep
  rw [dite_eq_left hex]
  obtain ⟨γ', hγ'⟩ := hex.choose_spec.1 θ hT
  refine ⟨γ', ?_⟩
  rw [← hγ']
  exact mem_insertStage (seed_spec hξ γ' (β, μ)).1 (hex.choose_spec.2 γ')

end TopologyByExample.Morita.Balogh
