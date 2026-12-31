/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Chosen
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10InPointDown
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10Remaining
public import LeanPool.AbstractElementaryCategoricity.Section11.PointBasis

/-!
- result: Claim 11.12, final assertion, in `G_L`: finite target supports
- source: source/openai-tex/build/sections/11-geometric-systems.tex:814-819
- step: "Choose relative bases for the current subextension over X. Each gained basis element in
  vertex t has a finite support in the fixed target basis, consisting of old coordinates and
  coordinates of C_{s^Y} with s ⊆ t. ... At every step at most κ coordinates are requested"
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A piece element of a pointed system is a point of its vertex (Definition 11.1: the union of
the pieces is independent in the top vertex; points descend along the strong pointed inclusion,
Corollary 10.10). -/
theorem GeometricSystem.IsPointed.piece_inPoint {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    {s : Finset (Fin n)} (hs : s ∈ L) {z : (X.vertex s).carrier} (hz : z ∈ X.piece s hs) :
    InPointSet D (X.vertex s) (PX.copy s) z := by
  have h1 : pointIndep D (X.vertex Finset.univ) (PX.copy Finset.univ)
      {X.le (Finset.subset_univ s) z} :=
    PX.piece_indep _ (Set.finite_singleton _) (by rintro y rfl; exact ⟨s, hs, z, hz, rfl⟩)
  have h2 := (pointIndep_singleton_iff D hD _ _ (X.inK _) _).mp h1
  obtain ⟨x, hx, hxP⟩ := infra_10_10_inPoint_down hD hls0
    (A := ⟨X.vertex s, PX.copy s, PX.copy_strong s, PX.copy_delta s⟩)
    (B := ⟨X.vertex Finset.univ, PX.copy Finset.univ, PX.copy_strong _, PX.copy_delta _⟩)
    (X.le (Finset.subset_univ s)) (X.le_strong _) (PX.copy_comm _) h2 ⟨z, rfl⟩
  have : x = z := (X.le (Finset.subset_univ s)).injective hx
  subst this
  exact hxP

/-- The requested coordinates of one round: at most `κ` coordinates of the specified complementary
pieces supporting every gained basis element of the current stage. -/
theorem infra_11_12_ch_support (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
      {X Y : W.Object μ hμ}
    {sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {f : PointedSystemMap (Gd.P X) (Gd.P Y)}
    (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (hQ : (Gd.G Y).IsWitnessingPartition Q)
    (_hfQ : ∀ s hs, f.onVertex s '' (Gd.G X).piece s hs ⊆ Q s hs)
    (a : GLSubext Gd sf f) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (ha : complementTotal a.extra ≤ κ) :
    ∃ R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier,
      (∀ s hs, R s hs ⊆ targetComplement Gd f Q s hs) ∧ (∀ s hs, #(R s hs) ≤ κ) ∧
        a.SupportedBy Gd R := by
  classical
  have hpt : ∀ t (ht : t ∈ L) z, z ∈ a.extra t ht →
      a.h.onVertex t z ∈ PointClosureOf ((Gd.G Y).indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ w, w ∈ Q s hs ∧ (Gd.G Y).le hst w = y} := by
    intro t ht z hz
    have hzU : z ∈ (Gd.G a.U).piece t ht := by
      rw [← (a.sub.2.2.2.2.2 t ht).2]; exact Or.inr hz
    have hzP := (Gd.P a.U).piece_inPoint hD hls0 ht hzU
    have hyP := infra_10_10_inPoint_up
      (A := ⟨_, (Gd.P a.U).copy t, (Gd.P a.U).copy_strong t, (Gd.P a.U).copy_delta t⟩)
      (B := ⟨_, (Gd.P Y).copy t, (Gd.P Y).copy_strong t, (Gd.P Y).copy_delta t⟩)
      (a.h.onVertex t) (a.h.onVertex_strong t) (a.h.pointed t) hzP
    have : a.h.onVertex t z ∈ (Gd.G Y).inP t := by rw [(Gd.P Y).inP_eq t]; exact hyP
    rwa [hQ.2.2 t] at this
  have hF : ∀ c : Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.val t.property),
      ∃ F : Set ((Gd.G Y).vertex c.1.val).carrier,
        F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ c.1.val, ∃ w, w ∈ Q s hs ∧ (Gd.G Y).le hst w = y} ∧
          F.Finite ∧ InFiniteClosure ((Gd.G Y).indep c.1.val) F (a.h.onVertex c.1.val c.2.val) :=
    fun c => (hpt c.1.val c.1.property c.2.val c.2.property).2
  choose F hFsub hFfin hFcl using hF
  have htot : #(Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.val t.property)) ≤ κ := by
    have := ha
    unfold complementTotal at this
    rwa [Cardinal.lift_id] at this
  refine ⟨fun s hs => {w | w ∈ targetComplement Gd f Q s hs ∧
      ∃ c, ∃ hst : s ⊆ c.1.val, (Gd.G Y).le hst w ∈ F c}, fun s hs w hw => hw.1,
    fun s hs => ?_, ?_⟩
  · have hfin : ∀ c : Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.val t.property),
        ({w | ∃ hst : s ⊆ c.1.val, (Gd.G Y).le hst w ∈ F c} : Set ((Gd.G Y).vertex
          s).carrier).Finite := by
      intro c
      by_cases hst : s ⊆ c.1.val
      · refine ((hFfin c).preimage ((Gd.G Y).le hst).injective.injOn).subset ?_
        rintro w ⟨h', hw⟩
        exact hw
      · refine Set.finite_empty.subset ?_
        rintro w ⟨h', _⟩
        exact (hst h').elim
    calc #({w | w ∈ targetComplement Gd f Q s hs ∧
          ∃ c, ∃ hst : s ⊆ c.1.val, (Gd.G Y).le hst w ∈ F c} : Set ((Gd.G Y).vertex s).carrier)
        ≤ #(↥(⋃ c, ({w | ∃ hst : s ⊆ c.1.val, (Gd.G Y).le hst w ∈ F c} :
            Set ((Gd.G Y).vertex s).carrier))) :=
          Cardinal.mk_le_mk_of_subset (fun w hw => Set.mem_iUnion.2 hw.2)
      _ ≤ Cardinal.sum (fun c => #({w | ∃ hst : s ⊆ c.1.val, (Gd.G Y).le hst w ∈ F c} :
            Set ((Gd.G Y).vertex s).carrier)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : (Σ t : {t : Finset (Fin n) // t ∈ L},
        ↥(a.extra t.val t.property)) => ℵ₀) :=
          Cardinal.sum_le_sum _ _ (fun c => (Cardinal.mk_lt_aleph0_iff.2 (hfin c)).le)
      _ = #(Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.val t.property)) * ℵ₀ := by
          simp [Cardinal.sum_const]
      _ ≤ κ * κ := mul_le_mul htot hκ (zero_le) (zero_le)
      _ = κ := Cardinal.mul_eq_self hκ
  · intro t ht z hz
    refine ⟨(hpt t ht z hz).1, F ⟨⟨t, ht⟩, ⟨z, hz⟩⟩, ?_, hFfin ⟨⟨t, ht⟩, ⟨z, hz⟩⟩, hFcl ⟨⟨t,
      ht⟩, ⟨z, hz⟩⟩⟩
    intro y hy
    obtain ⟨s, hs, hst, w, hw, rfl⟩ := hFsub _ hy
    by_cases hold : w ∈ f.onVertex s '' (Gd.G X).piece s hs
    · exact ⟨s, hs, hst, w, Or.inl hold, rfl⟩
    · exact ⟨s, hs, hst, w, Or.inr ⟨⟨hw, hold⟩, ⟨⟨t, ht⟩, ⟨z, hz⟩⟩, hst, hy⟩, rfl⟩

end
end AEC
