/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sSymm
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sBaseChange

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: associativity, for the actual `μ`-types (intermediate products `μ`-types)
- excerpt: aec.tex 2733 "Finite products associate"
- proof: the English three-dimensional array argument: a short sequence `a` for `p`, `K` for `p ⊗
  q`, longer `b, c, L` for `q, r, q ⊗ r`; a test list `Y` from `A`; both bracketings agree with a
  common generic entry `D(aᵢ, bⱼ, c_k, Y)` (`infra_612s_product_entry` twice on each side), Theorem
  6.6 closes. Joints and intermediate products compared on level-`µ` copies.
- note: any-scheme port of the single-model `infra_612_tied_assoc_copies`
  (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the
  smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of
  `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_612s_exists_outside_union {κ ι : Type u} (S : Set κ) (F : ι → Set κ)
    {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hcι : c ≤ #ι) (hS : #S ≤ c) (hF : ∀ i, #(F i) ≤ c)
    (hlt : #ι < #κ) : ∃ k, k ∉ S ∧ ∀ i, k ∉ F i := by
  classical
  by_contra hcon
  push Not at hcon
  have hι : ℵ₀ ≤ #ι := hc.trans hcι
  have hcov : (Set.univ : Set κ) ⊆ S ∪ ⋃ i, F i := fun k _ => by
    by_cases hk : k ∈ S
    · exact Or.inl hk
    · obtain ⟨i, hi⟩ := hcon k hk
      exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hU : #(⋃ i, F i) ≤ #ι := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    calc #ι * ⨆ i, #(F i) ≤ #ι * #ι :=
          mul_le_mul' le_rfl (ciSup_le' fun i => (hF i).trans hcι)
      _ = #ι := Cardinal.mul_eq_self hι
  have h1 : #κ ≤ #ι :=
    calc #κ = #(Set.univ : Set κ) := Cardinal.mk_univ.symm
      _ ≤ #(S ∪ ⋃ i, F i : Set κ) := Cardinal.mk_le_mk_of_subset hcov
      _ ≤ #S + #(⋃ i, F i) := Cardinal.mk_union_le _ _
      _ ≤ #ι + #ι := add_le_add (hS.trans hcι) hU
      _ = #ι := Cardinal.add_eq_self hι
  exact absurd hlt (not_lt.2 h1)

/-- **Associativity of `p ⊗ q ⊗ r`, intermediate products and joints at the level of `A` (any
scheme; port of `infra_612_tied_assoc_level_joints`).** The English three-dimensional array
argument; Theorem 6.6 testing closes. -/
theorem infra_612s_assoc_level_joints
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ)
    {A : W.Object μ hμ}
    (p q r : TupleOver K S W hμ A)
    (hνp : p.ν = μ) (hνq : q.ν = μ) (hνr : r.ν = μ)
    (hpσ : #p.idx ≤ σ) (hqσ : #q.idx ≤ σ) (hrσ : #r.idx ≤ σ)
    (pq qr j₁ j₂ : TupleOver K S W hμ A)
    (epq : p.idx ⊕ q.idx ≃ pq.idx) (eqr : q.idx ⊕ r.idx ≃ qr.idx)
    (e₁ : pq.idx ⊕ r.idx ≃ j₁.idx) (e₂ : p.idx ⊕ qr.idx ≃ j₂.idx)
    (hPQ : General.IsProductTied p q pq epq) (h₁ : General.IsProductTied pq r j₁ e₁)
    (hQR : General.IsProductTied q r qr eqr) (h₂ : General.IsProductTied p qr j₂ e₂)
    (hνpq : pq.ν = μ) (hνqr : qr.ν = μ) (hj₁ : j₁.ν = μ) (hj₂ : j₂.ν = μ) :
    SameGaloisType j₁ j₂
      (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
      (e₂.symm.trans (Equiv.sumCongr (Equiv.refl _) eqr.symm)) := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hsum2 : ∀ {U V : Type u}, #U ≤ σ → #V ≤ σ → #(U ⊕ V) ≤ σ := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hσ hU hV
  have hpqσ : #pq.idx ≤ σ := (Cardinal.mk_congr epq).symm.trans_le (hsum2 hpσ hqσ)
  have hqrσ : #qr.idx ≤ σ := (Cardinal.mk_congr eqr).symm.trans_le (hsum2 hqσ hrσ)
  have hj₁σ : #j₁.idx ≤ σ := (Cardinal.mk_congr e₁).symm.trans_le (hsum2 hpqσ hrσ)
  obtain ⟨x, ex, hSx, y, ey, hTy, hJpq⟩ := hPQ
  obtain ⟨X1, eX1, hSX1, Y1, eY1, hTY1, hJ1⟩ := h₁
  obtain ⟨x3, ex3, hSx3, y3, ey3, hTy3, hJqr⟩ := hQR
  obtain ⟨x2, ex2, hSx2, y2, ey2, hTy2, hJ2⟩ := h₂
  have hJpq' : SameGaloisType _ (x.join y) epq.symm (Equiv.sumCongr ex ey).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJpq (Equiv.sumCongr ex ey).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJ1' : SameGaloisType _ (X1.join Y1) e₁.symm (Equiv.sumCongr eX1 eY1).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ1 (Equiv.sumCongr eX1 eY1).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJqr' : SameGaloisType _ (x3.join y3) eqr.symm (Equiv.sumCongr ex3 ey3).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJqr (Equiv.sumCongr ex3 ey3).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJ2' : SameGaloisType _ (x2.join y2) e₂.symm (Equiv.sumCongr ex2 ey2).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ2 (Equiv.sumCongr ex2 ey2).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hI : #(p.idx ⊕ (q.idx ⊕ r.idx)) < μ :=
    ((Cardinal.mk_congr (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
      (Equiv.sumAssoc _ _ _)))).symm.trans_le hj₁σ).trans_lt hσlt
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT j₁ j₂
      (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
      (e₂.symm.trans (Equiv.sumCongr (Equiv.refl _) eqr.symm)) hj₁ hj₂ hI
      hneq
  apply hnot
  have hβμ : #β < μ := by
    exact hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hI hμ0))
  -- the uniform query bound `s = σ + |β|`
  set s : Cardinal.{u} := σ + #β with hsdef
  have hsμ : s < μ := add_lt_of_lt (hμ0.le) hσlt hβμ
  have hβs : #β ≤ s := le_add_self
  have hsum : ∀ {U V : Type u}, #U ≤ σ → #V ≤ s → #(U ⊕ V) ≤ s := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    calc #_ + #_ ≤ σ + (σ + #β) := add_le_add hU hV
      _ = σ + #β := by rw [← add_assoc, Cardinal.add_eq_self hσ]
  have hlt : ∀ {U : Type u}, #U ≤ s → #U < μ := fun h => h.trans_lt hsμ
  have hpμ : #p.idx < μ := hpσ.trans_lt hσlt
  have hqμ : #q.idx < μ := hqσ.trans_lt hσlt
  have hpqμ : #pq.idx < μ := hpqσ.trans_lt hσlt
  set E : Cardinal.{u} := s + aleph0 with hEdef
  have hEinf : aleph0 ≤ E := le_add_self
  have hE : ∀ {U : Type u}, #U ≤ s → #U + aleph0 ≤ E := fun h => add_le_add h le_rfl
  -- sequences: `a` short; `K` for `p ⊗ q`; `b, c, L` longer than `a`
  obtain ⟨a, haτ, haτμ, halong, haμ⟩ :=
    infra_612s_exists_seq_small tail hμT Hseq p hνp (hpσ.trans_lt hσlt) hsμ
  obtain ⟨Kq, hKτ, -, hKlong⟩ :=
    infra_612s_exists_seq_ge Hseq pq hνpq (hpqσ.trans_lt hσlt) hsμ
  have hmax : max s #a.κIndex < μ := max_lt hsμ haμ
  obtain ⟨b, hbτ, -, hblong⟩ := infra_612s_exists_seq_ge Hseq q hνq (hqσ.trans_lt hσlt) hmax
  obtain ⟨c, hcτ, -, hclong⟩ := infra_612s_exists_seq_ge Hseq r hνr (hrσ.trans_lt hσlt) hmax
  obtain ⟨L, hLτ, -, hLlong⟩ :=
    infra_612s_exists_seq_ge Hseq qr hνqr (hqrσ.trans_lt hσlt) hmax
  have hsb : s ≤ b.τ := (le_max_left _ _).trans hbτ
  have hsc : s ≤ c.τ := (le_max_left _ _).trans hcτ
  have hsL : s ≤ L.τ := (le_max_left _ _).trans hLτ
  have hEa : E < #a.κIndex := (add_le_add haτ le_rfl).trans_lt halong
  have hEK : E < #Kq.κIndex := (add_le_add hKτ le_rfl).trans_lt hKlong
  have hlong : ∀ {τ' : Cardinal.{u}} {κ' : Type u}, max s #a.κIndex ≤ τ' →
      τ' + aleph0 < #κ' → #a.κIndex < #κ' := fun h1 h2 =>
    ((le_max_right _ _).trans (h1.trans le_self_add)).trans_lt h2
  have hab : #a.κIndex < #b.κIndex := hlong hbτ hblong
  have hac : #a.κIndex < #c.κIndex := hlong hcτ hclong
  have haL : #a.κIndex < #L.κIndex := hlong hLτ hLlong
  have hEa' : E ≤ #a.κIndex := hEa.le
  -- the test lists `Z'_k = c_k ⌢ Y` and `Z''_i = a_i ⌢ Y`
  let Z' : c.κIndex → r.idx ⊕ β → Occurrence K S (W.asSystem hμ A) :=
    fun k => Sum.elim (c.family k) Y
  let Z'' : a.κIndex → p.idx ⊕ β → Occurrence K S (W.asSystem hμ A) :=
    fun i => Sum.elim (a.family i) Y
  have hrβ : #(r.idx ⊕ β) ≤ s := hsum hrσ hβs
  have hpβ : #(p.idx ⊕ β) ≤ s := hsum hpσ hβs
  -- `(p ⊗ q) ⊗ r`: columns `k` of `c`
  obtain ⟨C1, hC1, hE1⟩ := infra_612s_product_entry hW pq r X1 eX1 hSX1 Y1 eY1 hTY1 Kq c Y hpqμ
    (hlt (hsum hpqσ hβs)) (hlt hrβ) ((hsum hpqσ hβs).trans hsc) hclong
  -- `q ⊗ r` inside `p ⊗ (q ⊗ r)`: for each row `i`, columns `k` of `c`
  have h4 : ∀ i, ∃ C : Set c.κIndex, #C ≤ #(q.idx ⊕ (p.idx ⊕ β)) + ℵ₀ ∧ ∀ k, k ∉ C → ∀ j,
      W.DiagramEq (X := q.host) (Y := A)
        (typeJoint (p := q) (Sum.elim (c.family k) (Z'' i)))
        (seqJoint (b.family j) (Sum.elim (c.family k) (Z'' i))) →
      W.DiagramEq (X := y3.host) (Y := A)
        (alignJoint (Equiv.sumCongr ex3 ey3).symm (typeJoint (p := x3.join y3) (Z'' i)))
        (fun t => seqJoint (b.family j) (Sum.elim (c.family k) (Z'' i))
          (Equiv.sumAssoc _ _ _ t)) := fun i =>
    infra_612s_product_entry hW q r x3 ex3 hSx3 y3 ey3 hTy3 b c (Z'' i) hqμ
      (hlt (hsum hqσ hpβ)) (hlt (hsum hrσ hpβ)) ((hsum hqσ hpβ).trans hsc) hclong
  choose C4 hC4 hE4 using h4
  obtain ⟨k, hk1, hk4⟩ := infra_612s_exists_outside_union C1 C4 hEinf hEa'
    (hC1.trans (hE (hsum hpqσ hβs))) (fun i => (hC4 i).trans (hE (hsum hqσ hpβ))) hac
  -- `p ⊗ q` on the list `Z'_k`: columns `j` of `b`
  obtain ⟨C2, hC2, hE2⟩ := infra_612s_product_entry hW p q x ex hSx y ey hTy a b (Z' k) hpμ
    (hlt (hsum hpσ hrβ)) (hlt (hsum hqσ hrβ)) ((hsum hpσ hrβ).trans hsb) hblong
  obtain ⟨j, hj2, hjb⟩ := infra_612s_exists_outside_union C2
    (fun i => {j | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q) (Sum.elim (c.family k) (Z'' i)))
      (seqJoint (b.family j) (Sum.elim (c.family k) (Z'' i)))}) hEinf hEa'
    (hC2.trans (hE (hsum hpσ hrβ)))
    (fun i => (b.few_exceptions _ ((hsum hrσ hpβ).trans hsb)).trans (hE (hsum hrσ hpβ))) hab
  -- `p ⊗ (q ⊗ r)`: columns `n` of `L`
  obtain ⟨C3, hC3, hE3⟩ := infra_612s_product_entry hW p qr x2 ex2 hSx2 y2 ey2 hTy2 a L Y hpμ
    (hlt hpβ) (hlt (hsum hqrσ hβs)) (hpβ.trans hsL) hLlong
  obtain ⟨n, hn3, hnX⟩ := infra_612s_exists_outside_union C3
    (fun i => {n | ¬ W.DiagramEq (X := qr.host) (Y := A)
      (typeJoint (p := qr) (Z'' i)) (seqJoint (L.family n) (Z'' i))}) hEinf hEa'
    (hC3.trans (hE hpβ)) (fun i => (L.few_exceptions _ (hpβ.trans hsL)).trans (hE hpβ)) haL
  -- the row `i`
  obtain ⟨i, hiA, hiB⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) (Sum.elim (b.family j) (Z' k)))
      (seqJoint (a.family i) (Sum.elim (b.family j) (Z' k)))}
    {i | ¬ W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) (Sum.elim (L.family n) Y))
      (seqJoint (a.family i) (Sum.elim (L.family n) Y))} hEinf
    ((a.few_exceptions _ ((hsum hqσ hrβ).trans haτ)).trans (hE (hsum hqσ hrβ)))
    ((a.few_exceptions _ ((hsum hqrσ hβs).trans haτ)).trans (hE (hsum hqrσ hβs))) hEa
  -- the row `m` of `K`
  obtain ⟨m, hm, -⟩ := infra_78_exists_outside_two
    {m | ¬ W.DiagramEq (X := pq.host) (Y := A)
      (typeJoint (p := pq) (Z' k)) (seqJoint (Kq.family m) (Z' k))}
    {m | ¬ W.DiagramEq (X := pq.host) (Y := A)
      (typeJoint (p := pq) (Z' k)) (seqJoint (Kq.family m) (Z' k))} hEinf
    ((Kq.few_exceptions _ (hrβ.trans hKτ)).trans (hE hrβ))
    ((Kq.few_exceptions _ (hrβ.trans hKτ)).trans (hE hrβ)) hEK
  have Gm : W.DiagramEq (X := pq.host) (Y := A)
      (typeJoint (p := pq) (Z' k)) (seqJoint (Kq.family m) (Z' k)) := not_not.1 hm
  have E1 := hE1 k hk1 m Gm
  have E2 := hE2 j hj2 i (not_not.1 hiA)
  have E3 := hE3 n hn3 i (not_not.1 hiB)
  have Xn : W.DiagramEq (X := qr.host) (Y := A)
      (typeJoint (p := qr) (Z'' i)) (seqJoint (L.family n) (Z'' i)) := not_not.1 (hnX i)
  have E4 := hE4 i k (hk4 i) j (not_not.1 (hjb i))
  -- the common entry
  let M : p.idx ⊕ (q.idx ⊕ (r.idx ⊕ β)) → Occurrence K S (W.asSystem hμ A) :=
    seqJoint (a.family i) (Sum.elim (b.family j) (Sum.elim (c.family k) Y))
  let Φ := (Equiv.sumAssoc p.idx (q.idx ⊕ r.idx) β).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc q.idx r.idx β))
  -- side 1: `(p ⊗ q) ⊗ r`
  let swapGrouping := Equiv.sumAssoc p.idx q.idx r.idx
  let ψ := Equiv.sumCongr (swapGrouping.symm.trans (Equiv.sumCongr epq (Equiv.refl _)))
    (Equiv.refl β)
  let φ := (Equiv.sumCongr swapGrouping.symm (Equiv.refl β)).trans
    (Equiv.sumAssoc (p.idx ⊕ q.idx) r.idx β)
  have DJ1 := infra_612s_dEq_of_sameGalois hJ1' Y ((hsum2 hpqσ hrσ).trans_lt hσlt) hβμ
  have Gm' := infra_612s_dEq_comp (W.diagram_symm _ _ _ _ Gm)
    (Equiv.sumAssoc pq.idx r.idx β) (Equiv.sumAssoc pq.idx r.idx β).injective
    (xs' := fun t => seqJoint (Kq.family m) (Z' k) (Equiv.sumAssoc _ _ _ t))
    (ys' := fun t => typeJoint (p := pq) (Z' k) (Equiv.sumAssoc _ _ _ t))
    (fun _ => rfl) (fun _ => rfl)
  have A1 := W.diagram_trans _ _ _ _ _ _ DJ1 (W.diagram_trans _ _ _ _ _ _ E1 Gm')
  have A1' := infra_612s_dEq_comp A1 ψ ψ.injective
    (xs' := alignJoint (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
      (Equiv.sumAssoc _ _ _))) (typeJoint (p := j₁) Y))
    (ys' := fun t => typeJoint (p := pq) (Z' k) (Equiv.sumAssoc _ _ _ (ψ t)))
    (by rintro ((u | u | u) | d) <;> rfl) (fun _ => rfl)
  have DJpq := infra_612s_dEq_of_sameGalois hJpq' (Z' k) ((hsum2 hpσ hqσ).trans_lt hσlt)
    (hlt hrβ)
  have D' := infra_612s_dEq_comp DJpq φ φ.injective
    (xs' := fun t => typeJoint (p := pq) (Z' k) (Equiv.sumAssoc _ _ _ (ψ t)))
    (ys' := fun t => alignJoint (Equiv.sumCongr ex ey).symm
      (typeJoint (p := x.join y) (Z' k)) (φ t))
    (by rintro ((u | u | u) | d) <;> rfl) (fun _ => rfl)
  have E2' := infra_612s_dEq_comp E2 φ φ.injective
    (xs' := fun t => alignJoint (Equiv.sumCongr ex ey).symm
      (typeJoint (p := x.join y) (Z' k)) (φ t))
    (ys' := fun t => M (Φ t))
    (fun _ => rfl) (by rintro ((u | u | u) | d) <;> rfl)
  have S1 := W.diagram_trans _ _ _ _ _ _ A1'
    (W.diagram_trans _ _ _ _ _ _ D' E2')
  -- side 2: `p ⊗ (q ⊗ r)`
  let χ := Equiv.sumCongr (Equiv.sumCongr (Equiv.refl p.idx) eqr) (Equiv.refl β)
  let ω' := (Equiv.sumCongr (Equiv.sumComm p.idx (q.idx ⊕ r.idx)) (Equiv.refl β)).trans
    (Equiv.sumAssoc (q.idx ⊕ r.idx) p.idx β)
  let ω := ω'.trans (Equiv.sumCongr eqr (Equiv.refl (p.idx ⊕ β)))
  have DJ2 := infra_612s_dEq_of_sameGalois hJ2' Y ((hsum2 hpσ hqrσ).trans_lt hσlt) hβμ
  have T1 := infra_612s_dEq_comp (W.diagram_trans _ _ _ _ _ _ DJ2 E3) χ χ.injective
    (xs' := alignJoint (e₂.symm.trans (Equiv.sumCongr (Equiv.refl _) eqr.symm))
      (typeJoint (p := j₂) Y))
    (ys' := fun t => seqJoint (a.family i) (Sum.elim (L.family n) Y)
      (Equiv.sumAssoc _ _ _ (χ t)))
    (by rintro ((u | u) | d) <;> rfl) (fun _ => rfl)
  have T3 := infra_612s_dEq_comp (W.diagram_symm _ _ _ _ Xn) ω ω.injective
    (xs' := fun t => seqJoint (a.family i) (Sum.elim (L.family n) Y)
      (Equiv.sumAssoc _ _ _ (χ t)))
    (ys' := fun t => typeJoint (p := qr) (Z'' i) (ω t))
    (by rintro ((u | u) | d) <;> rfl) (fun _ => rfl)
  have DJqr := infra_612s_dEq_of_sameGalois hJqr' (Z'' i) ((hsum2 hqσ hrσ).trans_lt hσlt)
    (hlt hpβ)
  have T4 := infra_612s_dEq_comp (W.diagram_trans _ _ _ _ _ _ DJqr E4) ω' ω'.injective
    (xs' := fun t => typeJoint (p := qr) (Z'' i) (ω t))
    (ys' := fun t => M (Φ t))
    (by rintro ((u | u) | d) <;> rfl) (by rintro ((u | u | u) | d) <;> rfl)
  have S2 := W.diagram_trans _ _ _ _ _ _ T1 (W.diagram_trans _ _ _ _ _ _ T3 T4)
  exact W.diagram_trans _ _ _ _ _ _ S1 (W.diagram_symm _ _ _ _ S2)

/-- **Proposition 6.12 (any scheme): associativity, for the actual `μ`-types (intermediate products
  `μ`-types).** -/
theorem infra_612s_assoc {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (r : TupleOver K S W hμ A), r.ν = μ → #r.idx < μ →
          ∀ (pq qr j₁ j₂ : TupleOver K S W hμ A) (epq : p.idx ⊕ q.idx ≃ pq.idx)
            (eqr : q.idx ⊕ r.idx ≃ qr.idx)
            (e₁ : pq.idx ⊕ r.idx ≃ j₁.idx) (e₂ : p.idx ⊕ qr.idx ≃ j₂.idx),
            General.IsProductTied p q pq epq → General.IsProductTied pq r j₁ e₁ →
            General.IsProductTied q r qr eqr → General.IsProductTied p qr j₂ e₂ →
            pq.ν = μ → qr.ν = μ →
            ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂
              ((r₁.trans e₁.symm).trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
                (Equiv.sumAssoc _ _ _)))
              ((r₂.trans e₂.symm).trans (Equiv.sumCongr (Equiv.refl _) eqr.symm))) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T3, h3, Hind⟩ := infra_612s_indep W hW T5 hT5
  refine ⟨((tail.T ∩ T1) ∩ T2) ∩ T3, ((tail.subclass.inter h1).inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨⟨hμT, hμ1⟩, hμ2⟩, hμ3⟩ hμ A p q hp hq hpμ hqμ r hr hrμ pq qr j₁ j₂ epq eqr e₁ e₂
    hPQ h₁ hQR h₂ hνpq hνqr j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj₁ hj₂
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hsum : ∀ {U V : Type u}, #U < μ → #V < μ → #(U ⊕ V) < μ := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hU hV
  have hpqμ : #pq.idx < μ := (Cardinal.mk_congr epq).symm.trans_lt (hsum hpμ hqμ)
  have hqrμ : #qr.idx < μ := (Cardinal.mk_congr eqr).symm.trans_lt (hsum hqμ hrμ)
  have hwit : ∀ (x y : TupleOver K S W hμ A), x.ν = μ → y.ν = μ → #y.idx < μ →
      ∃ (z : TupleOver K S W x.hν x.host) (ez : y.idx ≃ z.idx),
        z.ν = μ ∧ General.IsTiedFreeMixed x.incl y z ez := by
    intro x y hx hy hyμ
    have hxT : x.ν ∈ T2 := by rw [hx]; exact hμ2
    obtain ⟨z, ez, hzν, -, hTz⟩ := Hex μ x.ν hμ2 hxT hμ x.hν hx.ge x.incl x.incl_arrow y hy hyμ
    exact ⟨z, ez, hzν.trans hx, hTz⟩
  have h₁' := infra_612s_isProductTied_copy pq r (hwit pq r hνpq hr hrμ)
    (Hind μ hμ3 hμ A pq r hνpq hr hpqμ hrμ) j₁ e₁ h₁ j'₁ r₁ hR₁ hj₁
  have h₂' := infra_612s_isProductTied_copy p qr (hwit p qr hp hνqr hqrμ)
    (Hind μ hμ3 hμ A p qr hp hνqr hpμ hqrμ) j₂ e₂ h₂ j'₂ r₂ hR₂ hj₂
  let σ : Cardinal.{u} := max (max #p.idx (max #q.idx #r.idx)) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσlt : σ < μ := max_lt (max_lt hpμ (max_lt hqμ hrμ)) hμ0
  have hpσ : #p.idx ≤ σ := (le_max_left _ _).trans (le_max_left _ _)
  have hqσ : #q.idx ≤ σ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hrσ : #r.idx ≤ σ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  exact infra_612s_assoc_level_joints hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) σ hσ hσlt p q r hp hq hr
    hpσ hqσ hrσ pq qr j'₁ j'₂ epq eqr _ _ hPQ h₁' hQR h₂' hνpq hνqr hj₁ hj₂

end
end AEC
