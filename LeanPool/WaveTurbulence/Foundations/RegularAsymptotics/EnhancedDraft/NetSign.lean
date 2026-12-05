/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.EnhancedDraft.Encoded

/-!
# Net signs (DH21 §4.4.5 (2), (defzetaq), (defzetat))

DH21 L900: with `ζ*(𝒬) = ∏_{𝔫 ∈ 𝒩*} (iζ_𝔫)` (defzetaq) and `ζ*(𝒯) = ∏_{𝔫 ∈ 𝒩} (-1)^{c_𝔫}`
(defzetat), "these signs are preserved under equivalence, and also under the bijection in
Proposition 4.23 (so `ζ*(𝒬) = ζ*(𝒯)` if `𝒯` is associated to `𝒬`)".

* `Shape.netSign`: the product of `(-1)^{c}` over the tuples, recursively; invariant under
  `Shape.Equiv` (`Shape.Equiv.netSign_eq`);
* `EncTree.netSign` (defzetat) equals the net sign of its shape (`EncTree.netSign_eq_shape`);
* for a couple carrier `G` decoded by a dominant code `𝒬`, `ζ(𝒢) = ∏_{𝔫 ∈ 𝒩*} (iζ_𝔫)` (B1
  `Garden.zeta`) is the net sign of the shape of `(𝒬, ∅)` (`zeta_eq_netSign`), computed link by
  link: a type-1 root link contributes `(i)(-i) = 1`, a chain link `(𝔫_{2j-1}, 𝔫_{2j})` contributes
  `(iζ)(iζ') = (-1)^{c_j}`;
* hence `ζ*(𝒬) = ζ*(𝒯(𝒬))` (`zeta_eq_netSign_cplEnc`) and equivalent dominant couples have the same
  net sign (`zeta_eq_of_equiv`).
-/

@[expose] public section

namespace WaveTurbulence.Links

open TTree WaveTurbulence.Reg EncTree

/-- `(-1)^c` for the first code digit `c = c + 1`. -/
def codeSign (c : Fin 3) : ℤ := if c = 1 then 1 else -1

mutual
/-- The net sign of a shape. -/
def Shape.netSign : Shape → ℤ
  | .triv => 1
  | .type1 a b c => a.netSign * b.netSign * c.netSign
  | .type2 L Y => L.netSign * Y.netSign

/-- The net sign of a list of tuples. -/
def Tuples.netSign : Tuples → ℤ
  | .nil => 1
  | .cons _ c X₁ X₂ rest => codeSign c * X₁.netSign * X₂.netSign * rest.netSign
end

theorem Tuples.prod_cons {M : Type*} [CommMonoid M] (I : Bool) (c : Fin 3) (X₁ X₂ : Shape)
    (rest : Tuples) (f : Bool × Fin 3 × Shape × Shape → M) :
    ∏ i, f ((Tuples.cons I c X₁ X₂ rest).get i) = f (I, c, X₁, X₂) * ∏ i, f (rest.get i) := by
  change ∏ i : Fin (rest.length + 1), _ = _
  rw [Fin.prod_univ_succ]
  rfl

theorem Tuples.netSign_eq_prod : (L : Tuples) →
    L.netSign = ∏ i, (codeSign (L.get i).2.1 * (L.get i).2.2.1.netSign * (L.get i).2.2.2.netSign)
  | .nil => by change (1 : ℤ) = ∏ i : Fin 0, _; simp
  | .cons I c X₁ X₂ rest => by
    rw [Tuples.prod_cons (f := fun t => codeSign t.2.1 * t.2.2.1.netSign * t.2.2.2.netSign),
      ← Tuples.netSign_eq_prod rest]
    simp only [Tuples.netSign]

theorem Tuples.netSign_append : (L L' : Tuples) → (L.append L').netSign = L.netSign * L'.netSign
  | .nil, L' => by simp [Tuples.append, Tuples.netSign]
  | .cons I c X₁ X₂ rest, L' => by
    simp only [Tuples.append, Tuples.netSign, Tuples.netSign_append rest L']; ring

/-- **Net signs are preserved under equivalence** (DH21 L900). -/
theorem Shape.Equiv.netSign_eq {s t : Shape} (h : Shape.Equiv s t) : s.netSign = t.netSign := by
  induction h with
  | triv => rfl
  | type1 _ _ _ ih₁ ih₂ ih₃ => simp [Shape.netSign, ih₁, ih₂, ih₃]
  | @type2 L L' Y Y' e _ hc _ _ _ ih₁ ih₂ ihY =>
    simp only [Shape.netSign, Tuples.netSign_eq_prod, ihY]
    congr 1
    rw [← Equiv.prod_comp e (fun j => codeSign (L'.get j).2.1 * (L'.get j).2.2.1.netSign *
      (L'.get j).2.2.2.netSign)]
    exact Finset.prod_congr rfl fun i _ => by rw [hc i, ih₁ i, ih₂ i]

/-! ### Encoded trees -/

/-! ### Couples: `ζ*(𝒬)` link by link -/

/-- The factor `(iζ_𝔫)(iζ_{𝔫'})` of a link. -/
noncomputable def linkFactor {w : ℕ} (σ : Fin w → ℤˣ) (l : (Fin w × Path) × (Fin w × Path)) : ℂ :=
  (Complex.I * ((nodeSign σ l.1 : ℤ) : ℂ)) * (Complex.I * ((nodeSign σ l.2 : ℤ) : ℂ))

theorem red_sign (m : MiniTreeCode) (ζ : ℤˣ) :
    slotSign (slotSign ζ m.c) m.red.2 = -slotSign ζ m.red.1 := by
  obtain ⟨c, b⟩ := m
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> fin_cases c <;> fin_cases b <;> decide

theorem green_sign (m : MiniTreeCode) (ζ : ℤˣ) :
    slotSign (slotSign ζ m.c) m.green.2 = -slotSign ζ m.green.1 := by
  obtain ⟨c, b⟩ := m
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> fin_cases c <;> fin_cases b <;> decide

theorem nodeSign_ext {w : ℕ} (σ : Fin w → ℤˣ) (a : Fin w × Path) (p : Path) :
    nodeSign σ (addrExt a p) = pathSign (nodeSign σ a) p := nodeSign_addrExt σ a p

theorem chain_link_factor {w : ℕ} (σ : Fin w → ℤˣ) (a : Fin w × Path) (ζ : ℤˣ)
    (ha : nodeSign σ a = ζ) (c : Fin 3) :
    linkFactor σ (a, addrExt a [c]) = (codeSign c : ℂ) := by
  have h2 : nodeSign σ (addrExt a [c]) = slotSign ζ c := by
    rw [nodeSign_ext, ha, pathSign_singleton]
  unfold linkFactor codeSign
  rw [h2, ha]
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> fin_cases c <;>
    simp [slotSign]

/-- A placed couple whose `+` tree is at `a`. -/
theorem placed_signs {w : ℕ} (σ : Fin w → ℤˣ) (a : Fin w × Path) (ζ : ℤˣ) (ha : nodeSign σ a = ζ)
    (m : MiniTreeCode) :
    nodeSign σ (addrExt a [m.red.1]) = slotSign ζ m.red.1 ∧
    nodeSign σ (addrExt a ([m.c] ++ RegChain.nil.lonePath ++ [m.red.2])) = -slotSign ζ m.red.1 ∧
    nodeSign σ (addrExt a [m.green.1]) = slotSign ζ m.green.1 ∧
    nodeSign σ (addrExt a ([m.c] ++ RegChain.nil.lonePath ++ [m.green.2])) =
      -slotSign ζ m.green.1 := by
  simp only [nodeSign_ext, ha, pathSign_singleton, RegChain.lonePath, List.append_nil,
    Comb.pathSign_append]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [red_sign, green_sign]

mutual
/-- The product of the link factors of a dominant couple code placed with signs `(+, -)`. -/
theorem linksAt_prod {w : ℕ} (σ : Fin w → ℤˣ) : (Q : RegCpl) → Q.dominant = true →
    (a b : Fin w × Path) → nodeSign σ a = 1 → nodeSign σ b = -1 →
    ((Q.linksAt a b).map (linkFactor σ)).prod = ((cplShape0 Q).netSign : ℂ)
  | .triv, _, _, _, _, _ => by simp [RegCpl.linksAt, cplShape0, Shape.netSign]
  | .type1 c Q₁ Q₂ Q₃, h, a, b, sa, sb => by
    simp only [RegCpl.dominant, Bool.and_eq_true] at h
    have s0 : ∀ i, nodeSign σ (addrExt a [i]) = slotSign 1 i := fun i => by
      rw [nodeSign_ext, sa, pathSign_singleton]
    have s1 : ∀ i, nodeSign σ (addrExt b [i]) = slotSign (-1) i := fun i => by
      rw [nodeSign_ext, sb, pathSign_singleton]
    have hp0 : c.partner 0 ≠ 1 := by fin_cases c <;> decide
    have hp2 : c.partner 2 ≠ 1 := by fin_cases c <;> decide
    have e₁ := linksAt_prod σ Q₁ h.1.1 (addrExt a [0]) (addrExt b [c.partner 0])
      (by rw [s0]; rfl) (by rw [s1]; simp [slotSign, hp0])
    have e₂ := linksAt_prod σ Q₂ h.1.2 (addrExt b [1]) (addrExt a [1])
      (by rw [s1]; simp [slotSign]) (by rw [s0]; simp [slotSign])
    have e₃ := linksAt_prod σ Q₃ h.2 (addrExt a [2]) (addrExt b [c.partner 2])
      (by rw [s0]; rfl) (by rw [s1]; simp [slotSign, hp2])
    have er : linkFactor σ (a, b) = 1 := by
      unfold linkFactor; rw [sa, sb]; simp
    simp only [RegCpl.linksAt, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      e₁, e₂, e₃, er, cplShape0, Shape.netSign, Int.cast_mul]
    ring
  | .type2 Xp Xm Qlp, h, a, b, sa, sb => by
    simp only [RegCpl.dominant, Bool.and_eq_true] at h
    have ep := chain_linksAt_prod σ Xp h.1.1 1 a sa
    have em := chain_linksAt_prod σ Xm h.1.2 (-1) b sb
    have el := linksAt_prod σ Qlp h.2 (addrExt a Xp.lonePath) (addrExt b Xm.lonePath)
      (by rw [nodeSign_ext, sa, lonePath_sign]) (by rw [nodeSign_ext, sb, lonePath_sign])
    simp only [RegCpl.linksAt, List.map_append, List.prod_append, ep, em, el, cplShape0,
      Shape.netSign, Tuples.netSign_append, Int.cast_mul]

/-- The product of the link factors of a dominant chain code rooted at `a` of sign `ζ`. -/
theorem chain_linksAt_prod {w : ℕ} (σ : Fin w → ℤˣ) : (X : RegChain) → X.dominant = true →
    (ζ : ℤˣ) → (a : Fin w × Path) → nodeSign σ a = ζ →
    ((X.linksAt ζ a).map (linkFactor σ)).prod = ((chainTuples0 X).netSign : ℂ)
  | .nil, _, _, _, _ => by simp [RegChain.linksAt, chainTuples0, Tuples.netSign]
  | .pair m Qr Qg inner rest, h, ζ, a, ha => by
    simp only [RegChain.dominant, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hi, hr⟩, hg⟩, hs⟩ := h
    have hin : inner = .nil := by cases inner <;> simp_all [RegChain.isNil]
    subst hin
    obtain ⟨r1, r2, g1, g2⟩ := placed_signs σ a ζ ha m
    have eR : ((if slotSign ζ m.red.1 = 1 then
        Qr.linksAt (addrExt a [m.red.1]) (addrExt a ([m.c] ++ RegChain.nil.lonePath ++ [m.red.2]))
      else Qr.linksAt (addrExt a ([m.c] ++ RegChain.nil.lonePath ++ [m.red.2]))
        (addrExt a [m.red.1])).map (linkFactor σ)).prod = ((cplShape0 Qr).netSign : ℂ) := by
      split_ifs with hz
      · exact linksAt_prod σ Qr hr _ _ (by rw [r1, hz]) (by rw [r2, hz])
      · have hz' := slotSign_eq_neg_one hz
        exact linksAt_prod σ Qr hr _ _ (by rw [r2, hz', neg_neg]) (by rw [r1, hz'])
    have eG : ((if slotSign ζ m.green.1 = 1 then
        Qg.linksAt (addrExt a [m.green.1])
          (addrExt a ([m.c] ++ RegChain.nil.lonePath ++ [m.green.2]))
      else Qg.linksAt (addrExt a ([m.c] ++ RegChain.nil.lonePath ++ [m.green.2]))
        (addrExt a [m.green.1])).map (linkFactor σ)).prod = ((cplShape0 Qg).netSign : ℂ) := by
      split_ifs with hz
      · exact linksAt_prod σ Qg hg _ _ (by rw [g1, hz]) (by rw [g2, hz])
      · have hz' := slotSign_eq_neg_one hz
        exact linksAt_prod σ Qg hg _ _ (by rw [g2, hz', neg_neg]) (by rw [g1, hz'])
    have eS := chain_linksAt_prod σ rest hs (slotSign (slotSign ζ m.c) m.lone)
      (addrExt a ([m.c] ++ RegChain.nil.lonePath ++ [m.lone]))
      (by simp only [nodeSign_ext, ha, RegChain.lonePath, List.append_nil, Comb.pathSign_append,
        pathSign_singleton])
    have eH : linkFactor σ (a, addrExt a ([m.c] ++ RegChain.nil.lonePath)) =
      (codeSign m.c : ℂ) := by
      simpa [RegChain.lonePath] using chain_link_factor σ a ζ ha m.c
    simp only [RegChain.linksAt, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      eH, eR, eG, eS, RegChain.linksAt, List.map_nil, List.prod_nil, chainTuples0, Tuples.netSign,
      Int.cast_mul, mul_one]
    ring
end

/-! ### Carriers -/

end WaveTurbulence.Links
