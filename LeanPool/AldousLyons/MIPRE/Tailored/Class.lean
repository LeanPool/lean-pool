/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Tailored.Halting.Reduction
public import LeanPool.AldousLyons.MIPRE.Foundations.Halting.Corollaries

/-!
# The computable tailored class with tensor-product soundness

Bowen, Chapman and Vidick's Paper II (arXiv:2501.00173, Definition 2.21 and
Theorem 2.31) uses the synchronous quantum value. Here soundness bounds the
supremum over all finite-dimensional tensor-product strategies, as in `MIPStarComputable`.

* `TMIPStarComputable L` requires a computable map from strings to tailored game descriptions.
  The game has a perfect ZPC strategy for members of `L` and full tensor-product quantum value
  at most `1/2` for nonmembers.
* `TMIPStarComputable.mipStar`: `TMIP* ⊆ MIP*`. A perfect ZPC strategy gives quantum value `1`
  (`TailoredGameData.HasPerfectZPC.quantumValue_eq_one`), and the conversion to a game
  description keeps the quantum value (`TailoredGameData.quantumValue_toGameData`). Hence
  `TMIPStarComputable.isRE`: `TMIP* ⊆ RE`, unconditionally, by the lower semicomputability of
  the quantum value.
* `re_subset_tmipStarComputable_of`, `tmipStarComputable_eq_re_of`: `RE ⊆ TMIP*`, hence
  `TMIP* = RE`, from a tailored gap compression. An r.e. language many-one reduces to halting
  (`Halting.exists_code_halts_of_isRE`), which reduces to tailored games
  (`tailored_halting_reduction_quantum_of`).

The plan had `TMIP* ⊆ RE` by enumerating signed-permutation strategies, on which perfection is
decidable. The route through the quantum value needs no new semidecider: the class's soundness
clause is in the quantum value, so membership is `val* > 1/2`.
-/

@[expose] public section

namespace MIPRE.Tailored

open Cost TailoredGameValue

/-- The computable tailored class with full tensor-product soundness. The map gives a
perfect ZPC strategy when `x ∈ L` and quantum value at most `1/2` over all finite-dimensional
tensor-product strategies when `x ∉ L`. Paper II uses synchronous soundness in Definition 2.21
and Theorem 2.31 (arXiv:2501.00173). -/
def TMIPStarComputable (L : Set BitStr) : Prop :=
  ∃ g : BitStr → TailoredGameData, Computable g ∧
    ∀ x, (x ∈ L → (g x).HasPerfectZPC) ∧ (x ∉ L → quantumValue (g x).game ≤ 1 / 2)

/-- **`TMIP* ⊆ MIP*`**: a perfect ZPC strategy gives value `1`, and a tailored game description
converts computably to a game description with the same quantum value. -/
theorem TMIPStarComputable.mipStar {L : Set BitStr} (h : TMIPStarComputable L) :
    MIPStarComputable L := by
  obtain ⟨g, hg, hgap⟩ := h
  refine ⟨fun x => (g x).toGameData, TailoredGameData.primrec_toGameData.to_comp.comp hg,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · change quantumValue (g x).toGameData.game = 1
    rw [TailoredGameData.quantumValue_toGameData]
    exact ((hgap x).1 hx).quantumValue_eq_one
  · change quantumValue (g x).toGameData.game ≤ 1 / 2
    rw [TailoredGameData.quantumValue_toGameData]
    exact (hgap x).2 hx

/-- **`TMIP* ⊆ RE`** (II:1838), unconditionally. -/
theorem TMIPStarComputable.isRE {L : Set BitStr} (h : TMIPStarComputable L) : IsRE L :=
  h.mipStar.isRE

variable {ℓ : ℕ}

/-- **`RE ⊆ TMIP*`**, from a tailored gap compression. -/
theorem re_subset_tmipStarComputable_of (TG : TailoredGapCompression ℓ) {L : Set BitStr}
    (h : IsRE L) : TMIPStarComputable L := by
  obtain ⟨r, hr, hrL⟩ := MIPRE.Halting.exists_code_halts_of_isRE h
  obtain ⟨g, hg, hgap⟩ := tailored_halting_reduction_quantum_of TG
  refine ⟨fun x => g (r x), hg.comp hr, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (hgap (r x)).1 ((hrL x).2 hx)
  · exact (hgap (r x)).2 fun hd => hx ((hrL x).1 hd)

/-- A tailored gap compression gives `RE` for the computable tailored class with
full tensor-product soundness. This is a class variant of Paper II, Theorem 2.31. -/
theorem tmipStarComputable_eq_re_of (TG : TailoredGapCompression ℓ) :
    TMIPStarComputable = IsRE :=
  funext fun _ => propext ⟨TMIPStarComputable.isRE, re_subset_tmipStarComputable_of TG⟩

end MIPRE.Tailored

end
