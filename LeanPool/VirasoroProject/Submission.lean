/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.VirasoroProject.FockSpaceSugawara
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sugawaraRepresentation_lgen_nonneg_apply_vacuum.{u_1} :
    ∀ (𝕜 : Type u_1) [Field 𝕜] [CharZero 𝕜] (α : 𝕜) {n : ℤ},
      0 ≤ n →
        (((VirasoroProject.ChargedFockSpace.sugawaraRepresentation 𝕜 α :
                    VirasoroProject.VirasoroAlgebra 𝕜 →
                      VirasoroProject.ChargedFockSpace 𝕜 α →ₗ[𝕜]
                        VirasoroProject.ChargedFockSpace 𝕜 α)
                  (VirasoroProject.VirasoroAlgebra.lgen 𝕜 n) :
                VirasoroProject.ChargedFockSpace 𝕜 α →ₗ[𝕜]
                  VirasoroProject.ChargedFockSpace 𝕜 α) :
              VirasoroProject.ChargedFockSpace 𝕜 α → VirasoroProject.ChargedFockSpace 𝕜 α)
            (VirasoroProject.ChargedFockSpace.vacuum 𝕜 α) =
          (2⁻¹ : 𝕜) •
            HSMul.hSMul (α :=
              UniversalEnvelopingAlgebra 𝕜 (VirasoroProject.HeisenbergAlgebra 𝕜))
              ((ιUEA 𝕜 :
                    VirasoroProject.HeisenbergAlgebra 𝕜 →
                      UniversalEnvelopingAlgebra 𝕜 (VirasoroProject.HeisenbergAlgebra 𝕜))
                  (VirasoroProject.HeisenbergAlgebra.jgen 𝕜 n) :
                UniversalEnvelopingAlgebra 𝕜 (VirasoroProject.HeisenbergAlgebra 𝕜))
              (HSMul.hSMul (α :=
                UniversalEnvelopingAlgebra 𝕜 (VirasoroProject.HeisenbergAlgebra 𝕜)) (β :=
                VirasoroProject.TriangularDecomposition.VermaHW (𝓰 :=
                  VirasoroProject.HeisenbergAlgebra 𝕜)
                  (VirasoroProject.HeisenbergAlgebra.hw 𝕜 α))
                ((ιUEA 𝕜 :
                      VirasoroProject.HeisenbergAlgebra 𝕜 →
                        UniversalEnvelopingAlgebra 𝕜 (VirasoroProject.HeisenbergAlgebra 𝕜))
                    (VirasoroProject.HeisenbergAlgebra.jgen 𝕜 0) :
                  UniversalEnvelopingAlgebra 𝕜 (VirasoroProject.HeisenbergAlgebra 𝕜))
                (VirasoroProject.ChargedFockSpace.vacuum 𝕜 α)) :=
  _root_.VirasoroProject.ChargedFockSpace.sugawaraRepresentation_lgen_nonneg_apply_vacuum
