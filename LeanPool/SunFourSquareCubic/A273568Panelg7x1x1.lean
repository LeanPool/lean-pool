/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x1x1 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x1x1f0` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f0 : Tree := (.split (.split (.leaf [e7_157])
 (.leaf [e7_160, e7_161, e7_165, e7_166, e7_168, e7_231, e7_169, e7_235, e7_321, e7_322, e7_323,
   e7_324, e7_325, e7_326, e7_327, e7_328, e7_329])
 (.leaf [e7_157])
 (.leaf [e7_158]))
 (.split (.split (.leaf [e7_159,e7_160,e7_161,e7_162])
 (.leaf [e7_159,e7_163,e7_164,e7_165,e7_166,e7_167,e7_168,e7_169,e7_170,e7_171,e7_172,e7_173])
 (.leaf [e7_159,e7_160,e7_161,e7_162])
 (.leaf [e7_159,e7_160,e7_161,e7_181]))
 (.leaf [e7_159,e7_163,e7_164,e7_182,e7_183,e7_165])
 (.leaf [e7_159, e7_163, e7_164, e7_183, e7_165, e7_167, e7_168, e7_169, e7_170, e7_186, e7_173,
   e7_178, e7_179, e7_330])
 (.leaf [e7_159, e7_163, e7_164, e7_182, e7_166, e7_167, e7_168, e7_169, e7_170, e7_191, e7_174,
   e7_176, e7_177, e7_331]))
 (.leaf [e7_157])
 (.leaf [e7_158]))
theorem okg7x1x1f0 : certify 7 ds7 9 true (0, 4, 4) (1, 0, 0) (0, 1, 1) g7x1x1f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f1` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f1 : Tree := (.split (.split (.leaf [e7_194])
 (.leaf [e7_197, e7_198, e7_199, e7_200, e7_247, e7_201, e7_233, e7_204, e7_332, e7_333, e7_334,
   e7_335, e7_336, e7_337, e7_338, e7_339, e7_340])
 (.leaf [e7_194])
 (.leaf [e7_195]))
 (.split (.split (.leaf [e7_196,e7_197,e7_198,e7_189])
 (.leaf [e7_189,e7_182,e7_183,e7_199,e7_200,e7_201,e7_202,e7_203,e7_204,e7_205,e7_207,e7_208])
 (.leaf [e7_196,e7_215,e7_198,e7_189])
 (.leaf [e7_216,e7_197,e7_217,e7_189]))
 (.leaf [e7_189,e7_163,e7_164,e7_182,e7_183,e7_199])
 (.leaf [e7_189, e7_163, e7_182, e7_183, e7_199, e7_201, e7_202, e7_203, e7_204, e7_206, e7_220,
   e7_209, e7_211, e7_341])
 (.leaf [e7_189, e7_164, e7_182, e7_183, e7_200, e7_201, e7_202, e7_203, e7_204, e7_205, e7_224,
   e7_212, e7_214, e7_342]))
 (.leaf [e7_194])
 (.leaf [e7_195]))
theorem okg7x1x1f1 : certify 7 ds7 9 true (0, 4, 4) (-1, 0, 0) (0, 1, 1) g7x1x1f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f2` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f2 : Tree :=
  (.split (.split (.leaf [e7_227, e7_228, e7_229, e7_230, e7_231, e7_232, e7_233, e7_234, e7_235,
    e7_236, e7_237, e7_238, e7_239, e7_241, e7_242, e7_243, e7_244])
 (.leaf [e7_157])
 (.leaf [e7_229, e7_246, e7_219, e7_232, e7_233, e7_235, e7_343, e7_236, e7_299, e7_238, e7_191,
   e7_254, e7_344, e7_175, e7_345, e7_256, e7_245, e7_346, e7_347, e7_348, e7_349, e7_350,
   e7_351, e7_352, e7_353])
 (.leaf [e7_227,e7_228,e7_249,e7_229,e7_296]))
 (.leaf [e7_194])
 (.leaf [e7_157])
 (.split (.leaf [e7_227,e7_228,e7_249,e7_229,e7_246])
 (.leaf [e7_227, e7_246, e7_230, e7_185, e7_233, e7_235, e7_236, e7_252, e7_224, e7_316, e7_254,
   e7_354, e7_355, e7_255, e7_356, e7_357, e7_244, e7_213, e7_358, e7_350, e7_351, e7_340,
   e7_359, e7_360])
 (.leaf [e7_194])
 (.leaf [e7_227, e7_249, e7_229, e7_230, e7_247, e7_232, e7_233, e7_248, e7_235, e7_250, e7_251,
   e7_252, e7_253, e7_240, e7_254, e7_256, e7_257])))
theorem okg7x1x1f2 : certify 7 ds7 9 true (0, 4, 4) (0, 1, 0) (1, 0, 1) g7x1x1f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f3` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f3 : Tree := (.split (.split (.leaf [e7_195])
 (.leaf [e7_159, e7_189, e7_182, e7_259, e7_166, e7_167, e7_280, e7_260, e7_190, e7_320, e7_263,
   e7_361, e7_176, e7_362, e7_363])
 (.split (.leaf [e7_158])
 (.leaf [e7_159,e7_189,e7_264,e7_182,e7_258,e7_259,e7_166])
 (.leaf [e7_159,e7_189,e7_264,e7_267,e7_182,e7_258,e7_268])
 (.leaf [e7_158]))
 (.leaf [e7_195]))
 (.split (.leaf [e7_159,e7_189,e7_163,e7_164,e7_182,e7_258,e7_166])
 (.leaf [e7_159,e7_189,e7_163,e7_164,e7_182,e7_258,e7_165])
 (.leaf [e7_264,e7_164,e7_182,e7_258,e7_166])
 (.leaf [e7_159,e7_189,e7_264,e7_182,e7_258,e7_166,e7_167,e7_168,e7_260,e7_269,e7_272,e7_208]))
 (.split (.leaf [e7_159, e7_189, e7_264, e7_164, e7_258, e7_200, e7_275, e7_280, e7_201, e7_202,
   e7_171, e7_276])
 (.leaf [e7_264,e7_164,e7_182,e7_258,e7_200])
 (.leaf [e7_159,e7_189,e7_264,e7_164,e7_182,e7_183,e7_199])
 (.leaf [e7_159,e7_189,e7_264,e7_164,e7_182,e7_183,e7_200]))
 (.split (.leaf [e7_195])
 (.split (.leaf [e7_195])
 (.leaf [e7_159,e7_189,e7_264,e7_164,e7_277,e7_258,e7_268])
 (.leaf [e7_159,e7_189,e7_264,e7_164,e7_258,e7_268,e7_200])
 (.leaf [e7_195]))
 (.leaf [e7_159, e7_189, e7_164, e7_268, e7_200, e7_280, e7_260, e7_202, e7_223, e7_364, e7_281,
   e7_311, e7_212, e7_365, e7_366])
 (.leaf [e7_195])))
theorem okg7x1x1f3 : certify 7 ds7 9 true (0, 4, 4) (0, -1, 0) (1, 0, 1) g7x1x1f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f4` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f4 : Tree :=
  (.split (.split (.leaf [e7_227, e7_228, e7_249, e7_230, e7_247, e7_231, e7_234, e7_248, e7_235,
    e7_284, e7_285, e7_253, e7_239, e7_241, e7_242, e7_286, e7_287])
 (.leaf [e7_158])
 (.leaf [e7_227,e7_228,e7_249,e7_229,e7_259])
 (.leaf [e7_249, e7_268, e7_247, e7_231, e7_223, e7_248, e7_367, e7_284, e7_285, e7_186, e7_263,
   e7_290, e7_368, e7_292, e7_369, e7_180, e7_370, e7_371, e7_288, e7_325, e7_372, e7_373,
   e7_374, e7_375]))
 (.leaf [e7_195])
 (.split (.leaf [e7_227,e7_228,e7_249,e7_229,e7_268])
 (.leaf [e7_228, e7_268, e7_247, e7_231, e7_234, e7_190, e7_284, e7_281, e7_289, e7_220, e7_290,
   e7_376, e7_377, e7_378, e7_379, e7_210, e7_287, e7_380, e7_381, e7_372, e7_338, e7_373,
   e7_382, e7_383, e7_384])
 (.leaf [e7_228, e7_249, e7_229, e7_247, e7_231, e7_232, e7_233, e7_234, e7_248, e7_250, e7_251,
   e7_253, e7_289, e7_239, e7_290, e7_292, e7_293])
 (.leaf [e7_195]))
 (.leaf [e7_158]))
theorem okg7x1x1f4 : certify 7 ds7 9 true (0, 4, 4) (0, 0, 1) (1, 1, 0) g7x1x1f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f5` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f5 : Tree := (.split (.split (.leaf [e7_194])
 (.leaf [e7_218, e7_184, e7_295, e7_165, e7_296, e7_185, e7_297, e7_170, e7_298, e7_299, e7_385,
   e7_276, e7_302, e7_386, e7_387])
 (.leaf [e7_194])
 (.split (.leaf [e7_157])
 (.leaf [e7_218,e7_184,e7_303,e7_294,e7_295,e7_165,e7_296])
 (.leaf [e7_157])
 (.leaf [e7_218,e7_184,e7_306,e7_303,e7_294,e7_295,e7_246])))
 (.split (.leaf [e7_159,e7_184,e7_163,e7_164,e7_294,e7_183,e7_165])
 (.leaf [e7_159,e7_184,e7_163,e7_164,e7_294,e7_183,e7_165])
 (.leaf [e7_218,e7_184,e7_303,e7_294,e7_183,e7_165,e7_297,e7_170,e7_307,e7_298,e7_207,e7_311])
 (.leaf [e7_163,e7_303,e7_294,e7_183,e7_165]))
 (.split (.leaf [e7_194])
 (.split (.leaf [e7_194])
 (.leaf [e7_218,e7_184,e7_306,e7_303,e7_294,e7_295,e7_246])
 (.leaf [e7_194])
 (.leaf [e7_218,e7_184,e7_306,e7_303,e7_294,e7_199,e7_246]))
 (.leaf [e7_194])
 (.leaf [e7_218, e7_184, e7_306, e7_199, e7_246, e7_219, e7_297, e7_203, e7_298, e7_272, e7_388,
   e7_316, e7_317, e7_389, e7_390]))
 (.split (.leaf [e7_218, e7_184, e7_163, e7_303, e7_294, e7_199, e7_297, e7_313, e7_203, e7_298,
   e7_320, e7_172])
 (.leaf [e7_163,e7_303,e7_294,e7_183,e7_199])
 (.leaf [e7_218,e7_189,e7_163,e7_303,e7_182,e7_183,e7_199])
 (.leaf [e7_218,e7_189,e7_163,e7_303,e7_182,e7_183,e7_199])))
theorem okg7x1x1f5 : certify 7 ds7 9 true (0, 4, 4) (0, 0, -1) (1, 1, 0) g7x1x1f5 = true := by
  decide +kernel
end Sun273568.Panels
