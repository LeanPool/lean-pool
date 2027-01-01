/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x8f5` for the tripleq29x8face5 case. -/
noncomputable def q29x8f5_part_0000 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0001 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0002 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0003 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0004 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0005 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0006 : Tree := (.leaf
    [o29x7644,o29x8668,o29x7858,o29x8725,o29x7786])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0007 : Tree := (.leaf
    [o29x7928,o29x8668,o29x7858,o29x8890,o29x8056,o29x8891,o29x8731,o29x8892,o29x7786])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0008 : Tree := (.split [o29x8477, o29x8255, o29x8256,
    o29x8397, o29x7759, o29x7811, o29x7635, o29x7569,
   o29x8567, o29x8602, o29x8443, o29x8732] q29x8f5_part_0004 q29x8f5_part_0005 q29x8f5_part_0006
    q29x8f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0009 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0010 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0011 : Tree := (.leaf
    [o29x8491,o29x8255,o29x8397,o29x7569,o29x8731,o29x8443])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0012 : Tree := (.leaf
    [o29x8491,o29x8255,o29x8397,o29x8369,o29x8273,o29x7732,o29x8731])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0013 : Tree := (.split [o29x8477, o29x8556, o29x8125,
    o29x7928, o29x7759, o29x7811, o29x8611, o29x7635,
   o29x8782, o29x8890, o29x8891, o29x8892, o29x8602, o29x8732, o29x8893, o29x8226] q29x8f5_part_0009
    q29x8f5_part_0010 q29x8f5_part_0011 q29x8f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0014 : Tree := (.split [o29x7630, o29x7886, o29x7632,
    o29x8555, o29x7916, o29x8027, o29x7560, o29x7841,
   o29x7992, o29x8573, o29x7562, o29x7938, o29x7888, o29x8886, o29x7939, o29x8721, o29x7564,
   o29x8266, o29x7828, o29x8191, o29x7929, o29x8617, o29x8043, o29x8028, o29x7894, o29x7924,
   o29x8887, o29x8730, o29x7993, o29x8727, o29x8616, o29x8277, o29x8888, o29x7606, o29x8010,
   o29x8561, o29x8722, o29x8686, o29x8020, o29x8699, o29x8049, o29x8050, o29x8223, o29x8889,
   o29x8110, o29x8051, o29x8037] q29x8f5_part_0002 q29x8f5_part_0003 q29x8f5_part_0008
    q29x8f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0015 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0016 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0017 : Tree := (.leaf [o29x8381, o29x7619, o29x7562,
    o29x7568, o29x7569, o29x8686, o29x8889])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0018 : Tree := (.leaf
    [o29x8381,o29x7619,o29x7562,o29x7889,o29x8378,o29x7568])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0019 : Tree := (.leaf
    [o29x8397,o29x8573,o29x7562,o29x7936,o29x7815,o29x8549])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0020 : Tree := (.leaf
    [o29x8381,o29x8478,o29x8397,o29x7619,o29x8573,o29x7789,o29x7889,o29x7936])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0021 : Tree := (.split [o29x7630, o29x8477, o29x8554,
    o29x7886, o29x7560, o29x7938, o29x7928, o29x7811,
   o29x7564, o29x7911, o29x8617, o29x8010, o29x8722, o29x8731, o29x8567, o29x8602, o29x8732,
   o29x8037] q29x8f5_part_0017 q29x8f5_part_0018 q29x8f5_part_0019 q29x8f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0022 : Tree := (.leaf [o29x8381, o29x7560, o29x7562,
   o29x7911, o29x7568, o29x8010])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0023 : Tree := (.leaf [o29x7560,o29x8886,o29x8010])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0024 : Tree := (.leaf [o29x8477,o29x7911,o29x8010])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0025 : Tree := (.leaf [o29x7911,o29x8310])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0026 : Tree := (.split [o29x8315, o29x8554, o29x8382,
    o29x7619, o29x7928, o29x8557, o29x8378, o29x8762,
   o29x7924, o29x8887, o29x8731, o29x8900, o29x8223] q29x8f5_part_0022 q29x8f5_part_0023
    q29x8f5_part_0024 q29x8f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0027 : Tree := (.split [o29x7646, o29x7843, o29x8189,
    o29x8555, o29x7916, o29x8556, o29x8125, o29x8819,
   o29x7992, o29x7888, o29x8894, o29x7939, o29x8611, o29x7931, o29x8190, o29x8895, o29x8801,
   o29x8043, o29x7703, o29x8369, o29x8730, o29x8782, o29x8273, o29x8009, o29x8896, o29x8897,
   o29x8888, o29x7732, o29x7733, o29x8194, o29x8890, o29x8891, o29x7941, o29x8201, o29x8898,
   o29x8050, o29x8899, o29x8110, o29x8051, o29x8226] q29x8f5_part_0015 q29x8f5_part_0016
    q29x8f5_part_0021 q29x8f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0028 : Tree := (.split [o29x7558, o29x7618, o29x8317,
    o29x7651, o29x7887, o29x7625, o29x8304,
    o29x8492, o29x8872, o29x8873, o29x7721, o29x8618, o29x8550, o29x7636, o29x8363, o29x8176,
    o29x7885, o29x7923, o29x8029, o29x8874, o29x8055, o29x8875, o29x8876, o29x8877, o29x8046,
    o29x8878, o29x7740, o29x7607, o29x8879, o29x8177, o29x8178, o29x8179, o29x8880, o29x8319,
    o29x8744, o29x8881, o29x8682, o29x8729, o29x8882, o29x8180, o29x8452, o29x8807, o29x8883,
    o29x8182, o29x8884, o29x8885, o29x8566, o29x8703, o29x8184, o29x8185, o29x8213, o29x8723]
    q29x8f5_part_0000 q29x8f5_part_0001 q29x8f5_part_0014 q29x8f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0029 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0030 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0031 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0032 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0033 : Tree := (.leaf [o29x7592, o29x8329, o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0034 : Tree := (.leaf
    [o29x7644,o29x8527,o29x8329,o29x8331,o29x8307,o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0035 : Tree := (.leaf [o29x8527,o29x7740])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0036 : Tree := (.leaf [o29x7848,o29x8527,o29x8768])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0037 : Tree := (.split [o29x7558, o29x7843, o29x8382,
    o29x7619, o29x8503, o29x7916, o29x7636, o29x8029,
   o29x8055, o29x8779, o29x8731, o29x8223, o29x8032] q29x8f5_part_0033 q29x8f5_part_0034
    q29x8f5_part_0035 q29x8f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0038 : Tree := (.leaf [o29x7644, o29x8382, o29x8684,
    o29x8331, o29x7636, o29x8307])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0039 : Tree := (.leaf
    [o29x7644,o29x8382,o29x8331,o29x8307,o29x8235,o29x8204,o29x8207])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0040 : Tree := (.leaf
    [o29x7644,o29x7807,o29x7806,o29x8382,o29x8684,o29x8573,o29x7936,o29x8528])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0041 : Tree := (.leaf
    [o29x7806,o29x8573,o29x7936,o29x8331,o29x8529,o29x8218])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0042 : Tree := (.split [o29x7848, o29x8368, o29x7843,
    o29x8574, o29x8503, o29x8480, o29x8305, o29x8527,
   o29x8329, o29x8558, o29x7724, o29x8102, o29x7903, o29x8716, o29x8802, o29x8731, o29x8768,
   o29x8223] q29x8f5_part_0038 q29x8f5_part_0039 q29x8f5_part_0040 q29x8f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0043 : Tree := (.split [o29x8317, o29x8554, o29x8555,
    o29x8556, o29x7625, o29x8125, o29x8819, o29x8872,
   o29x7888, o29x8873, o29x8557, o29x7939, o29x8611, o29x7931, o29x8749, o29x8912, o29x7929,
   o29x8176, o29x8043, o29x7923, o29x7703, o29x8730, o29x8273, o29x8913, o29x8879, o29x8698,
   o29x8201, o29x8729, o29x8914, o29x7944, o29x8312, o29x8883, o29x8766, o29x8915, o29x8182,
   o29x8221, o29x8916, o29x8566, o29x8899, o29x8893] q29x8f5_part_0031 q29x8f5_part_0032
    q29x8f5_part_0037 q29x8f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0044 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0045 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0046 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0047 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0048 : Tree := (.leaf
    [o29x7805,o29x7700,o29x7806,o29x8176,o29x7703,o29x8312,o29x8223])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0049 : Tree := (.leaf
    [o29x7805,o29x7700,o29x7806,o29x8235,o29x7973,o29x8223])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0050 : Tree := (.split [o29x7848, o29x8503, o29x8506,
    o29x8480, o29x8230, o29x8125, o29x7939, o29x8611,
   o29x7923, o29x7903, o29x8716, o29x7941, o29x8698, o29x8221, o29x8916, o29x8918] q29x8f5_part_0046
    q29x8f5_part_0047 q29x8f5_part_0048 q29x8f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0051 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0052 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0053 : Tree := (.leaf
    [o29x8503,o29x7702,o29x8516,o29x8533,o29x8221,o29x8708,o29x8916,o29x8223,o29x8918])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0054 : Tree := (.leaf
    [o29x8381,o29x7702,o29x8516,o29x8533,o29x7935])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0055 : Tree := (.split [o29x7848, o29x7700, o29x7710,
    o29x7806, o29x8506, o29x8480, o29x8230, o29x8235,
   o29x8102, o29x7903, o29x7973, o29x8716] q29x8f5_part_0051 q29x8f5_part_0052 q29x8f5_part_0053
    q29x8f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0056 : Tree := (.split [o29x8368, o29x8318, o29x8574,
    o29x8555, o29x7592, o29x7887, o29x8556, o29x8305,
   o29x7746, o29x7888, o29x8557, o29x8805, o29x8329, o29x8622, o29x7936, o29x8749, o29x8331,
   o29x8558, o29x7724, o29x8618, o29x8494, o29x8801, o29x8043, o29x8790, o29x8542, o29x8730,
   o29x8055, o29x8779, o29x8913, o29x8624, o29x8802, o29x8731, o29x8729, o29x8204, o29x8914,
   o29x8373, o29x8917, o29x8815, o29x8210, o29x8391, o29x7944, o29x8106, o29x8768, o29x8610,
   o29x8788, o29x8109, o29x8207] q29x8f5_part_0044 q29x8f5_part_0045 q29x8f5_part_0050
    q29x8f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0057 : Tree := (.split [o29x8302, o29x8315, o29x7646,
    o29x8189, o29x8901, o29x8810, o29x8894, o29x8721,
   o29x7671, o29x7830, o29x8190, o29x8191, o29x8378, o29x7937, o29x7669, o29x7885, o29x8762,
   o29x8887, o29x8369, o29x8874, o29x8782, o29x8806, o29x8101, o29x8112, o29x8192, o29x8902,
   o29x8897, o29x7733, o29x8118, o29x8903, o29x8194, o29x7895, o29x8904, o29x8905, o29x8705,
   o29x8906, o29x8907, o29x8908, o29x8310, o29x8216, o29x8898, o29x8370, o29x8196, o29x8197,
   o29x8909, o29x8910, o29x8911, o29x8770, o29x8110, o29x7642, o29x8199, o29x8200] q29x8f5_part_0029
    q29x8f5_part_0030 q29x8f5_part_0043 q29x8f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0058 : Tree := (.leaf [o29x7644, o29x7562, o29x7721,
    o29x8725])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0059 : Tree := (.leaf [o29x7562,o29x7721,o29x8226])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0061 : Tree := (.leaf [o29x7721,o29x8226])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0062 : Tree := (.split [o29x7558, o29x7618,
   o29x8255, o29x7634, o29x7560, o29x8304, o29x8713, o29x8191, o29x8547, o29x8875, o29x8277,
   o29x8729, o29x8443, o29x7786, o29x8703] q29x8f5_part_0058 q29x8f5_part_0059 q29x8f5_part_0060
    q29x8f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0063 : Tree := (.leaf [o29x7560, o29x7562, o29x8277,
   o29x8891, o29x8443, o29x7786, o29x8703])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0064 : Tree := (.leaf [o29x8554,o29x7560,o29x7562,o29x8891])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0065 : Tree := (.leaf
    [o29x8652,o29x8622,o29x8277,o29x8443,o29x7786,o29x8703])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0066 : Tree := (.leaf
    [o29x8554,o29x8480,o29x8652,o29x8190,o29x8891,o29x8062,o29x7786,o29x8214])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0067 : Tree := (.split [o29x7558, o29x7618, o29x8255,
    o29x8304, o29x7721, o29x8191, o29x8029, o29x8875,
   o29x8876, o29x8178, o29x8729, o29x8892, o29x8226] q29x8f5_part_0063 q29x8f5_part_0064
    q29x8f5_part_0065 q29x8f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0068 : Tree := (.leaf [o29x8029])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0069 : Tree := (.leaf [o29x8518])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0070 : Tree := (.leaf [o29x8425,o29x8518,o29x8063])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0071 : Tree := (.leaf [o29x7805])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0072 : Tree := (.split [o29x7558, o29x7618, o29x7848,
    o29x8255, o29x8421, o29x7809, o29x8499, o29x8590,
   o29x8062, o29x8443, o29x7786, o29x8703, o29x8226] q29x8f5_part_0068 q29x8f5_part_0069
    q29x8f5_part_0070 q29x8f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0073 : Tree := (.leaf [o29x7558, o29x7618, o29x8255,
   o29x8304, o29x8531, o29x8875, o29x8443, o29x8224])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0074 : Tree := (.leaf
    [o29x7558,o29x7618,o29x8478,o29x8554,o29x8480,o29x7889,o29x8875])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0075 : Tree := (.leaf
    [o29x7805,o29x8255,o29x8478,o29x8447,o29x8928,o29x7942])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0076 : Tree := (.leaf
    [o29x7805,o29x8478,o29x8503,o29x7889,o29x8101])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0077 : Tree := (.split [o29x8498, o29x7809, o29x8652,
    o29x8622, o29x8400, o29x8499, o29x8575, o29x7855,
   o29x8518, o29x8590, o29x8029, o29x7859, o29x8102, o29x8625, o29x7607, o29x8562, o29x8062,
   o29x7933, o29x7786, o29x8703, o29x8226, o29x8214] q29x8f5_part_0073 q29x8f5_part_0074
    q29x8f5_part_0075 q29x8f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0078 : Tree := (.split [o29x8491, o29x8317, o29x8397,
    o29x8555, o29x7651, o29x7887,
   o29x8556, o29x8027, o29x8492, o29x7992, o29x7938, o29x7759, o29x7790, o29x8426, o29x8609,
   o29x8618, o29x7636, o29x8482, o29x8667, o29x8589, o29x8017, o29x8600, o29x8617, o29x7815,
   o29x7858, o29x8055, o29x8018, o29x8192, o29x7832, o29x8925, o29x7771, o29x7606, o29x8696,
   o29x7922, o29x8682, o29x8020, o29x8048, o29x8606, o29x8926, o29x8927, o29x8180, o29x8733,
   o29x8182, o29x7783, o29x8885, o29x8218, o29x8799, o29x8037] q29x8f5_part_0062 q29x8f5_part_0067
    q29x8f5_part_0072 q29x8f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0079 : Tree := (.leaf [o29x7646, o29x8729])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0080 : Tree := (.leaf
    [o29x7646,o29x8205,o29x8729,o29x8900,o29x8218])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0081 : Tree := (.leaf [o29x7809,o29x8625,o29x8218])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0082 : Tree := (.leaf
    [o29x7646,o29x7809,o29x8205,o29x8900,o29x8218])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0083 : Tree := (.split [o29x7558, o29x7618, o29x8491,
    o29x8027, o29x7992, o29x7789, o29x7938, o29x7790,
   o29x7890, o29x7721, o29x7636, o29x8363, o29x8017, o29x8875, o29x8876, o29x7606, o29x8783,
   o29x8180] q29x8f5_part_0079 q29x8f5_part_0080 q29x8f5_part_0081 q29x8f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0084 : Tree := (.leaf [o29x7558,
   o29x7618, o29x8477, o29x7619, o29x7790, o29x7703, o29x8782, o29x8876, o29x8729, o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0085 : Tree := (.leaf [o29x7558, o29x8302, o29x8315,
    o29x8382, o29x7619, o29x7992, o29x7923, o29x8887,
   o29x7703, o29x8782, o29x8779, o29x8273, o29x8729, o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0086 : Tree := (.leaf
    [o29x7558,o29x7618,o29x8491,o29x7809,o29x7992,o29x7790,o29x8876])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0087 : Tree := (.leaf
    [o29x8491,o29x7805,o29x8526,o29x7790,o29x7842,o29x8220])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0088 : Tree := (.split [o29x7646, o29x8810, o29x8894,
    o29x7721, o29x8531, o29x8176, o29x8762, o29x8369,
   o29x8205, o29x8055, o29x8130, o29x8875, o29x8878, o29x7740, o29x8072, o29x8881, o29x8900,
   o29x8892, o29x8225, o29x8216, o29x8898, o29x7933, o29x8218, o29x8187] q29x8f5_part_0084
    q29x8f5_part_0085 q29x8f5_part_0086 q29x8f5_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0089 : Tree := (.leaf [o29x7558, o29x7618])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0090 : Tree := (.leaf [o29x7890,o29x8876])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0091 : Tree := (.leaf [o29x7826])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0092 : Tree := (.leaf [o29x8526,o29x7890,o29x7826])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0093 : Tree := (.split [o29x8491, o29x7805, o29x7809,
    o29x8503, o29x7992, o29x7938, o29x7790, o29x8499,
   o29x7855, o29x8017, o29x8531, o29x7859, o29x8925] q29x8f5_part_0089 q29x8f5_part_0090
    q29x8f5_part_0091 q29x8f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0094 : Tree := (.leaf [o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0095 : Tree := (.leaf [o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0096 : Tree := (.leaf [o29x8591])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0097 : Tree := (.leaf [o29x7646,o29x8591])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0098 : Tree := (.split [o29x8491, o29x7805, o29x8503,
    o29x8526, o29x7938, o29x7790, o29x8810, o29x7890,
   o29x7842, o29x8499, o29x7855, o29x8017, o29x8531, o29x7765, o29x8217] q29x8f5_part_0094
    q29x8f5_part_0095 q29x8f5_part_0096 q29x8f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0099 : Tree := (.split [o29x8498, o29x8317, o29x8478,
    o29x8397, o29x8554, o29x8555, o29x7651, o29x8480,
   o29x7887, o29x8556, o29x8125, o29x7889, o29x7936, o29x8190, o29x8609, o29x8618, o29x8575,
   o29x8617, o29x7878, o29x8029, o29x8101, o29x8192, o29x8102, o29x8009, o29x8897, o29x8879,
   o29x8549, o29x8698, o29x8929, o29x8682, o29x8201, o29x8914, o29x8562, o29x8536, o29x8927,
   o29x8807, o29x8014, o29x8182, o29x8899, o29x8223, o29x8051, o29x8037, o29x8226, o29x8214]
    q29x8f5_part_0083 q29x8f5_part_0088 q29x8f5_part_0093 q29x8f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0100 : Tree := (.leaf [o29x8622, o29x8447,
   o29x8619, o29x8060])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0101 : Tree := (.leaf [o29x8622,o29x8447,o29x8562])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0102 : Tree := (.leaf [o29x8444,o29x8622,o29x8447,o29x8060])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0103 : Tree := (.leaf [o29x8478,o29x7852,o29x8559])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0104 : Tree := (.split [o29x8317, o29x8255, o29x8556]
    q29x8f5_part_0100 q29x8f5_part_0101 q29x8f5_part_0102 q29x8f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0105 : Tree := (.leaf [o29x8255])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0106 : Tree := (.leaf [o29x7852])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0107 : Tree := (.leaf [o29x7852,o29x8446])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0108 : Tree := (.leaf [o29x8405])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0109 : Tree := (.split [o29x8317, o29x8478, o29x7651,
    o29x8556, o29x7889, o29x8622, o29x8928, o29x8102] q29x8f5_part_0105 q29x8f5_part_0106
    q29x8f5_part_0107 q29x8f5_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0110 : Tree := (.leaf [o29x8317, o29x8255])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0111 : Tree := (.leaf [o29x8317,o29x8255])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0112 : Tree := (.leaf [o29x8255])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0113 : Tree := (.leaf [o29x8428,o29x8102,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0114 : Tree := (.split [o29x8444, o29x8478, o29x8607,
    o29x7852, o29x8622, o29x8446, o29x8600, o29x8407,
   o29x8064] q29x8f5_part_0110 q29x8f5_part_0111 q29x8f5_part_0112 q29x8f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0115 : Tree := (.leaf [o29x8317, o29x7651, o29x8446])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0116 : Tree := (.leaf [o29x8317,o29x7651])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0117 : Tree := (.leaf [o29x8444,o29x8446,o29x8600,o29x8064])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0118 : Tree := (.leaf
    [o29x8444,o29x7850,o29x8526,o29x7936,o29x8105])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0119 : Tree := (.split [o29x8478, o29x8607, o29x7889,
    o29x7852, o29x8622, o29x8559, o29x8428, o29x8571,
   o29x8405, o29x8102, o29x8407, o29x7866] q29x8f5_part_0115 q29x8f5_part_0116 q29x8f5_part_0117
    q29x8f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0120 : Tree := (.split [o29x8491, o29x7805, o29x8498,
    o29x8397, o29x8423, o29x7809, o29x8425, o29x8503,
   o29x8555, o29x8584, o29x7789, o29x7938, o29x7759, o29x7790, o29x7826, o29x8609, o29x8499,
   o29x8618, o29x8575, o29x8515, o29x7917, o29x8017, o29x8531, o29x8518, o29x8590, o29x8617,
   o29x7815, o29x8192, o29x7771, o29x8696, o29x7922, o29x7801, o29x7942, o29x7783, o29x8218,
   o29x7786, o29x8930] q29x8f5_part_0104 q29x8f5_part_0109 q29x8f5_part_0114 q29x8f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0121 : Tree := (.leaf [o29x7992])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0122 : Tree := (.leaf [o29x7992,o29x8405])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0123 : Tree := (.leaf [o29x7992,o29x8405,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0124 : Tree := (.leaf [o29x7757,o29x7792,o29x7866])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0125 : Tree := (.split [o29x8317, o29x7852, o29x8925]
    q29x8f5_part_0121 q29x8f5_part_0122 q29x8f5_part_0123 q29x8f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0126 : Tree := (.leaf [o29x8317,o29x7757,o29x7890,o29x8100])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0127 : Tree := (.leaf [o29x8317])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0128 : Tree := (.leaf [o29x8317])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0129 : Tree := (.leaf [o29x8515,o29x7942])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0130 : Tree := (.leaf [o29x7854])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0131 : Tree := (.split
    [o29x7757,o29x8584,o29x7792,o29x8428,o29x7801,o29x7866] q29x8f5_part_0127 q29x8f5_part_0128
    q29x8f5_part_0129 q29x8f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0132 : Tree := (.leaf [o29x8317])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0134 : Tree := (.leaf [o29x8428])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0135 : Tree := (.leaf [o29x7812,o29x8428])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0136 : Tree := (.split
    [o29x7757,o29x8584,o29x7792,o29x7854,o29x8100,o29x7801] q29x8f5_part_0132 q29x8f5_part_0133
    q29x8f5_part_0134 q29x8f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0137 : Tree := (.split [o29x8491, o29x7805, o29x8498,
    o29x8478, o29x8397, o29x8554, o29x8423, o29x7809,
   o29x8425, o29x8503, o29x8526, o29x8480, o29x8556, o29x7938, o29x7889, o29x7790, o29x7936,
   o29x7826, o29x7842, o29x8559, o29x8609, o29x8499, o29x8131, o29x8575, o29x8017, o29x8531,
   o29x8518, o29x8590, o29x8617, o29x7837, o29x8102, o29x7899, o29x7932, o29x8562, o29x8105,
   o29x8536, o29x8218] q29x8f5_part_0125 q29x8f5_part_0126 q29x8f5_part_0131 q29x8f5_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0138 : Tree := (.split [o29x7807, o29x7849, o29x7843,
    o29x7886, o29x8574, o29x7916, o29x8517, o29x8573,
   o29x8872, o29x7888, o29x7928, o29x7811, o29x7939, o29x8721, o29x8611, o29x7911, o29x8463,
   o29x7929, o29x8603, o29x8043, o29x8483, o29x7924, o29x8730, o29x8919, o29x7925, o29x8920,
   o29x7903, o29x8715, o29x8568, o29x8616, o29x7913, o29x8612, o29x7919, o29x8467, o29x8877,
   o29x8888, o29x8177, o29x8903, o29x8695, o29x8194, o29x8195, o29x8035, o29x8921, o29x8551,
   o29x8890, o29x8722, o29x8056, o29x8411, o29x7941, o29x8922, o29x8731, o29x7839, o29x8210,
   o29x8923, o29x8924, o29x8039, o29x8567, o29x8602, o29x7920, o29x8050, o29x8620, o29x8610,
   o29x8732, o29x8893] q29x8f5_part_0078 q29x8f5_part_0099 q29x8f5_part_0120 q29x8f5_part_0137)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0139 : Tree := (.leaf [o29x7558, o29x8302, o29x8315,
    o29x8382, o29x7619, o29x8749, o29x7923,
   o29x7924, o29x7703, o29x8782, o29x8055, o29x8273, o29x8729, o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0140 : Tree := (.leaf [o29x8302, o29x8315, o29x7848,
    o29x8382, o29x8526, o29x8749, o29x7923, o29x8273,
   o29x8729, o29x8907, o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0141 : Tree := (.leaf
    [o29x8491,o29x7805,o29x8526,o29x7790,o29x8531,o29x8924])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0142 : Tree := (.leaf
    [o29x8302,o29x8315,o29x7805,o29x8424,o29x8526,o29x8749,o29x8907])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0143 : Tree := (.split [o29x8317, o29x7651, o29x8517,
    o29x8901, o29x7842, o29x8176,
   o29x8483, o29x8887, o29x8369, o29x8029, o29x8101, o29x8878, o29x8879, o29x8695, o29x8549,
   o29x8929, o29x8906, o29x8927, o29x8787, o29x8310, o29x8216, o29x8032, o29x8918, o29x8935,
   o29x8200] q29x8f5_part_0139 q29x8f5_part_0140 q29x8f5_part_0141 q29x8f5_part_0142)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0144 : Tree := (.leaf [o29x8317, o29x8483, o29x8549,
    o29x8032, o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0145 : Tree := (.leaf [o29x8317,o29x8110])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0146 : Tree := (.leaf
    [o29x8317,o29x8424,o29x8483,o29x8549,o29x8032])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0147 : Tree := (.leaf [o29x8424,o29x8549,o29x7781])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0148 : Tree := (.split [o29x8302, o29x8315, o29x7805,
    o29x8526, o29x8517, o29x8901, o29x8805, o29x8749,
   o29x8528, o29x8558, o29x8559, o29x8378, o29x7669, o29x8806, o29x8906, o29x8907, o29x8391,
   o29x7920] q29x8f5_part_0144 q29x8f5_part_0145 q29x8f5_part_0146 q29x8f5_part_0147)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0149 : Tree := (.leaf [o29x8317])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0150 : Tree := (.leaf [o29x8317])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0151 : Tree := (.leaf [o29x8317,o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0152 : Tree := (.leaf [o29x7988])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0153 : Tree := (.split [o29x8491, o29x7805, o29x7651,
    o29x8526, o29x8517, o29x7928, o29x7790, o29x8558,
   o29x7842, o29x8559, o29x8587, o29x7854, o29x8589, o29x8531, o29x8936] q29x8f5_part_0149
    q29x8f5_part_0150 q29x8f5_part_0151 q29x8f5_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0154 : Tree := (.leaf [o29x8517, o29x8907])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0155 : Tree := (.leaf [o29x8302,o29x8315])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0156 : Tree := (.leaf [o29x8517,o29x7790,o29x8495])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0157 : Tree := (.leaf [o29x8495])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0158 : Tree := (.split [o29x8491, o29x7805, o29x8424,
    o29x8526, o29x7928, o29x8749, o29x8558, o29x7842,
   o29x8559, o29x7854, o29x8589, o29x7962, o29x8596] q29x8f5_part_0154 q29x8f5_part_0155
    q29x8f5_part_0156 q29x8f5_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0159 : Tree := (.split [o29x7646, o29x7807, o29x7849,
    o29x7806, o29x7843, o29x8684,
   o29x8573, o29x8872, o29x7888, o29x7811, o29x8810, o29x7939, o29x8721, o29x8611, o29x7724,
   o29x8609, o29x8131, o29x8191, o29x7878, o29x8762, o29x8192, o29x7913, o29x8130, o29x7919,
   o29x8897, o29x8764, o29x8698, o29x8802, o29x8922, o29x8731, o29x8201, o29x8914, o29x8225,
   o29x8807, o29x8567, o29x8898, o29x8766, o29x8182, o29x8218, o29x8770, o29x8899, o29x8051,
   o29x8226, o29x8187] q29x8f5_part_0143 q29x8f5_part_0148 q29x8f5_part_0153 q29x8f5_part_0158)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0160 : Tree := (.leaf [o29x7843, o29x8329, o29x8331,
    o29x8916])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0161 : Tree := (.leaf
    [o29x8329,o29x8331,o29x7973,o29x8533,o29x8118,o29x8373,o29x8916])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0162 : Tree := (.leaf
    [o29x7843,o29x8872,o29x7811,o29x7977,o29x8715,o29x8533,o29x8922,o29x8916])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0163 : Tree := (.leaf
    [o29x7841,o29x7977,o29x7973,o29x8533,o29x8118,o29x8373])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0164 : Tree := (.split [o29x8302, o29x8315, o29x7700,
    o29x8901,
   o29x7671, o29x8618, o29x8762, o29x8698, o29x8906, o29x8907, o29x8910, o29x8110, o29x8918]
    q29x8f5_part_0160 q29x8f5_part_0161 q29x8f5_part_0162 q29x8f5_part_0163)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0165 : Tree := (.leaf [o29x8901,
   o29x8331, o29x8698])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0166 : Tree := (.leaf [o29x8381,o29x8901,o29x8331,o29x7935])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0167 : Tree := (.leaf [o29x8901,o29x8698])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0169 : Tree := (.split [o29x8302, o29x8315, o29x7700,
    o29x8099, o29x8314, o29x8329, o29x7671, o29x8618,
   o29x7973, o29x8533, o29x8118, o29x8906, o29x8373, o29x7981, o29x8110] q29x8f5_part_0165
    q29x8f5_part_0166 q29x8f5_part_0167 q29x8f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0170 : Tree := (.leaf [o29x8302, o29x8315, o29x7807,
   o29x7843, o29x8684, o29x7811, o29x8906])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0171 : Tree := (.leaf
    [o29x8302,o29x8315,o29x7700,o29x7671,o29x7842,o29x7973,o29x8411,o29x8906])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0172 : Tree := (.leaf
    [o29x8491,o29x7807,o29x8684,o29x7928,o29x8225])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0173 : Tree := (.leaf
    [o29x8491,o29x7807,o29x7700,o29x8163,o29x8748,o29x8225])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0174 : Tree := (.split [o29x7849, o29x8424, o29x7841,
    o29x7977, o29x7827, o29x7763, o29x8131, o29x7854,
   o29x8589, o29x7948, o29x8762, o29x8715, o29x7919, o29x8533, o29x8118, o29x8695, o29x8698,
   o29x8922, o29x8596, o29x8567, o29x7781, o29x8370] q29x8f5_part_0170 q29x8f5_part_0171
    q29x8f5_part_0172 q29x8f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0175 : Tree := (.leaf [o29x7827])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0176 : Tree := (.leaf [o29x8762])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0177 : Tree := (.leaf [o29x8491])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0178 : Tree := (.leaf [o29x7850,o29x7827,o29x8795])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0179 : Tree := (.split [o29x8302, o29x8315, o29x7700,
    o29x8477, o29x7893, o29x8424, o29x7763, o29x7854,
   o29x8715, o29x7973, o29x8533, o29x8118, o29x8698] q29x8f5_part_0175 q29x8f5_part_0176
    q29x8f5_part_0177 q29x8f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0180 : Tree := (.split [o29x7805, o29x7646, o29x7806,
    o29x8506, o29x8526, o29x7888, o29x8810, o29x8805,
   o29x7939, o29x8721, o29x8749, o29x7830, o29x8558, o29x8098, o29x8559, o29x7724, o29x8529,
   o29x8191, o29x8378, o29x7831, o29x8560, o29x7855, o29x7902, o29x7878, o29x8516, o29x8887,
   o29x8806, o29x8818, o29x8103, o29x8130, o29x8104, o29x8897, o29x8903, o29x8712, o29x8549,
   o29x8627, o29x8120, o29x8802, o29x8639, o29x7962, o29x8563, o29x8787, o29x8391, o29x8565,
   o29x7980, o29x8770, o29x8788, o29x8809] q29x8f5_part_0164 q29x8f5_part_0169 q29x8f5_part_0174
    q29x8f5_part_0179)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0181 : Tree := (.leaf [o29x7646, o29x8423, o29x8517,
    o29x8603])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0182 : Tree := (.leaf [o29x8749,o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0183 : Tree := (.leaf [o29x8749])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0184 : Tree := (.leaf [o29x8423,o29x8532,o29x8453])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0185 : Tree := (.leaf [o29x8749,o29x8453,o29x7865])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0186 : Tree := (.split [o29x7646,o29x8398,o29x7962]
    q29x8f5_part_0182 q29x8f5_part_0183 q29x8f5_part_0184 q29x8f5_part_0185)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0188 : Tree := (.leaf [o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0189 : Tree := (.leaf [o29x7812,o29x8428])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0190 : Tree := (.leaf [o29x7812])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0191 : Tree := (.split
    [o29x8423,o29x7825,o29x8499,o29x8603,o29x8532,o29x8497] q29x8f5_part_0187 q29x8f5_part_0188
    q29x8f5_part_0189 q29x8f5_part_0190)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0192 : Tree := (.leaf [o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0193 : Tree := (.leaf [o29x7646])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0194 : Tree := (.leaf [o29x8499])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0195 : Tree := (.leaf [o29x7974,o29x8748])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0196 : Tree := (.split
    [o29x8423,o29x7825,o29x7812,o29x8532,o29x8453,o29x8497] q29x8f5_part_0192 q29x8f5_part_0193
    q29x8f5_part_0194 q29x8f5_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0197 : Tree := (.split [o29x8491, o29x7805, o29x7807,
    o29x7849, o29x7806, o29x7843, o29x8424, o29x7757,
   o29x7850, o29x8684, o29x8526, o29x8573, o29x7928, o29x7811, o29x7790, o29x7939, o29x8558,
   o29x7842, o29x8559, o29x7827, o29x7724, o29x7763, o29x8131, o29x8575, o29x7854, o29x8495,
   o29x8017, o29x8531, o29x7878, o29x8568, o29x7913, o29x7919, o29x8549, o29x8890, o29x8572,
   o29x8937, o29x8567] q29x8f5_part_0181 q29x8f5_part_0186 q29x8f5_part_0191 q29x8f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0198 : Tree := (.leaf [o29x8398])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0199 : Tree := (.leaf [o29x7700])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0200 : Tree := (.leaf [o29x7954])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0201 : Tree := (.leaf [o29x8398,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0202 : Tree := (.split [o29x7646, o29x7807, o29x8684,
    o29x7841, o29x8810, o29x7939,
   o29x8225, o29x8567] q29x8f5_part_0198 q29x8f5_part_0199 q29x8f5_part_0200 q29x8f5_part_0201)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0203 : Tree := (.leaf [o29x7841,o29x8163,o29x7919])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0204 : Tree := (.leaf [o29x7841,o29x7808,o29x8163,o29x8523])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0205 : Tree := (.leaf [o29x7807,o29x8398,o29x8017])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0206 : Tree := (.leaf [o29x7754,o29x7841,o29x8163,o29x8523])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0207 : Tree := (.split [o29x7646,o29x7700,o29x7939]
    q29x8f5_part_0203 q29x8f5_part_0204 q29x8f5_part_0205 q29x8f5_part_0206)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0208 : Tree := (.leaf [o29x7646, o29x8573])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0209 : Tree := (.leaf [o29x7646,o29x8810,o29x7752])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0210 : Tree := (.leaf
    [o29x7754,o29x8425,o29x8573,o29x7790,o29x8568])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0211 : Tree := (.leaf [o29x7754,o29x8098,o29x7752,o29x8360])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0212 : Tree := (.split [o29x7807, o29x8684, o29x8398,
    o29x7841, o29x7722, o29x7812, o29x8017, o29x8453,
   o29x7892, o29x7865, o29x8567, o29x7875] q29x8f5_part_0208 q29x8f5_part_0209 q29x8f5_part_0210
    q29x8f5_part_0211)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0213 : Tree := (.leaf [o29x7646, o29x7700])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0214 : Tree := (.leaf [o29x7646,o29x7700])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0215 : Tree := (.leaf [o29x7812,o29x8453,o29x8567])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0216 : Tree := (.leaf [o29x7700])
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0217 : Tree := (.split [o29x7754, o29x7807, o29x8398,
    o29x7841, o29x7722, o29x8098, o29x7752, o29x8360,
   o29x7892] q29x8f5_part_0213 q29x8f5_part_0214 q29x8f5_part_0215 q29x8f5_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0218 : Tree := (.split [o29x8491, o29x7805, o29x7849,
    o29x7806, o29x8424, o29x7757, o29x7850, o29x8506,
   o29x8526, o29x7888, o29x7928, o29x7825, o29x8528, o29x8558, o29x7842, o29x8559, o29x7827,
   o29x7724, o29x8529, o29x7763, o29x8131, o29x8191, o29x7854, o29x7974, o29x8560, o29x8495,
   o29x7878, o29x8103, o29x8748, o29x8938, o29x8533, o29x8549, o29x8627, o29x8807, o29x8565,
   o29x8497, o29x7980] q29x8f5_part_0202 q29x8f5_part_0207 q29x8f5_part_0212 q29x8f5_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0219 : Tree := (.split [o29x8498, o29x8478, o29x8554,
    o29x7886, o29x8574, o29x8503, o29x8555, o29x8480,
   o29x7887, o29x8556, o29x8125, o29x8527, o29x8557, o29x7890, o29x7936, o29x8190, o29x8801,
   o29x8100, o29x7814, o29x8043, o29x8205, o29x8730, o29x8779, o29x8931, o29x8102, o29x7903,
   o29x8616, o29x7972, o29x8220, o29x8824, o29x8913, o29x8783, o29x8716, o29x8561, o29x8132,
   o29x7941, o29x8562, o29x8105, o29x8210, o29x8536, o29x8206, o29x8932, o29x8564, o29x8186,
   o29x8062, o29x8602, o29x7944, o29x8196, o29x8650, o29x8221, o29x8708, o29x8106, o29x8885,
   o29x8909, o29x8566, o29x7933, o29x8933, o29x8934, o29x8202, o29x7926, o29x8223, o29x8224,
   o29x8893, o29x8214] q29x8f5_part_0159 q29x8f5_part_0180 q29x8f5_part_0197 q29x8f5_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x8f5_part_0220 : Tree := (.split [] q29x8f5_part_0028 q29x8f5_part_0057
    q29x8f5_part_0138 q29x8f5_part_0219)

/-- Generated certificate tree. -/
noncomputable def q29x8f5 : Tree := q29x8f5_part_0220
theorem okq29x8f5 : (covered 29 dirs29 (4, 0, 4) (0, 0, -1) (1, 1, 0) q29x8f5 |||
  (sunMask% [
      "8004z54/440432z32/219z16/844z23/6400000092z220/404z58/8z27/4z163/1z55/8z485/48",
      "4az43/4250000000250000000005001z139/4z131/808z20/8080000010000002z35/104000000",
      "0040210080248z24/240043z28/580000402z68/c084604220422z19/2200000008z187/1z18/1",
      "z74/2z304/101z38/11000000200004z375/625z52/11284a00000028008z179/284z10/2z169/",
      "202z45/1z90/60420021102z21/1100000004z542/8z471/c0212cz10/10084b0084bz32/96000",
      "00000160064z72/3z30/8z289/808z20/1z57/46021318084cz14/2021301098z23/9800000060",
      "8z306/80881z117/2z585/189z54/4a020000000a002z93/12000000008z22/8111z53/2z21/44",
      "0000001z224/40311z15/101808z37/1018880c44z22/4444400001z13/888z59/2z21/4400000",
      "01z129/1091z56/22z14/1000000020000000140109b440001bz12/daz50/4z14/24000002c1a0",
      "1000280003c880001c800000000205e4z45/42z21/40001064908z338/2022z63/88z14/400000",
      "008z11/2038z13/200009c00000000084ez53/2700000000070034a000050200005z12/28z75/8",
      "z26/1010000008z53/4z170/84z136/848442422z14/1088000002200000008z395/20001z594/",
      "2002928z21/24az47/1280025000028008z109/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
