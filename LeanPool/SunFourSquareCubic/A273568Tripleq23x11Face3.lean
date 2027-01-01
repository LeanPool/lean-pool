/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x11f3` for the tripleq23x11face3 case. -/
noncomputable def q23x11f3_part_0000 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0001 : Tree := (.leaf [o23x7895])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0002 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0003 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0004 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0005 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0006 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0007 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0008 : Tree := (.leaf [o23x7914, o23x7820, o23x7999,
    o23x7968, o23x7855, o23x8265, o23x8266, o23x8267,
   o23x8182, o23x7978, o23x7103])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0009 : Tree := (.split [o23x8094, o23x8151, o23x6911,
    o23x7965, o23x7897, o23x7066, o23x6785, o23x8180,
   o23x6808, o23x6758, o23x6848, o23x8012, o23x8152, o23x6730, o23x8261, o23x6972, o23x6900,
   o23x8065, o23x7064, o23x8262, o23x6980, o23x6744, o23x7065, o23x8020, o23x6962, o23x8263,
   o23x6978, o23x8264] q23x11f3_part_0005 q23x11f3_part_0006 q23x11f3_part_0007 q23x11f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0010 : Tree := (.split [o23x8247, o23x6844, o23x6872,
    o23x8248, o23x6918, o23x8249, o23x6704, o23x7917,
   o23x6729, o23x7918, o23x8250, o23x6760, o23x7854, o23x8007, o23x6712, o23x8058, o23x8251,
   o23x8252, o23x6915, o23x7056, o23x8253, o23x6975, o23x8254, o23x8153, o23x8255, o23x8256,
   o23x8257, o23x7094, o23x7058, o23x8258, o23x7995, o23x7080, o23x6675, o23x8259, o23x7076,
   o23x8156, o23x7061, o23x8260] q23x11f3_part_0002 q23x11f3_part_0003 q23x11f3_part_0004
    q23x11f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0011 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0012 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0013 : Tree := (.leaf [o23x8151])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0014 : Tree := (.leaf [o23x8151,o23x6878,o23x6679,o23x7892])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0015 : Tree := (.split [o23x7906, o23x6710, o23x8247,
   o23x7818, o23x6686, o23x7007, o23x6729, o23x8256, o23x8270, o23x8267] q23x11f3_part_0011
    q23x11f3_part_0012 q23x11f3_part_0013 q23x11f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0016 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0017 : Tree := (.leaf [o23x6710, o23x7842, o23x6686,
    o23x6728])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0018 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0019 : Tree := (.leaf
    [o23x8033,o23x7842,o23x7999,o23x6807,o23x8265,o23x7094])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0020 : Tree := (.leaf
    [o23x8033,o23x7842,o23x8179,o23x8009,o23x7999,o23x6807,o23x8265])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0021 : Tree := (.split [o23x8247, o23x8151, o23x6911,
    o23x8248, o23x6918, o23x7007, o23x6729, o23x7854,
   o23x8007, o23x6785, o23x6972, o23x8065, o23x6975, o23x8266, o23x8256, o23x8267, o23x7080,
   o23x7065, o23x6962] q23x11f3_part_0017 q23x11f3_part_0018 q23x11f3_part_0019 q23x11f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0022 : Tree := (.leaf [o23x7906, o23x8033, o23x6965,
    o23x6710,
   o23x6878, o23x7892])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0023 : Tree := (.leaf [o23x6710,o23x8247,o23x6686,o23x8256])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0024 : Tree := (.leaf
    [o23x8033,o23x6965,o23x8247,o23x7999,o23x6878,o23x6807,o23x8141,o23x7080,o23x7980])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0025 : Tree := (.leaf
    [o23x8033,o23x6965,o23x6710,o23x7999,o23x6878,o23x7980])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0026 : Tree := (.split [o23x7842, o23x7843, o23x6846,
    o23x7818, o23x8151, o23x6911, o23x7007, o23x6804,
   o23x7006, o23x7042, o23x6972, o23x8065, o23x6975, o23x8266, o23x8267, o23x7046, o23x7976,
   o23x6830, o23x6794, o23x8271, o23x7872] q23x11f3_part_0022 q23x11f3_part_0023 q23x11f3_part_0024
    q23x11f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0027 : Tree := (.split [o23x8094, o23x6844, o23x7914,
    o23x6872, o23x7820, o23x7965, o23x8250, o23x6760,
   o23x7897, o23x7066, o23x7968, o23x6808, o23x6758, o23x7987, o23x7855, o23x8012, o23x7858,
   o23x8058, o23x8251, o23x6730, o23x8261, o23x8252, o23x6746, o23x6885, o23x6910, o23x6665,
   o23x6900, o23x7044, o23x8153, o23x7064, o23x8255, o23x7058, o23x8258, o23x8262, o23x6980,
   o23x8268, o23x7059, o23x6744, o23x8020, o23x8182, o23x6969, o23x7076, o23x8156, o23x7103,
   o23x7996, o23x8146, o23x8269, o23x6978, o23x8264] q23x11f3_part_0015 q23x11f3_part_0016
    q23x11f3_part_0021 q23x11f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0028 : Tree := (.split [o23x6829, o23x6703, o23x8234,
    o23x8235, o23x6979, o23x6627, o23x8236,
    o23x6775, o23x6759, o23x8083, o23x8084, o23x7919, o23x7049, o23x6860, o23x8237, o23x6906,
    o23x7050, o23x8087, o23x6756, o23x8238, o23x8239, o23x7051, o23x7827, o23x8240, o23x8241,
    o23x8242, o23x8243, o23x8244, o23x6832, o23x6753, o23x8245, o23x6708, o23x6976, o23x8246,
    o23x7053] q23x11f3_part_0000 q23x11f3_part_0001 q23x11f3_part_0010 q23x11f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0029 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0030 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0031 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0032 : Tree := (.leaf [o23x6755,o23x8250])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0033 : Tree := (.leaf
    [o23x8033,o23x8250,o23x8180,o23x6900,o23x7051,o23x7827])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0034 : Tree := (.split [o23x6829, o23x6703, o23x8247,
    o23x6784, o23x7918, o23x7880, o23x6906,
   o23x6785, o23x7986, o23x6808, o23x7055, o23x7907, o23x6769, o23x8239, o23x8286, o23x8153,
   o23x8255, o23x6737, o23x8269] q23x11f3_part_0030 q23x11f3_part_0031 q23x11f3_part_0032
    q23x11f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0035 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0036 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0037 : Tree := (.leaf [o23x8290,o23x7151,o23x8291,o23x6969])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0038 : Tree := (.leaf [o23x7893,o23x6969])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0039 : Tree := (.split [o23x6755, o23x7916, o23x7878,
    o23x8287, o23x7084, o23x6923, o23x6784, o23x7918,
   o23x8288, o23x6752, o23x8289, o23x6896] q23x11f3_part_0035 q23x11f3_part_0036 q23x11f3_part_0037
    q23x11f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0040 : Tree := (.leaf [o23x8247, o23x6923, o23x7880,
    o23x7088, o23x7924])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0041 : Tree := (.leaf [o23x6755,o23x7916,o23x7878])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0042 : Tree := (.leaf [o23x8023,o23x6939,o23x6883,o23x7090])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0043 : Tree := (.leaf [o23x6703,o23x8023])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0044 : Tree := (.split [o23x8033, o23x8287, o23x6849,
    o23x8094, o23x7084, o23x6880, o23x7937, o23x6779,
   o23x7998, o23x6784, o23x7918, o23x8209, o23x7921, o23x6823, o23x6906, o23x6785, o23x8106,
   o23x7151, o23x6969] q23x11f3_part_0040 q23x11f3_part_0041 q23x11f3_part_0042 q23x11f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0045 : Tree := (.leaf [o23x8180, o23x7055, o23x6900,
    o23x6737])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0046 : Tree := (.leaf [o23x8094,o23x7084,o23x6880])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0047 : Tree := (.leaf
    [o23x6853,o23x8023,o23x6880,o23x6779,o23x6900])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0048 : Tree := (.leaf [o23x6880,o23x6779,o23x8180,o23x6900])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0049 : Tree := (.split [o23x6829, o23x8033, o23x6703,
    o23x8247, o23x7998, o23x6784, o23x8250, o23x7880,
   o23x6906, o23x6785, o23x6808, o23x7907, o23x6769, o23x8063, o23x7085, o23x8106, o23x8153,
   o23x6969, o23x7978] q23x11f3_part_0045 q23x11f3_part_0046 q23x11f3_part_0047 q23x11f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0050 : Tree := (.split [o23x7077, o23x6844, o23x8151,
    o23x7962,
   o23x6911, o23x8235, o23x6818, o23x6704, o23x6782, o23x7919, o23x7920, o23x6804, o23x6878,
   o23x8007, o23x6712, o23x8280, o23x7079, o23x8251, o23x6919, o23x6972, o23x6714, o23x8000,
   o23x8096, o23x8253, o23x7089, o23x6975, o23x6716, o23x7923, o23x6926, o23x8281, o23x8282,
   o23x6916, o23x8283, o23x6890, o23x7927, o23x6732, o23x7094, o23x8284, o23x8156, o23x7062,
   o23x8285] q23x11f3_part_0034 q23x11f3_part_0039 q23x11f3_part_0044 q23x11f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0051 : Tree := (.leaf [o23x7121])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0052 : Tree := (.leaf [o23x7121])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0053 : Tree := (.leaf [o23x8082])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0054 : Tree := (.leaf [o23x7151])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0055 : Tree := (.split [o23x6755,
   o23x7916, o23x7878, o23x7077, o23x6897, o23x6818, o23x8290, o23x7096, o23x7918, o23x7079,
   o23x8288, o23x8291] q23x11f3_part_0051 q23x11f3_part_0052 q23x11f3_part_0053 q23x11f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0056 : Tree := (.leaf [o23x6818, o23x7079])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0057 : Tree := (.leaf [o23x8301])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0058 : Tree := (.leaf [o23x6849,o23x7937])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0059 : Tree := (.leaf [o23x6849,o23x7937])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0060 : Tree := (.split [o23x6755, o23x6685, o23x6697,
    o23x7077, o23x6938, o23x6897, o23x8290, o23x7096,
   o23x7151, o23x8288, o23x8206, o23x8300] q23x11f3_part_0056 q23x11f3_part_0057 q23x11f3_part_0058
    q23x11f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0061 : Tree := (.leaf [o23x6755])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0062 : Tree := (.leaf [o23x6755])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0063 : Tree := (.leaf [o23x6938,o23x6799])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0064 : Tree := (.leaf [o23x6755])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0065 : Tree := (.split [o23x7916, o23x6697, o23x8027,
    o23x6849, o23x8302, o23x6846, o23x8023, o23x7962,
   o23x7937, o23x8290, o23x6779, o23x8082, o23x7079, o23x8025, o23x8303, o23x8019]
    q23x11f3_part_0061 q23x11f3_part_0062 q23x11f3_part_0063 q23x11f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0066 : Tree := (.leaf [o23x6755, o23x7916, o23x7878,
    o23x8290])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0067 : Tree := (.leaf [o23x6755,o23x7916,o23x6697,o23x8290])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0068 : Tree := (.leaf
    [o23x8033,o23x6850,o23x8290,o23x6883,o23x6906])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0069 : Tree := (.leaf [o23x8033,o23x6883,o23x6906,o23x6975])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0070 : Tree := (.split [o23x6849, o23x7077, o23x6846,
    o23x8023, o23x6844, o23x7962, o23x7937, o23x6818,
   o23x6779, o23x8082, o23x7918, o23x6878, o23x7079, o23x8025, o23x8251, o23x6972, o23x8253]
    q23x11f3_part_0066 q23x11f3_part_0067 q23x11f3_part_0068 q23x11f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0071 : Tree := (.split [o23x8287, o23x8094, o23x7084,
    o23x8151, o23x6911, o23x8081, o23x6880, o23x6881,
   o23x6951, o23x6939, o23x8144, o23x6923, o23x7998, o23x6920, o23x6782, o23x6898, o23x8209,
   o23x7920, o23x7921, o23x6823, o23x8007, o23x6712, o23x8292, o23x7082, o23x7168, o23x6919,
   o23x6836, o23x6714, o23x8125, o23x7088, o23x8095, o23x8293, o23x7089, o23x8294, o23x7090,
   o23x7091, o23x7138, o23x8255, o23x7093, o23x6926, o23x8295, o23x8100, o23x8296, o23x8297,
   o23x8289, o23x7094, o23x8298, o23x7086, o23x8299, o23x6896, o23x8285] q23x11f3_part_0055
    q23x11f3_part_0060 q23x11f3_part_0065 q23x11f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0072 : Tree := (.leaf [o23x6799, o23x6822, o23x8067])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0073 : Tree := (.leaf [o23x6855,o23x7088,o23x8293])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0074 : Tree := (.leaf [o23x6855,o23x6822,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0075 : Tree := (.leaf [o23x6799,o23x6822,o23x8067])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0076 : Tree := (.split [o23x7084,
   o23x6844, o23x8144, o23x6923, o23x6972] q23x11f3_part_0072 q23x11f3_part_0073 q23x11f3_part_0074
    q23x11f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0077 : Tree := (.leaf [o23x8144,o23x7088])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0078 : Tree := (.leaf [o23x8144,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0079 : Tree := (.leaf [o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0080 : Tree := (.leaf [o23x6822,o23x8144,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0081 : Tree := (.split [o23x6855,o23x6850,o23x7084,o23x8290]
    q23x11f3_part_0077 q23x11f3_part_0078 q23x11f3_part_0079 q23x11f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0085 : Tree := (.leaf [o23x8037])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0086 : Tree := (.split
    [o23x6855,o23x6850,o23x7084,o23x6822,o23x7997,o23x7999,o23x8093] q23x11f3_part_0082
    q23x11f3_part_0083 q23x11f3_part_0084 q23x11f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0087 : Tree := (.leaf [o23x7084,
   o23x6972])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0088 : Tree := (.leaf [o23x6855,o23x7084,o23x6923,o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0089 : Tree := (.leaf [o23x6855,o23x6850,o23x7084,o23x8093])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0090 : Tree := (.leaf [o23x6850,o23x6972])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0091 : Tree := (.split [o23x6799, o23x6822, o23x7997,
    o23x8144, o23x7999, o23x8121, o23x8067] q23x11f3_part_0087 q23x11f3_part_0088 q23x11f3_part_0089
    q23x11f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0092 : Tree := (.split [o23x6853, o23x8033, o23x6879,
    o23x8094, o23x6846, o23x8023, o23x7962, o23x6911,
   o23x8060, o23x8081, o23x6880, o23x6881, o23x7937, o23x8304, o23x6818, o23x6779, o23x8082,
   o23x7998, o23x6920, o23x6883, o23x8083, o23x6898, o23x8085, o23x6904, o23x7921, o23x6823,
   o23x7099, o23x6835, o23x6906, o23x8292, o23x6919, o23x8063, o23x7085, o23x8095, o23x8253,
   o23x7089, o23x7090, o23x6828, o23x6926, o23x8100, o23x6890, o23x7994] q23x11f3_part_0076
    q23x11f3_part_0081 q23x11f3_part_0086 q23x11f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0093 : Tree := (.leaf [o23x6829, o23x8247, o23x8054])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0094 : Tree := (.leaf [o23x8094,o23x6883,o23x7921,o23x7151])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0095 : Tree := (.leaf [o23x8054,o23x7151,o23x6916,o23x6958])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0096 : Tree := (.leaf [o23x6829,o23x8054])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0097 : Tree := (.split [o23x6703, o23x8250, o23x6769,
    o23x6900, o23x6975, o23x8156] q23x11f3_part_0093 q23x11f3_part_0094 q23x11f3_part_0095
    q23x11f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0098 : Tree := (.leaf [o23x6703,o23x6975])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0099 : Tree := (.leaf [o23x7084,o23x6975,o23x7090,o23x8307])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0100 : Tree := (.leaf [o23x6799,o23x7099,o23x8121])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0101 : Tree := (.leaf
    [o23x6703,o23x8121,o23x8054,o23x6900,o23x6975])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0102 : Tree := (.split
    [o23x8094,o23x6883,o23x7921,o23x6919,o23x7151,o23x8306] q23x11f3_part_0098 q23x11f3_part_0099
    q23x11f3_part_0100 q23x11f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0103 : Tree := (.leaf [o23x6703, o23x8156])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0104 : Tree := (.leaf [o23x8304,o23x7099,o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0105 : Tree := (.leaf [o23x7999,o23x7099,o23x6919])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0106 : Tree := (.leaf [o23x6703,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0107 : Tree := (.split [o23x8094, o23x8082, o23x6883,
    o23x8121, o23x8054, o23x6900, o23x6916, o23x8075] q23x11f3_part_0103 q23x11f3_part_0104
    q23x11f3_part_0105 q23x11f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0108 : Tree := (.leaf [o23x6829, o23x6850,
   o23x6769])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0109 : Tree := (.leaf [o23x8082,o23x6975,o23x6916])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0110 : Tree := (.leaf [o23x6850,o23x8082])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0111 : Tree := (.leaf [o23x6850,o23x8082,o23x6975])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0112 : Tree := (.split [o23x6703, o23x8009, o23x6883,
    o23x8054, o23x6900, o23x8156] q23x11f3_part_0108 q23x11f3_part_0109 q23x11f3_part_0110
    q23x11f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0113 : Tree := (.split [o23x6853, o23x8033, o23x6879,
    o23x8023, o23x6844, o23x8151, o23x7962, o23x6911,
   o23x8060, o23x6880, o23x6822, o23x6881, o23x7936, o23x7937, o23x6818, o23x6831, o23x6779,
   o23x8144, o23x7998, o23x6782, o23x8084, o23x6878, o23x8007, o23x6906, o23x6807, o23x6785,
   o23x8099, o23x6972, o23x8063, o23x8078, o23x8000, o23x7085, o23x8096, o23x8106, o23x6926,
   o23x8281, o23x6875, o23x6890, o23x8067, o23x6969, o23x6952, o23x8305, o23x7978, o23x7100,
   o23x6795] q23x11f3_part_0097 q23x11f3_part_0102 q23x11f3_part_0107 q23x11f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0114 : Tree := (.split [o23x8036, o23x6747, o23x8022,
    o23x6741, o23x8059, o23x7069, o23x8248, o23x6833,
   o23x8061, o23x8102, o23x7917, o23x6912, o23x7054, o23x8071, o23x6914, o23x7070, o23x7038,
   o23x8010, o23x8087, o23x6848, o23x7922, o23x7071, o23x8272, o23x8273, o23x8261, o23x8252,
   o23x6886, o23x7992, o23x8014, o23x8088, o23x8015, o23x8274, o23x6967, o23x7072, o23x8275,
   o23x7157, o23x8276, o23x8277, o23x7073, o23x8079, o23x8103, o23x7075, o23x6928, o23x7076,
   o23x8278, o23x6917, o23x8279, o23x8133] q23x11f3_part_0050 q23x11f3_part_0071 q23x11f3_part_0092
    q23x11f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0115 : Tree := (.leaf [o23x7818,
   o23x7820, o23x8244, o23x7872])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0116 : Tree := (.leaf [o23x7818,o23x7820,o23x8244,o23x7872])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0117 : Tree := (.leaf [o23x6847])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0118 : Tree := (.leaf [o23x6710])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0119 : Tree := (.split [o23x6965, o23x7842,
   o23x6647, o23x6878, o23x7066, o23x7867, o23x7051, o23x7044, o23x8158] q23x11f3_part_0115
    q23x11f3_part_0116 q23x11f3_part_0117 q23x11f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0120 : Tree := (.leaf [o23x6965, o23x7897, o23x7066,
   o23x7080, o23x8244])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0121 : Tree := (.leaf
    [o23x7007,o23x7897,o23x7066,o23x7080,o23x8244])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0122 : Tree := (.leaf [o23x6878,o23x7080])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0123 : Tree := (.leaf [o23x6965,o23x6878,o23x7066,o23x8158])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0124 : Tree := (.split [o23x7842, o23x8234, o23x8247,
    o23x8309, o23x7051] q23x11f3_part_0120 q23x11f3_part_0121 q23x11f3_part_0122 q23x11f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0125 : Tree := (.leaf [o23x6965, o23x7842, o23x8234])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0126 : Tree := (.leaf [o23x8022,o23x8234,o23x8247])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0127 : Tree := (.leaf [o23x8022,o23x6833,o23x8310,o23x8311])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0128 : Tree := (.leaf
    [o23x7842,o23x8022,o23x8234,o23x6823,o23x8310])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0129 : Tree := (.split [o23x8036, o23x7962, o23x6878,
    o23x6847, o23x8265, o23x7051, o23x8140, o23x8277,
   o23x8158] q23x11f3_part_0125 q23x11f3_part_0126 q23x11f3_part_0127 q23x11f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0131 : Tree := (.leaf [o23x7051])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0134 : Tree := (.split
    [o23x6965,o23x6710,o23x7842,o23x6647,o23x6878,o23x6820,o23x7867] q23x11f3_part_0130
    q23x11f3_part_0131 q23x11f3_part_0132 q23x11f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0135 : Tree := (.split [o23x8033, o23x6846, o23x7914,
    o23x8235, o23x6872, o23x6757, o23x7965, o23x8144,
   o23x8009, o23x6775, o23x8250, o23x7999, o23x7049, o23x7006, o23x8308, o23x7042, o23x7050,
   o23x7968, o23x6758, o23x7855, o23x6848, o23x8012, o23x6715, o23x8155, o23x8065, o23x6974,
   o23x8266, o23x8141, o23x8240, o23x7101, o23x8267, o23x7046, o23x7955, o23x6969, o23x8043,
   o23x8245, o23x8145, o23x7103, o23x7980, o23x6976, o23x8246] q23x11f3_part_0119 q23x11f3_part_0124
    q23x11f3_part_0129 q23x11f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0136 : Tree := (.leaf [o23x7914, o23x7066, o23x7968,
    o23x7855, o23x8267])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0137 : Tree := (.leaf [o23x7918,o23x8010,o23x8259])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0138 : Tree := (.leaf [o23x6782,o23x8277,o23x6928])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0139 : Tree := (.leaf [o23x6846,o23x7914,o23x8009,o23x8267])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0140 : Tree := (.split [o23x8033, o23x8234, o23x6757,
    o23x8236, o23x7999, o23x7055, o23x6758, o23x8012, o23x6713,
   o23x7051, o23x6969] q23x11f3_part_0136 q23x11f3_part_0137 q23x11f3_part_0138 q23x11f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0141 : Tree := (.leaf [o23x8234, o23x8236, o23x8020])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0142 : Tree := (.leaf [o23x6695])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0143 : Tree := (.leaf
    [o23x8033,o23x6833,o23x7920,o23x7089,o23x8294,o23x8277,o23x6969])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0144 : Tree := (.leaf [o23x8033,o23x6833,o23x8277,o23x6969])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0145 : Tree := (.split [o23x7077, o23x8059, o23x8061,
    o23x6775, o23x6782, o23x7918, o23x7880, o23x8010,
   o23x7055, o23x7907, o23x7051, o23x7827, o23x8286, o23x7052, o23x7104, o23x6928, o23x7062]
    q23x11f3_part_0141 q23x11f3_part_0142 q23x11f3_part_0143 q23x11f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0146 : Tree := (.leaf [o23x7880, o23x8012,
   o23x7051, o23x8286])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0147 : Tree := (.leaf
    [o23x7077,o23x7880,o23x7920,o23x7055,o23x7085,o23x7089])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0148 : Tree := (.leaf
    [o23x6779,o23x8063,o23x7992,o23x7089,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0149 : Tree := (.leaf
    [o23x6757,o23x8009,o23x8012,o23x7085,o23x7992,o23x8054,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0150 : Tree := (.split [o23x8033, o23x6879, o23x8059,
    o23x6831, o23x6833, o23x8061, o23x6782, o23x8010,
   o23x7907, o23x6974, o23x8294, o23x8079, o23x6969, o23x6928] q23x11f3_part_0146 q23x11f3_part_0147
    q23x11f3_part_0148 q23x11f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0151 : Tree := (.leaf [o23x6846, o23x7968, o23x6758,
   o23x8267, o23x8310])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0152 : Tree := (.leaf
    [o23x6833,o23x7880,o23x7907,o23x6758,o23x8267,o23x6928])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0153 : Tree := (.leaf
    [o23x6846,o23x7085,o23x8106,o23x8267,o23x8034,o23x8310,o23x6928,o23x8158])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0154 : Tree := (.leaf
    [o23x6846,o23x7968,o23x6758,o23x8267,o23x8034,o23x8310,o23x8158])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0155 : Tree := (.split [o23x8033, o23x6757, o23x6831,
    o23x8009, o23x6782, o23x7999, o23x8012, o23x6974,
   o23x7051, o23x8277, o23x6969, o23x8043, o23x6976] q23x11f3_part_0151 q23x11f3_part_0152
    q23x11f3_part_0153 q23x11f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0156 : Tree := (.split [o23x8036, o23x8022, o23x6741,
    o23x8247, o23x7962, o23x8235, o23x6872, o23x8248,
   o23x8144, o23x7917, o23x7919, o23x8250, o23x6878, o23x8309, o23x8180, o23x6848, o23x8152,
   o23x8265, o23x8272, o23x6769, o23x8239, o23x7067, o23x6737, o23x7978, o23x8246]
    q23x11f3_part_0140 q23x11f3_part_0145 q23x11f3_part_0150 q23x11f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0157 : Tree := (.leaf [o23x8247, o23x6758, o23x7051,
   o23x8158])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0158 : Tree := (.leaf
    [o23x8247,o23x8312,o23x6952,o23x6928,o23x7100])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0159 : Tree := (.leaf
    [o23x8247,o23x7997,o23x8057,o23x6711,o23x8312,o23x6952])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0160 : Tree := (.leaf
    [o23x6816,o23x7006,o23x6823,o23x6711,o23x8147,o23x8158])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0161 : Tree := (.split [o23x6846, o23x6872, o23x7917,
    o23x8250, o23x7999,
   o23x8012, o23x6769, o23x7059, o23x8043, o23x6976] q23x11f3_part_0157 q23x11f3_part_0158
    q23x11f3_part_0159 q23x11f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0162 : Tree := (.leaf [o23x8247, o23x7999, o23x7907,
   o23x8043])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0163 : Tree := (.leaf [o23x6853,o23x8023,o23x7089,o23x8079])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0164 : Tree := (.leaf [o23x6853,o23x8023,o23x6883,o23x6711])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0165 : Tree := (.leaf
    [o23x6853,o23x8023,o23x8247,o23x6883,o23x7999])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0166 : Tree := (.split [o23x8059, o23x6872, o23x6779,
    o23x8061, o23x7917, o23x7054, o23x8250, o23x7079,
   o23x7922, o23x7992, o23x6952, o23x6928, o23x7100] q23x11f3_part_0162 q23x11f3_part_0163
    q23x11f3_part_0164 q23x11f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0167 : Tree := (.leaf [o23x8250])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0168 : Tree := (.leaf [o23x8250])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0169 : Tree := (.leaf [o23x8103])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0170 : Tree := (.leaf [o23x6902])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0171 : Tree := (.split
    [o23x6853,o23x6816,o23x6850,o23x6779,o23x6883] q23x11f3_part_0167 q23x11f3_part_0168
    q23x11f3_part_0169 q23x11f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0172 : Tree := (.leaf [o23x8250])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0173 : Tree := (.leaf [o23x6853,o23x8250])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0174 : Tree := (.leaf [o23x6853,o23x8250])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0175 : Tree := (.leaf [o23x6853,o23x8250])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0176 : Tree := (.split [o23x6816, o23x6850, o23x6883,
    o23x6823, o23x8012, o23x6711, o23x8030, o23x6902,
   o23x8101, o23x8043] q23x11f3_part_0172 q23x11f3_part_0173 q23x11f3_part_0174 q23x11f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0177 : Tree := (.split [o23x8033, o23x8036, o23x8022,
    o23x6879, o23x6741, o23x7962, o23x6757, o23x6831,
   o23x8248, o23x6833, o23x8144, o23x8009, o23x6782, o23x6878, o23x6847, o23x8180, o23x6848,
   o23x8152, o23x8265, o23x6773, o23x7085, o23x8054, o23x8098, o23x6974, o23x8106, o23x8034,
   o23x8310, o23x6969, o23x8311] q23x11f3_part_0161 q23x11f3_part_0166 q23x11f3_part_0171
    q23x11f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0178 : Tree := (.leaf [o23x6647])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0179 : Tree := (.leaf [o23x6647])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0180 : Tree := (.leaf [o23x8022,o23x6749])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0181 : Tree := (.leaf [o23x6647])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0182 : Tree := (.split [o23x6965, o23x7842, o23x7964,
    o23x6827, o23x7968, o23x6758, o23x8155,
   o23x7867, o23x7886] q23x11f3_part_0178 q23x11f3_part_0179 q23x11f3_part_0180 q23x11f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0183 : Tree := (.leaf [o23x7842, o23x7964])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0185 : Tree := (.leaf [o23x6816,o23x6773,o23x8106])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0186 : Tree := (.leaf [o23x7964,o23x6749])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0187 : Tree := (.split [o23x8022, o23x7914, o23x6758,
    o23x6848, o23x8140, o23x8240, o23x8267, o23x8034,
   o23x8310, o23x8311] q23x11f3_part_0183 q23x11f3_part_0184 q23x11f3_part_0185 q23x11f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0188 : Tree := (.leaf [o23x7964, o23x6758])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0189 : Tree := (.leaf [o23x6758,o23x8106])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0190 : Tree := (.leaf [o23x6850,o23x6883])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0191 : Tree := (.leaf [o23x7964,o23x8057,o23x6955,o23x8106])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0192 : Tree := (.split [o23x6816, o23x8022, o23x6827,
    o23x6749, o23x7085, o23x8140, o23x8157, o23x8034] q23x11f3_part_0188 q23x11f3_part_0189
    q23x11f3_part_0190 q23x11f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0193 : Tree := (.leaf
    [o23x6965,o23x6816,o23x8022,o23x7964,o23x6827,o23x6749,o23x6758,o23x7867,o23x7886])
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0194 : Tree := (.split [o23x8033, o23x6710, o23x6846,
    o23x6741, o23x7962, o23x6954, o23x6872, o23x6757,
   o23x7997, o23x8144, o23x8009, o23x6775, o23x8250, o23x7999, o23x7006, o23x6878, o23x6823,
   o23x6847, o23x8180, o23x8012, o23x8152, o23x8265, o23x6711, o23x6715, o23x6974, o23x8277,
   o23x7059, o23x6969, o23x6952, o23x8043, o23x8145, o23x8313, o23x7103, o23x6976, o23x8147,
   o23x8158] q23x11f3_part_0182 q23x11f3_part_0187 q23x11f3_part_0192 q23x11f3_part_0193)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0195 : Tree := (.split [o23x6829, o23x6703, o23x6844,
    o23x8151, o23x6911, o23x8060, o23x8084, o23x6804,
   o23x6760, o23x8237, o23x8007, o23x6906, o23x6807, o23x6785, o23x8280, o23x7986, o23x6808,
   o23x8058, o23x8251, o23x8261, o23x8099, o23x6972, o23x8078, o23x8000, o23x6886, o23x8096,
   o23x6900, o23x6975, o23x8153, o23x8255, o23x7094, o23x7058, o23x8258, o23x7995, o23x6744,
   o23x7065, o23x8271, o23x6895, o23x7076, o23x8278, o23x8156, o23x6971, o23x8269, o23x7961]
    q23x11f3_part_0135 q23x11f3_part_0156 q23x11f3_part_0177 q23x11f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x11f3_part_0196 : Tree := (.split [] q23x11f3_part_0028
    q23x11f3_part_0029 q23x11f3_part_0114 q23x11f3_part_0195)

/-- Generated certificate tree. -/
noncomputable def q23x11f3 : Tree := q23x11f3_part_0196
theorem okq23x11f3 : (covered 23 dirs23 (5, 3, 3) (0, -1, 0) (1, 0, 1) q23x11f3 |||
  (sunMask% [
      "4z164/1z37/4000004z24/14z35/24000a04z162/11z17/ez17/1c00000c1z390/800083000000",
      "00020800460000004z31/85000000088z13/200002200008z35/21z31/4z46/4z58/4z41/10200",
      "0000021z21/8000000508000002000002z126/40800004z127/18z14/1004z37/2z11/4z22/100",
      "0004z307/8a08202z25/404z43/8z51/64a00000000165012800021014z47/2000000100020800",
      "801z69/2z128/1z11/8000008z50/10000008z67/1z48/28z15/8z86/400010002z36/2z69/401",
      "000000011z11/8z120/2z382/1z16/240000000001z783/104z279/2z619/4022z15/480084004",
      "00000800002z11/8z85/11001008008z17/2z46/1001z12/808z14/2z33/22z133/3001z16/400",
      "00002z62/a084z19/108z11/1z13/22z60/404z69/6z64/1z67/480180000001003z13/18z32/8",
      "0000008z72/8z64/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
