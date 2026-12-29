/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs
public import LeanPool.SunFourSquareCubic.A273568Field29

/-! # Rotation certificate entries -/

@[expose] public section

namespace Sun273568.Triples

open Sun273568.Field

/-- Rotation entry 7800 in the three-prime certificates modulo 29. -/
noncomputable def o29x7800 : Panels.Entry := ⟨((79,-122,410),(-70,-415,-110),(-422,46,95)),2,4,6⟩
/-- Rotation entry 7801 in the three-prime certificates modulo 29. -/
noncomputable def o29x7801 : Panels.Entry :=
  ⟨((-385,-70,190),(-14,-398,-175),(-202,161,-350)),2,4,24⟩
/-- Rotation entry 7802 in the three-prime certificates modulo 29. -/
noncomputable def o29x7802 : Panels.Entry := ⟨((95,310,290),(334,-238,145),(262,191,-290)),3,1,4⟩
/-- Rotation entry 7803 in the three-prime certificates modulo 29. -/
noncomputable def o29x7803 : Panels.Entry := ⟨((-145,-290,290),(-406,58,-145),(-58,319,290)),3,4,0⟩
/-- Rotation entry 7804 in the three-prime certificates modulo 29. -/
noncomputable def o29x7804 : Panels.Entry := ⟨((305,290,110),(-10,-145,410),(-310,290,95)),1,0,3⟩
/-- Rotation entry 7805 in the three-prime certificates modulo 29. -/
noncomputable def o29x7805 : Panels.Entry := ⟨((-435,0,0),(0,-261,348),(0,-348,-261)),0,6,0⟩
/-- Rotation entry 7806 in the three-prime certificates modulo 29. -/
noncomputable def o29x7806 : Panels.Entry := ⟨((-315,0,-300),(0,435,0),(-300,0,315)),0,0,2⟩
/-- Rotation entry 7807 in the three-prime certificates modulo 29. -/
noncomputable def o29x7807 : Panels.Entry := ⟨((-145,290,-290),(58,319,290),(-406,-58,145)),2,1,0⟩
/-- Rotation entry 7808 in the three-prime certificates modulo 29. -/
noncomputable def o29x7808 : Panels.Entry := ⟨((-333,-144,240),(240,45,360),(144,-408,-45)),0,1,21⟩
/-- Rotation entry 7809 in the three-prime certificates modulo 29. -/
noncomputable def o29x7809 : Panels.Entry :=
  ⟨((-315,-240,-180),(240,-45,-360),(-180,360,-165)),0,0,28⟩
/-- Rotation entry 7810 in the three-prime certificates modulo 29. -/
noncomputable def o29x7810 : Panels.Entry := ⟨((-305,10,-310),(290,-145,-290),(110,410,-95)),2,0,17⟩
/-- Rotation entry 7811 in the three-prime certificates modulo 29. -/
noncomputable def o29x7811 : Panels.Entry := ⟨((-175,250,-310),(190,350,175),(-350,65,250)),3,0,13⟩
/-- Rotation entry 7812 in the three-prime certificates modulo 29. -/
noncomputable def o29x7812 : Panels.Entry :=
  ⟨((-219,-360,108),(108,-180,-381),(-360,165,-180)),0,2,5⟩
/-- Rotation entry 7813 in the three-prime certificates modulo 29. -/
noncomputable def o29x7813 : Panels.Entry := ⟨((-189,300,252),(348,0,261),(-180,-315,240)),0,3,18⟩
/-- Rotation entry 7814 in the three-prime certificates modulo 29. -/
noncomputable def o29x7814 : Panels.Entry := ⟨((-243,24,-360),(-24,432,45),(-360,-45,240)),0,4,14⟩
/-- Rotation entry 7815 in the three-prime certificates modulo 29. -/
noncomputable def o29x7815 : Panels.Entry :=
  ⟨((-315,-180,-240),(288,-84,-315),(-84,387,-180)),0,4,26⟩
/-- Rotation entry 7816 in the three-prime certificates modulo 29. -/
noncomputable def o29x7816 : Panels.Entry :=
  ⟨((-175,-310,-250),(-58,290,-319),(-394,95,158)),1,2,16⟩
/-- Rotation entry 7817 in the three-prime certificates modulo 29. -/
noncomputable def o29x7817 : Panels.Entry := ⟨((-143,250,-326),(26,350,257),(-410,-65,130)),1,3,17⟩
/-- Rotation entry 7818 in the three-prime certificates modulo 29. -/
noncomputable def o29x7818 : Panels.Entry :=
  ⟨((-175,-310,250),(166,-305,-262),(-362,10,-241)),2,2,15⟩
/-- Rotation entry 7819 in the three-prime certificates modulo 29. -/
noncomputable def o29x7819 : Panels.Entry := ⟨((-305,-242,194),(110,170,385),(-290,319,-58)),2,5,16⟩
/-- Rotation entry 7820 in the three-prime certificates modulo 29. -/
noncomputable def o29x7820 : Panels.Entry := ⟨((-415,130,-10),(98,289,-310),(86,298,305)),3,1,12⟩
/-- Rotation entry 7821 in the three-prime certificates modulo 29. -/
noncomputable def o29x7821 : Panels.Entry :=
  ⟨((-305,242,-194),(290,319,-58),(110,-170,-385)),3,5,17⟩
/-- Rotation entry 7822 in the three-prime certificates modulo 29. -/
noncomputable def o29x7822 : Panels.Entry := ⟨((-319,-290,58),(250,-310,-175),(-158,95,-394)),4,2,7⟩
/-- Rotation entry 7823 in the three-prime certificates modulo 29. -/
noncomputable def o29x7823 : Panels.Entry :=
  ⟨((-319,-158,250),(58,-394,-175),(-290,95,-310)),4,4,29⟩
/-- Rotation entry 7824 in the three-prime certificates modulo 29. -/
noncomputable def o29x7824 : Panels.Entry := ⟨((-65,250,350),(-250,-310,175),(-350,175,-190)),2,0,9⟩
/-- Rotation entry 7825 in the three-prime certificates modulo 29. -/
noncomputable def o29x7825 : Panels.Entry := ⟨((-385,-170,110),(70,110,415),(190,-385,70)),3,0,9⟩
/-- Rotation entry 7826 in the three-prime certificates modulo 29. -/
noncomputable def o29x7826 : Panels.Entry := ⟨((-189,348,180),(-252,-261,240),(-300,0,-315)),0,1,3⟩
/-- Rotation entry 7827 in the three-prime certificates modulo 29. -/
noncomputable def o29x7827 : Panels.Entry := ⟨((-243,-24,-360),(360,-45,-240),(24,432,-45)),0,1,20⟩
/-- Rotation entry 7828 in the three-prime certificates modulo 29. -/
noncomputable def o29x7828 : Panels.Entry := ⟨((-261,0,-348),(240,-315,-180),(252,300,-189)),0,2,8⟩
/-- Rotation entry 7829 in the three-prime certificates modulo 29. -/
noncomputable def o29x7829 : Panels.Entry := ⟨((-415,-110,-70),(-46,-95,422),(122,-410,-79)),3,2,17⟩
/-- Rotation entry 7830 in the three-prime certificates modulo 29. -/
noncomputable def o29x7830 : Panels.Entry := ⟨((-65,-10,-430),(-130,415,10),(-410,-130,65)),4,0,19⟩
/-- Rotation entry 7831 in the three-prime certificates modulo 29. -/
noncomputable def o29x7831 : Panels.Entry := ⟨((-51,0,-432),(0,435,0),(-432,0,51)),0,3,3⟩
/-- Rotation entry 7832 in the three-prime certificates modulo 29. -/
noncomputable def o29x7832 : Panels.Entry := ⟨((-95,310,-290),(394,175,58),(-158,250,319)),1,3,1⟩
/-- Rotation entry 7833 in the three-prime certificates modulo 29. -/
noncomputable def o29x7833 : Panels.Entry :=
  ⟨((-191,310,238),(-290,-290,145),(-262,95,-334)),1,3,11⟩
/-- Rotation entry 7834 in the three-prime certificates modulo 29. -/
noncomputable def o29x7834 : Panels.Entry := ⟨((-189,-180,348),(252,240,261),(300,-315,0)),0,2,1⟩
/-- Rotation entry 7835 in the three-prime certificates modulo 29. -/
noncomputable def o29x7835 : Panels.Entry :=
  ⟨((-95,-110,410),(-290,-290,-145),(-310,305,10)),2,0,12⟩
/-- Rotation entry 7836 in the three-prime certificates modulo 29. -/
noncomputable def o29x7836 : Panels.Entry := ⟨((-3,396,180),(396,-72,165),(-180,-165,360)),0,1,26⟩
/-- Rotation entry 7837 in the three-prime certificates modulo 29. -/
noncomputable def o29x7837 : Panels.Entry := ⟨((-191,262,-290),(310,-95,-290),(238,334,145)),1,1,4⟩
/-- Rotation entry 7838 in the three-prime certificates modulo 29. -/
noncomputable def o29x7838 : Panels.Entry := ⟨((-65,10,430),(-350,-254,-47),(-250,353,-46)),1,5,14⟩
/-- Rotation entry 7839 in the three-prime certificates modulo 29. -/
noncomputable def o29x7839 : Panels.Entry := ⟨((-47,254,-350),(430,-10,-65),(46,353,250)),3,1,22⟩
/-- Rotation entry 7840 in the three-prime certificates modulo 29. -/
noncomputable def o29x7840 : Panels.Entry := ⟨((-415,98,-86),(10,310,305),(-130,-289,298)),2,5,21⟩
/-- Rotation entry 7841 in the three-prime certificates modulo 29. -/
noncomputable def o29x7841 : Panels.Entry := ⟨((-385,170,-110),(-190,-385,70),(70,-110,-415)),2,0,8⟩
/-- Rotation entry 7842 in the three-prime certificates modulo 29. -/
noncomputable def o29x7842 : Panels.Entry := ⟨((-219,108,-360),(360,180,-165),(-108,381,180)),0,1,7⟩
/-- Rotation entry 7843 in the three-prime certificates modulo 29. -/
noncomputable def o29x7843 : Panels.Entry := ⟨((45,240,-360),(360,180,165),(-240,315,180)),0,0,8⟩
/-- Rotation entry 7844 in the three-prime certificates modulo 29. -/
noncomputable def o29x7844 : Panels.Entry := ⟨((-305,110,290),(-310,-95,-290),(10,410,-145)),4,0,1⟩
/-- Rotation entry 7845 in the three-prime certificates modulo 29. -/
noncomputable def o29x7845 : Panels.Entry := ⟨((-261,-348,0),(-252,189,-300),(-240,180,315)),0,1,11⟩
/-- Rotation entry 7846 in the three-prime certificates modulo 29. -/
noncomputable def o29x7846 : Panels.Entry :=
  ⟨((-385,-58,-194),(170,-319,-242),(-110,-290,305)),2,5,3⟩
/-- Rotation entry 7847 in the three-prime certificates modulo 29. -/
noncomputable def o29x7847 : Panels.Entry := ⟨((95,-110,410),(290,-290,-145),(-310,-305,-10)),3,0,5⟩
/-- Rotation entry 7848 in the three-prime certificates modulo 29. -/
noncomputable def o29x7848 : Panels.Entry := ⟨((-145,-58,-406),(290,290,-145),(-290,319,58)),1,6,0⟩
/-- Rotation entry 7849 in the three-prime certificates modulo 29. -/
noncomputable def o29x7849 : Panels.Entry := ⟨((-145,-290,-290),(406,-145,-58),(58,290,-319)),4,3,0⟩
/-- Rotation entry 7850 in the three-prime certificates modulo 29. -/
noncomputable def o29x7850 : Panels.Entry := ⟨((-435,0,0),(0,300,315),(0,-315,300)),0,0,30⟩
/-- Rotation entry 7851 in the three-prime certificates modulo 29. -/
noncomputable def o29x7851 : Panels.Entry := ⟨((-305,-290,110),(310,-290,95),(-10,-145,-410)),2,0,2⟩
/-- Rotation entry 7852 in the three-prime certificates modulo 29. -/
noncomputable def o29x7852 : Panels.Entry := ⟨((-385,190,-70),(170,385,110),(-110,-70,415)),3,0,27⟩
/-- Rotation entry 7853 in the three-prime certificates modulo 29. -/
noncomputable def o29x7853 : Panels.Entry := ⟨((-385,190,70),(110,70,415),(-170,-385,110)),4,0,28⟩
/-- Rotation entry 7854 in the three-prime certificates modulo 29. -/
noncomputable def o29x7854 : Panels.Entry := ⟨((45,-360,-240),(144,240,-333),(-408,45,-144)),0,2,12⟩
/-- Rotation entry 7855 in the three-prime certificates modulo 29. -/
noncomputable def o29x7855 : Panels.Entry := ⟨((-3,-180,-396),(180,360,-165),(-396,165,-72)),0,3,21⟩
/-- Rotation entry 7856 in the three-prime certificates modulo 29. -/
noncomputable def o29x7856 : Panels.Entry := ⟨((-189,-348,-180),(300,0,-315),(-252,261,-240)),0,4,2⟩
/-- Rotation entry 7857 in the three-prime certificates modulo 29. -/
noncomputable def o29x7857 : Panels.Entry := ⟨((-435,0,0),(0,432,51),(0,-51,432)),0,5,29⟩
/-- Rotation entry 7858 in the three-prime certificates modulo 29. -/
noncomputable def o29x7858 : Panels.Entry :=
  ⟨((-165,-180,-360),(360,108,-219),(-180,381,-108)),0,6,18⟩
/-- Rotation entry 7859 in the three-prime certificates modulo 29. -/
noncomputable def o29x7859 : Panels.Entry :=
  ⟨((-385,170,110),(-58,-319,290),(-194,-242,-305)),1,1,7⟩
/-- Rotation entry 7860 in the three-prime certificates modulo 29. -/
noncomputable def o29x7860 : Panels.Entry := ⟨((-95,-410,-110),(74,95,-418),(-418,110,-49)),1,2,8⟩
/-- Rotation entry 7861 in the three-prime certificates modulo 29. -/
noncomputable def o29x7861 : Panels.Entry := ⟨((-385,-70,-190),(14,398,-175),(-202,161,350)),1,4,23⟩
/-- Rotation entry 7862 in the three-prime certificates modulo 29. -/
noncomputable def o29x7862 : Panels.Entry :=
  ⟨((-271,-178,-290),(322,-254,-145),(110,305,-290)),2,1,1⟩
/-- Rotation entry 7863 in the three-prime certificates modulo 29. -/
noncomputable def o29x7863 : Panels.Entry := ⟨((-305,-86,-298),(310,-98,-289),(10,415,-130)),2,5,27⟩
/-- Rotation entry 7864 in the three-prime certificates modulo 29. -/
noncomputable def o29x7864 : Panels.Entry :=
  ⟨((-257,-130,-326),(350,-65,-250),(-26,410,-143)),3,2,13⟩
/-- Rotation entry 7865 in the three-prime certificates modulo 29. -/
noncomputable def o29x7865 : Panels.Entry := ⟨((-415,10,-130),(98,310,-289),(-86,305,298)),3,3,7⟩
/-- Rotation entry 7866 in the three-prime certificates modulo 29. -/
noncomputable def o29x7866 : Panels.Entry :=
  ⟨((-367,-110,206),(130,-415,10),(-194,-70,-383)),3,3,20⟩
/-- Rotation entry 7867 in the three-prime certificates modulo 29. -/
noncomputable def o29x7867 : Panels.Entry :=
  ⟨((-241,-362,-10),(250,-175,310),(262,-166,-305)),3,4,6⟩
/-- Rotation entry 7868 in the three-prime certificates modulo 29. -/
noncomputable def o29x7868 : Panels.Entry := ⟨((-305,-310,10),(298,-289,130),(86,-98,-415)),3,4,14⟩
/-- Rotation entry 7869 in the three-prime certificates modulo 29. -/
noncomputable def o29x7869 : Panels.Entry :=
  ⟨((-385,202,14),(-70,-161,398),(-190,-350,-175)),3,6,13⟩
/-- Rotation entry 7870 in the three-prime certificates modulo 29. -/
noncomputable def o29x7870 : Panels.Entry :=
  ⟨((-175,-362,166),(250,-241,-262),(-310,10,-305)),4,6,9⟩
/-- Rotation entry 7871 in the three-prime certificates modulo 29. -/
noncomputable def o29x7871 : Panels.Entry :=
  ⟨((-145,-290,290),(-10,-305,-310),(-410,110,-95)),3,0,23⟩
/-- Rotation entry 7872 in the three-prime certificates modulo 29. -/
noncomputable def o29x7872 : Panels.Entry := ⟨((45,-240,-360),(-24,360,-243),(-432,-45,-24)),0,3,10⟩
/-- Rotation entry 7873 in the three-prime certificates modulo 29. -/
noncomputable def o29x7873 : Panels.Entry :=
  ⟨((-315,-84,288),(-180,387,-84),(-240,-180,-315)),0,5,6⟩
/-- Rotation entry 7874 in the three-prime certificates modulo 29. -/
noncomputable def o29x7874 : Panels.Entry := ⟨((-415,-10,-130),(110,206,-367),(-70,383,194)),1,5,9⟩
/-- Rotation entry 7875 in the three-prime certificates modulo 29. -/
noncomputable def o29x7875 : Panels.Entry :=
  ⟨((-143,374,-170),(-170,110,385),(-374,-193,-110)),3,4,25⟩
/-- Rotation entry 7876 in the three-prime certificates modulo 29. -/
noncomputable def o29x7876 : Panels.Entry := ⟨((-385,-110,170),(-70,415,110),(190,-70,385)),3,0,11⟩
/-- Rotation entry 7877 in the three-prime certificates modulo 29. -/
noncomputable def o29x7877 : Panels.Entry := ⟨((-381,180,108),(108,360,-219),(180,165,360)),0,3,25⟩
/-- Rotation entry 7878 in the three-prime certificates modulo 29. -/
noncomputable def o29x7878 : Panels.Entry :=
  ⟨((-261,-252,-240),(0,-300,315),(348,-189,-180)),0,4,29⟩
/-- Rotation entry 7879 in the three-prime certificates modulo 29. -/
noncomputable def o29x7879 : Panels.Entry := ⟨((65,-10,-430),(250,-353,46),(-350,-254,-47)),1,5,14⟩
/-- Rotation entry 7880 in the three-prime certificates modulo 29. -/
noncomputable def o29x7880 : Panels.Entry :=
  ⟨((45,-360,240),(240,-180,-315),(-360,-165,-180)),0,0,11⟩
/-- Rotation entry 7881 in the three-prime certificates modulo 29. -/
noncomputable def o29x7881 : Panels.Entry := ⟨((-31,-430,-58),(-142,65,-406),(-410,10,145)),1,2,1⟩
/-- Rotation entry 7882 in the three-prime certificates modulo 29. -/
noncomputable def o29x7882 : Panels.Entry := ⟨((-191,-238,310),(290,145,290),(-262,334,95)),3,1,10⟩
/-- Rotation entry 7883 in the three-prime certificates modulo 29. -/
noncomputable def o29x7883 : Panels.Entry := ⟨((-385,-202,14),(-190,350,-175),(-70,161,398)),1,5,19⟩
/-- Rotation entry 7884 in the three-prime certificates modulo 29. -/
noncomputable def o29x7884 : Panels.Entry := ⟨((-305,110,-290),(-242,170,319),(194,385,-58)),3,2,1⟩
/-- Rotation entry 7885 in the three-prime certificates modulo 29. -/
noncomputable def o29x7885 : Panels.Entry :=
  ⟨((-45,144,-408),(-240,333,144),(-360,-240,-45)),0,5,15⟩
/-- Rotation entry 7886 in the three-prime certificates modulo 29. -/
noncomputable def o29x7886 : Panels.Entry := ⟨((165,-180,-360),(360,240,45),(-180,315,-240)),0,0,15⟩
/-- Rotation entry 7887 in the three-prime certificates modulo 29. -/
noncomputable def o29x7887 : Panels.Entry := ⟨((145,-290,-290),(410,95,110),(10,310,-305)),1,0,22⟩
/-- Rotation entry 7888 in the three-prime certificates modulo 29. -/
noncomputable def o29x7888 : Panels.Entry :=
  ⟨((-305,110,-290),(-310,-95,290),(-10,-410,-145)),3,0,1⟩
/-- Rotation entry 7889 in the three-prime certificates modulo 29. -/
noncomputable def o29x7889 : Panels.Entry := ⟨((65,-350,-250),(350,190,-175),(-250,175,-310)),3,0,6⟩
/-- Rotation entry 7890 in the three-prime certificates modulo 29. -/
noncomputable def o29x7890 : Panels.Entry := ⟨((65,-410,-130),(430,65,10),(-10,130,-415)),3,0,24⟩
/-- Rotation entry 7891 in the three-prime certificates modulo 29. -/
noncomputable def o29x7891 : Panels.Entry :=
  ⟨((-143,-374,-170),(-170,-110,385),(374,-193,110)),1,1,23⟩
/-- Rotation entry 7892 in the three-prime certificates modulo 29. -/
noncomputable def o29x7892 : Panels.Entry :=
  ⟨((-145,-290,290),(254,-305,-178),(-322,-110,-271)),3,2,28⟩
/-- Rotation entry 7893 in the three-prime certificates modulo 29. -/
noncomputable def o29x7893 : Panels.Entry := ⟨((-315,-300,0),(-300,315,0),(0,0,435)),0,0,1⟩
/-- Rotation entry 7894 in the three-prime certificates modulo 29. -/
noncomputable def o29x7894 : Panels.Entry := ⟨((-165,396,-72),(-180,-3,396),(-360,-180,-165)),0,5,8⟩
/-- Rotation entry 7895 in the three-prime certificates modulo 29. -/
noncomputable def o29x7895 : Panels.Entry := ⟨((145,58,-406),(10,430,65),(-410,31,-142)),2,5,10⟩
/-- Rotation entry 7896 in the three-prime certificates modulo 29. -/
noncomputable def o29x7896 : Panels.Entry := ⟨((95,-410,110),(418,110,49),(74,-95,-418)),3,2,10⟩
/-- Rotation entry 7897 in the three-prime certificates modulo 29. -/
noncomputable def o29x7897 : Panels.Entry := ⟨((-315,240,-180),(300,252,-189),(0,261,348)),0,5,22⟩
/-- Rotation entry 7898 in the three-prime certificates modulo 29. -/
noncomputable def o29x7898 : Panels.Entry :=
  ⟨((-241,362,-10),(-262,-166,305),(-250,-175,-310)),1,1,12⟩
/-- Rotation entry 7899 in the three-prime certificates modulo 29. -/
noncomputable def o29x7899 : Panels.Entry :=
  ⟨((-241,-250,-262),(-10,-310,305),(362,-175,-166)),1,3,22⟩
/-- Rotation entry 7900 in the three-prime certificates modulo 29. -/
noncomputable def o29x7900 : Panels.Entry := ⟨((51,-432,0),(0,0,-435),(-432,-51,0)),0,1,1⟩
/-- Rotation entry 7901 in the three-prime certificates modulo 29. -/
noncomputable def o29x7901 : Panels.Entry :=
  ⟨((-381,-108,-180),(108,219,-360),(-180,360,165)),0,1,27⟩
/-- Rotation entry 7902 in the three-prime certificates modulo 29. -/
noncomputable def o29x7902 : Panels.Entry := ⟨((-189,-348,180),(300,0,315),(252,-261,-240)),0,4,3⟩
/-- Rotation entry 7903 in the three-prime certificates modulo 29. -/
noncomputable def o29x7903 : Panels.Entry :=
  ⟨((-319,158,-250),(-290,-95,310),(-58,-394,-175)),1,1,29⟩
/-- Rotation entry 7904 in the three-prime certificates modulo 29. -/
noncomputable def o29x7904 : Panels.Entry :=
  ⟨((95,-334,-262),(-290,145,-290),(-310,-238,191)),1,5,18⟩
/-- Rotation entry 7905 in the three-prime certificates modulo 29. -/
noncomputable def o29x7905 : Panels.Entry :=
  ⟨((95,-310,-290),(-262,191,-290),(-334,-238,145)),2,4,1⟩
/-- Rotation entry 7906 in the three-prime certificates modulo 29. -/
noncomputable def o29x7906 : Panels.Entry := ⟨((-367,-206,110),(194,-383,-70),(130,-10,415)),3,1,15⟩
/-- Rotation entry 7907 in the three-prime certificates modulo 29. -/
noncomputable def o29x7907 : Panels.Entry := ⟨((-257,326,130),(26,-143,410),(-350,-250,-65)),3,4,18⟩
/-- Rotation entry 7908 in the three-prime certificates modulo 29. -/
noncomputable def o29x7908 : Panels.Entry :=
  ⟨((-385,-14,-202),(190,-175,-350),(70,398,-161)),3,5,18⟩
/-- Rotation entry 7909 in the three-prime certificates modulo 29. -/
noncomputable def o29x7909 : Panels.Entry := ⟨((-319,-242,170),(-290,305,-110),(58,194,385)),3,1,29⟩
/-- Rotation entry 7910 in the three-prime certificates modulo 29. -/
noncomputable def o29x7910 : Panels.Entry := ⟨((315,-300,0),(0,0,-435),(-300,-315,0)),0,0,4⟩
/-- Rotation entry 7911 in the three-prime certificates modulo 29. -/
noncomputable def o29x7911 : Panels.Entry := ⟨((-65,410,-130),(-10,130,415),(-430,-65,10)),4,0,23⟩
/-- Rotation entry 7912 in the three-prime certificates modulo 29. -/
noncomputable def o29x7912 : Panels.Entry := ⟨((-161,70,-398),(350,-190,-175),(202,385,-14)),1,2,12⟩
/-- Rotation entry 7913 in the three-prime certificates modulo 29. -/
noncomputable def o29x7913 : Panels.Entry := ⟨((-383,10,-206),(-70,-415,110),(194,-130,-367)),1,3,5⟩
/-- Rotation entry 7914 in the three-prime certificates modulo 29. -/
noncomputable def o29x7914 : Panels.Entry :=
  ⟨((-95,310,-290),(262,-191,-290),(-334,-238,-145)),1,4,1⟩
/-- Rotation entry 7915 in the three-prime certificates modulo 29. -/
noncomputable def o29x7915 : Panels.Entry := ⟨((-175,14,-398),(350,-202,-161),(190,385,-70)),2,5,8⟩
/-- Rotation entry 7916 in the three-prime certificates modulo 29. -/
noncomputable def o29x7916 : Panels.Entry := ⟨((65,350,-250),(250,175,310),(-350,190,175)),1,0,12⟩
/-- Rotation entry 7917 in the three-prime certificates modulo 29. -/
noncomputable def o29x7917 : Panels.Entry := ⟨((-45,360,-240),(408,-45,-144),(144,240,333)),0,3,11⟩
/-- Rotation entry 7918 in the three-prime certificates modulo 29. -/
noncomputable def o29x7918 : Panels.Entry := ⟨((-333,144,240),(240,-45,360),(-144,-408,45)),0,4,27⟩
/-- Rotation entry 7919 in the three-prime certificates modulo 29. -/
noncomputable def o29x7919 : Panels.Entry :=
  ⟨((-337,266,-70),(-266,-287,190),(-70,-190,-385)),1,4,13⟩
/-- Rotation entry 7920 in the three-prime certificates modulo 29. -/
noncomputable def o29x7920 : Panels.Entry := ⟨((95,262,-334),(310,191,238),(-290,290,145)),3,5,14⟩
/-- Rotation entry 7921 in the three-prime certificates modulo 29. -/
noncomputable def o29x7921 : Panels.Entry :=
  ⟨((-385,70,190),(-202,-161,-350),(-14,398,-175)),4,1,26⟩
/-- Rotation entry 7922 in the three-prime certificates modulo 29. -/
noncomputable def o29x7922 : Panels.Entry := ⟨((-241,338,130),(-338,-266,65),(-130,65,-410)),2,4,10⟩
/-- Rotation entry 7923 in the three-prime certificates modulo 29. -/
noncomputable def o29x7923 : Panels.Entry :=
  ⟨((-165,180,-360),(-180,-381,-108),(360,-108,-219)),0,5,16⟩
/-- Rotation entry 7924 in the three-prime certificates modulo 29. -/
noncomputable def o29x7924 : Panels.Entry := ⟨((-45,432,-24),(-360,-24,243),(-240,-45,-360)),0,5,21⟩
/-- Rotation entry 7925 in the three-prime certificates modulo 29. -/
noncomputable def o29x7925 : Panels.Entry :=
  ⟨((-175,-250,-310),(394,-158,-95),(58,319,-290)),1,1,19⟩
/-- Rotation entry 7926 in the three-prime certificates modulo 29. -/
noncomputable def o29x7926 : Panels.Entry :=
  ⟨((-367,130,-194),(-206,-10,383),(-110,-415,-70)),4,3,26⟩
/-- Rotation entry 7927 in the three-prime certificates modulo 29. -/
noncomputable def o29x7927 : Panels.Entry := ⟨((-261,252,240),(-348,-189,-180),(0,300,-315)),0,1,29⟩
/-- Rotation entry 7928 in the three-prime certificates modulo 29. -/
noncomputable def o29x7928 : Panels.Entry := ⟨((-95,-310,-290),(410,10,-145),(-110,305,-290)),3,0,4⟩
/-- Rotation entry 7929 in the three-prime certificates modulo 29. -/
noncomputable def o29x7929 : Panels.Entry := ⟨((261,240,-252),(0,315,300),(-348,180,-189)),0,2,29⟩
/-- Rotation entry 7930 in the three-prime certificates modulo 29. -/
noncomputable def o29x7930 : Panels.Entry := ⟨((241,130,-338),(338,65,266),(-130,410,65)),1,3,6⟩
/-- Rotation entry 7931 in the three-prime certificates modulo 29. -/
noncomputable def o29x7931 : Panels.Entry :=
  ⟨((-305,-10,-310),(-290,-145,290),(110,-410,-95)),4,0,15⟩
/-- Rotation entry 7932 in the three-prime certificates modulo 29. -/
noncomputable def o29x7932 : Panels.Entry :=
  ⟨((-305,-110,-290),(-178,-271,290),(254,-322,-145)),1,4,4⟩
/-- Rotation entry 7933 in the three-prime certificates modulo 29. -/
noncomputable def o29x7933 : Panels.Entry :=
  ⟨((-367,-110,-206),(-194,-70,383),(130,-415,-10)),4,2,19⟩
/-- Rotation entry 7934 in the three-prime certificates modulo 29. -/
noncomputable def o29x7934 : Panels.Entry := ⟨((-305,254,-178),(-290,-145,290),(110,322,271)),4,5,9⟩
/-- Rotation entry 7935 in the three-prime certificates modulo 29. -/
noncomputable def o29x7935 : Panels.Entry := ⟨((-175,-350,-190),(14,202,-385),(-398,161,70)),3,1,21⟩
/-- Rotation entry 7936 in the three-prime certificates modulo 29. -/
noncomputable def o29x7936 : Panels.Entry :=
  ⟨((175,-250,-310),(190,350,-175),(-350,65,-250)),4,0,14⟩
/-- Rotation entry 7937 in the three-prime certificates modulo 29. -/
noncomputable def o29x7937 : Panels.Entry := ⟨((-189,-300,-252),(180,-315,240),(348,0,-261)),0,2,15⟩
/-- Rotation entry 7938 in the three-prime certificates modulo 29. -/
noncomputable def o29x7938 : Panels.Entry :=
  ⟨((-145,410,10),(-290,-110,305),(-290,-95,-310)),2,0,30⟩
/-- Rotation entry 7939 in the three-prime certificates modulo 29. -/
noncomputable def o29x7939 : Panels.Entry :=
  ⟨((-385,70,-190),(-110,-415,70),(170,-110,-385)),3,0,25⟩
/-- Rotation entry 7940 in the three-prime certificates modulo 29. -/
noncomputable def o29x7940 : Panels.Entry :=
  ⟨((-145,290,-290),(322,-110,-271),(254,305,178)),2,3,21⟩
/-- Rotation entry 7941 in the three-prime certificates modulo 29. -/
noncomputable def o29x7941 : Panels.Entry :=
  ⟨((-385,110,-170),(-170,-374,143),(110,-193,-374)),2,5,6⟩
/-- Rotation entry 7942 in the three-prime certificates modulo 29. -/
noncomputable def o29x7942 : Panels.Entry := ⟨((-271,322,110),(290,145,290),(-178,-254,305)),3,1,16⟩
/-- Rotation entry 7943 in the three-prime certificates modulo 29. -/
noncomputable def o29x7943 : Panels.Entry := ⟨((-415,110,-70),(130,367,-194),(-10,206,383)),1,5,15⟩
/-- Rotation entry 7944 in the three-prime certificates modulo 29. -/
noncomputable def o29x7944 : Panels.Entry := ⟨((-145,58,-406),(10,431,58),(-410,-10,145)),3,5,4⟩
/-- Rotation entry 7945 in the three-prime certificates modulo 29. -/
noncomputable def o29x7945 : Panels.Entry :=
  ⟨((-95,-290,-310),(-158,319,-250),(-394,-58,175)),2,4,3⟩
/-- Rotation entry 7946 in the three-prime certificates modulo 29. -/
noncomputable def o29x7946 : Panels.Entry := ⟨((-161,-70,-398),(-202,385,14),(-350,-190,175)),3,2,6⟩
/-- Rotation entry 7947 in the three-prime certificates modulo 29. -/
noncomputable def o29x7947 : Panels.Entry := ⟨((-261,-240,-252),(0,315,-300),(-348,180,189)),0,3,30⟩
/-- Rotation entry 7948 in the three-prime certificates modulo 29. -/
noncomputable def o29x7948 : Panels.Entry := ⟨((-261,-252,240),(348,-189,180),(0,-300,-315)),0,4,30⟩
/-- Rotation entry 7949 in the three-prime certificates modulo 29. -/
noncomputable def o29x7949 : Panels.Entry := ⟨((-45,24,432),(240,-360,45),(-360,-243,-24)),0,5,25⟩
/-- Rotation entry 7950 in the three-prime certificates modulo 29. -/
noncomputable def o29x7950 : Panels.Entry := ⟨((-79,-70,422),(122,-415,-46),(-410,-110,-95)),1,3,25⟩
/-- Rotation entry 7951 in the three-prime certificates modulo 29. -/
noncomputable def o29x7951 : Panels.Entry := ⟨((-289,-298,-130),(98,86,-415),(-310,305,-10)),1,4,11⟩
/-- Rotation entry 7952 in the three-prime certificates modulo 29. -/
noncomputable def o29x7952 : Panels.Entry :=
  ⟨((-145,-322,254),(290,-271,-178),(-290,-110,-305)),1,5,29⟩
/-- Rotation entry 7953 in the three-prime certificates modulo 29. -/
noncomputable def o29x7953 : Panels.Entry :=
  ⟨((-287,-190,-266),(-190,385,-70),(-266,-70,337)),3,2,9⟩
/-- Rotation entry 7954 in the three-prime certificates modulo 29. -/
noncomputable def o29x7954 : Panels.Entry := ⟨((-353,254,10),(46,47,430),(-250,-350,65)),3,4,26⟩
/-- Rotation entry 7955 in the three-prime certificates modulo 29. -/
noncomputable def o29x7955 : Panels.Entry := ⟨((-415,-122,-46),(70,-79,-422),(-110,410,-95)),3,5,16⟩
/-- Rotation entry 7956 in the three-prime certificates modulo 29. -/
noncomputable def o29x7956 : Panels.Entry := ⟨((65,-10,430),(-130,-415,10),(-410,130,65)),2,0,13⟩
/-- Rotation entry 7957 in the three-prime certificates modulo 29. -/
noncomputable def o29x7957 : Panels.Entry := ⟨((-45,-240,360),(432,-45,24),(-24,-360,-243)),0,3,8⟩
/-- Rotation entry 7958 in the three-prime certificates modulo 29. -/
noncomputable def o29x7958 : Panels.Entry := ⟨((-271,-178,290),(110,305,290),(322,-254,145)),1,1,1⟩
/-- Rotation entry 7959 in the three-prime certificates modulo 29. -/
noncomputable def o29x7959 : Panels.Entry := ⟨((-65,142,406),(10,-410,145),(-430,-31,-58)),1,5,4⟩
/-- Rotation entry 7960 in the three-prime certificates modulo 29. -/
noncomputable def o29x7960 : Panels.Entry :=
  ⟨((-305,-310,-10),(-86,98,-415),(298,-289,-130)),4,4,13⟩
/-- Rotation entry 7961 in the three-prime certificates modulo 29. -/
noncomputable def o29x7961 : Panels.Entry :=
  ⟨((305,-10,310),(166,-362,-175),(-262,-241,250)),2,1,17⟩
/-- Rotation entry 7962 in the three-prime certificates modulo 29. -/
noncomputable def o29x7962 : Panels.Entry := ⟨((-79,-410,122),(422,-95,-46),(-70,-110,-415)),3,3,9⟩
/-- Rotation entry 7963 in the three-prime certificates modulo 29. -/
noncomputable def o29x7963 : Panels.Entry := ⟨((-31,-410,-142),(-58,145,-406),(-430,10,65)),3,3,22⟩
/-- Rotation entry 7964 in the three-prime certificates modulo 29. -/
noncomputable def o29x7964 : Panels.Entry := ⟨((-305,310,10),(-86,-98,415),(-298,-289,-130)),1,1,20⟩
/-- Rotation entry 7965 in the three-prime certificates modulo 29. -/
noncomputable def o29x7965 : Panels.Entry := ⟨((-257,-350,26),(130,-65,410),(326,-250,-143)),2,3,10⟩
/-- Rotation entry 7966 in the three-prime certificates modulo 29. -/
noncomputable def o29x7966 : Panels.Entry := ⟨((-65,-430,10),(406,-58,145),(142,-31,-410)),3,4,15⟩
/-- Rotation entry 7967 in the three-prime certificates modulo 29. -/
noncomputable def o29x7967 : Panels.Entry :=
  ⟨((-219,-108,360),(-360,180,-165),(108,381,180)),0,4,10⟩
/-- Rotation entry 7968 in the three-prime certificates modulo 29. -/
noncomputable def o29x7968 : Panels.Entry := ⟨((95,310,290),(394,-175,58),(-158,-250,319)),3,3,4⟩
/-- Rotation entry 7969 in the three-prime certificates modulo 29. -/
noncomputable def o29x7969 : Panels.Entry := ⟨((95,-310,290),(410,-10,-145),(-110,-305,-290)),1,0,1⟩
/-- Rotation entry 7970 in the three-prime certificates modulo 29. -/
noncomputable def o29x7970 : Panels.Entry :=
  ⟨((-381,-180,108),(-180,165,-360),(-108,360,219)),0,3,23⟩
/-- Rotation entry 7971 in the three-prime certificates modulo 29. -/
noncomputable def o29x7971 : Panels.Entry := ⟨((-161,-350,202),(70,190,385),(398,-175,14)),1,2,13⟩
/-- Rotation entry 7972 in the three-prime certificates modulo 29. -/
noncomputable def o29x7972 : Panels.Entry :=
  ⟨((-305,-290,-110),(178,-290,271),(254,-145,-322)),1,3,3⟩
/-- Rotation entry 7973 in the three-prime certificates modulo 29. -/
noncomputable def o29x7973 : Panels.Entry := ⟨((-65,-350,250),(410,26,143),(130,-257,-326)),1,5,12⟩
/-- Rotation entry 7974 in the three-prime certificates modulo 29. -/
noncomputable def o29x7974 : Panels.Entry :=
  ⟨((165,-360,-180),(-72,165,-396),(-396,-180,-3)),0,2,13⟩
/-- Rotation entry 7975 in the three-prime certificates modulo 29. -/
noncomputable def o29x7975 : Panels.Entry :=
  ⟨((143,-326,-250),(-26,257,-350),(-410,-130,-65)),3,1,20⟩
/-- Rotation entry 7976 in the three-prime certificates modulo 29. -/
noncomputable def o29x7976 : Panels.Entry := ⟨((31,-142,-410),(-58,406,-145),(-430,-65,-10)),3,1,24⟩
/-- Rotation entry 7977 in the three-prime certificates modulo 29. -/
noncomputable def o29x7977 : Panels.Entry :=
  ⟨((-145,-410,-10),(290,-95,-310),(-290,110,-305)),3,0,30⟩
/-- Rotation entry 7978 in the three-prime certificates modulo 29. -/
noncomputable def o29x7978 : Panels.Entry := ⟨((-415,10,130),(70,383,194),(110,-206,367)),4,5,8⟩
/-- Rotation entry 7979 in the three-prime certificates modulo 29. -/
noncomputable def o29x7979 : Panels.Entry :=
  ⟨((-239,-350,-98),(-98,175,-386),(350,-190,-175)),1,3,12⟩
/-- Rotation entry 7980 in the three-prime certificates modulo 29. -/
noncomputable def o29x7980 : Panels.Entry := ⟨((-31,-410,142),(430,-10,65),(58,-145,-406)),4,2,21⟩
/-- Rotation entry 7981 in the three-prime certificates modulo 29. -/
noncomputable def o29x7981 : Panels.Entry := ⟨((-353,-250,46),(10,65,430),(254,-350,47)),3,2,12⟩
/-- Rotation entry 7982 in the three-prime certificates modulo 29. -/
noncomputable def o29x7982 : Panels.Entry := ⟨((-415,-130,10),(-86,298,305),(98,-289,310)),2,4,5⟩
/-- Rotation entry 7983 in the three-prime certificates modulo 29. -/
noncomputable def o29x7983 : Panels.Entry := ⟨((-51,-432,0),(-432,51,0),(0,0,435)),0,4,4⟩
/-- Rotation entry 7984 in the three-prime certificates modulo 29. -/
noncomputable def o29x7984 : Panels.Entry := ⟨((-243,24,360),(-360,-45,-240),(-24,432,-45)),0,4,13⟩
/-- Rotation entry 7985 in the three-prime certificates modulo 29. -/
noncomputable def o29x7985 : Panels.Entry := ⟨((191,-238,310),(-262,-334,-95),(-290,145,290)),2,4,7⟩
/-- Rotation entry 7986 in the three-prime certificates modulo 29. -/
noncomputable def o29x7986 : Panels.Entry := ⟨((65,130,410),(338,241,-130),(266,-338,65)),3,4,22⟩
/-- Rotation entry 7987 in the three-prime certificates modulo 29. -/
noncomputable def o29x7987 : Panels.Entry := ⟨((189,-180,348),(300,315,0),(252,-240,-261)),0,3,4⟩
/-- Rotation entry 7988 in the three-prime certificates modulo 29. -/
noncomputable def o29x7988 : Panels.Entry := ⟨((-431,-58,10),(-10,145,410),(58,-406,145)),3,1,3⟩
/-- Rotation entry 7989 in the three-prime certificates modulo 29. -/
noncomputable def o29x7989 : Panels.Entry := ⟨((189,252,300),(348,-261,0),(-180,-240,315)),0,1,13⟩
/-- Rotation entry 7990 in the three-prime certificates modulo 29. -/
noncomputable def o29x7990 : Panels.Entry := ⟨((175,-250,310),(362,241,-10),(166,-262,-305)),3,1,13⟩
/-- Rotation entry 7991 in the three-prime certificates modulo 29. -/
noncomputable def o29x7991 : Panels.Entry := ⟨((239,-98,350),(350,175,-190),(98,-386,-175)),3,1,8⟩
/-- Rotation entry 7992 in the three-prime certificates modulo 29. -/
noncomputable def o29x7992 : Panels.Entry := ⟨((-65,430,-10),(-410,-65,-130),(130,10,-415)),2,0,18⟩
/-- Rotation entry 7993 in the three-prime certificates modulo 29. -/
noncomputable def o29x7993 : Panels.Entry := ⟨((191,290,-262),(310,-290,-95),(238,145,334)),1,2,3⟩
/-- Rotation entry 7994 in the three-prime certificates modulo 29. -/
noncomputable def o29x7994 : Panels.Entry := ⟨((289,130,298),(98,-415,86),(-310,-10,305)),1,3,8⟩
/-- Rotation entry 7995 in the three-prime certificates modulo 29. -/
noncomputable def o29x7995 : Panels.Entry := ⟨((-191,238,310),(-290,145,-290),(262,334,-95)),1,4,8⟩
/-- Rotation entry 7996 in the three-prime certificates modulo 29. -/
noncomputable def o29x7996 : Panels.Entry := ⟨((95,410,-110),(46,-122,-415),(422,-79,70)),2,1,7⟩
/-- Rotation entry 7997 in the three-prime certificates modulo 29. -/
noncomputable def o29x7997 : Panels.Entry := ⟨((-161,202,350),(-398,-14,-175),(70,385,-190)),2,1,16⟩
/-- Rotation entry 7998 in the three-prime certificates modulo 29. -/
noncomputable def o29x7998 : Panels.Entry :=
  ⟨((143,374,-170),(-170,-110,-385),(374,-193,-110)),2,1,24⟩
/-- Rotation entry 7999 in the three-prime certificates modulo 29. -/
noncomputable def o29x7999 : Panels.Entry := ⟨((431,-10,58),(-58,-145,406),(-10,410,145)),2,2,4⟩
/-- Rotation entry 8000 in the three-prime certificates modulo 29. -/
noncomputable def o29x8000 : Panels.Entry := ⟨((415,10,-130),(98,-310,289),(86,305,298)),2,2,10⟩
/-- Rotation entry 8001 in the three-prime certificates modulo 29. -/
noncomputable def o29x8001 : Panels.Entry := ⟨((31,430,-58),(-410,10,-145),(142,-65,-406)),2,3,1⟩
/-- Rotation entry 8002 in the three-prime certificates modulo 29. -/
noncomputable def o29x8002 : Panels.Entry := ⟨((175,394,-58),(-310,95,-290),(250,-158,-319)),2,5,4⟩
/-- Rotation entry 8003 in the three-prime certificates modulo 29. -/
noncomputable def o29x8003 : Panels.Entry := ⟨((-95,290,310),(-262,-290,191),(-334,145,-238)),3,3,2⟩
/-- Rotation entry 8004 in the three-prime certificates modulo 29. -/
noncomputable def o29x8004 : Panels.Entry := ⟨((65,430,-10),(-350,47,-254),(250,-46,-353)),3,5,15⟩
/-- Rotation entry 8005 in the three-prime certificates modulo 29. -/
noncomputable def o29x8005 : Panels.Entry := ⟨((-95,158,394),(-310,250,-175),(290,319,-58)),3,5,21⟩
/-- Rotation entry 8006 in the three-prime certificates modulo 29. -/
noncomputable def o29x8006 : Panels.Entry := ⟨((219,360,108),(360,-165,-180),(108,-180,381)),0,3,6⟩
/-- Rotation entry 8007 in the three-prime certificates modulo 29. -/
noncomputable def o29x8007 : Panels.Entry := ⟨((-315,84,288),(-240,180,-315),(180,387,84)),0,6,12⟩
/-- Rotation entry 8008 in the three-prime certificates modulo 29. -/
noncomputable def o29x8008 : Panels.Entry := ⟨((-31,410,-142),(-430,-10,65),(-58,-145,-406)),1,3,28⟩
/-- Rotation entry 8009 in the three-prime certificates modulo 29. -/
noncomputable def o29x8009 : Panels.Entry := ⟨((175,166,-362),(310,-305,10),(250,262,241)),1,5,11⟩
/-- Rotation entry 8010 in the three-prime certificates modulo 29. -/
noncomputable def o29x8010 : Panels.Entry := ⟨((305,290,-110),(254,-145,322),(-178,290,271)),2,2,2⟩
/-- Rotation entry 8011 in the three-prime certificates modulo 29. -/
noncomputable def o29x8011 : Panels.Entry := ⟨((-305,178,254),(-110,271,-322),(290,290,145)),2,5,12⟩
/-- Rotation entry 8012 in the three-prime certificates modulo 29. -/
noncomputable def o29x8012 : Panels.Entry := ⟨((145,290,-290),(238,-310,-191),(334,95,262)),3,2,23⟩
/-- Rotation entry 8013 in the three-prime certificates modulo 29. -/
noncomputable def o29x8013 : Panels.Entry := ⟨((-305,290,-110),(254,145,-322),(178,290,271)),3,3,3⟩
/-- Rotation entry 8014 in the three-prime certificates modulo 29. -/
noncomputable def o29x8014 : Panels.Entry := ⟨((65,406,-142),(-430,58,-31),(10,-145,-410)),3,5,3⟩
/-- Rotation entry 8015 in the three-prime certificates modulo 29. -/
noncomputable def o29x8015 : Panels.Entry := ⟨((-241,-10,362),(-262,305,-166),(250,310,175)),1,2,10⟩
/-- Rotation entry 8016 in the three-prime certificates modulo 29. -/
noncomputable def o29x8016 : Panels.Entry := ⟨((-415,-10,130),(-70,383,-194),(110,206,367)),2,6,10⟩
/-- Rotation entry 8017 in the three-prime certificates modulo 29. -/
noncomputable def o29x8017 : Panels.Entry := ⟨((-261,348,0),(-240,-180,315),(-252,-189,-300)),0,4,5⟩
/-- Rotation entry 8018 in the three-prime certificates modulo 29. -/
noncomputable def o29x8018 : Panels.Entry := ⟨((287,266,-190),(190,70,385),(-266,337,70)),1,1,5⟩
/-- Rotation entry 8019 in the three-prime certificates modulo 29. -/
noncomputable def o29x8019 : Panels.Entry := ⟨((145,334,-238),(290,95,310),(-290,262,191)),2,5,30⟩
/-- Rotation entry 8020 in the three-prime certificates modulo 29. -/
noncomputable def o29x8020 : Panels.Entry := ⟨((145,406,-58),(-10,65,430),(-410,142,-31)),2,6,5⟩
/-- Rotation entry 8021 in the three-prime certificates modulo 29. -/
noncomputable def o29x8021 : Panels.Entry := ⟨((145,410,10),(406,-142,-65),(58,-31,430)),3,1,30⟩
/-- Rotation entry 8022 in the three-prime certificates modulo 29. -/
noncomputable def o29x8022 : Panels.Entry := ⟨((-289,130,-298),(310,-10,-305),(98,415,86)),3,3,10⟩
/-- Rotation entry 8023 in the three-prime certificates modulo 29. -/
noncomputable def o29x8023 : Panels.Entry := ⟨((-31,142,-410),(430,65,-10),(-58,406,145)),4,1,23⟩
/-- Rotation entry 8024 in the three-prime certificates modulo 29. -/
noncomputable def o29x8024 : Panels.Entry :=
  ⟨((-383,194,-70),(-206,-367,110),(10,-130,-415)),4,4,23⟩
/-- Rotation entry 8025 in the three-prime certificates modulo 29. -/
noncomputable def o29x8025 : Panels.Entry := ⟨((-145,406,58),(10,-58,431),(410,145,10)),4,5,3⟩
/-- Rotation entry 8026 in the three-prime certificates modulo 29. -/
noncomputable def o29x8026 : Panels.Entry := ⟨((-415,70,-110),(-130,-194,367),(10,383,206)),4,6,20⟩
/-- Rotation entry 8027 in the three-prime certificates modulo 29. -/
noncomputable def o29x8027 : Panels.Entry := ⟨((-65,130,-410),(-10,-415,-130),(430,10,-65)),1,0,28⟩
/-- Rotation entry 8028 in the three-prime certificates modulo 29. -/
noncomputable def o29x8028 : Panels.Entry := ⟨((315,288,84),(-180,84,387),(-240,315,-180)),0,5,7⟩
/-- Rotation entry 8029 in the three-prime certificates modulo 29. -/
noncomputable def o29x8029 : Panels.Entry :=
  ⟨((-165,360,-180),(-360,-219,-108),(180,-108,-381)),0,6,14⟩
/-- Rotation entry 8030 in the three-prime certificates modulo 29. -/
noncomputable def o29x8030 : Panels.Entry := ⟨((-175,190,350),(-398,-70,-161),(14,385,-202)),3,3,26⟩
/-- Rotation entry 8031 in the three-prime certificates modulo 29. -/
noncomputable def o29x8031 : Panels.Entry := ⟨((-415,70,-110),(122,79,-410),(46,422,95)),4,4,20⟩
/-- Rotation entry 8032 in the three-prime certificates modulo 29. -/
noncomputable def o29x8032 : Panels.Entry := ⟨((65,130,-410),(350,-257,-26),(250,326,143)),4,5,21⟩
/-- Rotation entry 8033 in the three-prime certificates modulo 29. -/
noncomputable def o29x8033 : Panels.Entry := ⟨((65,406,142),(430,-58,-31),(10,-145,410)),4,6,2⟩
/-- Rotation entry 8034 in the three-prime certificates modulo 29. -/
noncomputable def o29x8034 : Panels.Entry :=
  ⟨((-145,254,322),(-290,178,-271),(290,305,-110)),2,5,29⟩
/-- Rotation entry 8035 in the three-prime certificates modulo 29. -/
noncomputable def o29x8035 : Panels.Entry := ⟨((-65,10,-430),(142,-410,-31),(406,145,-58)),2,3,13⟩
/-- Rotation entry 8036 in the three-prime certificates modulo 29. -/
noncomputable def o29x8036 : Panels.Entry := ⟨((-353,254,-10),(46,47,-430),(250,350,65)),4,4,25⟩
/-- Rotation entry 8037 in the three-prime certificates modulo 29. -/
noncomputable def o29x8037 : Panels.Entry := ⟨((65,430,10),(-350,47,254),(-250,46,-353)),4,6,16⟩
/-- Rotation entry 8038 in the three-prime certificates modulo 29. -/
noncomputable def o29x8038 : Panels.Entry := ⟨((431,-10,-58),(58,145,406),(-10,410,-145)),1,3,4⟩
/-- Rotation entry 8039 in the three-prime certificates modulo 29. -/
noncomputable def o29x8039 : Panels.Entry := ⟨((-31,58,-430),(142,-406,-65),(410,145,-10)),3,4,2⟩
/-- Rotation entry 8040 in the three-prime certificates modulo 29. -/
noncomputable def o29x8040 : Panels.Entry := ⟨((-175,58,394),(-310,-290,-95),(-250,319,-158)),4,5,2⟩
/-- Rotation entry 8041 in the three-prime certificates modulo 29. -/
noncomputable def o29x8041 : Panels.Entry := ⟨((367,130,194),(-206,10,383),(-110,415,-70)),2,3,24⟩
/-- Rotation entry 8042 in the three-prime certificates modulo 29. -/
noncomputable def o29x8042 : Panels.Entry := ⟨((-145,290,290),(410,110,95),(10,-305,310)),1,0,25⟩
/-- Rotation entry 8043 in the three-prime certificates modulo 29. -/
noncomputable def o29x8043 : Panels.Entry := ⟨((165,-72,-396),(360,-165,180),(180,396,3)),0,5,5⟩
/-- Rotation entry 8044 in the three-prime certificates modulo 29. -/
noncomputable def o29x8044 : Panels.Entry :=
  ⟨((45,144,-408),(-240,-333,-144),(360,-240,-45)),0,5,18⟩
/-- Rotation entry 8045 in the three-prime certificates modulo 29. -/
noncomputable def o29x8045 : Panels.Entry := ⟨((383,194,-70),(10,130,415),(-206,367,-110)),1,1,26⟩
/-- Rotation entry 8046 in the three-prime certificates modulo 29. -/
noncomputable def o29x8046 : Panels.Entry := ⟨((385,58,-194),(110,290,305),(-170,319,-242)),1,6,2⟩
/-- Rotation entry 8047 in the three-prime certificates modulo 29. -/
noncomputable def o29x8047 : Panels.Entry := ⟨((-415,-70,-110),(-122,79,410),(-46,422,-95)),2,1,14⟩
/-- Rotation entry 8048 in the three-prime certificates modulo 29. -/
noncomputable def o29x8048 : Panels.Entry := ⟨((305,194,-242),(290,-58,319),(-110,385,170)),2,6,14⟩
/-- Rotation entry 8049 in the three-prime certificates modulo 29. -/
noncomputable def o29x8049 : Panels.Entry := ⟨((-65,-250,-350),(430,-46,-47),(10,353,-254)),3,6,8⟩
/-- Rotation entry 8050 in the three-prime certificates modulo 29. -/
noncomputable def o29x8050 : Panels.Entry := ⟨((-145,406,-58),(-410,-142,31),(-10,-65,-430)),3,6,12⟩
/-- Rotation entry 8051 in the three-prime certificates modulo 29. -/
noncomputable def o29x8051 : Panels.Entry :=
  ⟨((-145,322,-254),(-290,110,305),(-290,-271,-178)),4,5,29⟩
/-- Rotation entry 8052 in the three-prime certificates modulo 29. -/
noncomputable def o29x8052 : Panels.Entry := ⟨((145,-58,-406),(-410,-31,-142),(-10,430,-65)),4,6,8⟩
/-- Rotation entry 8053 in the three-prime certificates modulo 29. -/
noncomputable def o29x8053 : Panels.Entry :=
  ⟨((-175,-98,-386),(-190,-350,175),(-350,239,98)),4,6,14⟩
/-- Rotation entry 8054 in the three-prime certificates modulo 29. -/
noncomputable def o29x8054 : Panels.Entry :=
  ⟨((271,322,-110),(178,-254,-305),(290,-145,290)),1,4,18⟩
/-- Rotation entry 8055 in the three-prime certificates modulo 29. -/
noncomputable def o29x8055 : Panels.Entry := ⟨((-45,24,-432),(-360,-243,24),(240,-360,-45)),0,6,26⟩
/-- Rotation entry 8056 in the three-prime certificates modulo 29. -/
noncomputable def o29x8056 : Panels.Entry :=
  ⟨((-319,-58,-290),(-250,-175,310),(158,-394,-95)),2,4,11⟩
/-- Rotation entry 8057 in the three-prime certificates modulo 29. -/
noncomputable def o29x8057 : Panels.Entry :=
  ⟨((367,110,-206),(-194,-70,-383),(-130,415,-10)),3,3,20⟩
/-- Rotation entry 8058 in the three-prime certificates modulo 29. -/
noncomputable def o29x8058 : Panels.Entry := ⟨((-65,338,-266),(410,130,65),(-130,241,338)),3,5,20⟩
/-- Rotation entry 8059 in the three-prime certificates modulo 29. -/
noncomputable def o29x8059 : Panels.Entry :=
  ⟨((-145,-254,-322),(-290,-178,271),(-290,305,-110)),3,5,29⟩
/-- Rotation entry 8060 in the three-prime certificates modulo 29. -/
noncomputable def o29x8060 : Panels.Entry :=
  ⟨((-241,262,250),(-10,-305,310),(-362,-166,-175)),4,1,24⟩
/-- Rotation entry 8061 in the three-prime certificates modulo 29. -/
noncomputable def o29x8061 : Panels.Entry := ⟨((-367,-194,-130),(110,70,-415),(-206,383,10)),3,4,27⟩
/-- Rotation entry 8062 in the three-prime certificates modulo 29. -/
noncomputable def o29x8062 : Panels.Entry := ⟨((145,-10,-410),(58,431,10),(-406,58,-145)),3,4,29⟩
/-- Rotation entry 8063 in the three-prime certificates modulo 29. -/
noncomputable def o29x8063 : Panels.Entry := ⟨((49,418,110),(418,-74,95),(-110,-95,410)),2,4,19⟩
/-- Rotation entry 8064 in the three-prime certificates modulo 29. -/
noncomputable def o29x8064 : Panels.Entry :=
  ⟨((-319,290,-58),(-242,-305,-194),(170,110,-385)),1,3,23⟩
/-- Rotation entry 8065 in the three-prime certificates modulo 29. -/
noncomputable def o29x8065 : Panels.Entry :=
  ⟨((-175,386,-98),(-190,-175,-350),(350,98,-239)),2,6,15⟩
/-- Rotation entry 8066 in the three-prime certificates modulo 29. -/
noncomputable def o29x8066 : Panels.Entry := ⟨((-65,350,250),(430,47,46),(-10,-254,353)),3,5,6⟩
/-- Rotation entry 8067 in the three-prime certificates modulo 29. -/
noncomputable def o29x8067 : Panels.Entry :=
  ⟨((-305,254,178),(-110,-322,271),(-290,-145,-290)),3,6,10⟩
/-- Rotation entry 8068 in the three-prime certificates modulo 29. -/
noncomputable def o29x8068 : Panels.Entry := ⟨((-415,46,122),(-110,95,-410),(70,422,79)),3,6,14⟩
/-- Rotation entry 8069 in the three-prime certificates modulo 29. -/
noncomputable def o29x8069 : Panels.Entry := ⟨((145,238,334),(290,191,-262),(290,-310,95)),1,5,30⟩
/-- Rotation entry 8070 in the three-prime certificates modulo 29. -/
noncomputable def o29x8070 : Panels.Entry := ⟨((143,250,326),(410,-65,-130),(26,-350,257)),3,3,15⟩
/-- Rotation entry 8071 in the three-prime certificates modulo 29. -/
noncomputable def o29x8071 : Panels.Entry := ⟨((-65,250,-350),(10,-353,-254),(430,46,-47)),1,5,10⟩
/-- Rotation entry 8072 in the three-prime certificates modulo 29. -/
noncomputable def o29x8072 : Panels.Entry := ⟨((305,242,-194),(110,170,385),(-290,319,-58)),2,5,16⟩
/-- Rotation entry 8073 in the three-prime certificates modulo 29. -/
noncomputable def o29x8073 : Panels.Entry := ⟨((-65,130,410),(250,-326,143),(-350,-257,26)),2,6,27⟩
/-- Rotation entry 8074 in the three-prime certificates modulo 29. -/
noncomputable def o29x8074 : Panels.Entry := ⟨((-415,-70,110),(-130,194,-367),(-10,383,206)),1,6,13⟩
/-- Rotation entry 8075 in the three-prime certificates modulo 29. -/
noncomputable def o29x8075 : Panels.Entry := ⟨((-415,122,46),(-110,-410,95),(-70,-79,-422)),2,5,17⟩
/-- Rotation entry 8076 in the three-prime certificates modulo 29. -/
noncomputable def o29x8076 : Panels.Entry := ⟨((-95,334,-262),(310,238,191),(-290,145,290)),2,6,17⟩
/-- Rotation entry 8077 in the three-prime certificates modulo 29. -/
noncomputable def o29x8077 : Panels.Entry :=
  ⟨((-385,-190,70),(70,-266,-337),(-190,287,-266)),2,6,22⟩
/-- Rotation entry 8078 in the three-prime certificates modulo 29. -/
noncomputable def o29x8078 : Panels.Entry := ⟨((-65,266,-338),(130,338,241),(-410,65,130)),3,6,15⟩
/-- Rotation entry 8079 in the three-prime certificates modulo 29. -/
noncomputable def o29x8079 : Panels.Entry := ⟨((-45,-360,-240),(-408,-45,144),(144,-240,333)),0,3,5⟩
/-- Rotation entry 8080 in the three-prime certificates modulo 29. -/
noncomputable def o29x8080 : Panels.Entry := ⟨((-95,-290,310),(-262,290,191),(334,145,238)),1,3,2⟩
/-- Rotation entry 8081 in the three-prime certificates modulo 29. -/
noncomputable def o29x8081 : Panels.Entry := ⟨((49,-110,418),(110,410,95),(418,-95,-74)),1,3,18⟩
/-- Rotation entry 8082 in the three-prime certificates modulo 29. -/
noncomputable def o29x8082 : Panels.Entry := ⟨((175,-398,-14),(350,161,-202),(-190,-70,-385)),1,5,5⟩
/-- Rotation entry 8083 in the three-prime certificates modulo 29. -/
noncomputable def o29x8083 : Panels.Entry := ⟨((353,-46,250),(254,47,-350),(-10,-430,-65)),2,1,10⟩
/-- Rotation entry 8084 in the three-prime certificates modulo 29. -/
noncomputable def o29x8084 : Panels.Entry := ⟨((145,-290,290),(-238,191,310),(334,262,95)),2,1,21⟩
/-- Rotation entry 8085 in the three-prime certificates modulo 29. -/
noncomputable def o29x8085 : Panels.Entry := ⟨((385,-110,170),(194,305,-242),(58,-290,-319)),2,3,6⟩
/-- Rotation entry 8086 in the three-prime certificates modulo 29. -/
noncomputable def o29x8086 : Panels.Entry := ⟨((415,-110,-70),(122,410,79),(46,-95,422)),2,3,16⟩
/-- Rotation entry 8087 in the three-prime certificates modulo 29. -/
noncomputable def o29x8087 : Panels.Entry := ⟨((-175,-250,310),(166,262,305),(362,-241,10)),2,4,20⟩
/-- Rotation entry 8088 in the three-prime certificates modulo 29. -/
noncomputable def o29x8088 : Panels.Entry := ⟨((143,-26,410),(250,350,-65),(326,-257,-130)),3,1,26⟩
/-- Rotation entry 8089 in the three-prime certificates modulo 29. -/
noncomputable def o29x8089 : Panels.Entry := ⟨((-31,-58,430),(-410,145,-10),(142,406,65)),2,1,3⟩
/-- Rotation entry 8090 in the three-prime certificates modulo 29. -/
noncomputable def o29x8090 : Panels.Entry := ⟨((-79,-422,-70),(-122,-46,415),(410,-95,110)),3,1,28⟩
/-- Rotation entry 8091 in the three-prime certificates modulo 29. -/
noncomputable def o29x8091 : Panels.Entry :=
  ⟨((-95,-394,-158),(-310,175,-250),(-290,-58,319)),3,6,26⟩
/-- Rotation entry 8092 in the three-prime certificates modulo 29. -/
noncomputable def o29x8092 : Panels.Entry := ⟨((261,-240,252),(348,180,-189),(0,-315,-300)),0,3,29⟩
/-- Rotation entry 8093 in the three-prime certificates modulo 29. -/
noncomputable def o29x8093 : Panels.Entry := ⟨((-305,-298,-86),(10,-130,415),(310,-289,-98)),3,6,24⟩
/-- Rotation entry 8094 in the three-prime certificates modulo 29. -/
noncomputable def o29x8094 : Panels.Entry := ⟨((-79,-122,410),(422,46,95),(70,-415,-110)),3,1,11⟩
/-- Rotation entry 8095 in the three-prime certificates modulo 29. -/
noncomputable def o29x8095 : Panels.Entry := ⟨((-165,-72,396),(360,165,180),(180,-396,3)),0,6,11⟩
/-- Rotation entry 8096 in the three-prime certificates modulo 29. -/
noncomputable def o29x8096 : Panels.Entry :=
  ⟨((-175,-166,362),(-250,-262,-241),(310,-305,10)),1,5,11⟩
/-- Rotation entry 8097 in the three-prime certificates modulo 29. -/
noncomputable def o29x8097 : Panels.Entry := ⟨((-175,166,362),(310,305,10),(250,-262,241)),3,6,5⟩
/-- Rotation entry 8098 in the three-prime certificates modulo 29. -/
noncomputable def o29x8098 : Panels.Entry := ⟨((-45,-360,240),(432,-24,45),(24,-243,-360)),0,1,6⟩
/-- Rotation entry 8099 in the three-prime certificates modulo 29. -/
noncomputable def o29x8099 : Panels.Entry := ⟨((305,-310,-10),(110,95,410),(290,290,-145)),1,0,20⟩
/-- Rotation entry 8100 in the three-prime certificates modulo 29. -/
noncomputable def o29x8100 : Panels.Entry :=
  ⟨((-165,-360,-180),(-72,-165,396),(396,-180,-3)),0,3,20⟩
/-- Rotation entry 8101 in the three-prime certificates modulo 29. -/
noncomputable def o29x8101 : Panels.Entry := ⟨((-95,-110,-410),(-418,-49,110),(74,-418,95)),1,1,11⟩
/-- Rotation entry 8102 in the three-prime certificates modulo 29. -/
noncomputable def o29x8102 : Panels.Entry :=
  ⟨((145,-290,-290),(322,271,-110),(-254,178,-305)),1,1,25⟩
/-- Rotation entry 8103 in the three-prime certificates modulo 29. -/
noncomputable def o29x8103 : Panels.Entry :=
  ⟨((193,-110,-374),(-110,385,-170),(-374,-170,-143)),1,3,13⟩
/-- Rotation entry 8104 in the three-prime certificates modulo 29. -/
noncomputable def o29x8104 : Panels.Entry := ⟨((145,10,-410),(-406,65,-142),(-58,-430,-31)),1,3,30⟩
/-- Rotation entry 8105 in the three-prime certificates modulo 29. -/
noncomputable def o29x8105 : Panels.Entry := ⟨((191,-290,-262),(310,290,-95),(-238,145,-334)),3,2,3⟩
/-- Rotation entry 8106 in the three-prime certificates modulo 29. -/
noncomputable def o29x8106 : Panels.Entry :=
  ⟨((239,-98,-350),(-98,386,-175),(-350,-175,-190)),4,1,7⟩
/-- Rotation entry 8107 in the three-prime certificates modulo 29. -/
noncomputable def o29x8107 : Panels.Entry := ⟨((31,-430,-58),(-410,-10,-145),(-142,-65,406)),4,3,4⟩
/-- Rotation entry 8108 in the three-prime certificates modulo 29. -/
noncomputable def o29x8108 : Panels.Entry := ⟨((257,-350,-26),(130,65,410),(326,250,-143)),4,3,8⟩
/-- Rotation entry 8109 in the three-prime certificates modulo 29. -/
noncomputable def o29x8109 : Panels.Entry := ⟨((-95,-394,158),(290,58,319),(310,-175,-250)),4,5,25⟩
/-- Rotation entry 8110 in the three-prime certificates modulo 29. -/
noncomputable def o29x8110 : Panels.Entry := ⟨((385,-190,-70),(190,287,266),(70,266,-337)),4,5,28⟩
/-- Rotation entry 8111 in the three-prime certificates modulo 29. -/
noncomputable def o29x8111 : Panels.Entry := ⟨((145,-58,-406),(-410,-31,-142),(10,-430,65)),4,6,8⟩
/-- Rotation entry 8112 in the three-prime certificates modulo 29. -/
noncomputable def o29x8112 : Panels.Entry := ⟨((65,-430,-10),(406,58,145),(142,31,-410)),1,1,17⟩
/-- Rotation entry 8113 in the three-prime certificates modulo 29. -/
noncomputable def o29x8113 : Panels.Entry :=
  ⟨((305,-262,-166),(-10,-241,362),(-310,-250,-175)),1,5,27⟩
/-- Rotation entry 8114 in the three-prime certificates modulo 29. -/
noncomputable def o29x8114 : Panels.Entry :=
  ⟨((-305,-166,-262),(10,362,-241),(310,-175,-250)),4,6,25⟩
/-- Rotation entry 8115 in the three-prime certificates modulo 29. -/
noncomputable def o29x8115 : Panels.Entry := ⟨((175,-386,-98),(190,175,-350),(350,98,239)),1,5,16⟩
/-- Rotation entry 8116 in the three-prime certificates modulo 29. -/
noncomputable def o29x8116 : Panels.Entry := ⟨((-175,-394,-58),(-250,158,-319),(-310,95,290)),1,6,4⟩
/-- Rotation entry 8117 in the three-prime certificates modulo 29. -/
noncomputable def o29x8117 : Panels.Entry := ⟨((305,86,-298),(310,-98,289),(-10,-415,-130)),1,6,28⟩
/-- Rotation entry 8118 in the three-prime certificates modulo 29. -/
noncomputable def o29x8118 : Panels.Entry :=
  ⟨((65,-130,-410),(-338,241,-130),(-266,-338,65)),2,1,27⟩
/-- Rotation entry 8119 in the three-prime certificates modulo 29. -/
noncomputable def o29x8119 : Panels.Entry := ⟨((-95,-410,110),(74,95,418),(418,-110,-49)),2,3,7⟩
/-- Rotation entry 8120 in the three-prime certificates modulo 29. -/
noncomputable def o29x8120 : Panels.Entry :=
  ⟨((193,-374,110),(374,143,-170),(-110,-170,-385)),2,4,16⟩
/-- Rotation entry 8121 in the three-prime certificates modulo 29. -/
noncomputable def o29x8121 : Panels.Entry :=
  ⟨((-385,-170,-110),(-194,242,305),(58,-319,290)),4,4,10⟩
/-- Rotation entry 8122 in the three-prime certificates modulo 29. -/
noncomputable def o29x8122 : Panels.Entry := ⟨((-305,-310,-10),(-298,289,130),(86,-98,415)),4,4,13⟩
/-- Rotation entry 8123 in the three-prime certificates modulo 29. -/
noncomputable def o29x8123 : Panels.Entry :=
  ⟨((257,-130,-326),(26,410,-143),(-350,-65,-250)),2,3,20⟩
/-- Rotation entry 8124 in the three-prime certificates modulo 29. -/
noncomputable def o29x8124 : Panels.Entry := ⟨((-175,14,-398),(350,-202,-161),(-190,-385,70)),2,5,8⟩
/-- Rotation entry 8125 in the three-prime certificates modulo 29. -/
noncomputable def o29x8125 : Panels.Entry :=
  ⟨((-65,-350,-250),(350,-190,175),(250,175,-310)),2,0,11⟩
/-- Rotation entry 8126 in the three-prime certificates modulo 29. -/
noncomputable def o29x8126 : Panels.Entry := ⟨((353,-250,46),(254,350,-47),(10,-65,-430)),2,3,5⟩
/-- Rotation entry 8127 in the three-prime certificates modulo 29. -/
noncomputable def o29x8127 : Panels.Entry :=
  ⟨((-175,-190,-350),(-386,175,98),(-98,-350,239)),2,3,23⟩
/-- Rotation entry 8128 in the three-prime certificates modulo 29. -/
noncomputable def o29x8128 : Panels.Entry := ⟨((-145,-410,10),(-406,145,58),(58,-10,431)),4,3,29⟩
/-- Rotation entry 8129 in the three-prime certificates modulo 29. -/
noncomputable def o29x8129 : Panels.Entry := ⟨((65,-430,10),(-406,-58,145),(142,31,410)),2,1,18⟩
/-- Rotation entry 8130 in the three-prime certificates modulo 29. -/
noncomputable def o29x8130 : Panels.Entry := ⟨((319,-170,-242),(290,110,305),(58,385,-194)),1,3,29⟩
/-- Rotation entry 8131 in the three-prime certificates modulo 29. -/
noncomputable def o29x8131 : Panels.Entry := ⟨((-45,-240,-360),(-24,-360,243),(432,-45,-24)),0,2,7⟩
/-- Rotation entry 8132 in the three-prime certificates modulo 29. -/
noncomputable def o29x8132 : Panels.Entry := ⟨((79,-422,-70),(410,95,-110),(-122,46,-415)),2,4,21⟩
/-- Rotation entry 8133 in the three-prime certificates modulo 29. -/
noncomputable def o29x8133 : Panels.Entry := ⟨((-367,-206,110),(-130,10,-415),(-194,383,70)),3,1,15⟩
/-- Rotation entry 8134 in the three-prime certificates modulo 29. -/
noncomputable def o29x8134 : Panels.Entry := ⟨((-333,-240,144),(-240,360,45),(144,45,408)),0,3,26⟩
/-- Rotation entry 8135 in the three-prime certificates modulo 29. -/
noncomputable def o29x8135 : Panels.Entry := ⟨((-319,-290,-58),(-250,310,-175),(-158,95,394)),3,3,8⟩
/-- Rotation entry 8136 in the three-prime certificates modulo 29. -/
noncomputable def o29x8136 : Panels.Entry :=
  ⟨((145,-238,334),(290,-191,-262),(-290,-310,-95)),3,6,29⟩
/-- Rotation entry 8137 in the three-prime certificates modulo 29. -/
noncomputable def o29x8137 : Panels.Entry := ⟨((-315,0,300),(-180,348,-189),(240,261,252)),0,6,3⟩
/-- Rotation entry 8138 in the three-prime certificates modulo 29. -/
noncomputable def o29x8138 : Panels.Entry := ⟨((-45,-24,432),(360,-243,24),(-240,-360,-45)),0,6,23⟩
/-- Rotation entry 8139 in the three-prime certificates modulo 29. -/
noncomputable def o29x8139 : Panels.Entry := ⟨((-385,58,194),(170,319,242),(110,-290,305)),3,5,2⟩
/-- Rotation entry 8140 in the three-prime certificates modulo 29. -/
noncomputable def o29x8140 : Panels.Entry := ⟨((-45,144,408),(-240,333,-144),(360,240,-45)),0,6,16⟩
/-- Rotation entry 8141 in the three-prime certificates modulo 29. -/
noncomputable def o29x8141 : Panels.Entry := ⟨((95,-290,-310),(158,319,-250),(-394,58,-175)),3,1,2⟩
/-- Rotation entry 8142 in the three-prime certificates modulo 29. -/
noncomputable def o29x8142 : Panels.Entry := ⟨((161,-202,350),(70,385,190),(398,14,-175)),1,1,15⟩
/-- Rotation entry 8143 in the three-prime certificates modulo 29. -/
noncomputable def o29x8143 : Panels.Entry :=
  ⟨((-319,58,290),(242,-194,305),(-170,-385,-110)),3,1,27⟩
/-- Rotation entry 8144 in the three-prime certificates modulo 29. -/
noncomputable def o29x8144 : Panels.Entry := ⟨((353,-10,254),(250,-65,-350),(-46,-430,47)),1,2,27⟩
/-- Rotation entry 8145 in the three-prime certificates modulo 29. -/
noncomputable def o29x8145 : Panels.Entry :=
  ⟨((193,-110,374),(110,-385,-170),(-374,-170,143)),2,2,14⟩
/-- Rotation entry 8146 in the three-prime certificates modulo 29. -/
noncomputable def o29x8146 : Panels.Entry := ⟨((385,58,194),(170,-319,-242),(-110,-290,305)),2,5,3⟩
/-- Rotation entry 8147 in the three-prime certificates modulo 29. -/
noncomputable def o29x8147 : Panels.Entry := ⟨((95,74,418),(110,-418,49),(-410,-95,110)),2,6,21⟩
/-- Rotation entry 8148 in the three-prime certificates modulo 29. -/
noncomputable def o29x8148 : Panels.Entry := ⟨((257,-26,350),(326,-143,-250),(-130,-410,65)),3,4,12⟩
/-- Rotation entry 8149 in the three-prime certificates modulo 29. -/
noncomputable def o29x8149 : Panels.Entry := ⟨((193,374,110),(374,-143,-170),(110,-170,385)),4,1,18⟩
/-- Rotation entry 8150 in the three-prime certificates modulo 29. -/
noncomputable def o29x8150 : Panels.Entry := ⟨((-305,290,110),(-10,145,-410),(310,290,95)),4,0,2⟩
/-- Rotation entry 8151 in the three-prime certificates modulo 29. -/
noncomputable def o29x8151 : Panels.Entry := ⟨((319,290,-58),(242,-305,-194),(170,-110,385)),4,2,26⟩
/-- Rotation entry 8152 in the three-prime certificates modulo 29. -/
noncomputable def o29x8152 : Panels.Entry :=
  ⟨((-271,110,322),(-290,-290,-145),(-178,305,-254)),2,2,19⟩
/-- Rotation entry 8153 in the three-prime certificates modulo 29. -/
noncomputable def o29x8153 : Panels.Entry := ⟨((45,240,360),(144,333,-240),(408,-144,45)),0,4,7⟩
/-- Rotation entry 8154 in the three-prime certificates modulo 29. -/
noncomputable def o29x8154 : Panels.Entry := ⟨((305,10,310),(-166,-362,175),(262,-241,-250)),4,4,15⟩
/-- Rotation entry 8155 in the three-prime certificates modulo 29. -/
noncomputable def o29x8155 : Panels.Entry := ⟨((415,10,130),(130,-65,-410),(-10,-430,65)),1,0,9⟩
/-- Rotation entry 8156 in the three-prime certificates modulo 29. -/
noncomputable def o29x8156 : Panels.Entry := ⟨((45,-408,144),(-240,-144,-333),(-360,45,240)),0,6,20⟩
/-- Rotation entry 8157 in the three-prime certificates modulo 29. -/
noncomputable def o29x8157 : Panels.Entry := ⟨((305,194,242),(290,-58,-319),(110,-385,170)),1,5,13⟩
/-- Rotation entry 8158 in the three-prime certificates modulo 29. -/
noncomputable def o29x8158 : Panels.Entry := ⟨((415,-110,70),(130,367,-194),(-10,206,383)),1,5,15⟩
/-- Rotation entry 8159 in the three-prime certificates modulo 29. -/
noncomputable def o29x8159 : Panels.Entry := ⟨((-47,-350,254),(46,250,353),(430,-65,-10)),2,2,25⟩
/-- Rotation entry 8160 in the three-prime certificates modulo 29. -/
noncomputable def o29x8160 : Panels.Entry := ⟨((305,166,262),(-310,175,250),(10,362,-241)),4,6,25⟩
/-- Rotation entry 8161 in the three-prime certificates modulo 29. -/
noncomputable def o29x8161 : Panels.Entry :=
  ⟨((145,-322,-254),(290,271,-178),(290,-110,305)),3,6,30⟩
/-- Rotation entry 8162 in the three-prime certificates modulo 29. -/
noncomputable def o29x8162 : Panels.Entry := ⟨((319,-58,290),(158,394,-95),(250,-175,-310)),4,1,5⟩
/-- Rotation entry 8163 in the three-prime certificates modulo 29. -/
noncomputable def o29x8163 : Panels.Entry := ⟨((165,-360,180),(396,180,-3),(72,-165,-396)),0,3,14⟩
/-- Rotation entry 8164 in the three-prime certificates modulo 29. -/
noncomputable def o29x8164 : Panels.Entry := ⟨((191,238,310),(-262,334,-95),(290,145,-290)),4,1,9⟩
/-- Rotation entry 8165 in the three-prime certificates modulo 29. -/
noncomputable def o29x8165 : Panels.Entry :=
  ⟨((-191,-310,238),(-262,-95,-334),(-290,290,145)),3,3,5⟩
/-- Rotation entry 8166 in the three-prime certificates modulo 29. -/
noncomputable def o29x8166 : Panels.Entry := ⟨((289,-310,98),(298,305,86),(130,-10,-415)),4,3,16⟩
/-- Rotation entry 8167 in the three-prime certificates modulo 29. -/
noncomputable def o29x8167 : Panels.Entry := ⟨((-95,290,310),(-334,145,-238),(-262,-290,191)),3,3,2⟩
/-- Rotation entry 8168 in the three-prime certificates modulo 29. -/
noncomputable def o29x8168 : Panels.Entry :=
  ⟨((145,-254,322),(-290,-305,-110),(-290,178,271)),1,6,30⟩
/-- Rotation entry 8169 in the three-prime certificates modulo 29. -/
noncomputable def o29x8169 : Panels.Entry :=
  ⟨((271,110,322),(290,-290,-145),(-178,-305,254)),3,3,14⟩
/-- Rotation entry 8170 in the three-prime certificates modulo 29. -/
noncomputable def o29x8170 : Panels.Entry := ⟨((319,250,158),(290,-310,-95),(-58,-175,394)),2,3,29⟩
/-- Rotation entry 8171 in the three-prime certificates modulo 29. -/
noncomputable def o29x8171 : Panels.Entry := ⟨((145,58,406),(10,430,-65),(410,-31,-142)),1,6,9⟩
/-- Rotation entry 8172 in the three-prime certificates modulo 29. -/
noncomputable def o29x8172 : Panels.Entry := ⟨((257,26,350),(130,-410,-65),(-326,-143,250)),1,1,6⟩
/-- Rotation entry 8173 in the three-prime certificates modulo 29. -/
noncomputable def o29x8173 : Panels.Entry :=
  ⟨((-257,-26,350),(-326,-143,-250),(-130,410,-65)),2,1,5⟩
/-- Rotation entry 8174 in the three-prime certificates modulo 29. -/
noncomputable def o29x8174 : Panels.Entry := ⟨((-241,-130,338),(-130,410,65),(-338,-65,-266)),1,3,6⟩
/-- Rotation entry 8175 in the three-prime certificates modulo 29. -/
noncomputable def o29x8175 : Panels.Entry := ⟨((-47,46,430),(-350,250,-65),(254,353,-10)),1,4,16⟩
/-- Rotation entry 8176 in the three-prime certificates modulo 29. -/
noncomputable def o29x8176 : Panels.Entry := ⟨((315,0,-300),(240,-261,252),(180,348,189)),0,5,3⟩
/-- Rotation entry 8177 in the three-prime certificates modulo 29. -/
noncomputable def o29x8177 : Panels.Entry := ⟨((-241,-130,-338),(130,-410,65),(338,65,-266)),2,2,5⟩
/-- Rotation entry 8178 in the three-prime certificates modulo 29. -/
noncomputable def o29x8178 : Panels.Entry := ⟨((383,-10,-206),(194,-130,367),(70,415,110)),2,2,6⟩
/-- Rotation entry 8179 in the three-prime certificates modulo 29. -/
noncomputable def o29x8179 : Panels.Entry := ⟨((-145,-10,-410),(-58,-430,31),(406,-65,-142)),2,2,29⟩
/-- Rotation entry 8180 in the three-prime certificates modulo 29. -/
noncomputable def o29x8180 : Panels.Entry := ⟨((385,170,-110),(-58,319,290),(-194,242,-305)),3,4,9⟩
/-- Rotation entry 8181 in the three-prime certificates modulo 29. -/
noncomputable def o29x8181 : Panels.Entry := ⟨((-95,410,-110),(46,122,415),(422,79,-70)),3,4,10⟩
/-- Rotation entry 8182 in the three-prime certificates modulo 29. -/
noncomputable def o29x8182 : Panels.Entry :=
  ⟨((-65,-130,-410),(-250,-326,143),(350,-257,26)),3,6,22⟩
/-- Rotation entry 8183 in the three-prime certificates modulo 29. -/
noncomputable def o29x8183 : Panels.Entry := ⟨((289,-130,-298),(310,-10,305),(98,415,-86)),4,2,9⟩
/-- Rotation entry 8184 in the three-prime certificates modulo 29. -/
noncomputable def o29x8184 : Panels.Entry := ⟨((-65,350,-250),(-410,26,143),(-130,-257,-326)),4,5,5⟩
/-- Rotation entry 8185 in the three-prime certificates modulo 29. -/
noncomputable def o29x8185 : Panels.Entry := ⟨((415,110,-70),(10,206,383),(-130,367,-194)),4,5,18⟩
/-- Rotation entry 8186 in the three-prime certificates modulo 29. -/
noncomputable def o29x8186 : Panels.Entry :=
  ⟨((145,290,-290),(-334,262,95),(-238,-191,-310)),3,4,28⟩
/-- Rotation entry 8187 in the three-prime certificates modulo 29. -/
noncomputable def o29x8187 : Panels.Entry := ⟨((145,-334,-238),(290,-95,310),(290,262,-191)),4,6,29⟩
/-- Rotation entry 8188 in the three-prime certificates modulo 29. -/
noncomputable def o29x8188 : Panels.Entry :=
  ⟨((-145,-290,-290),(-254,-178,305),(322,-271,110)),4,4,24⟩
/-- Rotation entry 8189 in the three-prime certificates modulo 29. -/
noncomputable def o29x8189 : Panels.Entry := ⟨((95,290,-310),(-410,145,10),(-110,-290,-305)),1,0,2⟩
/-- Rotation entry 8190 in the three-prime certificates modulo 29. -/
noncomputable def o29x8190 : Panels.Entry :=
  ⟨((-145,-290,-290),(10,-310,305),(410,-95,-110)),4,0,27⟩
/-- Rotation entry 8191 in the three-prime certificates modulo 29. -/
noncomputable def o29x8191 : Panels.Entry := ⟨((-45,240,-360),(-432,-45,24),(24,-360,-243)),0,2,9⟩
/-- Rotation entry 8192 in the three-prime certificates modulo 29. -/
noncomputable def o29x8192 : Panels.Entry := ⟨((305,-10,-310),(262,241,250),(-166,362,-175)),1,1,18⟩
/-- Rotation entry 8193 in the three-prime certificates modulo 29. -/
noncomputable def o29x8193 : Panels.Entry := ⟨((367,-110,-206),(194,-70,383),(130,415,10)),1,3,14⟩
/-- Rotation entry 8194 in the three-prime certificates modulo 29. -/
noncomputable def o29x8194 : Panels.Entry :=
  ⟨((-337,-70,-266),(-70,-385,190),(266,-190,-287)),2,2,16⟩
/-- Rotation entry 8195 in the three-prime certificates modulo 29. -/
noncomputable def o29x8195 : Panels.Entry := ⟨((161,-70,-398),(202,385,14),(-350,190,-175)),2,3,11⟩
/-- Rotation entry 8196 in the three-prime certificates modulo 29. -/
noncomputable def o29x8196 : Panels.Entry := ⟨((65,142,-406),(10,410,145),(-430,31,-58)),3,6,1⟩
/-- Rotation entry 8197 in the three-prime certificates modulo 29. -/
noncomputable def o29x8197 : Panels.Entry := ⟨((289,-298,-130),(98,-86,415),(310,305,-10)),4,1,6⟩
/-- Rotation entry 8198 in the three-prime certificates modulo 29. -/
noncomputable def o29x8198 : Panels.Entry := ⟨((-47,-430,-46),(350,-65,250),(254,10,-353)),4,2,14⟩
/-- Rotation entry 8199 in the three-prime certificates modulo 29. -/
noncomputable def o29x8199 : Panels.Entry :=
  ⟨((-175,-98,-386),(-350,239,98),(-190,-350,175)),4,6,14⟩
/-- Rotation entry 8200 in the three-prime certificates modulo 29. -/
noncomputable def o29x8200 : Panels.Entry := ⟨((385,-70,-190),(190,266,287),(-70,337,-266)),4,6,26⟩
/-- Rotation entry 8201 in the three-prime certificates modulo 29. -/
noncomputable def o29x8201 : Panels.Entry := ⟨((65,-250,-350),(10,-353,254),(430,46,47)),2,6,9⟩
/-- Rotation entry 8202 in the three-prime certificates modulo 29. -/
noncomputable def o29x8202 : Panels.Entry := ⟨((-175,190,-350),(-98,350,239),(-386,-175,98)),4,3,25⟩
/-- Rotation entry 8203 in the three-prime certificates modulo 29. -/
noncomputable def o29x8203 : Panels.Entry := ⟨((387,-84,-180),(84,-288,315),(180,315,240)),0,1,17⟩
/-- Rotation entry 8204 in the three-prime certificates modulo 29. -/
noncomputable def o29x8204 : Panels.Entry :=
  ⟨((305,-262,166),(310,250,-175),(-10,-241,-362)),2,6,28⟩
/-- Rotation entry 8205 in the three-prime certificates modulo 29. -/
noncomputable def o29x8205 : Panels.Entry := ⟨((-165,72,-396),(180,396,-3),(-360,165,180)),0,6,6⟩
/-- Rotation entry 8206 in the three-prime certificates modulo 29. -/
noncomputable def o29x8206 : Panels.Entry := ⟨((241,-130,-338),(130,410,-65),(-338,65,-266)),3,3,12⟩
/-- Rotation entry 8207 in the three-prime certificates modulo 29. -/
noncomputable def o29x8207 : Panels.Entry := ⟨((65,-410,130),(250,143,326),(350,-26,-257)),4,6,23⟩
/-- Rotation entry 8208 in the three-prime certificates modulo 29. -/
noncomputable def o29x8208 : Panels.Entry := ⟨((257,-326,130),(350,250,-65),(26,-143,-410)),4,4,17⟩
/-- Rotation entry 8209 in the three-prime certificates modulo 29. -/
noncomputable def o29x8209 : Panels.Entry := ⟨((-47,-430,46),(-254,-10,-353),(350,-65,-250)),3,3,13⟩
/-- Rotation entry 8210 in the three-prime certificates modulo 29. -/
noncomputable def o29x8210 : Panels.Entry := ⟨((175,-190,-350),(386,175,98),(-98,350,-239)),3,2,26⟩
/-- Rotation entry 8211 in the three-prime certificates modulo 29. -/
noncomputable def o29x8211 : Panels.Entry :=
  ⟨((145,254,-322),(290,-305,-110),(-290,-178,-271)),4,6,30⟩
/-- Rotation entry 8212 in the three-prime certificates modulo 29. -/
noncomputable def o29x8212 : Panels.Entry := ⟨((47,-254,-350),(-430,10,-65),(46,353,-250)),4,1,21⟩
/-- Rotation entry 8213 in the three-prime certificates modulo 29. -/
noncomputable def o29x8213 : Panels.Entry := ⟨((-95,74,-418),(-410,95,110),(-110,-418,-49)),4,5,27⟩
/-- Rotation entry 8214 in the three-prime certificates modulo 29. -/
noncomputable def o29x8214 : Panels.Entry := ⟨((-305,86,-298),(-10,415,130),(-310,-98,289)),4,6,21⟩
/-- Rotation entry 8215 in the three-prime certificates modulo 29. -/
noncomputable def o29x8215 : Panels.Entry := ⟨((175,362,-166),(250,-241,-262),(-310,10,-305)),4,6,9⟩
/-- Rotation entry 8216 in the three-prime certificates modulo 29. -/
noncomputable def o29x8216 : Panels.Entry :=
  ⟨((385,110,-170),(-170,374,-143),(-110,-193,-374)),3,5,11⟩
/-- Rotation entry 8217 in the three-prime certificates modulo 29. -/
noncomputable def o29x8217 : Panels.Entry := ⟨((-319,58,-290),(170,385,-110),(-242,194,305)),4,1,28⟩
/-- Rotation entry 8218 in the three-prime certificates modulo 29. -/
noncomputable def o29x8218 : Panels.Entry := ⟨((-79,70,-422),(410,-110,-95),(122,415,46)),4,2,24⟩
/-- Rotation entry 8219 in the three-prime certificates modulo 29. -/
noncomputable def o29x8219 : Panels.Entry := ⟨((-47,430,-46),(350,65,250),(-254,10,353)),2,2,20⟩
/-- Rotation entry 8220 in the three-prime certificates modulo 29. -/
noncomputable def o29x8220 : Panels.Entry :=
  ⟨((-385,-190,-70),(14,-175,398),(202,-350,-161)),1,3,21⟩
/-- Rotation entry 8221 in the three-prime certificates modulo 29. -/
noncomputable def o29x8221 : Panels.Entry := ⟨((95,310,-290),(-334,238,145),(-262,-191,-290)),4,1,4⟩
/-- Rotation entry 8222 in the three-prime certificates modulo 29. -/
noncomputable def o29x8222 : Panels.Entry :=
  ⟨((143,-170,-374),(374,-110,193),(-170,-385,110)),4,3,28⟩
/-- Rotation entry 8223 in the three-prime certificates modulo 29. -/
noncomputable def o29x8223 : Panels.Entry :=
  ⟨((-305,254,-178),(-290,-145,290),(-110,-322,-271)),4,5,9⟩
/-- Rotation entry 8224 in the three-prime certificates modulo 29. -/
noncomputable def o29x8224 : Panels.Entry := ⟨((-385,58,-194),(-110,290,305),(-170,-319,242)),4,6,3⟩
/-- Rotation entry 8225 in the three-prime certificates modulo 29. -/
noncomputable def o29x8225 : Panels.Entry := ⟨((-95,110,-410),(418,-49,-110),(74,418,95)),3,4,5⟩
/-- Rotation entry 8226 in the three-prime certificates modulo 29. -/
noncomputable def o29x8226 : Panels.Entry := ⟨((65,-338,-266),(410,130,-65),(-130,241,-338)),4,6,19⟩
/-- Rotation entry 8227 in the three-prime certificates modulo 29. -/
noncomputable def o29x8227 : Panels.Entry := ⟨((319,290,58),(-58,145,-406),(-290,290,145)),3,3,0⟩
/-- Rotation entry 8228 in the three-prime certificates modulo 29. -/
noncomputable def o29x8228 : Panels.Entry := ⟨((45,240,360),(-360,-180,165),(240,-315,180)),0,0,7⟩
/-- Rotation entry 8229 in the three-prime certificates modulo 29. -/
noncomputable def o29x8229 : Panels.Entry := ⟨((385,-110,170),(-70,-415,-110),(190,70,-385)),2,0,6⟩
/-- Rotation entry 8230 in the three-prime certificates modulo 29. -/
noncomputable def o29x8230 : Panels.Entry := ⟨((385,-170,110),(-190,-385,70),(70,-110,-415)),2,0,8⟩
/-- Rotation entry 8231 in the three-prime certificates modulo 29. -/
noncomputable def o29x8231 : Panels.Entry := ⟨((65,350,250),(-250,-175,310),(350,-190,175)),2,0,11⟩
/-- Rotation entry 8232 in the three-prime certificates modulo 29. -/
noncomputable def o29x8232 : Panels.Entry := ⟨((415,110,70),(110,-170,-385),(-70,385,-190)),3,0,17⟩
/-- Rotation entry 8233 in the three-prime certificates modulo 29. -/
noncomputable def o29x8233 : Panels.Entry := ⟨((175,350,190),(-310,250,-175),(-250,-65,350)),3,0,21⟩
/-- Rotation entry 8234 in the three-prime certificates modulo 29. -/
noncomputable def o29x8234 : Panels.Entry := ⟨((315,-84,288),(-180,-387,84),(240,-180,-315)),0,5,11⟩
/-- Rotation entry 8235 in the three-prime certificates modulo 29. -/
noncomputable def o29x8235 : Panels.Entry := ⟨((315,-180,-240),(0,348,-261),(300,189,252)),0,5,23⟩
/-- Rotation entry 8236 in the three-prime certificates modulo 29. -/
noncomputable def o29x8236 : Panels.Entry := ⟨((305,110,290),(-242,-170,319),(194,-385,-58)),1,2,4⟩
/-- Rotation entry 8237 in the three-prime certificates modulo 29. -/
noncomputable def o29x8237 : Panels.Entry := ⟨((257,350,26),(-326,250,-143),(-130,65,410)),1,2,9⟩
/-- Rotation entry 8238 in the three-prime certificates modulo 29. -/
noncomputable def o29x8238 : Panels.Entry :=
  ⟨((383,-70,194),(-206,-110,367),(-10,-415,-130)),1,2,28⟩
/-- Rotation entry 8239 in the three-prime certificates modulo 29. -/
noncomputable def o29x8239 : Panels.Entry := ⟨((145,406,58),(-410,145,10),(-10,-58,431)),1,5,2⟩
/-- Rotation entry 8240 in the three-prime certificates modulo 29. -/
noncomputable def o29x8240 : Panels.Entry :=
  ⟨((385,-110,-170),(-170,-374,-143),(110,-193,374)),1,6,5⟩
/-- Rotation entry 8241 in the three-prime certificates modulo 29. -/
noncomputable def o29x8241 : Panels.Entry := ⟨((145,58,406),(-10,-430,65),(410,-31,-142)),1,6,9⟩
/-- Rotation entry 8242 in the three-prime certificates modulo 29. -/
noncomputable def o29x8242 : Panels.Entry := ⟨((415,-98,-86),(10,310,-305),(130,289,298)),1,6,22⟩
/-- Rotation entry 8243 in the three-prime certificates modulo 29. -/
noncomputable def o29x8243 : Panels.Entry := ⟨((305,-166,-262),(-10,362,-241),(310,175,250)),1,6,24⟩
/-- Rotation entry 8244 in the three-prime certificates modulo 29. -/
noncomputable def o29x8244 : Panels.Entry := ⟨((145,334,238),(-290,262,-191),(290,95,-310)),1,6,29⟩
/-- Rotation entry 8245 in the three-prime certificates modulo 29. -/
noncomputable def o29x8245 : Panels.Entry := ⟨((95,290,310),(-334,-145,238),(262,-290,191)),2,2,3⟩
/-- Rotation entry 8246 in the three-prime certificates modulo 29. -/
noncomputable def o29x8246 : Panels.Entry := ⟨((241,130,338),(-338,-65,266),(130,-410,65)),2,2,5⟩
/-- Rotation entry 8247 in the three-prime certificates modulo 29. -/
noncomputable def o29x8247 : Panels.Entry := ⟨((353,-250,46),(10,-65,-430),(254,350,-47)),2,3,5⟩
/-- Rotation entry 8248 in the three-prime certificates modulo 29. -/
noncomputable def o29x8248 : Panels.Entry := ⟨((65,-10,430),(142,-410,-31),(406,145,-58)),2,3,13⟩
/-- Rotation entry 8249 in the three-prime certificates modulo 29. -/
noncomputable def o29x8249 : Panels.Entry := ⟨((161,350,202),(-398,175,14),(-70,-190,385)),2,3,14⟩
/-- Rotation entry 8250 in the three-prime certificates modulo 29. -/
noncomputable def o29x8250 : Panels.Entry := ⟨((415,-86,98),(-130,-298,289),(10,-305,-310)),2,6,26⟩
/-- Rotation entry 8251 in the three-prime certificates modulo 29. -/
noncomputable def o29x8251 : Panels.Entry := ⟨((415,-130,10),(-70,-194,383),(110,367,206)),3,5,12⟩
/-- Rotation entry 8252 in the three-prime certificates modulo 29. -/
noncomputable def o29x8252 : Panels.Entry := ⟨((353,-254,10),(46,47,-430),(250,350,65)),4,4,25⟩
/-- Rotation entry 8253 in the three-prime certificates modulo 29. -/
noncomputable def o29x8253 : Panels.Entry := ⟨((145,290,290),(-238,-191,310),(334,-262,95)),4,4,27⟩
/-- Rotation entry 8254 in the three-prime certificates modulo 29. -/
noncomputable def o29x8254 : Panels.Entry := ⟨((415,-70,110),(-10,-383,-206),(130,194,-367)),4,6,20⟩
/-- Rotation entry 8255 in the three-prime certificates modulo 29. -/
noncomputable def o29x8255 : Panels.Entry := ⟨((319,290,-58),(58,-145,-406),(-290,290,-145)),4,2,0⟩
/-- Rotation entry 8256 in the three-prime certificates modulo 29. -/
noncomputable def o29x8256 : Panels.Entry := ⟨((-145,406,58),(-290,-145,290),(290,58,319)),4,5,0⟩
/-- Rotation entry 8257 in the three-prime certificates modulo 29. -/
noncomputable def o29x8257 : Panels.Entry := ⟨((315,300,0),(0,0,-435),(-300,315,0)),0,0,1⟩
/-- Rotation entry 8258 in the three-prime certificates modulo 29. -/
noncomputable def o29x8258 : Panels.Entry := ⟨((-45,-240,360),(240,-315,-180),(360,180,165)),0,0,8⟩
/-- Rotation entry 8259 in the three-prime certificates modulo 29. -/
noncomputable def o29x8259 : Panels.Entry := ⟨((165,180,360),(-360,240,45),(-180,-315,240)),0,0,18⟩
/-- Rotation entry 8260 in the three-prime certificates modulo 29. -/
noncomputable def o29x8260 : Panels.Entry := ⟨((315,240,180),(240,-45,-360),(-180,360,-165)),0,0,28⟩
/-- Rotation entry 8261 in the three-prime certificates modulo 29. -/
noncomputable def o29x8261 : Panels.Entry := ⟨((175,-350,190),(250,-65,-350),(310,250,175)),1,0,27⟩
/-- Rotation entry 8262 in the three-prime certificates modulo 29. -/
noncomputable def o29x8262 : Panels.Entry := ⟨((-145,-10,410),(290,-310,95),(290,305,110)),1,0,30⟩
/-- Rotation entry 8263 in the three-prime certificates modulo 29. -/
noncomputable def o29x8263 : Panels.Entry := ⟨((415,130,-10),(-130,410,-65),(-10,65,430)),2,0,5⟩
/-- Rotation entry 8264 in the three-prime certificates modulo 29. -/
noncomputable def o29x8264 : Panels.Entry := ⟨((-175,190,350),(-250,-350,65),(310,-175,250)),3,0,26⟩
/-- Rotation entry 8265 in the three-prime certificates modulo 29. -/
noncomputable def o29x8265 : Panels.Entry := ⟨((95,-290,310),(110,-290,-305),(410,145,10)),4,0,3⟩
/-- Rotation entry 8266 in the three-prime certificates modulo 29. -/
noncomputable def o29x8266 : Panels.Entry := ⟨((-65,410,-130),(-430,-65,10),(-10,130,415)),4,0,23⟩
/-- Rotation entry 8267 in the three-prime certificates modulo 29. -/
noncomputable def o29x8267 : Panels.Entry :=
  ⟨((381,180,108),(180,-165,-360),(-108,360,-219)),0,2,24⟩
/-- Rotation entry 8268 in the three-prime certificates modulo 29. -/
noncomputable def o29x8268 : Panels.Entry := ⟨((315,0,300),(180,-348,-189),(240,261,-252)),0,5,2⟩
/-- Rotation entry 8269 in the three-prime certificates modulo 29. -/
noncomputable def o29x8269 : Panels.Entry := ⟨((45,408,144),(-240,144,-333),(-360,-45,240)),0,5,14⟩
/-- Rotation entry 8270 in the three-prime certificates modulo 29. -/
noncomputable def o29x8270 : Panels.Entry := ⟨((165,-360,180),(180,-108,-381),(360,219,108)),0,6,14⟩
/-- Rotation entry 8271 in the three-prime certificates modulo 29. -/
noncomputable def o29x8271 : Panels.Entry := ⟨((315,-180,240),(-300,-189,252),(0,-348,-261)),0,6,24⟩
/-- Rotation entry 8272 in the three-prime certificates modulo 29. -/
noncomputable def o29x8272 : Panels.Entry := ⟨((45,-24,432),(240,-360,-45),(360,243,-24)),0,6,26⟩
/-- Rotation entry 8273 in the three-prime certificates modulo 29. -/
noncomputable def o29x8273 : Panels.Entry := ⟨((435,0,0),(0,-429,72),(0,-72,-429)),0,6,29⟩
/-- Rotation entry 8274 in the three-prime certificates modulo 29. -/
noncomputable def o29x8274 : Panels.Entry :=
  ⟨((271,-290,178),(-110,-290,-305),(322,145,-254)),1,2,2⟩
/-- Rotation entry 8275 in the three-prime certificates modulo 29. -/
noncomputable def o29x8275 : Panels.Entry := ⟨((289,310,-98),(-298,305,86),(130,10,415)),1,2,17⟩
/-- Rotation entry 8276 in the three-prime certificates modulo 29. -/
noncomputable def o29x8276 : Panels.Entry := ⟨((385,190,70),(202,-350,-161),(-14,175,-398)),1,3,21⟩
/-- Rotation entry 8277 in the three-prime certificates modulo 29. -/
noncomputable def o29x8277 : Panels.Entry := ⟨((49,418,-110),(-418,74,95),(110,95,410)),1,4,20⟩
/-- Rotation entry 8278 in the three-prime certificates modulo 29. -/
noncomputable def o29x8278 : Panels.Entry := ⟨((143,26,410),(250,-350,-65),(326,257,-130)),1,4,24⟩
/-- Rotation entry 8279 in the three-prime certificates modulo 29. -/
noncomputable def o29x8279 : Panels.Entry :=
  ⟨((319,-170,242),(-58,-385,-194),(290,110,-305)),2,2,30⟩
/-- Rotation entry 8280 in the three-prime certificates modulo 29. -/
noncomputable def o29x8280 : Panels.Entry := ⟨((145,-290,290),(334,-95,-262),(238,310,191)),2,3,26⟩
/-- Rotation entry 8281 in the three-prime certificates modulo 29. -/
noncomputable def o29x8281 : Panels.Entry := ⟨((-145,410,10),(-406,-145,58),(58,10,431)),2,3,30⟩
/-- Rotation entry 8282 in the three-prime certificates modulo 29. -/
noncomputable def o29x8282 : Panels.Entry := ⟨((305,178,254),(-110,-271,322),(290,-290,-145)),3,5,5⟩
/-- Rotation entry 8283 in the three-prime certificates modulo 29. -/
noncomputable def o29x8283 : Panels.Entry :=
  ⟨((145,254,322),(-290,305,-110),(-290,-178,271)),3,5,29⟩
/-- Rotation entry 8284 in the three-prime certificates modulo 29. -/
noncomputable def o29x8284 : Panels.Entry := ⟨((-95,110,410),(-422,-70,-79),(-46,415,-122)),4,3,6⟩
/-- Rotation entry 8285 in the three-prime certificates modulo 29. -/
noncomputable def o29x8285 : Panels.Entry := ⟨((385,110,170),(194,-305,-242),(58,290,-319)),4,3,12⟩
/-- Rotation entry 8286 in the three-prime certificates modulo 29. -/
noncomputable def o29x8286 : Panels.Entry := ⟨((145,-10,410),(-58,-431,10),(-406,58,145)),4,4,30⟩
/-- Rotation entry 8287 in the three-prime certificates modulo 29. -/
noncomputable def o29x8287 : Panels.Entry := ⟨((-145,58,406),(-10,-431,58),(410,10,145)),4,6,4⟩
/-- Rotation entry 8288 in the three-prime certificates modulo 29. -/
noncomputable def o29x8288 : Panels.Entry :=
  ⟨((175,350,-190),(-250,-65,-350),(-310,250,175)),4,0,22⟩
/-- Rotation entry 8289 in the three-prime certificates modulo 29. -/
noncomputable def o29x8289 : Panels.Entry := ⟨((51,432,0),(0,0,-435),(-432,51,0)),0,4,4⟩
/-- Rotation entry 8290 in the three-prime certificates modulo 29. -/
noncomputable def o29x8290 : Panels.Entry := ⟨((-79,422,-70),(-122,46,415),(410,95,110)),1,4,22⟩
/-- Rotation entry 8291 in the three-prime certificates modulo 29. -/
noncomputable def o29x8291 : Panels.Entry := ⟨((319,58,-290),(58,406,145),(290,-145,290)),1,4,0⟩
/-- Rotation entry 8292 in the three-prime certificates modulo 29. -/
noncomputable def o29x8292 : Panels.Entry := ⟨((65,-266,338),(410,-65,-130),(130,338,241)),3,6,15⟩
/-- Rotation entry 8293 in the three-prime certificates modulo 29. -/
noncomputable def o29x8293 : Panels.Entry := ⟨((315,180,240),(180,165,-360),(-240,360,45)),0,0,26⟩
/-- Rotation entry 8294 in the three-prime certificates modulo 29. -/
noncomputable def o29x8294 : Panels.Entry := ⟨((-145,10,410),(-290,-310,-95),(290,-305,110)),3,0,29⟩
/-- Rotation entry 8295 in the three-prime certificates modulo 29. -/
noncomputable def o29x8295 : Panels.Entry := ⟨((315,-240,180),(300,252,-189),(0,261,348)),0,5,22⟩
/-- Rotation entry 8296 in the three-prime certificates modulo 29. -/
noncomputable def o29x8296 : Panels.Entry :=
  ⟨((-165,180,360),(-360,108,-219),(-180,-381,108)),0,6,15⟩
/-- Rotation entry 8297 in the three-prime certificates modulo 29. -/
noncomputable def o29x8297 : Panels.Entry := ⟨((-45,-360,240),(360,-165,-180),(240,180,315)),0,0,6⟩
/-- Rotation entry 8298 in the three-prime certificates modulo 29. -/
noncomputable def o29x8298 : Panels.Entry := ⟨((435,0,0),(0,429,72),(0,-72,429)),0,5,30⟩
/-- Rotation entry 8299 in the three-prime certificates modulo 29. -/
noncomputable def o29x8299 : Panels.Entry := ⟨((415,46,122),(-110,-95,410),(70,-422,-79)),2,6,19⟩
/-- Rotation entry 8300 in the three-prime certificates modulo 29. -/
noncomputable def o29x8300 : Panels.Entry :=
  ⟨((271,-110,-322),(-178,305,-254),(290,290,145)),2,2,19⟩
/-- Rotation entry 8301 in the three-prime certificates modulo 29. -/
noncomputable def o29x8301 : Panels.Entry := ⟨((387,180,-84),(-84,315,288),(180,-240,315)),0,2,20⟩
/-- Rotation entry 8302 in the three-prime certificates modulo 29. -/
noncomputable def o29x8302 : Panels.Entry := ⟨((261,0,-348),(0,435,0),(348,0,261)),0,3,0⟩
/-- Rotation entry 8303 in the three-prime certificates modulo 29. -/
noncomputable def o29x8303 : Panels.Entry :=
  ⟨((415,-110,70),(-110,-170,385),(-70,-385,-190)),1,0,15⟩
/-- Rotation entry 8304 in the three-prime certificates modulo 29. -/
noncomputable def o29x8304 : Panels.Entry := ⟨((415,10,-130),(-10,-430,-65),(-130,65,-410)),2,0,10⟩
/-- Rotation entry 8305 in the three-prime certificates modulo 29. -/
noncomputable def o29x8305 : Panels.Entry := ⟨((305,-310,10),(-290,-290,-145),(110,95,-410)),2,0,19⟩
/-- Rotation entry 8306 in the three-prime certificates modulo 29. -/
noncomputable def o29x8306 : Panels.Entry := ⟨((243,-24,-360),(-24,432,-45),(360,45,240)),0,4,13⟩
/-- Rotation entry 8307 in the three-prime certificates modulo 29. -/
noncomputable def o29x8307 : Panels.Entry := ⟨((315,-300,0),(-240,-252,-261),(180,189,-348)),0,5,4⟩
/-- Rotation entry 8308 in the three-prime certificates modulo 29. -/
noncomputable def o29x8308 : Panels.Entry := ⟨((241,10,-362),(-262,305,-166),(250,310,175)),1,2,10⟩
/-- Rotation entry 8309 in the three-prime certificates modulo 29. -/
noncomputable def o29x8309 : Panels.Entry :=
  ⟨((305,242,-194),(-110,-170,-385),(-290,319,-58)),2,5,16⟩
/-- Rotation entry 8310 in the three-prime certificates modulo 29. -/
noncomputable def o29x8310 : Panels.Entry := ⟨((175,14,-398),(-190,385,-70),(350,202,161)),3,5,9⟩
/-- Rotation entry 8311 in the three-prime certificates modulo 29. -/
noncomputable def o29x8311 : Panels.Entry := ⟨((175,-250,-310),(-58,319,-290),(394,158,95)),4,4,14⟩
/-- Rotation entry 8312 in the three-prime certificates modulo 29. -/
noncomputable def o29x8312 : Panels.Entry := ⟨((175,98,-386),(-350,239,-98),(190,350,175)),3,5,13⟩
/-- Rotation entry 8313 in the three-prime certificates modulo 29. -/
noncomputable def o29x8313 : Panels.Entry := ⟨((435,0,0),(0,0,435),(0,-435,0)),0,0,0⟩
/-- Rotation entry 8314 in the three-prime certificates modulo 29. -/
noncomputable def o29x8314 : Panels.Entry :=
  ⟨((385,-190,70),(-110,-70,415),(-170,-385,-110)),3,0,27⟩
/-- Rotation entry 8315 in the three-prime certificates modulo 29. -/
noncomputable def o29x8315 : Panels.Entry := ⟨((261,-348,0),(-348,-261,0),(0,0,-435)),0,4,0⟩
/-- Rotation entry 8316 in the three-prime certificates modulo 29. -/
noncomputable def o29x8316 : Panels.Entry := ⟨((145,-10,410),(-290,305,110),(-290,-310,95)),4,0,30⟩
/-- Rotation entry 8317 in the three-prime certificates modulo 29. -/
noncomputable def o29x8317 : Panels.Entry := ⟨((145,290,-290),(58,290,319),(406,-145,58)),3,2,0⟩
/-- Rotation entry 8318 in the three-prime certificates modulo 29. -/
noncomputable def o29x8318 : Panels.Entry := ⟨((165,-180,-360),(-180,315,-240),(360,240,45)),0,0,15⟩
/-- Rotation entry 8319 in the three-prime certificates modulo 29. -/
noncomputable def o29x8319 : Panels.Entry :=
  ⟨((305,-178,-254),(-290,-290,-145),(-110,271,-322)),2,5,12⟩
/-- Rotation entry 8320 in the three-prime certificates modulo 29. -/
noncomputable def o29x8320 : Panels.Entry := ⟨((65,130,410),(-266,338,-65),(-338,-241,130)),3,4,22⟩
/-- Rotation entry 8321 in the three-prime certificates modulo 29. -/
noncomputable def o29x8321 : Panels.Entry := ⟨((305,-194,242),(290,58,-319),(110,385,170)),3,6,19⟩
/-- Rotation entry 8322 in the three-prime certificates modulo 29. -/
noncomputable def o29x8322 : Panels.Entry := ⟨((385,194,-58),(-110,305,290),(170,-242,319)),4,5,4⟩
/-- Rotation entry 8323 in the three-prime certificates modulo 29. -/
noncomputable def o29x8323 : Panels.Entry := ⟨((-145,-290,290),(58,-319,-290),(406,-58,145)),3,4,0⟩
/-- Rotation entry 8324 in the three-prime certificates modulo 29. -/
noncomputable def o29x8324 : Panels.Entry := ⟨((385,70,190),(-190,266,287),(-70,-337,266)),1,6,23⟩
/-- Rotation entry 8325 in the three-prime certificates modulo 29. -/
noncomputable def o29x8325 : Panels.Entry := ⟨((387,84,-180),(84,288,315),(180,-315,240)),0,4,15⟩
/-- Rotation entry 8326 in the three-prime certificates modulo 29. -/
noncomputable def o29x8326 : Panels.Entry :=
  ⟨((-165,-360,180),(180,-240,-315),(360,-45,240)),0,0,19⟩
/-- Rotation entry 8327 in the three-prime certificates modulo 29. -/
noncomputable def o29x8327 : Panels.Entry :=
  ⟨((145,-334,238),(-290,-262,-191),(290,-95,-310)),3,5,30⟩
/-- Rotation entry 8328 in the three-prime certificates modulo 29. -/
noncomputable def o29x8328 : Panels.Entry := ⟨((95,110,410),(290,290,-145),(-310,305,-10)),1,0,11⟩
/-- Rotation entry 8329 in the three-prime certificates modulo 29. -/
noncomputable def o29x8329 : Panels.Entry := ⟨((305,-110,-290),(10,410,-145),(310,95,290)),4,0,1⟩
/-- Rotation entry 8330 in the three-prime certificates modulo 29. -/
noncomputable def o29x8330 : Panels.Entry :=
  ⟨((175,-190,350),(-250,-350,-65),(310,-175,-250)),4,0,25⟩
/-- Rotation entry 8331 in the three-prime certificates modulo 29. -/
noncomputable def o29x8331 : Panels.Entry := ⟨((385,-70,-190),(110,415,70),(170,-110,385)),4,0,26⟩
/-- Rotation entry 8332 in the three-prime certificates modulo 29. -/
noncomputable def o29x8332 : Panels.Entry := ⟨((165,-180,360),(-396,-3,180),(-72,-396,-165)),0,1,16⟩
/-- Rotation entry 8333 in the three-prime certificates modulo 29. -/
noncomputable def o29x8333 : Panels.Entry := ⟨((243,-360,-24),(-360,-240,-45),(24,45,-432)),0,3,15⟩
/-- Rotation entry 8334 in the three-prime certificates modulo 29. -/
noncomputable def o29x8334 : Panels.Entry := ⟨((305,290,110),(-194,58,385),(242,-319,170)),1,1,3⟩
/-- Rotation entry 8335 in the three-prime certificates modulo 29. -/
noncomputable def o29x8335 : Panels.Entry := ⟨((289,-98,310),(-298,86,305),(-130,-415,-10)),1,1,14⟩
/-- Rotation entry 8336 in the three-prime certificates modulo 29. -/
noncomputable def o29x8336 : Panels.Entry := ⟨((415,130,10),(-70,194,383),(110,-367,206)),1,6,6⟩
/-- Rotation entry 8337 in the three-prime certificates modulo 29. -/
noncomputable def o29x8337 : Panels.Entry := ⟨((287,266,190),(-190,-70,385),(266,-337,70)),2,1,6⟩
/-- Rotation entry 8338 in the three-prime certificates modulo 29. -/
noncomputable def o29x8338 : Panels.Entry :=
  ⟨((383,-70,-194),(-206,-110,-367),(10,415,-130)),2,3,27⟩
/-- Rotation entry 8339 in the three-prime certificates modulo 29. -/
noncomputable def o29x8339 : Panels.Entry := ⟨((415,-130,10),(-86,-298,-305),(98,289,-310)),3,1,12⟩
/-- Rotation entry 8340 in the three-prime certificates modulo 29. -/
noncomputable def o29x8340 : Panels.Entry :=
  ⟨((175,-250,310),(-362,-241,10),(166,-262,-305)),3,1,13⟩
/-- Rotation entry 8341 in the three-prime certificates modulo 29. -/
noncomputable def o29x8341 : Panels.Entry := ⟨((367,206,-110),(-194,383,70),(130,-10,415)),3,1,15⟩
/-- Rotation entry 8342 in the three-prime certificates modulo 29. -/
noncomputable def o29x8342 : Panels.Entry := ⟨((385,110,-170),(-170,374,-143),(110,193,374)),3,5,11⟩
/-- Rotation entry 8343 in the three-prime certificates modulo 29. -/
noncomputable def o29x8343 : Panels.Entry := ⟨((385,14,202),(70,398,-161),(-190,175,350)),3,5,18⟩
/-- Rotation entry 8344 in the three-prime certificates modulo 29. -/
noncomputable def o29x8344 : Panels.Entry := ⟨((319,-58,290),(-242,194,305),(-170,-385,110)),4,1,28⟩
/-- Rotation entry 8345 in the three-prime certificates modulo 29. -/
noncomputable def o29x8345 : Panels.Entry := ⟨((415,110,-70),(-122,410,-79),(46,95,422)),4,3,18⟩
/-- Rotation entry 8346 in the three-prime certificates modulo 29. -/
noncomputable def o29x8346 : Panels.Entry := ⟨((383,70,-194),(-10,415,130),(206,-110,367)),4,3,21⟩
/-- Rotation entry 8347 in the three-prime certificates modulo 29. -/
noncomputable def o29x8347 : Panels.Entry :=
  ⟨((65,-410,130),(-338,-130,-241),(266,-65,-338)),4,3,23⟩
/-- Rotation entry 8348 in the three-prime certificates modulo 29. -/
noncomputable def o29x8348 : Panels.Entry := ⟨((95,-422,46),(-110,-70,-415),(410,79,-122)),4,6,28⟩
/-- Rotation entry 8349 in the three-prime certificates modulo 29. -/
noncomputable def o29x8349 : Panels.Entry := ⟨((415,70,110),(70,190,-385),(-110,385,170)),2,0,14⟩
/-- Rotation entry 8350 in the three-prime certificates modulo 29. -/
noncomputable def o29x8350 : Panels.Entry := ⟨((385,-190,-70),(170,385,-110),(110,70,415)),4,0,28⟩
/-- Rotation entry 8351 in the three-prime certificates modulo 29. -/
noncomputable def o29x8351 : Panels.Entry := ⟨((261,348,0),(-252,189,300),(240,-180,315)),0,1,12⟩
/-- Rotation entry 8352 in the three-prime certificates modulo 29. -/
noncomputable def o29x8352 : Panels.Entry := ⟨((381,108,180),(108,219,-360),(-180,360,165)),0,1,27⟩
/-- Rotation entry 8353 in the three-prime certificates modulo 29. -/
noncomputable def o29x8353 : Panels.Entry := ⟨((315,-240,-180),(288,315,84),(84,-180,387)),0,2,21⟩
/-- Rotation entry 8354 in the three-prime certificates modulo 29. -/
noncomputable def o29x8354 : Panels.Entry := ⟨((45,-408,144),(360,-45,-240),(240,144,333)),0,6,20⟩
/-- Rotation entry 8355 in the three-prime certificates modulo 29. -/
noncomputable def o29x8355 : Panels.Entry := ⟨((385,-194,-58),(-110,-305,290),(170,242,319)),2,6,1⟩
/-- Rotation entry 8356 in the three-prime certificates modulo 29. -/
noncomputable def o29x8356 : Panels.Entry := ⟨((-79,-122,410),(-422,-46,-95),(70,-415,-110)),3,1,11⟩
/-- Rotation entry 8357 in the three-prime certificates modulo 29. -/
noncomputable def o29x8357 : Panels.Entry := ⟨((319,-58,-290),(58,-406,145),(290,145,290)),3,1,0⟩
/-- Rotation entry 8358 in the three-prime certificates modulo 29. -/
noncomputable def o29x8358 : Panels.Entry := ⟨((257,130,326),(350,-65,-250),(-26,410,-143)),3,2,13⟩
/-- Rotation entry 8359 in the three-prime certificates modulo 29. -/
noncomputable def o29x8359 : Panels.Entry := ⟨((95,-74,418),(110,418,49),(-410,95,110)),4,5,27⟩
/-- Rotation entry 8360 in the three-prime certificates modulo 29. -/
noncomputable def o29x8360 : Panels.Entry := ⟨((145,-290,-290),(238,310,-191),(334,-95,262)),1,2,25⟩
/-- Rotation entry 8361 in the three-prime certificates modulo 29. -/
noncomputable def o29x8361 : Panels.Entry := ⟨((415,70,-110),(70,190,385),(110,-385,170)),1,0,13⟩
/-- Rotation entry 8362 in the three-prime certificates modulo 29. -/
noncomputable def o29x8362 : Panels.Entry := ⟨((175,-310,-250),(350,250,-65),(190,-175,350)),4,0,17⟩
/-- Rotation entry 8363 in the three-prime certificates modulo 29. -/
noncomputable def o29x8363 : Panels.Entry := ⟨((315,240,-180),(84,180,387),(288,-315,84)),0,2,27⟩
/-- Rotation entry 8364 in the three-prime certificates modulo 29. -/
noncomputable def o29x8364 : Panels.Entry :=
  ⟨((271,110,-322),(-178,-305,-254),(290,-290,145)),4,2,13⟩
/-- Rotation entry 8365 in the three-prime certificates modulo 29. -/
noncomputable def o29x8365 : Panels.Entry := ⟨((415,-46,122),(-110,95,410),(70,422,-79)),4,5,13⟩
/-- Rotation entry 8366 in the three-prime certificates modulo 29. -/
noncomputable def o29x8366 : Panels.Entry := ⟨((175,58,394),(250,319,-158),(-310,290,95)),1,5,3⟩
/-- Rotation entry 8367 in the three-prime certificates modulo 29. -/
noncomputable def o29x8367 : Panels.Entry := ⟨((-47,254,350),(-46,-353,250),(430,-10,65)),4,1,21⟩
/-- Rotation entry 8368 in the three-prime certificates modulo 29. -/
noncomputable def o29x8368 : Panels.Entry := ⟨((145,-406,58),(-290,-58,319),(-290,-145,-290)),3,6,0⟩
/-- Rotation entry 8369 in the three-prime certificates modulo 29. -/
noncomputable def o29x8369 : Panels.Entry := ⟨((315,0,-300),(240,261,252),(180,-348,189)),0,6,3⟩
/-- Rotation entry 8370 in the three-prime certificates modulo 29. -/
noncomputable def o29x8370 : Panels.Entry := ⟨((95,-422,-46),(-410,-79,-122),(110,70,-415)),3,5,27⟩
/-- Rotation entry 8371 in the three-prime certificates modulo 29. -/
noncomputable def o29x8371 : Panels.Entry := ⟨((145,410,-10),(-58,31,430),(406,-142,65)),4,1,29⟩
/-- Rotation entry 8372 in the three-prime certificates modulo 29. -/
noncomputable def o29x8372 : Panels.Entry := ⟨((-145,-406,58),(290,-145,-290),(290,-58,319)),2,6,0⟩
/-- Rotation entry 8373 in the three-prime certificates modulo 29. -/
noncomputable def o29x8373 : Panels.Entry := ⟨((49,-418,-110),(-418,-74,95),(110,-95,410)),3,1,14⟩
/-- Rotation entry 8374 in the three-prime certificates modulo 29. -/
noncomputable def o29x8374 : Panels.Entry :=
  ⟨((-145,-58,406),(-290,319,-58),(-290,-290,-145)),2,5,0⟩
/-- Rotation entry 8375 in the three-prime certificates modulo 29. -/
noncomputable def o29x8375 : Panels.Entry := ⟨((385,-70,190),(-70,337,266),(-190,-266,287)),3,5,25⟩
/-- Rotation entry 8376 in the three-prime certificates modulo 29. -/
noncomputable def o29x8376 : Panels.Entry := ⟨((175,-310,250),(190,-175,-350),(350,250,65)),3,0,18⟩
/-- Rotation entry 8377 in the three-prime certificates modulo 29. -/
noncomputable def o29x8377 : Panels.Entry := ⟨((429,0,72),(72,0,-429),(0,435,0)),0,2,3⟩
/-- Rotation entry 8378 in the three-prime certificates modulo 29. -/
noncomputable def o29x8378 : Panels.Entry :=
  ⟨((387,-180,-84),(-84,-315,288),(-180,-240,-315)),0,2,14⟩
/-- Rotation entry 8379 in the three-prime certificates modulo 29. -/
noncomputable def o29x8379 : Panels.Entry := ⟨((315,288,84),(-240,315,-180),(-180,84,387)),0,5,7⟩
/-- Rotation entry 8380 in the three-prime certificates modulo 29. -/
noncomputable def o29x8380 : Panels.Entry := ⟨((305,-290,110),(-10,145,410),(-310,-290,95)),3,0,3⟩
/-- Rotation entry 8381 in the three-prime certificates modulo 29. -/
noncomputable def o29x8381 : Panels.Entry :=
  ⟨((145,-290,-290),(-290,145,-290),(290,290,-145)),1,0,0⟩
/-- Rotation entry 8382 in the three-prime certificates modulo 29. -/
noncomputable def o29x8382 : Panels.Entry :=
  ⟨((165,-360,-180),(-360,-45,-240),(180,240,-315)),0,0,13⟩
/-- Rotation entry 8383 in the three-prime certificates modulo 29. -/
noncomputable def o29x8383 : Panels.Entry := ⟨((65,-430,-10),(-350,-47,-254),(250,46,-353)),1,6,17⟩
/-- Rotation entry 8384 in the three-prime certificates modulo 29. -/
noncomputable def o29x8384 : Panels.Entry := ⟨((145,10,410),(-58,431,10),(-406,-58,145)),2,1,29⟩
/-- Rotation entry 8385 in the three-prime certificates modulo 29. -/
noncomputable def o29x8385 : Panels.Entry := ⟨((257,26,350),(326,143,-250),(-130,410,65)),1,1,6⟩
/-- Rotation entry 8386 in the three-prime certificates modulo 29. -/
noncomputable def o29x8386 : Panels.Entry := ⟨((261,0,348),(252,300,-189),(-240,315,180)),0,2,8⟩
/-- Rotation entry 8387 in the three-prime certificates modulo 29. -/
noncomputable def o29x8387 : Panels.Entry := ⟨((165,-72,396),(180,396,-3),(-360,165,180)),0,6,6⟩
/-- Rotation entry 8388 in the three-prime certificates modulo 29. -/
noncomputable def o29x8388 : Panels.Entry := ⟨((-95,-110,410),(-422,70,-79),(-46,-415,-122)),2,3,12⟩
/-- Rotation entry 8389 in the three-prime certificates modulo 29. -/
noncomputable def o29x8389 : Panels.Entry := ⟨((305,-10,310),(-298,-130,289),(86,-415,-98)),2,3,17⟩
/-- Rotation entry 8390 in the three-prime certificates modulo 29. -/
noncomputable def o29x8390 : Panels.Entry := ⟨((239,-98,350),(350,175,-190),(-98,386,175)),3,1,8⟩
/-- Rotation entry 8391 in the three-prime certificates modulo 29. -/
noncomputable def o29x8391 : Panels.Entry := ⟨((-65,-406,142),(-430,58,-31),(10,-145,-410)),3,5,3⟩
/-- Rotation entry 8392 in the three-prime certificates modulo 29. -/
noncomputable def o29x8392 : Panels.Entry := ⟨((175,-166,362),(310,305,-10),(-250,262,241)),4,5,6⟩
/-- Rotation entry 8393 in the three-prime certificates modulo 29. -/
noncomputable def o29x8393 : Panels.Entry := ⟨((175,98,386),(-350,239,98),(-190,-350,175)),4,6,14⟩
/-- Rotation entry 8394 in the three-prime certificates modulo 29. -/
noncomputable def o29x8394 : Panels.Entry := ⟨((-95,290,310),(-262,-290,191),(334,-145,238)),3,3,2⟩
/-- Rotation entry 8395 in the three-prime certificates modulo 29. -/
noncomputable def o29x8395 : Panels.Entry := ⟨((-65,-430,10),(-350,47,-254),(250,-46,-353)),3,5,15⟩
/-- Rotation entry 8396 in the three-prime certificates modulo 29. -/
noncomputable def o29x8396 : Panels.Entry := ⟨((-305,-290,110),(-10,-145,-410),(310,-290,95)),2,0,2⟩
/-- Rotation entry 8397 in the three-prime certificates modulo 29. -/
noncomputable def o29x8397 : Panels.Entry := ⟨((-315,0,-300),(0,-435,0),(-300,0,315)),0,0,2⟩
/-- Rotation entry 8398 in the three-prime certificates modulo 29. -/
noncomputable def o29x8398 : Panels.Entry := ⟨((-385,-190,-70),(170,-385,110),(-110,70,415)),1,0,21⟩
/-- Rotation entry 8399 in the three-prime certificates modulo 29. -/
noncomputable def o29x8399 : Panels.Entry := ⟨((-385,-190,70),(110,-70,415),(-170,385,110)),2,0,22⟩
/-- Rotation entry 8400 in the three-prime certificates modulo 29. -/
noncomputable def o29x8400 : Panels.Entry := ⟨((-261,252,240),(348,189,180),(0,300,-315)),0,1,29⟩
/-- Rotation entry 8401 in the three-prime certificates modulo 29. -/
noncomputable def o29x8401 : Panels.Entry :=
  ⟨((-261,240,-252),(0,-315,-300),(-348,-180,189)),0,3,29⟩
/-- Rotation entry 8402 in the three-prime certificates modulo 29. -/
noncomputable def o29x8402 : Panels.Entry := ⟨((-165,-180,360),(396,-3,180),(-72,396,165)),0,4,17⟩
/-- Rotation entry 8403 in the three-prime certificates modulo 29. -/
noncomputable def o29x8403 : Panels.Entry :=
  ⟨((-381,108,-180),(108,-219,-360),(-180,-360,165)),0,4,21⟩
/-- Rotation entry 8404 in the three-prime certificates modulo 29. -/
noncomputable def o29x8404 : Panels.Entry := ⟨((-165,72,396),(360,-165,180),(180,396,3)),0,5,5⟩
/-- Rotation entry 8405 in the three-prime certificates modulo 29. -/
noncomputable def o29x8405 : Panels.Entry := ⟨((-353,-254,10),(46,-47,430),(-250,350,65)),1,1,24⟩
/-- Rotation entry 8406 in the three-prime certificates modulo 29. -/
noncomputable def o29x8406 : Panels.Entry := ⟨((-287,190,-266),(-190,-385,-70),(-266,70,337)),1,2,7⟩
/-- Rotation entry 8407 in the three-prime certificates modulo 29. -/
noncomputable def o29x8407 : Panels.Entry :=
  ⟨((-145,290,290),(254,305,-178),(-322,110,-271)),1,2,22⟩
/-- Rotation entry 8408 in the three-prime certificates modulo 29. -/
noncomputable def o29x8408 : Panels.Entry := ⟨((-415,-10,-130),(98,-310,-289),(-86,-305,298)),1,3,9⟩
/-- Rotation entry 8409 in the three-prime certificates modulo 29. -/
noncomputable def o29x8409 : Panels.Entry := ⟨((-415,122,-46),(70,79,-422),(-110,-410,-95)),1,6,18⟩
/-- Rotation entry 8410 in the three-prime certificates modulo 29. -/
noncomputable def o29x8410 : Panels.Entry := ⟨((-319,290,58),(250,310,-175),(-158,-95,-394)),2,2,9⟩
/-- Rotation entry 8411 in the three-prime certificates modulo 29. -/
noncomputable def o29x8411 : Panels.Entry :=
  ⟨((-385,-58,-194),(-110,-290,305),(-170,319,242)),2,5,3⟩
/-- Rotation entry 8412 in the three-prime certificates modulo 29. -/
noncomputable def o29x8412 : Panels.Entry := ⟨((-95,418,74),(-110,49,-418),(-410,-110,95)),2,5,26⟩
/-- Rotation entry 8413 in the three-prime certificates modulo 29. -/
noncomputable def o29x8413 : Panels.Entry := ⟨((-289,298,-130),(98,-86,-415),(-310,-305,-10)),3,1,5⟩
/-- Rotation entry 8414 in the three-prime certificates modulo 29. -/
noncomputable def o29x8414 : Panels.Entry :=
  ⟨((-175,394,-58),(-250,-158,-319),(-310,-95,290)),3,5,1⟩
/-- Rotation entry 8415 in the three-prime certificates modulo 29. -/
noncomputable def o29x8415 : Panels.Entry := ⟨((-415,10,-130),(110,-206,-367),(-70,-383,194)),3,6,7⟩
/-- Rotation entry 8416 in the three-prime certificates modulo 29. -/
noncomputable def o29x8416 : Panels.Entry :=
  ⟨((-415,-110,-70),(130,-367,-194),(-10,-206,383)),3,6,17⟩
/-- Rotation entry 8417 in the three-prime certificates modulo 29. -/
noncomputable def o29x8417 : Panels.Entry :=
  ⟨((-145,322,254),(290,271,-178),(-290,110,-305)),3,6,30⟩
/-- Rotation entry 8418 in the three-prime certificates modulo 29. -/
noncomputable def o29x8418 : Panels.Entry := ⟨((-415,10,130),(-70,-383,-194),(110,-206,367)),4,5,8⟩
/-- Rotation entry 8419 in the three-prime certificates modulo 29. -/
noncomputable def o29x8419 : Panels.Entry :=
  ⟨((-385,202,-14),(190,350,-175),(-70,-161,-398)),4,5,14⟩
/-- Rotation entry 8420 in the three-prime certificates modulo 29. -/
noncomputable def o29x8420 : Panels.Entry := ⟨((-65,-130,410),(250,326,143),(-350,257,26)),4,5,21⟩
/-- Rotation entry 8421 in the three-prime certificates modulo 29. -/
noncomputable def o29x8421 : Panels.Entry := ⟨((-315,300,0),(-300,-315,0),(0,0,435)),0,0,4⟩
/-- Rotation entry 8422 in the three-prime certificates modulo 29. -/
noncomputable def o29x8422 : Panels.Entry := ⟨((45,360,240),(240,180,-315),(-360,165,-180)),0,0,5⟩
/-- Rotation entry 8423 in the three-prime certificates modulo 29. -/
noncomputable def o29x8423 : Panels.Entry :=
  ⟨((-315,240,180),(180,360,-165),(-240,-45,-360)),0,0,21⟩
/-- Rotation entry 8424 in the three-prime certificates modulo 29. -/
noncomputable def o29x8424 : Panels.Entry :=
  ⟨((-315,240,-180),(240,45,-360),(-180,-360,-165)),0,0,22⟩
/-- Rotation entry 8425 in the three-prime certificates modulo 29. -/
noncomputable def o29x8425 : Panels.Entry := ⟨((-435,0,0),(0,-300,315),(0,315,300)),0,0,29⟩
/-- Rotation entry 8426 in the three-prime certificates modulo 29. -/
noncomputable def o29x8426 : Panels.Entry := ⟨((-189,348,180),(300,0,315),(252,261,-240)),0,1,3⟩
/-- Rotation entry 8427 in the three-prime certificates modulo 29. -/
noncomputable def o29x8427 : Panels.Entry :=
  ⟨((-219,108,360),(-360,-180,-165),(108,-381,180)),0,1,8⟩
/-- Rotation entry 8428 in the three-prime certificates modulo 29. -/
noncomputable def o29x8428 : Panels.Entry :=
  ⟨((-219,360,108),(108,180,-381),(-360,-165,-180)),0,2,11⟩
/-- Rotation entry 8429 in the three-prime certificates modulo 29. -/
noncomputable def o29x8429 : Panels.Entry := ⟨((-3,180,396),(180,-360,165),(396,165,-72)),0,2,28⟩
/-- Rotation entry 8430 in the three-prime certificates modulo 29. -/
noncomputable def o29x8430 : Panels.Entry := ⟨((-261,0,348),(240,315,180),(-252,300,-189)),0,3,9⟩
/-- Rotation entry 8431 in the three-prime certificates modulo 29. -/
noncomputable def o29x8431 : Panels.Entry := ⟨((-189,-300,252),(348,0,261),(-180,315,240)),0,3,16⟩
/-- Rotation entry 8432 in the three-prime certificates modulo 29. -/
noncomputable def o29x8432 : Panels.Entry := ⟨((-315,0,300),(-180,-348,-189),(240,-261,252)),0,5,3⟩
/-- Rotation entry 8433 in the three-prime certificates modulo 29. -/
noncomputable def o29x8433 : Panels.Entry := ⟨((165,396,-72),(-180,3,-396),(-360,180,165)),0,5,9⟩
/-- Rotation entry 8434 in the three-prime certificates modulo 29. -/
noncomputable def o29x8434 : Panels.Entry := ⟨((45,432,-24),(-360,24,-243),(-240,45,360)),0,5,28⟩
/-- Rotation entry 8435 in the three-prime certificates modulo 29. -/
noncomputable def o29x8435 : Panels.Entry := ⟨((-31,410,-142),(-58,-145,-406),(-430,-10,65)),1,3,28⟩
/-- Rotation entry 8436 in the three-prime certificates modulo 29. -/
noncomputable def o29x8436 : Panels.Entry := ⟨((-415,-46,122),(-110,-95,-410),(70,-422,79)),1,5,20⟩
/-- Rotation entry 8437 in the three-prime certificates modulo 29. -/
noncomputable def o29x8437 : Panels.Entry :=
  ⟨((-95,394,-158),(-310,-175,-250),(-290,58,319)),1,5,24⟩
/-- Rotation entry 8438 in the three-prime certificates modulo 29. -/
noncomputable def o29x8438 : Panels.Entry := ⟨((-95,46,422),(110,-415,70),(410,122,79)),2,6,24⟩
/-- Rotation entry 8439 in the three-prime certificates modulo 29. -/
noncomputable def o29x8439 : Panels.Entry := ⟨((-241,10,362),(-262,-305,-166),(250,-310,175)),3,2,8⟩
/-- Rotation entry 8440 in the three-prime certificates modulo 29. -/
noncomputable def o29x8440 : Panels.Entry := ⟨((-289,310,98),(-130,10,-415),(-298,-305,86)),3,2,15⟩
/-- Rotation entry 8441 in the three-prime certificates modulo 29. -/
noncomputable def o29x8441 : Panels.Entry := ⟨((-161,350,202),(70,-190,385),(398,175,14)),3,2,19⟩
/-- Rotation entry 8442 in the three-prime certificates modulo 29. -/
noncomputable def o29x8442 : Panels.Entry := ⟨((-241,250,-262),(362,175,-166),(-10,310,305)),3,3,28⟩
/-- Rotation entry 8443 in the three-prime certificates modulo 29. -/
noncomputable def o29x8443 : Panels.Entry := ⟨((-65,350,250),(410,-26,143),(130,257,-326)),3,6,6⟩
/-- Rotation entry 8444 in the three-prime certificates modulo 29. -/
noncomputable def o29x8444 : Panels.Entry := ⟨((-319,58,290),(290,145,290),(-58,406,-145)),3,1,0⟩
/-- Rotation entry 8445 in the three-prime certificates modulo 29. -/
noncomputable def o29x8445 : Panels.Entry := ⟨((-95,310,290),(-110,-305,290),(410,-10,145)),2,0,1⟩
/-- Rotation entry 8446 in the three-prime certificates modulo 29. -/
noncomputable def o29x8446 : Panels.Entry := ⟨((-243,360,-24),(-360,-240,45),(24,45,432)),0,2,16⟩
/-- Rotation entry 8447 in the three-prime certificates modulo 29. -/
noncomputable def o29x8447 : Panels.Entry := ⟨((165,360,180),(396,-180,-3),(72,165,-396)),0,3,20⟩
/-- Rotation entry 8448 in the three-prime certificates modulo 29. -/
noncomputable def o29x8448 : Panels.Entry := ⟨((-333,240,144),(-240,-360,45),(144,-45,408)),0,3,24⟩
/-- Rotation entry 8449 in the three-prime certificates modulo 29. -/
noncomputable def o29x8449 : Panels.Entry := ⟨((-65,-142,406),(10,410,145),(-430,31,-58)),3,6,1⟩
/-- Rotation entry 8450 in the three-prime certificates modulo 29. -/
noncomputable def o29x8450 : Panels.Entry := ⟨((65,250,350),(-250,310,-175),(-350,-175,190)),3,0,8⟩
/-- Rotation entry 8451 in the three-prime certificates modulo 29. -/
noncomputable def o29x8451 : Panels.Entry :=
  ⟨((-319,-158,-250),(-58,394,-175),(-290,95,310)),3,4,30⟩
/-- Rotation entry 8452 in the three-prime certificates modulo 29. -/
noncomputable def o29x8452 : Panels.Entry := ⟨((65,430,-10),(406,-58,145),(142,-31,-410)),3,4,15⟩
/-- Rotation entry 8453 in the three-prime certificates modulo 29. -/
noncomputable def o29x8453 : Panels.Entry := ⟨((-367,110,206),(130,415,10),(-194,70,-383)),1,3,14⟩
/-- Rotation entry 8454 in the three-prime certificates modulo 29. -/
noncomputable def o29x8454 : Panels.Entry := ⟨((175,310,250),(394,-95,-158),(-58,290,-319)),1,2,16⟩
/-- Rotation entry 8455 in the three-prime certificates modulo 29. -/
noncomputable def o29x8455 : Panels.Entry :=
  ⟨((-319,170,-242),(-58,-385,-194),(290,110,-305)),2,2,30⟩
/-- Rotation entry 8456 in the three-prime certificates modulo 29. -/
noncomputable def o29x8456 : Panels.Entry :=
  ⟨((175,310,-250),(-190,-175,-350),(-350,250,65)),2,0,15⟩
/-- Rotation entry 8457 in the three-prime certificates modulo 29. -/
noncomputable def o29x8457 : Panels.Entry := ⟨((-319,158,250),(58,394,-175),(-290,-95,-310)),2,1,30⟩
/-- Rotation entry 8458 in the three-prime certificates modulo 29. -/
noncomputable def o29x8458 : Panels.Entry :=
  ⟨((-385,-202,-14),(190,-350,-175),(-70,161,-398)),2,6,20⟩
/-- Rotation entry 8459 in the three-prime certificates modulo 29. -/
noncomputable def o29x8459 : Panels.Entry :=
  ⟨((-319,-170,242),(290,-110,305),(58,-385,-194)),3,3,30⟩
/-- Rotation entry 8460 in the three-prime certificates modulo 29. -/
noncomputable def o29x8460 : Panels.Entry := ⟨((145,-290,290),(290,290,145),(-290,145,290)),2,0,0⟩
/-- Rotation entry 8461 in the three-prime certificates modulo 29. -/
noncomputable def o29x8461 : Panels.Entry := ⟨((-65,-10,430),(250,353,46),(350,-254,47)),3,6,20⟩
/-- Rotation entry 8462 in the three-prime certificates modulo 29. -/
noncomputable def o29x8462 : Panels.Entry := ⟨((-305,10,310),(110,410,95),(-290,145,-290)),1,0,18⟩
/-- Rotation entry 8463 in the three-prime certificates modulo 29. -/
noncomputable def o29x8463 : Panels.Entry := ⟨((-243,-24,-360),(-24,-432,45),(-360,45,240)),0,1,20⟩
/-- Rotation entry 8464 in the three-prime certificates modulo 29. -/
noncomputable def o29x8464 : Panels.Entry := ⟨((-189,180,348),(252,-240,261),(300,315,0)),0,2,4⟩
/-- Rotation entry 8465 in the three-prime certificates modulo 29. -/
noncomputable def o29x8465 : Panels.Entry := ⟨((-161,-398,70),(202,-14,385),(-350,175,190)),1,1,10⟩
/-- Rotation entry 8466 in the three-prime certificates modulo 29. -/
noncomputable def o29x8466 : Panels.Entry := ⟨((-257,-326,130),(26,143,410),(-350,250,-65)),1,1,16⟩
/-- Rotation entry 8467 in the three-prime certificates modulo 29. -/
noncomputable def o29x8467 : Panels.Entry := ⟨((-385,194,-58),(110,305,290),(170,242,-319)),1,5,1⟩
/-- Rotation entry 8468 in the three-prime certificates modulo 29. -/
noncomputable def o29x8468 : Panels.Entry := ⟨((-145,-10,-410),(-58,-430,31),(-406,65,142)),2,2,29⟩
/-- Rotation entry 8469 in the three-prime certificates modulo 29. -/
noncomputable def o29x8469 : Panels.Entry := ⟨((-145,254,322),(290,-178,271),(290,305,-110)),2,5,29⟩
/-- Rotation entry 8470 in the three-prime certificates modulo 29. -/
noncomputable def o29x8470 : Panels.Entry := ⟨((-415,130,-10),(110,367,206),(70,194,-383)),3,5,12⟩
/-- Rotation entry 8471 in the three-prime certificates modulo 29. -/
noncomputable def o29x8471 : Panels.Entry :=
  ⟨((-175,310,250),(166,305,-262),(-362,-10,-241)),4,2,17⟩
/-- Rotation entry 8472 in the three-prime certificates modulo 29. -/
noncomputable def o29x8472 : Panels.Entry := ⟨((-45,240,360),(432,45,24),(-24,360,-243)),0,3,10⟩
/-- Rotation entry 8473 in the three-prime certificates modulo 29. -/
noncomputable def o29x8473 : Panels.Entry :=
  ⟨((-385,-70,190),(-202,161,-350),(-14,-398,-175)),2,4,24⟩
/-- Rotation entry 8474 in the three-prime certificates modulo 29. -/
noncomputable def o29x8474 : Panels.Entry :=
  ⟨((-305,-290,-110),(254,-145,-322),(178,-290,271)),1,3,3⟩
/-- Rotation entry 8475 in the three-prime certificates modulo 29. -/
noncomputable def o29x8475 : Panels.Entry := ⟨((-143,-250,-326),(26,-350,257),(-410,65,130)),3,3,15⟩
/-- Rotation entry 8476 in the three-prime certificates modulo 29. -/
noncomputable def o29x8476 : Panels.Entry :=
  ⟨((-305,-254,178),(-110,322,271),(-290,145,-290)),1,5,8⟩
/-- Rotation entry 8477 in the three-prime certificates modulo 29. -/
noncomputable def o29x8477 : Panels.Entry := ⟨((-145,58,-406),(290,-290,-145),(-290,-319,58)),3,5,0⟩
/-- Rotation entry 8478 in the three-prime certificates modulo 29. -/
noncomputable def o29x8478 : Panels.Entry := ⟨((-145,-290,-290),(58,-319,290),(-406,58,145)),4,4,0⟩
/-- Rotation entry 8479 in the three-prime certificates modulo 29. -/
noncomputable def o29x8479 : Panels.Entry := ⟨((-385,110,170),(-70,-415,110),(190,70,385)),1,0,5⟩
/-- Rotation entry 8480 in the three-prime certificates modulo 29. -/
noncomputable def o29x8480 : Panels.Entry :=
  ⟨((-175,-250,-310),(190,-350,175),(-350,-65,250)),1,0,19⟩
/-- Rotation entry 8481 in the three-prime certificates modulo 29. -/
noncomputable def o29x8481 : Panels.Entry :=
  ⟨((-305,-10,-310),(290,145,-290),(110,-410,-95)),4,0,15⟩
/-- Rotation entry 8482 in the three-prime certificates modulo 29. -/
noncomputable def o29x8482 : Panels.Entry := ⟨((-51,0,-432),(0,-435,0),(-432,0,51)),0,3,3⟩
/-- Rotation entry 8483 in the three-prime certificates modulo 29. -/
noncomputable def o29x8483 : Panels.Entry :=
  ⟨((-165,-72,-396),(180,-396,-3),(-360,-165,180)),0,5,12⟩
/-- Rotation entry 8484 in the three-prime certificates modulo 29. -/
noncomputable def o29x8484 : Panels.Entry := ⟨((-241,362,-10),(250,175,310),(262,166,-305)),1,1,12⟩
/-- Rotation entry 8485 in the three-prime certificates modulo 29. -/
noncomputable def o29x8485 : Panels.Entry := ⟨((-161,70,-398),(-202,-385,14),(-350,190,175)),1,2,12⟩
/-- Rotation entry 8486 in the three-prime certificates modulo 29. -/
noncomputable def o29x8486 : Panels.Entry := ⟨((-289,-130,-298),(310,10,-305),(98,-415,86)),1,3,8⟩
/-- Rotation entry 8487 in the three-prime certificates modulo 29. -/
noncomputable def o29x8487 : Panels.Entry :=
  ⟨((-191,310,238),(-262,95,-334),(-290,-290,145)),1,3,11⟩
/-- Rotation entry 8488 in the three-prime certificates modulo 29. -/
noncomputable def o29x8488 : Panels.Entry := ⟨((-353,-250,46),(-10,-65,-430),(254,-350,47)),3,2,12⟩
/-- Rotation entry 8489 in the three-prime certificates modulo 29. -/
noncomputable def o29x8489 : Panels.Entry := ⟨((-145,10,-410),(-58,430,31),(-406,-65,142)),4,2,30⟩
/-- Rotation entry 8490 in the three-prime certificates modulo 29. -/
noncomputable def o29x8490 : Panels.Entry := ⟨((-95,110,410),(-290,290,-145),(-310,-305,10)),4,0,6⟩
/-- Rotation entry 8491 in the three-prime certificates modulo 29. -/
noncomputable def o29x8491 : Panels.Entry := ⟨((-435,0,0),(0,261,348),(0,348,-261)),0,5,0⟩
/-- Rotation entry 8492 in the three-prime certificates modulo 29. -/
noncomputable def o29x8492 : Panels.Entry := ⟨((-65,10,-430),(-130,-415,10),(-410,130,65)),2,0,13⟩
/-- Rotation entry 8493 in the three-prime certificates modulo 29. -/
noncomputable def o29x8493 : Panels.Entry :=
  ⟨((-305,-310,-10),(110,-95,-410),(290,-290,145)),4,0,13⟩
/-- Rotation entry 8494 in the three-prime certificates modulo 29. -/
noncomputable def o29x8494 : Panels.Entry := ⟨((-261,0,-348),(240,315,-180),(252,-300,-189)),0,2,10⟩
/-- Rotation entry 8495 in the three-prime certificates modulo 29. -/
noncomputable def o29x8495 : Panels.Entry := ⟨((-189,-348,180),(-252,261,240),(-300,0,-315)),0,4,3⟩
/-- Rotation entry 8496 in the three-prime certificates modulo 29. -/
noncomputable def o29x8496 : Panels.Entry :=
  ⟨((-305,110,290),(-178,271,-290),(-254,-322,-145)),4,1,1⟩
/-- Rotation entry 8497 in the three-prime certificates modulo 29. -/
noncomputable def o29x8497 : Panels.Entry :=
  ⟨((-385,70,190),(-14,398,-175),(-202,-161,-350)),4,1,26⟩
/-- Rotation entry 8498 in the three-prime certificates modulo 29. -/
noncomputable def o29x8498 : Panels.Entry := ⟨((-145,290,-290),(406,145,-58),(58,-290,-319)),2,3,0⟩
/-- Rotation entry 8499 in the three-prime certificates modulo 29. -/
noncomputable def o29x8499 : Panels.Entry := ⟨((45,360,-240),(144,-240,-333),(-408,-45,-144)),0,2,6⟩
/-- Rotation entry 8500 in the three-prime certificates modulo 29. -/
noncomputable def o29x8500 : Panels.Entry := ⟨((45,240,-360),(-24,-360,-243),(-432,45,-24)),0,3,8⟩
/-- Rotation entry 8501 in the three-prime certificates modulo 29. -/
noncomputable def o29x8501 : Panels.Entry :=
  ⟨((-257,130,-326),(350,65,-250),(-26,-410,-143)),1,2,19⟩
/-- Rotation entry 8502 in the three-prime certificates modulo 29. -/
noncomputable def o29x8502 : Panels.Entry := ⟨((-305,298,-86),(10,130,415),(310,289,-98)),1,5,26⟩
/-- Rotation entry 8503 in the three-prime certificates modulo 29. -/
noncomputable def o29x8503 : Panels.Entry :=
  ⟨((-95,310,-290),(410,-10,-145),(-110,-305,-290)),1,0,1⟩
/-- Rotation entry 8504 in the three-prime certificates modulo 29. -/
noncomputable def o29x8504 : Panels.Entry := ⟨((-315,-84,288),(-240,-180,-315),(180,-387,84)),0,5,6⟩
/-- Rotation entry 8505 in the three-prime certificates modulo 29. -/
noncomputable def o29x8505 : Panels.Entry := ⟨((79,122,410),(-70,415,-110),(-422,-46,95)),4,1,12⟩
/-- Rotation entry 8506 in the three-prime certificates modulo 29. -/
noncomputable def o29x8506 : Panels.Entry := ⟨((-95,-410,-110),(290,-145,290),(-310,-10,305)),1,0,8⟩
/-- Rotation entry 8507 in the three-prime certificates modulo 29. -/
noncomputable def o29x8507 : Panels.Entry := ⟨((-79,410,-122),(-70,110,415),(-422,-95,-46)),2,2,8⟩
/-- Rotation entry 8508 in the three-prime certificates modulo 29. -/
noncomputable def o29x8508 : Panels.Entry := ⟨((65,10,430),(-130,415,10),(-410,-130,65)),4,0,19⟩
/-- Rotation entry 8509 in the three-prime certificates modulo 29. -/
noncomputable def o29x8509 : Panels.Entry := ⟨((-257,350,26),(130,65,410),(326,250,-143)),4,3,8⟩
/-- Rotation entry 8510 in the three-prime certificates modulo 29. -/
noncomputable def o29x8510 : Panels.Entry := ⟨((95,310,290),(410,10,-145),(-110,305,-290)),3,0,4⟩
/-- Rotation entry 8511 in the three-prime certificates modulo 29. -/
noncomputable def o29x8511 : Panels.Entry := ⟨((-65,430,10),(406,58,145),(142,31,-410)),1,1,17⟩
/-- Rotation entry 8512 in the three-prime certificates modulo 29. -/
noncomputable def o29x8512 : Panels.Entry := ⟨((145,238,334),(290,191,-262),(-290,310,-95)),1,5,30⟩
/-- Rotation entry 8513 in the three-prime certificates modulo 29. -/
noncomputable def o29x8513 : Panels.Entry := ⟨((-415,110,70),(-46,95,-422),(-122,-410,-79)),2,3,16⟩
/-- Rotation entry 8514 in the three-prime certificates modulo 29. -/
noncomputable def o29x8514 : Panels.Entry := ⟨((-319,250,-158),(58,-175,-394),(290,310,-95)),4,3,30⟩
/-- Rotation entry 8515 in the three-prime certificates modulo 29. -/
noncomputable def o29x8515 : Panels.Entry := ⟨((165,360,-180),(-72,-165,-396),(-396,180,-3)),0,2,19⟩
/-- Rotation entry 8516 in the three-prime certificates modulo 29. -/
noncomputable def o29x8516 : Panels.Entry :=
  ⟨((-165,180,-360),(360,-108,-219),(-180,-381,-108)),0,5,16⟩
/-- Rotation entry 8517 in the three-prime certificates modulo 29. -/
noncomputable def o29x8517 : Panels.Entry := ⟨((65,410,-130),(430,-65,10),(-10,-130,-415)),1,0,26⟩
/-- Rotation entry 8518 in the three-prime certificates modulo 29. -/
noncomputable def o29x8518 : Panels.Entry := ⟨((-243,24,-360),(360,45,-240),(24,-432,-45)),0,4,14⟩
/-- Rotation entry 8519 in the three-prime certificates modulo 29. -/
noncomputable def o29x8519 : Panels.Entry := ⟨((-415,110,-70),(-46,95,422),(122,410,-79)),1,2,15⟩
/-- Rotation entry 8520 in the three-prime certificates modulo 29. -/
noncomputable def o29x8520 : Panels.Entry := ⟨((-189,252,300),(-180,240,-315),(-348,-261,0)),0,4,20⟩
/-- Rotation entry 8521 in the three-prime certificates modulo 29. -/
noncomputable def o29x8521 : Panels.Entry := ⟨((95,-310,290),(394,175,58),(-158,250,319)),1,3,1⟩
/-- Rotation entry 8522 in the three-prime certificates modulo 29. -/
noncomputable def o29x8522 : Panels.Entry := ⟨((-65,-410,130),(350,26,257),(-250,143,326)),1,6,26⟩
/-- Rotation entry 8523 in the three-prime certificates modulo 29. -/
noncomputable def o29x8523 : Panels.Entry :=
  ⟨((-241,-262,250),(-10,305,310),(-362,166,-175)),2,4,26⟩
/-- Rotation entry 8524 in the three-prime certificates modulo 29. -/
noncomputable def o29x8524 : Panels.Entry := ⟨((-175,-310,250),(58,-290,-319),(394,-95,158)),2,3,15⟩
/-- Rotation entry 8525 in the three-prime certificates modulo 29. -/
noncomputable def o29x8525 : Panels.Entry :=
  ⟨((-315,-240,-180),(300,-252,-189),(0,-261,348)),0,6,28⟩
/-- Rotation entry 8526 in the three-prime certificates modulo 29. -/
noncomputable def o29x8526 : Panels.Entry :=
  ⟨((-175,-310,-250),(350,-250,65),(-190,-175,350)),1,0,16⟩
/-- Rotation entry 8527 in the three-prime certificates modulo 29. -/
noncomputable def o29x8527 : Panels.Entry := ⟨((-65,-410,-130),(-10,-130,415),(-430,65,10)),2,0,25⟩
/-- Rotation entry 8528 in the three-prime certificates modulo 29. -/
noncomputable def o29x8528 : Panels.Entry :=
  ⟨((-145,-290,-290),(410,-110,-95),(-10,-305,310)),4,0,24⟩
/-- Rotation entry 8529 in the three-prime certificates modulo 29. -/
noncomputable def o29x8529 : Panels.Entry :=
  ⟨((-315,180,-240),(288,84,-315),(-84,-387,-180)),0,1,24⟩
/-- Rotation entry 8530 in the three-prime certificates modulo 29. -/
noncomputable def o29x8530 : Panels.Entry := ⟨((-429,0,72),(72,0,429),(0,435,0)),0,3,2⟩
/-- Rotation entry 8531 in the three-prime certificates modulo 29. -/
noncomputable def o29x8531 : Panels.Entry :=
  ⟨((-219,-108,-360),(360,-180,-165),(-108,-381,180)),0,4,9⟩
/-- Rotation entry 8532 in the three-prime certificates modulo 29. -/
noncomputable def o29x8532 : Panels.Entry :=
  ⟨((-315,-180,-240),(288,-84,-315),(84,-387,180)),0,4,26⟩
/-- Rotation entry 8533 in the three-prime certificates modulo 29. -/
noncomputable def o29x8533 : Panels.Entry := ⟨((-161,-398,-70),(350,-175,190),(-202,14,385)),2,1,9⟩
/-- Rotation entry 8534 in the three-prime certificates modulo 29. -/
noncomputable def o29x8534 : Panels.Entry := ⟨((-415,110,70),(130,367,194),(10,-206,383)),2,6,16⟩
/-- Rotation entry 8535 in the three-prime certificates modulo 29. -/
noncomputable def o29x8535 : Panels.Entry := ⟨((-161,-70,-398),(350,190,-175),(202,-385,-14)),3,2,6⟩
/-- Rotation entry 8536 in the three-prime certificates modulo 29. -/
noncomputable def o29x8536 : Panels.Entry := ⟨((-383,-10,-206),(-70,415,110),(194,130,-367)),3,3,11⟩
/-- Rotation entry 8537 in the three-prime certificates modulo 29. -/
noncomputable def o29x8537 : Panels.Entry := ⟨((-191,-262,-290),(310,95,-290),(238,-334,145)),3,4,1⟩
/-- Rotation entry 8538 in the three-prime certificates modulo 29. -/
noncomputable def o29x8538 : Panels.Entry := ⟨((-431,-58,-10),(10,-145,410),(-58,406,145)),4,1,2⟩
/-- Rotation entry 8539 in the three-prime certificates modulo 29. -/
noncomputable def o29x8539 : Panels.Entry :=
  ⟨((-175,-14,-398),(350,202,-161),(190,-385,-70)),4,6,10⟩
/-- Rotation entry 8540 in the three-prime certificates modulo 29. -/
noncomputable def o29x8540 : Panels.Entry :=
  ⟨((-315,180,240),(-180,165,-360),(-240,-360,-45)),0,0,23⟩
/-- Rotation entry 8541 in the three-prime certificates modulo 29. -/
noncomputable def o29x8541 : Panels.Entry := ⟨((-189,-252,300),(180,240,315),(-348,261,0)),0,1,14⟩
/-- Rotation entry 8542 in the three-prime certificates modulo 29. -/
noncomputable def o29x8542 : Panels.Entry := ⟨((-165,-396,-72),(-180,3,396),(-360,180,-165)),0,6,10⟩
/-- Rotation entry 8543 in the three-prime certificates modulo 29. -/
noncomputable def o29x8543 : Panels.Entry :=
  ⟨((-305,-254,-178),(290,-145,-290),(-110,322,-271)),2,6,7⟩
/-- Rotation entry 8544 in the three-prime certificates modulo 29. -/
noncomputable def o29x8544 : Panels.Entry :=
  ⟨((-175,310,-250),(-58,-290,-319),(-394,-95,158)),3,2,18⟩
/-- Rotation entry 8545 in the three-prime certificates modulo 29. -/
noncomputable def o29x8545 : Panels.Entry :=
  ⟨((-191,-310,238),(-290,290,145),(-262,-95,-334)),3,3,5⟩
/-- Rotation entry 8546 in the three-prime certificates modulo 29. -/
noncomputable def o29x8546 : Panels.Entry := ⟨((-315,-180,240),(240,-360,45),(180,165,360)),0,0,25⟩
/-- Rotation entry 8547 in the three-prime certificates modulo 29. -/
noncomputable def o29x8547 : Panels.Entry := ⟨((-353,250,46),(10,-65,430),(254,350,47)),1,2,6⟩
/-- Rotation entry 8548 in the three-prime certificates modulo 29. -/
noncomputable def o29x8548 : Panels.Entry := ⟨((-95,-310,290),(158,250,319),(-394,175,58)),4,2,4⟩
/-- Rotation entry 8549 in the three-prime certificates modulo 29. -/
noncomputable def o29x8549 : Panels.Entry := ⟨((-79,-70,-422),(410,110,-95),(122,-415,46)),2,2,26⟩
/-- Rotation entry 8550 in the three-prime certificates modulo 29. -/
noncomputable def o29x8550 : Panels.Entry := ⟨((-189,300,-252),(180,315,240),(348,0,-261)),0,2,17⟩
/-- Rotation entry 8551 in the three-prime certificates modulo 29. -/
noncomputable def o29x8551 : Panels.Entry :=
  ⟨((-367,-130,-194),(-206,10,383),(-110,415,-70)),2,3,24⟩
/-- Rotation entry 8552 in the three-prime certificates modulo 29. -/
noncomputable def o29x8552 : Panels.Entry := ⟨((-315,-300,0),(180,-189,-348),(240,-252,261)),0,6,1⟩
/-- Rotation entry 8553 in the three-prime certificates modulo 29. -/
noncomputable def o29x8553 : Panels.Entry := ⟨((-3,-396,180),(396,72,165),(-180,165,360)),0,4,24⟩
/-- Rotation entry 8554 in the three-prime certificates modulo 29. -/
noncomputable def o29x8554 : Panels.Entry :=
  ⟨((45,-240,-360),(360,-180,165),(-240,-315,180)),0,0,10⟩
/-- Rotation entry 8555 in the three-prime certificates modulo 29. -/
noncomputable def o29x8555 : Panels.Entry := ⟨((-305,-110,-290),(-310,95,290),(-10,410,-145)),1,0,4⟩
/-- Rotation entry 8556 in the three-prime certificates modulo 29. -/
noncomputable def o29x8556 : Panels.Entry := ⟨((-385,-70,-190),(-110,415,70),(170,110,-385)),1,0,23⟩
/-- Rotation entry 8557 in the three-prime certificates modulo 29. -/
noncomputable def o29x8557 : Panels.Entry := ⟨((65,-350,-250),(250,-175,310),(-350,-190,175)),3,0,6⟩
/-- Rotation entry 8558 in the three-prime certificates modulo 29. -/
noncomputable def o29x8558 : Panels.Entry := ⟨((-145,-410,10),(-290,110,305),(-290,95,-310)),4,0,29⟩
/-- Rotation entry 8559 in the three-prime certificates modulo 29. -/
noncomputable def o29x8559 : Panels.Entry := ⟨((-261,-348,0),(-240,180,315),(-252,189,-300)),0,1,11⟩
/-- Rotation entry 8560 in the three-prime certificates modulo 29. -/
noncomputable def o29x8560 : Panels.Entry := ⟨((-45,-360,-240),(408,45,-144),(144,-240,333)),0,3,5⟩
/-- Rotation entry 8561 in the three-prime certificates modulo 29. -/
noncomputable def o29x8561 : Panels.Entry := ⟨((-337,-70,-266),(-266,190,287),(70,385,-190)),2,2,16⟩
/-- Rotation entry 8562 in the three-prime certificates modulo 29. -/
noncomputable def o29x8562 : Panels.Entry :=
  ⟨((-337,-266,-70),(-266,287,190),(-70,190,-385)),3,1,19⟩
/-- Rotation entry 8563 in the three-prime certificates modulo 29. -/
noncomputable def o29x8563 : Panels.Entry := ⟨((-47,-430,46),(254,10,353),(-350,65,250)),3,3,13⟩
/-- Rotation entry 8564 in the three-prime certificates modulo 29. -/
noncomputable def o29x8564 : Panels.Entry := ⟨((-175,250,-310),(394,158,-95),(58,-319,-290)),3,4,13⟩
/-- Rotation entry 8565 in the three-prime certificates modulo 29. -/
noncomputable def o29x8565 : Panels.Entry := ⟨((-241,-338,130),(-338,266,65),(-130,-65,-410)),4,1,8⟩
/-- Rotation entry 8566 in the three-prime certificates modulo 29. -/
noncomputable def o29x8566 : Panels.Entry := ⟨((-337,70,-266),(-70,385,190),(266,190,-287)),4,2,18⟩
/-- Rotation entry 8567 in the three-prime certificates modulo 29. -/
noncomputable def o29x8567 : Panels.Entry :=
  ⟨((145,290,-290),(322,-271,-110),(-254,-178,-305)),3,4,23⟩
/-- Rotation entry 8568 in the three-prime certificates modulo 29. -/
noncomputable def o29x8568 : Panels.Entry :=
  ⟨((191,290,-262),(310,-290,-95),(-238,-145,-334)),1,2,3⟩
/-- Rotation entry 8569 in the three-prime certificates modulo 29. -/
noncomputable def o29x8569 : Panels.Entry :=
  ⟨((-319,-250,-158),(58,175,-394),(290,-310,-95)),2,3,29⟩
/-- Rotation entry 8570 in the three-prime certificates modulo 29. -/
noncomputable def o29x8570 : Panels.Entry := ⟨((-191,262,-290),(238,334,145),(310,-95,-290)),1,1,4⟩
/-- Rotation entry 8571 in the three-prime certificates modulo 29. -/
noncomputable def o29x8571 : Panels.Entry :=
  ⟨((-143,-374,-170),(-170,-110,385),(-374,193,-110)),1,1,23⟩
/-- Rotation entry 8572 in the three-prime certificates modulo 29. -/
noncomputable def o29x8572 : Panels.Entry := ⟨((-305,110,-290),(-178,271,290),(254,322,-145)),3,1,1⟩
/-- Rotation entry 8573 in the three-prime certificates modulo 29. -/
noncomputable def o29x8573 : Panels.Entry :=
  ⟨((175,250,-310),(190,-350,-175),(-350,-65,-250)),2,0,20⟩
/-- Rotation entry 8574 in the three-prime certificates modulo 29. -/
noncomputable def o29x8574 : Panels.Entry :=
  ⟨((165,180,-360),(360,-240,45),(-180,-315,-240)),0,0,17⟩
/-- Rotation entry 8575 in the three-prime certificates modulo 29. -/
noncomputable def o29x8575 : Panels.Entry := ⟨((-45,240,-360),(-24,360,243),(432,45,-24)),0,2,9⟩
/-- Rotation entry 8576 in the three-prime certificates modulo 29. -/
noncomputable def o29x8576 : Panels.Entry :=
  ⟨((-65,-250,350),(-250,310,175),(-350,-175,-190)),4,0,7⟩
/-- Rotation entry 8577 in the three-prime certificates modulo 29. -/
noncomputable def o29x8577 : Panels.Entry := ⟨((-333,-144,240),(240,45,360),(-144,408,45)),0,1,21⟩
/-- Rotation entry 8578 in the three-prime certificates modulo 29. -/
noncomputable def o29x8578 : Panels.Entry := ⟨((-95,-410,110),(422,-79,70),(-46,122,415)),2,1,7⟩
/-- Rotation entry 8579 in the three-prime certificates modulo 29. -/
noncomputable def o29x8579 : Panels.Entry :=
  ⟨((-319,-170,-242),(-58,385,-194),(290,-110,-305)),4,2,29⟩
/-- Rotation entry 8580 in the three-prime certificates modulo 29. -/
noncomputable def o29x8580 : Panels.Entry :=
  ⟨((-175,-190,350),(-398,70,-161),(14,-385,-202)),1,3,24⟩
/-- Rotation entry 8581 in the three-prime certificates modulo 29. -/
noncomputable def o29x8581 : Panels.Entry := ⟨((-305,-110,290),(-310,95,-290),(10,-410,-145)),2,0,4⟩
/-- Rotation entry 8582 in the three-prime certificates modulo 29. -/
noncomputable def o29x8582 : Panels.Entry := ⟨((241,-130,-338),(338,-65,266),(-130,-410,65)),3,3,12⟩
/-- Rotation entry 8583 in the three-prime certificates modulo 29. -/
noncomputable def o29x8583 : Panels.Entry :=
  ⟨((-319,-290,-58),(-242,305,-194),(170,-110,-385)),3,3,25⟩
/-- Rotation entry 8584 in the three-prime certificates modulo 29. -/
noncomputable def o29x8584 : Panels.Entry := ⟨((-385,170,110),(70,-110,415),(190,385,70)),1,0,7⟩
/-- Rotation entry 8585 in the three-prime certificates modulo 29. -/
noncomputable def o29x8585 : Panels.Entry := ⟨((-305,290,110),(310,290,95),(-10,145,-410)),4,0,2⟩
/-- Rotation entry 8586 in the three-prime certificates modulo 29. -/
noncomputable def o29x8586 : Panels.Entry := ⟨((-189,348,-180),(300,0,-315),(-252,-261,-240)),0,1,2⟩
/-- Rotation entry 8587 in the three-prime certificates modulo 29. -/
noncomputable def o29x8587 : Panels.Entry :=
  ⟨((-333,-144,-240),(144,-408,45),(-240,-45,360)),0,1,22⟩
/-- Rotation entry 8588 in the three-prime certificates modulo 29. -/
noncomputable def o29x8588 : Panels.Entry := ⟨((-429,0,72),(72,0,429),(0,-435,0)),0,3,2⟩
/-- Rotation entry 8589 in the three-prime certificates modulo 29. -/
noncomputable def o29x8589 : Panels.Entry :=
  ⟨((-3,180,-396),(180,-360,-165),(-396,-165,-72)),0,3,27⟩
/-- Rotation entry 8590 in the three-prime certificates modulo 29. -/
noncomputable def o29x8590 : Panels.Entry := ⟨((-381,108,180),(180,360,165),(-108,219,-360)),0,4,22⟩
/-- Rotation entry 8591 in the three-prime certificates modulo 29. -/
noncomputable def o29x8591 : Panels.Entry := ⟨((-431,58,10),(-10,-145,410),(58,406,145)),1,4,3⟩
/-- Rotation entry 8592 in the three-prime certificates modulo 29. -/
noncomputable def o29x8592 : Panels.Entry := ⟨((-385,-202,14),(-70,161,398),(-190,350,-175)),1,5,19⟩
/-- Rotation entry 8593 in the three-prime certificates modulo 29. -/
noncomputable def o29x8593 : Panels.Entry := ⟨((-431,58,-10),(10,145,410),(-58,-406,145)),2,4,2⟩
/-- Rotation entry 8594 in the three-prime certificates modulo 29. -/
noncomputable def o29x8594 : Panels.Entry := ⟨((-175,362,166),(250,241,-262),(-310,-10,-305)),2,5,7⟩
/-- Rotation entry 8595 in the three-prime certificates modulo 29. -/
noncomputable def o29x8595 : Panels.Entry :=
  ⟨((-385,70,-190),(14,-398,-175),(-202,-161,350)),3,1,25⟩
/-- Rotation entry 8596 in the three-prime certificates modulo 29. -/
noncomputable def o29x8596 : Panels.Entry := ⟨((-385,-170,110),(-58,319,290),(-194,242,-305)),3,4,9⟩
/-- Rotation entry 8597 in the three-prime certificates modulo 29. -/
noncomputable def o29x8597 : Panels.Entry := ⟨((-415,130,10),(-86,-298,305),(98,289,310)),4,1,11⟩
/-- Rotation entry 8598 in the three-prime certificates modulo 29. -/
noncomputable def o29x8598 : Panels.Entry :=
  ⟨((-271,178,-290),(322,254,-145),(110,-305,-290)),4,4,4⟩
/-- Rotation entry 8599 in the three-prime certificates modulo 29. -/
noncomputable def o29x8599 : Panels.Entry := ⟨((-415,-110,70),(130,-367,194),(10,206,383)),4,5,18⟩
/-- Rotation entry 8600 in the three-prime certificates modulo 29. -/
noncomputable def o29x8600 : Panels.Entry := ⟨((-45,360,240),(432,24,45),(24,243,-360)),0,4,12⟩
/-- Rotation entry 8601 in the three-prime certificates modulo 29. -/
noncomputable def o29x8601 : Panels.Entry := ⟨((-31,430,-58),(-142,-65,-406),(-410,-10,145)),3,2,4⟩
/-- Rotation entry 8602 in the three-prime certificates modulo 29. -/
noncomputable def o29x8602 : Panels.Entry :=
  ⟨((-319,-158,-250),(-290,95,310),(-58,394,-175)),3,4,30⟩
/-- Rotation entry 8603 in the three-prime certificates modulo 29. -/
noncomputable def o29x8603 : Panels.Entry := ⟨((-165,360,-180),(-72,165,396),(396,180,-3)),0,3,14⟩
/-- Rotation entry 8604 in the three-prime certificates modulo 29. -/
noncomputable def o29x8604 : Panels.Entry := ⟨((-415,-130,-10),(98,-289,-310),(86,-298,305)),1,4,6⟩
/-- Rotation entry 8605 in the three-prime certificates modulo 29. -/
noncomputable def o29x8605 : Panels.Entry :=
  ⟨((-319,242,170),(-290,-305,-110),(58,-194,385)),1,4,30⟩
/-- Rotation entry 8606 in the three-prime certificates modulo 29. -/
noncomputable def o29x8606 : Panels.Entry :=
  ⟨((193,110,-374),(-110,-385,-170),(-374,170,-143)),3,3,19⟩
/-- Rotation entry 8607 in the three-prime certificates modulo 29. -/
noncomputable def o29x8607 : Panels.Entry := ⟨((-65,430,-10),(-130,-10,415),(410,65,130)),2,0,18⟩
/-- Rotation entry 8608 in the three-prime certificates modulo 29. -/
noncomputable def o29x8608 : Panels.Entry := ⟨((-175,250,310),(166,-262,305),(362,241,10)),4,1,14⟩
/-- Rotation entry 8609 in the three-prime certificates modulo 29. -/
noncomputable def o29x8609 : Panels.Entry := ⟨((-261,252,-240),(0,300,315),(348,189,-180)),0,1,30⟩
/-- Rotation entry 8610 in the three-prime certificates modulo 29. -/
noncomputable def o29x8610 : Panels.Entry :=
  ⟨((-337,70,-266),(-266,-190,287),(70,-385,-190)),4,2,18⟩
/-- Rotation entry 8611 in the three-prime certificates modulo 29. -/
noncomputable def o29x8611 : Panels.Entry := ⟨((-65,350,-250),(350,190,175),(250,-175,-310)),4,0,5⟩
/-- Rotation entry 8612 in the three-prime certificates modulo 29. -/
noncomputable def o29x8612 : Panels.Entry := ⟨((241,130,-338),(130,-410,-65),(-338,-65,-266)),1,3,6⟩
/-- Rotation entry 8613 in the three-prime certificates modulo 29. -/
noncomputable def o29x8613 : Panels.Entry :=
  ⟨((-241,-250,-262),(362,-175,-166),(-10,-310,305)),1,3,22⟩
/-- Rotation entry 8614 in the three-prime certificates modulo 29. -/
noncomputable def o29x8614 : Panels.Entry := ⟨((-191,-262,-290),(238,-334,145),(310,95,-290)),3,4,1⟩
/-- Rotation entry 8615 in the three-prime certificates modulo 29. -/
noncomputable def o29x8615 : Panels.Entry :=
  ⟨((-241,-362,-10),(-262,166,305),(-250,175,-310)),3,4,6⟩
/-- Rotation entry 8616 in the three-prime certificates modulo 29. -/
noncomputable def o29x8616 : Panels.Entry := ⟨((175,190,-350),(386,-175,98),(-98,-350,-239)),1,2,24⟩
/-- Rotation entry 8617 in the three-prime certificates modulo 29. -/
noncomputable def o29x8617 : Panels.Entry := ⟨((315,180,-240),(84,-387,-180),(-288,84,-315)),0,4,25⟩
/-- Rotation entry 8618 in the three-prime certificates modulo 29. -/
noncomputable def o29x8618 : Panels.Entry := ⟨((-45,-240,-360),(-432,45,24),(24,360,-243)),0,2,7⟩
/-- Rotation entry 8619 in the three-prime certificates modulo 29. -/
noncomputable def o29x8619 : Panels.Entry := ⟨((-333,144,240),(240,-45,360),(144,408,-45)),0,4,27⟩
/-- Rotation entry 8620 in the three-prime certificates modulo 29. -/
noncomputable def o29x8620 : Panels.Entry := ⟨((79,422,-70),(410,-95,-110),(-122,-46,-415)),4,1,27⟩
/-- Rotation entry 8621 in the three-prime certificates modulo 29. -/
noncomputable def o29x8621 : Panels.Entry :=
  ⟨((-319,290,-58),(-250,-310,-175),(-158,-95,394)),1,3,10⟩
/-- Rotation entry 8622 in the three-prime certificates modulo 29. -/
noncomputable def o29x8622 : Panels.Entry := ⟨((-385,-170,-110),(-190,385,70),(70,110,-415)),4,0,10⟩
/-- Rotation entry 8623 in the three-prime certificates modulo 29. -/
noncomputable def o29x8623 : Panels.Entry :=
  ⟨((-305,254,-178),(290,145,-290),(-110,-322,-271)),4,5,9⟩
/-- Rotation entry 8624 in the three-prime certificates modulo 29. -/
noncomputable def o29x8624 : Panels.Entry := ⟨((-65,250,-350),(430,46,-47),(10,-353,-254)),1,5,10⟩
/-- Rotation entry 8625 in the three-prime certificates modulo 29. -/
noncomputable def o29x8625 : Panels.Entry := ⟨((-415,-70,110),(-10,383,206),(-130,194,-367)),1,6,13⟩
/-- Rotation entry 8626 in the three-prime certificates modulo 29. -/
noncomputable def o29x8626 : Panels.Entry := ⟨((-31,-58,430),(142,406,65),(-410,145,-10)),2,1,3⟩
/-- Rotation entry 8627 in the three-prime certificates modulo 29. -/
noncomputable def o29x8627 : Panels.Entry := ⟨((-415,-130,10),(-98,289,-310),(86,-298,-305)),2,4,5⟩
/-- Rotation entry 8628 in the three-prime certificates modulo 29. -/
noncomputable def o29x8628 : Panels.Entry := ⟨((-47,-254,350),(-46,353,250),(-430,-10,-65)),2,4,27⟩
/-- Rotation entry 8629 in the three-prime certificates modulo 29. -/
noncomputable def o29x8629 : Panels.Entry := ⟨((-145,-410,-10),(406,-145,58),(-58,10,431)),3,2,30⟩
/-- Rotation entry 8630 in the three-prime certificates modulo 29. -/
noncomputable def o29x8630 : Panels.Entry := ⟨((-337,-266,70),(70,-190,-385),(266,-287,190)),4,1,20⟩
/-- Rotation entry 8631 in the three-prime certificates modulo 29. -/
noncomputable def o29x8631 : Panels.Entry := ⟨((-47,-430,-46),(350,-65,250),(-254,-10,353)),4,2,14⟩
/-- Rotation entry 8632 in the three-prime certificates modulo 29. -/
noncomputable def o29x8632 : Panels.Entry := ⟨((65,-350,250),(130,257,326),(-410,26,143)),4,5,5⟩
/-- Rotation entry 8633 in the three-prime certificates modulo 29. -/
noncomputable def o29x8633 : Panels.Entry := ⟨((-415,-86,-98),(10,305,-310),(130,-298,-289)),4,5,24⟩
/-- Rotation entry 8634 in the three-prime certificates modulo 29. -/
noncomputable def o29x8634 : Panels.Entry := ⟨((-175,-362,166),(310,-10,305),(-250,241,262)),4,6,9⟩
/-- Rotation entry 8635 in the three-prime certificates modulo 29. -/
noncomputable def o29x8635 : Panels.Entry := ⟨((-95,-418,74),(110,49,418),(-410,110,95)),4,6,24⟩
/-- Rotation entry 8636 in the three-prime certificates modulo 29. -/
noncomputable def o29x8636 : Panels.Entry := ⟨((143,-250,326),(410,65,-130),(26,350,257)),1,3,17⟩
/-- Rotation entry 8637 in the three-prime certificates modulo 29. -/
noncomputable def o29x8637 : Panels.Entry := ⟨((-145,290,290),(-406,-58,-145),(-58,-319,290)),1,1,0⟩
/-- Rotation entry 8638 in the three-prime certificates modulo 29. -/
noncomputable def o29x8638 : Panels.Entry :=
  ⟨((-305,-10,310),(-298,130,-289),(-86,-415,-98)),3,2,16⟩
/-- Rotation entry 8639 in the three-prime certificates modulo 29. -/
noncomputable def o29x8639 : Panels.Entry := ⟨((-95,-310,-290),(394,-175,58),(-158,-250,319)),3,3,4⟩
/-- Rotation entry 8640 in the three-prime certificates modulo 29. -/
noncomputable def o29x8640 : Panels.Entry := ⟨((-175,310,250),(58,290,-319),(394,95,158)),4,3,17⟩
/-- Rotation entry 8641 in the three-prime certificates modulo 29. -/
noncomputable def o29x8641 : Panels.Entry := ⟨((-65,10,430),(250,-353,46),(350,254,47)),1,5,14⟩
/-- Rotation entry 8642 in the three-prime certificates modulo 29. -/
noncomputable def o29x8642 : Panels.Entry :=
  ⟨((-315,84,288),(-240,180,-315),(-180,-387,-84)),0,6,12⟩
/-- Rotation entry 8643 in the three-prime certificates modulo 29. -/
noncomputable def o29x8643 : Panels.Entry :=
  ⟨((-65,-338,-266),(410,-130,65),(-130,-241,338)),1,6,14⟩
/-- Rotation entry 8644 in the three-prime certificates modulo 29. -/
noncomputable def o29x8644 : Panels.Entry := ⟨((-415,-110,70),(-46,-95,-422),(-122,410,-79)),4,3,18⟩
/-- Rotation entry 8645 in the three-prime certificates modulo 29. -/
noncomputable def o29x8645 : Panels.Entry :=
  ⟨((-145,-290,-290),(322,110,-271),(254,-305,178)),4,3,27⟩
/-- Rotation entry 8646 in the three-prime certificates modulo 29. -/
noncomputable def o29x8646 : Panels.Entry :=
  ⟨((145,-334,-238),(290,-95,310),(-290,-262,191)),4,6,29⟩
/-- Rotation entry 8647 in the three-prime certificates modulo 29. -/
noncomputable def o29x8647 : Panels.Entry := ⟨((-95,-310,290),(-110,305,290),(410,10,145)),4,0,4⟩
/-- Rotation entry 8648 in the three-prime certificates modulo 29. -/
noncomputable def o29x8648 : Panels.Entry :=
  ⟨((-319,158,-250),(-58,-394,-175),(-290,-95,310)),1,1,29⟩
/-- Rotation entry 8649 in the three-prime certificates modulo 29. -/
noncomputable def o29x8649 : Panels.Entry := ⟨((-415,-130,-10),(110,-367,206),(70,-194,-383)),1,6,6⟩
/-- Rotation entry 8650 in the three-prime certificates modulo 29. -/
noncomputable def o29x8650 : Panels.Entry :=
  ⟨((-385,-194,-58),(110,-305,290),(170,-242,-319)),3,6,4⟩
/-- Rotation entry 8651 in the three-prime certificates modulo 29. -/
noncomputable def o29x8651 : Panels.Entry :=
  ⟨((-145,-254,322),(290,178,271),(290,-305,-110)),4,6,30⟩
/-- Rotation entry 8652 in the three-prime certificates modulo 29. -/
noncomputable def o29x8652 : Panels.Entry :=
  ⟨((-145,410,-10),(290,95,-310),(-290,-110,-305)),1,0,29⟩
/-- Rotation entry 8653 in the three-prime certificates modulo 29. -/
noncomputable def o29x8653 : Panels.Entry := ⟨((-95,410,-110),(74,-95,-418),(-418,-110,-49)),3,2,10⟩
/-- Rotation entry 8654 in the three-prime certificates modulo 29. -/
noncomputable def o29x8654 : Panels.Entry := ⟨((-79,-410,-122),(-70,-110,415),(-422,95,-46)),4,2,10⟩
/-- Rotation entry 8655 in the three-prime certificates modulo 29. -/
noncomputable def o29x8655 : Panels.Entry := ⟨((161,-398,70),(350,175,190),(-202,-14,385)),4,4,7⟩
/-- Rotation entry 8656 in the three-prime certificates modulo 29. -/
noncomputable def o29x8656 : Panels.Entry :=
  ⟨((-175,-398,-14),(190,-70,-385),(350,-161,202)),4,5,12⟩
/-- Rotation entry 8657 in the three-prime certificates modulo 29. -/
noncomputable def o29x8657 : Panels.Entry :=
  ⟨((-95,-334,-262),(310,-238,191),(-290,-145,290)),4,5,15⟩
/-- Rotation entry 8658 in the three-prime certificates modulo 29. -/
noncomputable def o29x8658 : Panels.Entry := ⟨((95,-410,110),(310,-10,-305),(290,145,290)),3,0,10⟩
/-- Rotation entry 8659 in the three-prime certificates modulo 29. -/
noncomputable def o29x8659 : Panels.Entry := ⟨((-261,348,0),(-252,-189,-300),(-240,-180,315)),0,4,5⟩
/-- Rotation entry 8660 in the three-prime certificates modulo 29. -/
noncomputable def o29x8660 : Panels.Entry := ⟨((-319,170,242),(290,110,305),(58,385,-194)),1,3,29⟩
/-- Rotation entry 8661 in the three-prime certificates modulo 29. -/
noncomputable def o29x8661 : Panels.Entry :=
  ⟨((-175,-386,-98),(-190,175,-350),(350,-98,-239)),4,5,17⟩
/-- Rotation entry 8662 in the three-prime certificates modulo 29. -/
noncomputable def o29x8662 : Panels.Entry := ⟨((415,10,130),(130,-65,-410),(10,430,-65)),1,0,9⟩
/-- Rotation entry 8663 in the three-prime certificates modulo 29. -/
noncomputable def o29x8663 : Panels.Entry := ⟨((-175,350,190),(-310,-250,175),(250,-65,350)),2,0,28⟩
/-- Rotation entry 8664 in the three-prime certificates modulo 29. -/
noncomputable def o29x8664 : Panels.Entry := ⟨((-3,396,180),(-396,72,-165),(-180,-165,360)),0,1,26⟩
/-- Rotation entry 8665 in the three-prime certificates modulo 29. -/
noncomputable def o29x8665 : Panels.Entry := ⟨((-165,360,180),(-396,-180,-3),(72,-165,396)),0,2,13⟩
/-- Rotation entry 8666 in the three-prime certificates modulo 29. -/
noncomputable def o29x8666 : Panels.Entry := ⟨((189,180,348),(300,-315,0),(252,240,-261)),0,3,1⟩
/-- Rotation entry 8667 in the three-prime certificates modulo 29. -/
noncomputable def o29x8667 : Panels.Entry := ⟨((-45,360,-240),(-408,45,144),(144,240,333)),0,3,11⟩
/-- Rotation entry 8668 in the three-prime certificates modulo 29. -/
noncomputable def o29x8668 : Panels.Entry := ⟨((387,84,180),(180,-315,-240),(84,288,-315)),0,4,16⟩
/-- Rotation entry 8669 in the three-prime certificates modulo 29. -/
noncomputable def o29x8669 : Panels.Entry := ⟨((239,98,350),(350,-175,-190),(98,386,-175)),1,4,10⟩
/-- Rotation entry 8670 in the three-prime certificates modulo 29. -/
noncomputable def o29x8670 : Panels.Entry := ⟨((-161,202,350),(-70,-385,190),(398,14,175)),2,1,16⟩
/-- Rotation entry 8671 in the three-prime certificates modulo 29. -/
noncomputable def o29x8671 : Panels.Entry := ⟨((353,10,254),(250,65,-350),(-46,430,47)),3,2,21⟩
/-- Rotation entry 8672 in the three-prime certificates modulo 29. -/
noncomputable def o29x8672 : Panels.Entry := ⟨((49,110,418),(110,-410,95),(418,95,-74)),3,3,16⟩
/-- Rotation entry 8673 in the three-prime certificates modulo 29. -/
noncomputable def o29x8673 : Panels.Entry := ⟨((175,398,-14),(350,-161,-202),(-190,70,-385)),3,6,11⟩
/-- Rotation entry 8674 in the three-prime certificates modulo 29. -/
noncomputable def o29x8674 : Panels.Entry := ⟨((-145,406,-58),(-410,-142,31),(10,65,430)),3,6,12⟩
/-- Rotation entry 8675 in the three-prime certificates modulo 29. -/
noncomputable def o29x8675 : Panels.Entry :=
  ⟨((95,334,-262),(-290,-145,-290),(-310,238,191)),3,6,16⟩
/-- Rotation entry 8676 in the three-prime certificates modulo 29. -/
noncomputable def o29x8676 : Panels.Entry := ⟨((95,46,422),(410,-122,-79),(110,415,-70)),3,6,25⟩
/-- Rotation entry 8677 in the three-prime certificates modulo 29. -/
noncomputable def o29x8677 : Panels.Entry := ⟨((261,240,252),(348,-180,-189),(0,315,-300)),0,3,30⟩
/-- Rotation entry 8678 in the three-prime certificates modulo 29. -/
noncomputable def o29x8678 : Panels.Entry :=
  ⟨((143,326,-250),(-26,-257,-350),(-410,130,-65)),1,4,14⟩
/-- Rotation entry 8679 in the three-prime certificates modulo 29. -/
noncomputable def o29x8679 : Panels.Entry := ⟨((175,250,310),(362,-241,-10),(166,262,-305)),1,4,19⟩
/-- Rotation entry 8680 in the three-prime certificates modulo 29. -/
noncomputable def o29x8680 : Panels.Entry := ⟨((305,290,-110),(-194,58,-385),(-242,319,170)),2,1,2⟩
/-- Rotation entry 8681 in the three-prime certificates modulo 29. -/
noncomputable def o29x8681 : Panels.Entry := ⟨((143,326,250),(410,-130,-65),(-26,-257,350)),2,4,13⟩
/-- Rotation entry 8682 in the three-prime certificates modulo 29. -/
noncomputable def o29x8682 : Panels.Entry := ⟨((145,406,-58),(410,-145,10),(-10,-58,-431)),2,6,3⟩
/-- Rotation entry 8683 in the three-prime certificates modulo 29. -/
noncomputable def o29x8683 : Panels.Entry := ⟨((-143,374,-170),(-170,110,385),(374,193,110)),3,4,25⟩
/-- Rotation entry 8684 in the three-prime certificates modulo 29. -/
noncomputable def o29x8684 : Panels.Entry :=
  ⟨((65,350,-250),(350,-190,-175),(-250,-175,-310)),1,0,12⟩
/-- Rotation entry 8685 in the three-prime certificates modulo 29. -/
noncomputable def o29x8685 : Panels.Entry := ⟨((-385,170,-110),(-194,-242,305),(58,319,290)),2,1,8⟩
/-- Rotation entry 8686 in the three-prime certificates modulo 29. -/
noncomputable def o29x8686 : Panels.Entry := ⟨((65,410,130),(250,-143,326),(350,26,-257)),2,5,25⟩
/-- Rotation entry 8687 in the three-prime certificates modulo 29. -/
noncomputable def o29x8687 : Panels.Entry := ⟨((95,-110,410),(422,70,-79),(-46,415,122)),3,2,5⟩
/-- Rotation entry 8688 in the three-prime certificates modulo 29. -/
noncomputable def o29x8688 : Panels.Entry := ⟨((-385,-58,194),(170,-319,242),(110,290,305)),1,6,2⟩
/-- Rotation entry 8689 in the three-prime certificates modulo 29. -/
noncomputable def o29x8689 : Panels.Entry := ⟨((-175,-166,362),(310,-305,10),(250,262,241)),1,5,11⟩
/-- Rotation entry 8690 in the three-prime certificates modulo 29. -/
noncomputable def o29x8690 : Panels.Entry :=
  ⟨((-145,290,290),(-10,305,-310),(-410,-110,-95)),1,0,25⟩
/-- Rotation entry 8691 in the three-prime certificates modulo 29. -/
noncomputable def o29x8691 : Panels.Entry := ⟨((-415,-10,130),(70,-383,194),(110,206,367)),2,6,10⟩
/-- Rotation entry 8692 in the three-prime certificates modulo 29. -/
noncomputable def o29x8692 : Panels.Entry := ⟨((95,410,110),(418,-110,49),(74,95,-418)),1,2,8⟩
/-- Rotation entry 8693 in the three-prime certificates modulo 29. -/
noncomputable def o29x8693 : Panels.Entry := ⟨((95,290,-310),(158,-319,-250),(-394,-58,-175)),1,4,2⟩
/-- Rotation entry 8694 in the three-prime certificates modulo 29. -/
noncomputable def o29x8694 : Panels.Entry := ⟨((-305,310,-10),(-298,-289,130),(86,98,415)),2,1,19⟩
/-- Rotation entry 8695 in the three-prime certificates modulo 29. -/
noncomputable def o29x8695 : Panels.Entry := ⟨((-367,110,-206),(-194,70,383),(130,415,-10)),2,2,13⟩
/-- Rotation entry 8696 in the three-prime certificates modulo 29. -/
noncomputable def o29x8696 : Panels.Entry := ⟨((-31,410,142),(430,10,65),(58,145,-406)),2,2,27⟩
/-- Rotation entry 8697 in the three-prime certificates modulo 29. -/
noncomputable def o29x8697 : Panels.Entry :=
  ⟨((-385,110,-170),(-170,-374,143),(-110,193,374)),2,5,6⟩
/-- Rotation entry 8698 in the three-prime certificates modulo 29. -/
noncomputable def o29x8698 : Panels.Entry :=
  ⟨((65,338,-266),(410,-130,-65),(-130,-241,-338)),2,5,13⟩
/-- Rotation entry 8699 in the three-prime certificates modulo 29. -/
noncomputable def o29x8699 : Panels.Entry := ⟨((-95,394,158),(290,-58,319),(310,175,-250)),2,6,23⟩
/-- Rotation entry 8700 in the three-prime certificates modulo 29. -/
noncomputable def o29x8700 : Panels.Entry :=
  ⟨((193,374,110),(374,-143,-170),(-110,170,-385)),4,1,18⟩
/-- Rotation entry 8701 in the three-prime certificates modulo 29. -/
noncomputable def o29x8701 : Panels.Entry :=
  ⟨((-191,290,-262),(238,-145,-334),(-310,-290,-95)),4,3,2⟩
/-- Rotation entry 8702 in the three-prime certificates modulo 29. -/
noncomputable def o29x8702 : Panels.Entry := ⟨((-95,410,110),(74,-95,418),(418,110,-49)),4,3,9⟩
/-- Rotation entry 8703 in the three-prime certificates modulo 29. -/
noncomputable def o29x8703 : Panels.Entry := ⟨((65,130,-410),(-338,-241,-130),(-266,338,65)),4,4,21⟩
/-- Rotation entry 8704 in the three-prime certificates modulo 29. -/
noncomputable def o29x8704 : Panels.Entry :=
  ⟨((-175,350,-190),(-98,-239,-350),(386,98,-175)),1,1,27⟩
/-- Rotation entry 8705 in the three-prime certificates modulo 29. -/
noncomputable def o29x8705 : Panels.Entry := ⟨((-95,-74,-418),(-410,-95,110),(-110,418,-49)),2,6,21⟩
/-- Rotation entry 8706 in the three-prime certificates modulo 29. -/
noncomputable def o29x8706 : Panels.Entry :=
  ⟨((-385,202,14),(-190,-350,-175),(-70,-161,398)),3,6,13⟩
/-- Rotation entry 8707 in the three-prime certificates modulo 29. -/
noncomputable def o29x8707 : Panels.Entry := ⟨((-95,-46,-422),(410,-122,-79),(110,415,-70)),3,6,25⟩
/-- Rotation entry 8708 in the three-prime certificates modulo 29. -/
noncomputable def o29x8708 : Panels.Entry := ⟨((-319,58,-290),(-250,175,310),(158,394,-95)),4,1,5⟩
/-- Rotation entry 8709 in the three-prime certificates modulo 29. -/
noncomputable def o29x8709 : Panels.Entry := ⟨((-175,190,-350),(-386,-175,98),(-98,350,239)),4,3,25⟩
/-- Rotation entry 8710 in the three-prime certificates modulo 29. -/
noncomputable def o29x8710 : Panels.Entry := ⟨((145,290,290),(290,-290,145),(290,145,-290)),4,0,0⟩
/-- Rotation entry 8711 in the three-prime certificates modulo 29. -/
noncomputable def o29x8711 : Panels.Entry := ⟨((415,70,-110),(122,-79,410),(-46,422,95)),1,1,13⟩
/-- Rotation entry 8712 in the three-prime certificates modulo 29. -/
noncomputable def o29x8712 : Panels.Entry :=
  ⟨((241,250,-262),(362,-175,166),(-10,-310,-305)),2,2,21⟩
/-- Rotation entry 8713 in the three-prime certificates modulo 29. -/
noncomputable def o29x8713 : Panels.Entry := ⟨((305,310,-10),(110,-95,410),(290,-290,-145)),3,0,14⟩
/-- Rotation entry 8714 in the three-prime certificates modulo 29. -/
noncomputable def o29x8714 : Panels.Entry := ⟨((257,130,-326),(26,-410,-143),(-350,65,-250)),4,3,14⟩
/-- Rotation entry 8715 in the three-prime certificates modulo 29. -/
noncomputable def o29x8715 : Panels.Entry := ⟨((145,10,-410),(58,-431,10),(-406,-58,-145)),1,1,30⟩
/-- Rotation entry 8716 in the three-prime certificates modulo 29. -/
noncomputable def o29x8716 : Panels.Entry := ⟨((-415,-70,-110),(46,-422,95),(122,-79,-410)),2,1,14⟩
/-- Rotation entry 8717 in the three-prime certificates modulo 29. -/
noncomputable def o29x8717 : Panels.Entry := ⟨((65,430,10),(-406,58,145),(142,-31,410)),4,4,16⟩
/-- Rotation entry 8718 in the three-prime certificates modulo 29. -/
noncomputable def o29x8718 : Panels.Entry := ⟨((-289,98,310),(-298,86,-305),(130,415,-10)),2,1,13⟩
/-- Rotation entry 8719 in the three-prime certificates modulo 29. -/
noncomputable def o29x8719 : Panels.Entry := ⟨((-435,0,0),(0,-432,51),(0,51,432)),0,6,30⟩
/-- Rotation entry 8720 in the three-prime certificates modulo 29. -/
noncomputable def o29x8720 : Panels.Entry :=
  ⟨((-367,206,110),(-130,-10,-415),(-194,-383,70)),1,4,17⟩
/-- Rotation entry 8721 in the three-prime certificates modulo 29. -/
noncomputable def o29x8721 : Panels.Entry := ⟨((145,290,-290),(410,-95,110),(10,-310,-305)),3,0,28⟩
/-- Rotation entry 8722 in the three-prime certificates modulo 29. -/
noncomputable def o29x8722 : Panels.Entry := ⟨((239,98,-350),(-98,-386,-175),(-350,175,-190)),2,4,9⟩
/-- Rotation entry 8723 in the three-prime certificates modulo 29. -/
noncomputable def o29x8723 : Panels.Entry := ⟨((145,-58,-406),(10,-430,65),(-410,-31,-142)),4,6,8⟩
/-- Rotation entry 8724 in the three-prime certificates modulo 29. -/
noncomputable def o29x8724 : Panels.Entry := ⟨((387,180,84),(-180,240,315),(-84,315,-288)),0,3,19⟩
/-- Rotation entry 8725 in the three-prime certificates modulo 29. -/
noncomputable def o29x8725 : Panels.Entry :=
  ⟨((-175,350,-190),(14,-202,-385),(-398,-161,70)),1,4,27⟩
/-- Rotation entry 8726 in the three-prime certificates modulo 29. -/
noncomputable def o29x8726 : Panels.Entry := ⟨((145,290,290),(334,95,-262),(-238,310,-191)),4,3,24⟩
/-- Rotation entry 8727 in the three-prime certificates modulo 29. -/
noncomputable def o29x8727 : Panels.Entry := ⟨((367,130,-194),(-110,415,70),(-206,10,-383)),1,2,23⟩
/-- Rotation entry 8728 in the three-prime certificates modulo 29. -/
noncomputable def o29x8728 : Panels.Entry := ⟨((-367,194,130),(206,383,10),(-110,70,-415)),2,1,22⟩
/-- Rotation entry 8729 in the three-prime certificates modulo 29. -/
noncomputable def o29x8729 : Panels.Entry := ⟨((385,190,-70),(190,-287,266),(70,-266,-337)),2,6,22⟩
/-- Rotation entry 8730 in the three-prime certificates modulo 29. -/
noncomputable def o29x8730 : Panels.Entry := ⟨((165,72,-396),(360,165,180),(180,-396,3)),0,6,11⟩
/-- Rotation entry 8731 in the three-prime certificates modulo 29. -/
noncomputable def o29x8731 : Panels.Entry :=
  ⟨((-305,-254,-178),(-290,145,290),(-110,322,-271)),2,6,7⟩
/-- Rotation entry 8732 in the three-prime certificates modulo 29. -/
noncomputable def o29x8732 : Panels.Entry := ⟨((-415,70,-110),(46,422,95),(122,79,-410)),4,4,20⟩
/-- Rotation entry 8733 in the three-prime certificates modulo 29. -/
noncomputable def o29x8733 : Panels.Entry := ⟨((305,10,-310),(262,-241,250),(166,362,175)),3,4,16⟩
/-- Rotation entry 8734 in the three-prime certificates modulo 29. -/
noncomputable def o29x8734 : Panels.Entry :=
  ⟨((-367,194,-130),(110,-70,-415),(-206,-383,10)),1,1,21⟩
/-- Rotation entry 8735 in the three-prime certificates modulo 29. -/
noncomputable def o29x8735 : Panels.Entry := ⟨((-65,410,130),(-338,-130,241),(266,-65,338)),3,2,24⟩
/-- Rotation entry 8736 in the three-prime certificates modulo 29. -/
noncomputable def o29x8736 : Panels.Entry := ⟨((-385,-110,170),(194,-305,242),(58,290,319)),3,2,11⟩
/-- Rotation entry 8737 in the three-prime certificates modulo 29. -/
noncomputable def o29x8737 : Panels.Entry := ⟨((257,326,130),(-26,-143,410),(-350,250,65)),2,1,15⟩
/-- Rotation entry 8738 in the three-prime certificates modulo 29. -/
noncomputable def o29x8738 : Panels.Entry :=
  ⟨((-381,180,108),(-180,-165,-360),(-108,-360,219)),0,3,25⟩
/-- Rotation entry 8739 in the three-prime certificates modulo 29. -/
noncomputable def o29x8739 : Panels.Entry := ⟨((-45,24,432),(360,243,24),(-240,360,-45)),0,5,25⟩
/-- Rotation entry 8740 in the three-prime certificates modulo 29. -/
noncomputable def o29x8740 : Panels.Entry :=
  ⟨((193,374,-110),(-374,143,-170),(-110,170,385)),3,1,17⟩
/-- Rotation entry 8741 in the three-prime certificates modulo 29. -/
noncomputable def o29x8741 : Panels.Entry :=
  ⟨((-415,70,110),(-130,-194,-367),(-10,-383,206)),3,5,19⟩
/-- Rotation entry 8742 in the three-prime certificates modulo 29. -/
noncomputable def o29x8742 : Panels.Entry := ⟨((-319,-58,290),(242,194,305),(-170,385,-110)),1,4,21⟩
/-- Rotation entry 8743 in the three-prime certificates modulo 29. -/
noncomputable def o29x8743 : Panels.Entry := ⟨((-47,430,-46),(350,65,250),(254,-10,-353)),2,2,20⟩
/-- Rotation entry 8744 in the three-prime certificates modulo 29. -/
noncomputable def o29x8744 : Panels.Entry := ⟨((-175,98,-386),(-350,-239,98),(-190,350,175)),2,5,20⟩
/-- Rotation entry 8745 in the three-prime certificates modulo 29. -/
noncomputable def o29x8745 : Panels.Entry := ⟨((65,266,-338),(-410,-65,-130),(-130,338,241)),2,6,18⟩
/-- Rotation entry 8746 in the three-prime certificates modulo 29. -/
noncomputable def o29x8746 : Panels.Entry := ⟨((-45,-24,432),(240,360,45),(-360,243,-24)),0,6,23⟩
/-- Rotation entry 8747 in the three-prime certificates modulo 29. -/
noncomputable def o29x8747 : Panels.Entry := ⟨((175,190,350),(-14,385,-202),(-398,70,161)),2,2,23⟩
/-- Rotation entry 8748 in the three-prime certificates modulo 29. -/
noncomputable def o29x8748 : Panels.Entry :=
  ⟨((-271,-322,110),(290,-145,290),(-178,254,305)),1,4,18⟩
/-- Rotation entry 8749 in the three-prime certificates modulo 29. -/
noncomputable def o29x8749 : Panels.Entry := ⟨((-65,-430,-10),(-410,65,-130),(130,-10,-415)),4,0,16⟩
/-- Rotation entry 8750 in the three-prime certificates modulo 29. -/
noncomputable def o29x8750 : Panels.Entry := ⟨((-175,-350,190),(-310,250,175),(250,65,350)),4,0,22⟩
/-- Rotation entry 8751 in the three-prime certificates modulo 29. -/
noncomputable def o29x8751 : Panels.Entry :=
  ⟨((-95,-290,310),(-262,290,191),(-334,-145,-238)),1,3,2⟩
/-- Rotation entry 8752 in the three-prime certificates modulo 29. -/
noncomputable def o29x8752 : Panels.Entry :=
  ⟨((-95,-158,394),(-310,-250,-175),(290,-319,-58)),1,6,27⟩
/-- Rotation entry 8753 in the three-prime certificates modulo 29. -/
noncomputable def o29x8753 : Panels.Entry :=
  ⟨((-191,-238,310),(-290,-145,-290),(262,-334,-95)),3,1,10⟩
/-- Rotation entry 8754 in the three-prime certificates modulo 29. -/
noncomputable def o29x8754 : Panels.Entry := ⟨((289,-130,298),(98,415,86),(-310,10,305)),3,3,10⟩
/-- Rotation entry 8755 in the three-prime certificates modulo 29. -/
noncomputable def o29x8755 : Panels.Entry := ⟨((415,-10,-130),(98,310,289),(86,-305,298)),4,2,8⟩
/-- Rotation entry 8756 in the three-prime certificates modulo 29. -/
noncomputable def o29x8756 : Panels.Entry := ⟨((95,-410,-110),(46,122,-415),(422,79,70)),4,4,9⟩
/-- Rotation entry 8757 in the three-prime certificates modulo 29. -/
noncomputable def o29x8757 : Panels.Entry := ⟨((-161,-202,350),(-70,385,190),(398,-14,175)),4,4,18⟩
/-- Rotation entry 8758 in the three-prime certificates modulo 29. -/
noncomputable def o29x8758 : Panels.Entry :=
  ⟨((143,-374,-170),(-170,110,-385),(-374,-193,110)),4,4,26⟩
/-- Rotation entry 8759 in the three-prime certificates modulo 29. -/
noncomputable def o29x8759 : Panels.Entry := ⟨((175,-394,-58),(-310,-95,-290),(250,158,-319)),4,6,1⟩
/-- Rotation entry 8760 in the three-prime certificates modulo 29. -/
noncomputable def o29x8760 : Panels.Entry := ⟨((219,-360,108),(360,165,-180),(108,180,381)),0,3,12⟩
/-- Rotation entry 8761 in the three-prime certificates modulo 29. -/
noncomputable def o29x8761 : Panels.Entry := ⟨((189,-252,300),(348,261,0),(-180,240,315)),0,4,19⟩
/-- Rotation entry 8762 in the three-prime certificates modulo 29. -/
noncomputable def o29x8762 : Panels.Entry :=
  ⟨((-165,-360,-180),(-360,219,-108),(180,108,-381)),0,5,20⟩
/-- Rotation entry 8763 in the three-prime certificates modulo 29. -/
noncomputable def o29x8763 : Panels.Entry := ⟨((-315,-240,180),(0,-261,-348),(300,-252,189)),0,5,27⟩
/-- Rotation entry 8764 in the three-prime certificates modulo 29. -/
noncomputable def o29x8764 : Panels.Entry := ⟨((65,-406,-142),(-430,-58,-31),(10,145,-410)),1,6,3⟩
/-- Rotation entry 8765 in the three-prime certificates modulo 29. -/
noncomputable def o29x8765 : Panels.Entry :=
  ⟨((65,-250,350),(-410,-143,-26),(130,-326,-257)),1,6,10⟩
/-- Rotation entry 8766 in the three-prime certificates modulo 29. -/
noncomputable def o29x8766 : Panels.Entry := ⟨((175,-166,-362),(310,305,10),(250,-262,241)),3,6,5⟩
/-- Rotation entry 8767 in the three-prime certificates modulo 29. -/
noncomputable def o29x8767 : Panels.Entry := ⟨((143,-326,250),(410,130,-65),(-26,257,350)),4,1,19⟩
/-- Rotation entry 8768 in the three-prime certificates modulo 29. -/
noncomputable def o29x8768 : Panels.Entry := ⟨((305,-290,-110),(254,145,322),(-178,-290,271)),4,2,2⟩
/-- Rotation entry 8769 in the three-prime certificates modulo 29. -/
noncomputable def o29x8769 : Panels.Entry :=
  ⟨((367,-130,194),(-206,-10,383),(-110,-415,-70)),4,3,26⟩
/-- Rotation entry 8770 in the three-prime certificates modulo 29. -/
noncomputable def o29x8770 : Panels.Entry := ⟨((145,-406,-58),(410,145,10),(-10,58,-431)),4,5,3⟩
/-- Rotation entry 8771 in the three-prime certificates modulo 29. -/
noncomputable def o29x8771 : Panels.Entry :=
  ⟨((-305,-178,254),(-110,-271,-322),(290,-290,145)),4,6,6⟩
/-- Rotation entry 8772 in the three-prime certificates modulo 29. -/
noncomputable def o29x8772 : Panels.Entry := ⟨((-243,-24,360),(-360,45,-240),(-24,-432,-45)),0,1,19⟩
/-- Rotation entry 8773 in the three-prime certificates modulo 29. -/
noncomputable def o29x8773 : Panels.Entry := ⟨((45,-360,240),(432,24,-45),(24,243,360)),0,4,11⟩
/-- Rotation entry 8774 in the three-prime certificates modulo 29. -/
noncomputable def o29x8774 : Panels.Entry := ⟨((-65,-350,250),(430,-47,46),(-10,254,353)),1,6,12⟩
/-- Rotation entry 8775 in the three-prime certificates modulo 29. -/
noncomputable def o29x8775 : Panels.Entry := ⟨((305,166,262),(-310,175,250),(-10,-362,241)),4,6,25⟩
/-- Rotation entry 8776 in the three-prime certificates modulo 29. -/
noncomputable def o29x8776 : Panels.Entry := ⟨((145,-410,10),(406,142,-65),(58,31,430)),1,4,29⟩
/-- Rotation entry 8777 in the three-prime certificates modulo 29. -/
noncomputable def o29x8777 : Panels.Entry := ⟨((385,-58,194),(170,319,-242),(-110,290,305)),4,6,3⟩
/-- Rotation entry 8778 in the three-prime certificates modulo 29. -/
noncomputable def o29x8778 : Panels.Entry := ⟨((-95,158,394),(-290,-319,58),(310,-250,175)),3,5,21⟩
/-- Rotation entry 8779 in the three-prime certificates modulo 29. -/
noncomputable def o29x8779 : Panels.Entry := ⟨((-45,-432,-24),(-360,24,243),(-240,45,-360)),0,6,27⟩
/-- Rotation entry 8780 in the three-prime certificates modulo 29. -/
noncomputable def o29x8780 : Panels.Entry := ⟨((65,-130,410),(338,-241,-130),(266,338,65)),1,1,28⟩
/-- Rotation entry 8781 in the three-prime certificates modulo 29. -/
noncomputable def o29x8781 : Panels.Entry :=
  ⟨((-261,-252,240),(-348,189,-180),(0,-300,-315)),0,4,30⟩
/-- Rotation entry 8782 in the three-prime certificates modulo 29. -/
noncomputable def o29x8782 : Panels.Entry :=
  ⟨((-165,-180,-360),(-180,381,-108),(360,108,-219)),0,6,18⟩
/-- Rotation entry 8783 in the three-prime certificates modulo 29. -/
noncomputable def o29x8783 : Panels.Entry :=
  ⟨((95,-262,-334),(310,-191,238),(-290,-290,145)),1,6,20⟩
/-- Rotation entry 8784 in the three-prime certificates modulo 29. -/
noncomputable def o29x8784 : Panels.Entry := ⟨((-383,-194,-70),(-206,367,110),(10,130,-415)),2,1,25⟩
/-- Rotation entry 8785 in the three-prime certificates modulo 29. -/
noncomputable def o29x8785 : Panels.Entry :=
  ⟨((-191,-290,-262),(238,145,-334),(-310,290,-95)),2,3,2⟩
/-- Rotation entry 8786 in the three-prime certificates modulo 29. -/
noncomputable def o29x8786 : Panels.Entry := ⟨((-31,-142,-410),(430,-65,-10),(-58,-406,145)),2,4,25⟩
/-- Rotation entry 8787 in the three-prime certificates modulo 29. -/
noncomputable def o29x8787 : Panels.Entry := ⟨((287,-266,-190),(190,-70,385),(-266,-337,70)),3,4,11⟩
/-- Rotation entry 8788 in the three-prime certificates modulo 29. -/
noncomputable def o29x8788 : Panels.Entry := ⟨((145,-406,-58),(-10,-65,430),(-410,-142,-31)),4,5,11⟩
/-- Rotation entry 8789 in the three-prime certificates modulo 29. -/
noncomputable def o29x8789 : Panels.Entry :=
  ⟨((-385,-110,-170),(-170,374,143),(-110,-193,374)),4,6,12⟩
/-- Rotation entry 8790 in the three-prime certificates modulo 29. -/
noncomputable def o29x8790 : Panels.Entry := ⟨((315,-288,84),(-180,-84,387),(-240,-315,-180)),0,6,9⟩
/-- Rotation entry 8791 in the three-prime certificates modulo 29. -/
noncomputable def o29x8791 : Panels.Entry := ⟨((-95,46,-422),(410,122,-79),(110,-415,-70)),1,5,23⟩
/-- Rotation entry 8792 in the three-prime certificates modulo 29. -/
noncomputable def o29x8792 : Panels.Entry := ⟨((-415,-70,-110),(122,-79,-410),(46,-422,95)),2,1,14⟩
/-- Rotation entry 8793 in the three-prime certificates modulo 29. -/
noncomputable def o29x8793 : Panels.Entry := ⟨((65,-406,142),(430,58,-31),(10,145,410)),2,5,2⟩
/-- Rotation entry 8794 in the three-prime certificates modulo 29. -/
noncomputable def o29x8794 : Panels.Entry :=
  ⟨((-175,-350,-190),(-98,239,-350),(386,-98,-175)),3,4,21⟩
/-- Rotation entry 8795 in the three-prime certificates modulo 29. -/
noncomputable def o29x8795 : Panels.Entry := ⟨((49,-418,110),(418,74,95),(-110,95,410)),4,1,13⟩
/-- Rotation entry 8796 in the three-prime certificates modulo 29. -/
noncomputable def o29x8796 : Panels.Entry :=
  ⟨((-161,-202,350),(-398,14,-175),(70,-385,-190)),4,4,18⟩
/-- Rotation entry 8797 in the three-prime certificates modulo 29. -/
noncomputable def o29x8797 : Panels.Entry := ⟨((-145,-290,290),(322,110,271),(-254,305,178)),3,2,28⟩
/-- Rotation entry 8798 in the three-prime certificates modulo 29. -/
noncomputable def o29x8798 : Panels.Entry := ⟨((415,-70,-110),(122,79,410),(-46,-422,95)),3,4,19⟩
/-- Rotation entry 8799 in the three-prime certificates modulo 29. -/
noncomputable def o29x8799 : Panels.Entry := ⟨((241,-250,-262),(362,175,166),(-10,310,-305)),4,2,27⟩
/-- Rotation entry 8800 in the three-prime certificates modulo 29. -/
noncomputable def o29x8800 : Panels.Entry := ⟨((-305,86,-298),(310,98,-289),(10,-415,-130)),4,6,21⟩
/-- Rotation entry 8801 in the three-prime certificates modulo 29. -/
noncomputable def o29x8801 : Panels.Entry :=
  ⟨((261,-240,-252),(0,-315,300),(-348,-180,-189)),0,2,30⟩
/-- Rotation entry 8802 in the three-prime certificates modulo 29. -/
noncomputable def o29x8802 : Panels.Entry := ⟨((65,-430,10),(-350,-47,254),(-250,-46,-353)),2,5,18⟩
/-- Rotation entry 8803 in the three-prime certificates modulo 29. -/
noncomputable def o29x8803 : Panels.Entry :=
  ⟨((-289,-98,310),(-298,-86,-305),(130,-415,-10)),4,4,19⟩
/-- Rotation entry 8804 in the three-prime certificates modulo 29. -/
noncomputable def o29x8804 : Panels.Entry := ⟨((-145,-290,290),(410,-110,95),(10,305,310)),3,0,23⟩
/-- Rotation entry 8805 in the three-prime certificates modulo 29. -/
noncomputable def o29x8805 : Panels.Entry := ⟨((-65,-130,-410),(-10,415,-130),(430,-10,-65)),3,0,22⟩
/-- Rotation entry 8806 in the three-prime certificates modulo 29. -/
noncomputable def o29x8806 : Panels.Entry :=
  ⟨((385,-170,-110),(-58,-319,290),(-194,-242,-305)),1,1,7⟩
/-- Rotation entry 8807 in the three-prime certificates modulo 29. -/
noncomputable def o29x8807 : Panels.Entry :=
  ⟨((305,10,-310),(262,-241,250),(-166,-362,-175)),3,4,16⟩
/-- Rotation entry 8808 in the three-prime certificates modulo 29. -/
noncomputable def o29x8808 : Panels.Entry := ⟨((95,-110,-410),(-46,415,-122),(422,70,79)),4,3,6⟩
/-- Rotation entry 8809 in the three-prime certificates modulo 29. -/
noncomputable def o29x8809 : Panels.Entry := ⟨((305,-194,-242),(290,58,319),(-110,-385,170)),4,5,20⟩
/-- Rotation entry 8810 in the three-prime certificates modulo 29. -/
noncomputable def o29x8810 : Panels.Entry := ⟨((65,10,-430),(-130,415,-10),(410,130,65)),3,0,20⟩
/-- Rotation entry 8811 in the three-prime certificates modulo 29. -/
noncomputable def o29x8811 : Panels.Entry :=
  ⟨((387,-180,84),(-180,-240,315),(-84,-315,-288)),0,3,13⟩
/-- Rotation entry 8812 in the three-prime certificates modulo 29. -/
noncomputable def o29x8812 : Panels.Entry :=
  ⟨((145,-290,290),(-238,191,310),(-334,-262,-95)),2,1,21⟩
/-- Rotation entry 8813 in the three-prime certificates modulo 29. -/
noncomputable def o29x8813 : Panels.Entry :=
  ⟨((145,-290,290),(334,-95,-262),(-238,-310,-191)),2,3,26⟩
/-- Rotation entry 8814 in the three-prime certificates modulo 29. -/
noncomputable def o29x8814 : Panels.Entry := ⟨((271,-322,-110),(178,254,-305),(290,145,290)),3,1,16⟩
/-- Rotation entry 8815 in the three-prime certificates modulo 29. -/
noncomputable def o29x8815 : Panels.Entry :=
  ⟨((367,-130,-194),(-110,-415,70),(-206,-10,-383)),3,2,25⟩
/-- Rotation entry 8816 in the three-prime certificates modulo 29. -/
noncomputable def o29x8816 : Panels.Entry :=
  ⟨((-367,-194,130),(206,-383,10),(-110,-70,-415)),4,4,28⟩
/-- Rotation entry 8817 in the three-prime certificates modulo 29. -/
noncomputable def o29x8817 : Panels.Entry := ⟨((319,-290,58),(-290,-290,145),(-58,-145,-406)),1,3,0⟩
/-- Rotation entry 8818 in the three-prime certificates modulo 29. -/
noncomputable def o29x8818 : Panels.Entry := ⟨((305,-10,-310),(262,241,250),(166,-362,175)),1,1,18⟩
/-- Rotation entry 8819 in the three-prime certificates modulo 29. -/
noncomputable def o29x8819 : Panels.Entry := ⟨((-305,10,-310),(-290,145,290),(110,410,-95)),2,0,17⟩
/-- Rotation entry 8820 in the three-prime certificates modulo 29. -/
noncomputable def o29x8820 : Panels.Entry := ⟨((-385,110,170),(194,305,242),(58,-290,319)),1,2,5⟩
/-- Rotation entry 8821 in the three-prime certificates modulo 29. -/
noncomputable def o29x8821 : Panels.Entry := ⟨((-319,-290,58),(-158,95,-394),(250,-310,-175)),4,2,7⟩
/-- Rotation entry 8822 in the three-prime certificates modulo 29. -/
noncomputable def o29x8822 : Panels.Entry := ⟨((257,-326,130),(-26,143,410),(-350,-250,65)),4,4,17⟩
/-- Rotation entry 8823 in the three-prime certificates modulo 29. -/
noncomputable def o29x8823 : Panels.Entry :=
  ⟨((193,-374,-110),(-374,-143,-170),(-110,-170,385)),1,4,15⟩
/-- Rotation entry 8824 in the three-prime certificates modulo 29. -/
noncomputable def o29x8824 : Panels.Entry := ⟨((-47,-254,-350),(430,10,-65),(46,-353,250)),1,4,28⟩
/-- Rotation entry 8825 in the three-prime certificates modulo 29. -/
noncomputable def o29x8825 : Panels.Entry := ⟨((-65,-250,-350),(10,353,-254),(430,-46,-47)),3,6,8⟩
/-- Rotation entry 8826 in the three-prime certificates modulo 29. -/
noncomputable def o29x8826 : Panels.Entry :=
  ⟨((65,-266,-338),(-410,65,-130),(-130,-338,241)),4,5,16⟩
/-- Rotation entry 8827 in the three-prime certificates modulo 29. -/
noncomputable def o29x8827 : Panels.Entry := ⟨((-415,-122,46),(-110,410,95),(-70,79,-422)),4,6,15⟩
/-- Rotation entry 8828 in the three-prime certificates modulo 29. -/
noncomputable def o29x8828 : Panels.Entry :=
  ⟨((-65,-266,-338),(130,-338,241),(-410,-65,130)),1,5,17⟩
/-- Rotation entry 8829 in the three-prime certificates modulo 29. -/
noncomputable def o29x8829 : Panels.Entry := ⟨((45,-240,360),(144,-333,-240),(408,144,45)),0,1,9⟩
/-- Rotation entry 8830 in the three-prime certificates modulo 29. -/
noncomputable def o29x8830 : Panels.Entry := ⟨((415,-10,130),(130,65,-410),(-10,430,65)),3,0,7⟩
/-- Rotation entry 8831 in the three-prime certificates modulo 29. -/
noncomputable def o29x8831 : Panels.Entry := ⟨((219,-108,360),(108,-381,-180),(360,180,-165)),0,1,7⟩
/-- Rotation entry 8832 in the three-prime certificates modulo 29. -/
noncomputable def o29x8832 : Panels.Entry := ⟨((387,-84,180),(180,315,-240),(-84,288,315)),0,1,18⟩
/-- Rotation entry 8833 in the three-prime certificates modulo 29. -/
noncomputable def o29x8833 : Panels.Entry :=
  ⟨((-45,-144,408),(-240,-333,-144),(360,-240,-45)),0,5,18⟩
/-- Rotation entry 8834 in the three-prime certificates modulo 29. -/
noncomputable def o29x8834 : Panels.Entry := ⟨((271,178,290),(322,-254,-145),(110,305,-290)),2,1,1⟩
/-- Rotation entry 8835 in the three-prime certificates modulo 29. -/
noncomputable def o29x8835 : Panels.Entry := ⟨((145,410,10),(-406,142,65),(58,-31,430)),3,1,30⟩
/-- Rotation entry 8836 in the three-prime certificates modulo 29. -/
noncomputable def o29x8836 : Panels.Entry := ⟨((305,-110,290),(242,-170,-319),(194,385,-58)),3,2,1⟩
/-- Rotation entry 8837 in the three-prime certificates modulo 29. -/
noncomputable def o29x8837 : Panels.Entry := ⟨((-31,58,430),(-410,-145,-10),(142,-406,65)),4,4,3⟩
/-- Rotation entry 8838 in the three-prime certificates modulo 29. -/
noncomputable def o29x8838 : Panels.Entry := ⟨((239,350,-98),(-350,190,-175),(-98,175,386)),2,2,11⟩
/-- Rotation entry 8839 in the three-prime certificates modulo 29. -/
noncomputable def o29x8839 : Panels.Entry := ⟨((319,58,290),(158,-394,-95),(250,175,-310)),2,4,11⟩
/-- Rotation entry 8840 in the three-prime certificates modulo 29. -/
noncomputable def o29x8840 : Panels.Entry := ⟨((-65,-10,430),(-350,254,-47),(-250,-353,-46)),3,6,20⟩
/-- Rotation entry 8841 in the three-prime certificates modulo 29. -/
noncomputable def o29x8841 : Panels.Entry := ⟨((305,10,310),(166,362,-175),(-262,241,250)),4,4,15⟩
/-- Rotation entry 8842 in the three-prime certificates modulo 29. -/
noncomputable def o29x8842 : Panels.Entry := ⟨((-175,-250,310),(362,-241,10),(166,262,305)),2,4,20⟩
/-- Rotation entry 8843 in the three-prime certificates modulo 29. -/
noncomputable def o29x8843 : Panels.Entry := ⟨((257,326,130),(350,-250,-65),(26,143,-410)),2,1,15⟩
/-- Rotation entry 8844 in the three-prime certificates modulo 29. -/
noncomputable def o29x8844 : Panels.Entry :=
  ⟨((143,374,-170),(-170,-110,-385),(-374,193,110)),2,1,24⟩
/-- Rotation entry 8845 in the three-prime certificates modulo 29. -/
noncomputable def o29x8845 : Panels.Entry := ⟨((-51,432,0),(-432,-51,0),(0,0,435)),0,1,1⟩
/-- Rotation entry 8846 in the three-prime certificates modulo 29. -/
noncomputable def o29x8846 : Panels.Entry := ⟨((271,-110,322),(290,290,-145),(-178,305,254)),1,3,20⟩
/-- Rotation entry 8847 in the three-prime certificates modulo 29. -/
noncomputable def o29x8847 : Panels.Entry := ⟨((-175,250,310),(362,241,10),(166,-262,305)),4,1,14⟩
/-- Rotation entry 8848 in the three-prime certificates modulo 29. -/
noncomputable def o29x8848 : Panels.Entry := ⟨((95,410,-110),(-418,110,49),(74,95,418)),2,3,7⟩
/-- Rotation entry 8849 in the three-prime certificates modulo 29. -/
noncomputable def o29x8849 : Panels.Entry := ⟨((-143,410,26),(-326,-130,257),(250,65,350)),4,2,22⟩
/-- Rotation entry 8850 in the three-prime certificates modulo 29. -/
noncomputable def o29x8850 : Panels.Entry := ⟨((387,84,180),(180,-315,-240),(-84,-288,315)),0,4,16⟩
/-- Rotation entry 8851 in the three-prime certificates modulo 29. -/
noncomputable def o29x8851 : Panels.Entry := ⟨((191,238,310),(-262,334,-95),(-290,-145,290)),4,1,9⟩
/-- Rotation entry 8852 in the three-prime certificates modulo 29. -/
noncomputable def o29x8852 : Panels.Entry := ⟨((319,-250,158),(290,310,-95),(-58,175,394)),4,3,30⟩
/-- Rotation entry 8853 in the three-prime certificates modulo 29. -/
noncomputable def o29x8853 : Panels.Entry := ⟨((271,-178,290),(322,254,-145),(110,-305,-290)),4,4,4⟩
/-- Rotation entry 8854 in the three-prime certificates modulo 29. -/
noncomputable def o29x8854 : Panels.Entry :=
  ⟨((-145,-254,322),(-290,-178,-271),(290,-305,-110)),4,6,30⟩
/-- Rotation entry 8855 in the three-prime certificates modulo 29. -/
noncomputable def o29x8855 : Panels.Entry :=
  ⟨((239,-350,-98),(-350,-190,-175),(-98,-175,386)),4,2,5⟩
/-- Rotation entry 8856 in the three-prime certificates modulo 29. -/
noncomputable def o29x8856 : Panels.Entry := ⟨((353,46,250),(254,-47,-350),(-10,430,-65)),4,4,8⟩
/-- Rotation entry 8857 in the three-prime certificates modulo 29. -/
noncomputable def o29x8857 : Panels.Entry :=
  ⟨((193,-110,374),(110,-385,-170),(374,170,-143)),2,2,14⟩
/-- Rotation entry 8858 in the three-prime certificates modulo 29. -/
noncomputable def o29x8858 : Panels.Entry := ⟨((-143,-410,26),(-326,130,257),(250,-65,350)),2,2,28⟩
/-- Rotation entry 8859 in the three-prime certificates modulo 29. -/
noncomputable def o29x8859 : Panels.Entry := ⟨((241,10,362),(-262,305,166),(-250,-310,175)),2,3,9⟩
/-- Rotation entry 8860 in the three-prime certificates modulo 29. -/
noncomputable def o29x8860 : Panels.Entry := ⟨((95,-410,-110),(-418,-110,49),(74,-95,418)),4,3,9⟩
/-- Rotation entry 8861 in the three-prime certificates modulo 29. -/
noncomputable def o29x8861 : Panels.Entry := ⟨((431,10,58),(-58,145,406),(-10,-410,145)),4,2,1⟩
/-- Rotation entry 8862 in the three-prime certificates modulo 29. -/
noncomputable def o29x8862 : Panels.Entry := ⟨((241,338,130),(-338,266,-65),(-130,-65,410)),3,1,7⟩
/-- Rotation entry 8863 in the three-prime certificates modulo 29. -/
noncomputable def o29x8863 : Panels.Entry := ⟨((353,-10,254),(46,430,-47),(-250,65,350)),1,2,27⟩
/-- Rotation entry 8864 in the three-prime certificates modulo 29. -/
noncomputable def o29x8864 : Panels.Entry := ⟨((-95,-74,418),(-410,-95,-110),(110,-418,-49)),1,5,22⟩
/-- Rotation entry 8865 in the three-prime certificates modulo 29. -/
noncomputable def o29x8865 : Panels.Entry := ⟨((-305,86,298),(10,-415,130),(-310,-98,-289)),3,5,22⟩
/-- Rotation entry 8866 in the three-prime certificates modulo 29. -/
noncomputable def o29x8866 : Panels.Entry :=
  ⟨((-175,-350,190),(-14,-202,-385),(398,-161,70)),4,1,22⟩
/-- Rotation entry 8867 in the three-prime certificates modulo 29. -/
noncomputable def o29x8867 : Panels.Entry :=
  ⟨((-271,-110,322),(-290,290,-145),(-178,-305,-254)),4,2,13⟩
/-- Rotation entry 8868 in the three-prime certificates modulo 29. -/
noncomputable def o29x8868 : Panels.Entry := ⟨((241,-338,130),(-338,-266,-65),(-130,65,410)),1,4,9⟩
/-- Rotation entry 8869 in the three-prime certificates modulo 29. -/
noncomputable def o29x8869 : Panels.Entry := ⟨((193,110,374),(110,385,-170),(-374,170,143)),4,2,20⟩
/-- Rotation entry 8870 in the three-prime certificates modulo 29. -/
noncomputable def o29x8870 : Panels.Entry := ⟨((-305,-86,298),(10,415,130),(-310,98,-289)),1,6,28⟩
/-- Rotation entry 8871 in the three-prime certificates modulo 29. -/
noncomputable def o29x8871 : Panels.Entry := ⟨((145,-58,406),(10,-430,-65),(410,31,-142)),3,5,7⟩
/-- Rotation entry 8872 in the three-prime certificates modulo 29. -/
noncomputable def o29x8872 : Panels.Entry := ⟨((-145,290,-290),(10,310,305),(410,95,-110)),2,0,21⟩
/-- Rotation entry 8873 in the three-prime certificates modulo 29. -/
noncomputable def o29x8873 : Panels.Entry := ⟨((95,-290,-310),(-410,-145,10),(-110,290,-305)),3,0,2⟩
/-- Rotation entry 8874 in the three-prime certificates modulo 29. -/
noncomputable def o29x8874 : Panels.Entry :=
  ⟨((-45,-144,-408),(-240,-333,144),(-360,240,-45)),0,6,17⟩
/-- Rotation entry 8875 in the three-prime certificates modulo 29. -/
noncomputable def o29x8875 : Panels.Entry := ⟨((383,206,-10),(-194,367,130),(-70,110,-415)),1,4,7⟩
/-- Rotation entry 8876 in the three-prime certificates modulo 29. -/
noncomputable def o29x8876 : Panels.Entry := ⟨((319,58,-290),(170,-385,110),(242,194,305)),1,4,21⟩
/-- Rotation entry 8877 in the three-prime certificates modulo 29. -/
noncomputable def o29x8877 : Panels.Entry := ⟨((65,-142,-406),(10,-410,145),(-430,-31,-58)),1,5,4⟩
/-- Rotation entry 8878 in the three-prime certificates modulo 29. -/
noncomputable def o29x8878 : Panels.Entry :=
  ⟨((385,-110,-170),(-170,-374,-143),(-110,193,-374)),1,6,5⟩
/-- Rotation entry 8879 in the three-prime certificates modulo 29. -/
noncomputable def o29x8879 : Panels.Entry := ⟨((305,86,-298),(310,-98,289),(10,415,130)),1,6,28⟩
/-- Rotation entry 8880 in the three-prime certificates modulo 29. -/
noncomputable def o29x8880 : Panels.Entry := ⟨((289,298,-130),(98,86,415),(310,-305,-10)),2,4,12⟩
/-- Rotation entry 8881 in the three-prime certificates modulo 29. -/
noncomputable def o29x8881 : Panels.Entry := ⟨((385,70,-190),(190,-266,287),(-70,-337,-266)),2,5,24⟩
/-- Rotation entry 8882 in the three-prime certificates modulo 29. -/
noncomputable def o29x8882 : Panels.Entry := ⟨((-95,110,-410),(-418,49,110),(74,418,95)),3,4,5⟩
/-- Rotation entry 8883 in the three-prime certificates modulo 29. -/
noncomputable def o29x8883 : Panels.Entry := ⟨((95,262,-334),(-290,290,145),(310,191,238)),3,5,14⟩
/-- Rotation entry 8884 in the three-prime certificates modulo 29. -/
noncomputable def o29x8884 : Panels.Entry := ⟨((95,-74,-418),(-110,-418,49),(-410,95,-110)),3,6,28⟩
/-- Rotation entry 8885 in the three-prime certificates modulo 29. -/
noncomputable def o29x8885 : Panels.Entry := ⟨((289,-130,-298),(-98,-415,86),(-310,10,-305)),4,2,9⟩
/-- Rotation entry 8886 in the three-prime certificates modulo 29. -/
noncomputable def o29x8886 : Panels.Entry := ⟨((385,170,-110),(70,110,415),(190,-385,70)),3,0,9⟩
/-- Rotation entry 8887 in the three-prime certificates modulo 29. -/
noncomputable def o29x8887 : Panels.Entry := ⟨((-45,-24,-432),(-360,243,24),(240,360,-45)),0,5,24⟩
/-- Rotation entry 8888 in the three-prime certificates modulo 29. -/
noncomputable def o29x8888 : Panels.Entry := ⟨((-145,-58,-406),(10,-431,58),(-410,10,145)),1,6,1⟩
/-- Rotation entry 8889 in the three-prime certificates modulo 29. -/
noncomputable def o29x8889 : Panels.Entry := ⟨((305,262,166),(310,-250,-175),(-10,241,-362)),4,5,22⟩
/-- Rotation entry 8890 in the three-prime certificates modulo 29. -/
noncomputable def o29x8890 : Panels.Entry :=
  ⟨((95,-310,-290),(-334,-238,145),(-262,191,-290)),2,4,1⟩
/-- Rotation entry 8891 in the three-prime certificates modulo 29. -/
noncomputable def o29x8891 : Panels.Entry :=
  ⟨((175,-350,-190),(-398,-161,-70),(-14,202,-385)),2,4,28⟩
/-- Rotation entry 8892 in the three-prime certificates modulo 29. -/
noncomputable def o29x8892 : Panels.Entry := ⟨((145,238,-334),(-290,310,95),(290,191,262)),2,6,29⟩
/-- Rotation entry 8893 in the three-prime certificates modulo 29. -/
noncomputable def o29x8893 : Panels.Entry :=
  ⟨((-385,-110,-170),(-170,374,143),(110,193,-374)),4,6,12⟩
/-- Rotation entry 8894 in the three-prime certificates modulo 29. -/
noncomputable def o29x8894 : Panels.Entry := ⟨((65,-410,-130),(-430,-65,-10),(-10,130,-415)),3,0,24⟩
/-- Rotation entry 8895 in the three-prime certificates modulo 29. -/
noncomputable def o29x8895 : Panels.Entry := ⟨((45,-360,-240),(-408,45,-144),(144,240,-333)),0,2,12⟩
/-- Rotation entry 8896 in the three-prime certificates modulo 29. -/
noncomputable def o29x8896 : Panels.Entry := ⟨((415,46,-122),(-70,422,-79),(-110,-95,-410)),1,5,20⟩
/-- Rotation entry 8897 in the three-prime certificates modulo 29. -/
noncomputable def o29x8897 : Panels.Entry := ⟨((-65,130,-410),(-250,326,143),(350,257,26)),1,5,28⟩
/-- Rotation entry 8898 in the three-prime certificates modulo 29. -/
noncomputable def o29x8898 : Panels.Entry := ⟨((305,-86,-298),(310,98,289),(10,-415,130)),3,5,22⟩
/-- Rotation entry 8899 in the three-prime certificates modulo 29. -/
noncomputable def o29x8899 : Panels.Entry := ⟨((65,250,-350),(10,353,254),(430,-46,47)),4,5,7⟩
/-- Rotation entry 8900 in the three-prime certificates modulo 29. -/
noncomputable def o29x8900 : Panels.Entry := ⟨((65,-130,-410),(350,257,-26),(250,-326,143)),2,6,27⟩
/-- Rotation entry 8901 in the three-prime certificates modulo 29. -/
noncomputable def o29x8901 : Panels.Entry := ⟨((95,110,-410),(-310,305,10),(290,290,145)),2,0,12⟩
/-- Rotation entry 8902 in the three-prime certificates modulo 29. -/
noncomputable def o29x8902 : Panels.Entry := ⟨((95,74,-418),(-110,418,49),(-410,-95,-110)),1,5,22⟩
/-- Rotation entry 8903 in the three-prime certificates modulo 29. -/
noncomputable def o29x8903 : Panels.Entry := ⟨((289,130,-298),(-98,415,86),(-310,-10,-305)),2,2,7⟩
/-- Rotation entry 8904 in the three-prime certificates modulo 29. -/
noncomputable def o29x8904 : Panels.Entry :=
  ⟨((-65,-350,-250),(-410,-26,143),(-130,257,-326)),2,6,11⟩
/-- Rotation entry 8905 in the three-prime certificates modulo 29. -/
noncomputable def o29x8905 : Panels.Entry :=
  ⟨((415,-110,-70),(10,-206,383),(-130,-367,-194)),2,6,16⟩
/-- Rotation entry 8906 in the three-prime certificates modulo 29. -/
noncomputable def o29x8906 : Panels.Entry :=
  ⟨((383,-206,-10),(-194,-367,130),(-70,-110,-415)),3,1,9⟩
/-- Rotation entry 8907 in the three-prime certificates modulo 29. -/
noncomputable def o29x8907 : Panels.Entry := ⟨((319,-58,-290),(170,385,110),(242,-194,305)),3,1,27⟩
/-- Rotation entry 8908 in the three-prime certificates modulo 29. -/
noncomputable def o29x8908 : Panels.Entry :=
  ⟨((385,-58,-194),(110,-290,305),(-170,-319,-242)),3,5,2⟩
/-- Rotation entry 8909 in the three-prime certificates modulo 29. -/
noncomputable def o29x8909 : Panels.Entry := ⟨((-241,130,-338),(130,410,65),(338,-65,-266)),4,2,11⟩
/-- Rotation entry 8910 in the three-prime certificates modulo 29. -/
noncomputable def o29x8910 : Panels.Entry := ⟨((383,10,-206),(194,130,367),(70,-415,110)),4,2,12⟩
/-- Rotation entry 8911 in the three-prime certificates modulo 29. -/
noncomputable def o29x8911 : Panels.Entry := ⟨((-145,10,-410),(-58,430,31),(406,65,-142)),4,2,30⟩
/-- Rotation entry 8912 in the three-prime certificates modulo 29. -/
noncomputable def o29x8912 : Panels.Entry := ⟨((45,360,-240),(-408,-45,-144),(144,-240,-333)),0,2,6⟩
/-- Rotation entry 8913 in the three-prime certificates modulo 29. -/
noncomputable def o29x8913 : Panels.Entry := ⟨((-145,-406,-58),(-410,142,31),(-10,65,-430)),1,5,6⟩
/-- Rotation entry 8914 in the three-prime certificates modulo 29. -/
noncomputable def o29x8914 : Panels.Entry :=
  ⟨((-145,-322,-254),(-290,-110,305),(-290,271,-178)),2,6,30⟩
/-- Rotation entry 8915 in the three-prime certificates modulo 29. -/
noncomputable def o29x8915 : Panels.Entry := ⟨((415,-46,-122),(-70,-422,-79),(-110,95,-410)),3,6,14⟩
/-- Rotation entry 8916 in the three-prime certificates modulo 29. -/
noncomputable def o29x8916 : Panels.Entry :=
  ⟨((175,350,-190),(-398,161,-70),(-14,-202,-385)),4,1,22⟩
/-- Rotation entry 8917 in the three-prime certificates modulo 29. -/
noncomputable def o29x8917 : Panels.Entry := ⟨((191,-290,-262),(310,290,-95),(238,-145,334)),3,2,3⟩
/-- Rotation entry 8918 in the three-prime certificates modulo 29. -/
noncomputable def o29x8918 : Panels.Entry :=
  ⟨((145,-238,-334),(-290,-310,95),(290,-191,262)),4,5,30⟩
/-- Rotation entry 8919 in the three-prime certificates modulo 29. -/
noncomputable def o29x8919 : Panels.Entry := ⟨((-31,-58,-430),(-142,-406,65),(410,-145,-10)),1,1,2⟩
/-- Rotation entry 8920 in the three-prime certificates modulo 29. -/
noncomputable def o29x8920 : Panels.Entry :=
  ⟨((145,-290,-290),(-334,-262,95),(-238,191,-310)),1,1,22⟩
/-- Rotation entry 8921 in the three-prime certificates modulo 29. -/
noncomputable def o29x8921 : Panels.Entry :=
  ⟨((-175,-190,-350),(-98,-350,239),(-386,175,98)),2,3,23⟩
/-- Rotation entry 8922 in the three-prime certificates modulo 29. -/
noncomputable def o29x8922 : Panels.Entry := ⟨((-305,-86,-298),(-10,-415,130),(-310,98,289)),2,5,27⟩
/-- Rotation entry 8923 in the three-prime certificates modulo 29. -/
noncomputable def o29x8923 : Panels.Entry := ⟨((-305,290,-110),(178,290,271),(254,145,-322)),3,3,3⟩
/-- Rotation entry 8924 in the three-prime certificates modulo 29. -/
noncomputable def o29x8924 : Panels.Entry := ⟨((-385,190,-70),(14,175,398),(202,350,-161)),3,3,27⟩
/-- Rotation entry 8925 in the three-prime certificates modulo 29. -/
noncomputable def o29x8925 : Panels.Entry := ⟨((-79,410,122),(422,95,-46),(-70,110,-415)),1,3,7⟩
/-- Rotation entry 8926 in the three-prime certificates modulo 29. -/
noncomputable def o29x8926 : Panels.Entry := ⟨((145,-10,-410),(-406,-65,-142),(-58,430,-31)),3,3,29⟩
/-- Rotation entry 8927 in the three-prime certificates modulo 29. -/
noncomputable def o29x8927 : Panels.Entry := ⟨((319,170,-242),(290,-110,305),(58,-385,-194)),3,3,30⟩
/-- Rotation entry 8928 in the three-prime certificates modulo 29. -/
noncomputable def o29x8928 : Panels.Entry := ⟨((-95,-110,-410),(418,49,-110),(74,-418,95)),1,1,11⟩
/-- Rotation entry 8929 in the three-prime certificates modulo 29. -/
noncomputable def o29x8929 : Panels.Entry := ⟨((145,334,-238),(290,95,310),(290,-262,-191)),2,5,30⟩
/-- Rotation entry 8930 in the three-prime certificates modulo 29. -/
noncomputable def o29x8930 : Panels.Entry :=
  ⟨((-287,266,-190),(-266,-337,-70),(-190,70,385)),4,4,12⟩
/-- Rotation entry 8931 in the three-prime certificates modulo 29. -/
noncomputable def o29x8931 : Panels.Entry := ⟨((-31,-58,-430),(142,406,-65),(410,-145,-10)),1,1,2⟩
/-- Rotation entry 8932 in the three-prime certificates modulo 29. -/
noncomputable def o29x8932 : Panels.Entry := ⟨((-31,58,-430),(-142,406,65),(410,145,-10)),3,4,2⟩
/-- Rotation entry 8933 in the three-prime certificates modulo 29. -/
noncomputable def o29x8933 : Panels.Entry := ⟨((161,70,-398),(202,-385,14),(-350,-190,-175)),4,3,5⟩
/-- Rotation entry 8934 in the three-prime certificates modulo 29. -/
noncomputable def o29x8934 : Panels.Entry := ⟨((-65,-10,-430),(142,410,-31),(406,-145,-58)),4,3,19⟩
/-- Rotation entry 8935 in the three-prime certificates modulo 29. -/
noncomputable def o29x8935 : Panels.Entry :=
  ⟨((305,-242,-194),(110,-170,385),(-290,-319,-58)),4,6,18⟩
/-- Rotation entry 8936 in the three-prime certificates modulo 29. -/
noncomputable def o29x8936 : Panels.Entry :=
  ⟨((-319,-58,-290),(170,-385,-110),(-242,-194,305)),2,4,22⟩
/-- Rotation entry 8937 in the three-prime certificates modulo 29. -/
noncomputable def o29x8937 : Panels.Entry := ⟨((-241,250,-262),(-10,310,305),(362,175,-166)),3,3,28⟩
/-- Rotation entry 8938 in the three-prime certificates modulo 29. -/
noncomputable def o29x8938 : Panels.Entry :=
  ⟨((-287,-266,-190),(-266,337,-70),(-190,-70,385)),2,1,6⟩
/-- Rotation entry 8939 in the three-prime certificates modulo 29. -/
noncomputable def o29x8939 : Panels.Entry := ⟨((319,290,-58),(-290,290,-145),(58,-145,-406)),4,2,0⟩
/-- Rotation entry 8940 in the three-prime certificates modulo 29. -/
noncomputable def o29x8940 : Panels.Entry :=
  ⟨((315,180,-240),(-180,-165,-360),(240,-360,45)),0,0,25⟩
/-- Rotation entry 8941 in the three-prime certificates modulo 29. -/
noncomputable def o29x8941 : Panels.Entry := ⟨((315,240,-180),(180,-360,-165),(240,-45,360)),0,0,27⟩
/-- Rotation entry 8942 in the three-prime certificates modulo 29. -/
noncomputable def o29x8942 : Panels.Entry := ⟨((315,240,180),(-240,45,360),(-180,360,-165)),0,0,28⟩
/-- Rotation entry 8943 in the three-prime certificates modulo 29. -/
noncomputable def o29x8943 : Panels.Entry := ⟨((305,-10,310),(-110,-410,95),(-290,145,290)),2,0,17⟩
/-- Rotation entry 8944 in the three-prime certificates modulo 29. -/
noncomputable def o29x8944 : Panels.Entry := ⟨((95,-110,410),(-290,290,145),(310,305,10)),3,0,5⟩
/-- Rotation entry 8945 in the three-prime certificates modulo 29. -/
noncomputable def o29x8945 : Panels.Entry := ⟨((305,310,-10),(-110,95,-410),(290,-290,-145)),3,0,14⟩
/-- Rotation entry 8946 in the three-prime certificates modulo 29. -/
noncomputable def o29x8946 : Panels.Entry := ⟨((261,348,0),(-240,180,-315),(252,-189,-300)),0,1,12⟩
/-- Rotation entry 8947 in the three-prime certificates modulo 29. -/
noncomputable def o29x8947 : Panels.Entry := ⟨((333,-240,144),(-144,45,408),(240,360,45)),0,2,23⟩
/-- Rotation entry 8948 in the three-prime certificates modulo 29. -/
noncomputable def o29x8948 : Panels.Entry := ⟨((189,300,-252),(180,-315,-240),(348,0,261)),0,3,16⟩
/-- Rotation entry 8949 in the three-prime certificates modulo 29. -/
noncomputable def o29x8949 : Panels.Entry := ⟨((165,360,180),(-396,180,3),(72,165,-396)),0,3,20⟩
/-- Rotation entry 8950 in the three-prime certificates modulo 29. -/
noncomputable def o29x8950 : Panels.Entry :=
  ⟨((381,180,-108),(-180,165,-360),(108,-360,-219)),0,3,23⟩
/-- Rotation entry 8951 in the three-prime certificates modulo 29. -/
noncomputable def o29x8951 : Panels.Entry := ⟨((315,0,300),(-180,-348,189),(-240,261,252)),0,6,2⟩
/-- Rotation entry 8952 in the three-prime certificates modulo 29. -/
noncomputable def o29x8952 : Panels.Entry := ⟨((315,-180,240),(-300,-189,252),(0,348,261)),0,6,24⟩
/-- Rotation entry 8953 in the three-prime certificates modulo 29. -/
noncomputable def o29x8953 : Panels.Entry := ⟨((31,430,58),(-142,65,-406),(410,-10,-145)),1,2,1⟩
/-- Rotation entry 8954 in the three-prime certificates modulo 29. -/
noncomputable def o29x8954 : Panels.Entry := ⟨((95,110,410),(-422,70,79),(46,415,-122)),1,2,11⟩
/-- Rotation entry 8955 in the three-prime certificates modulo 29. -/
noncomputable def o29x8955 : Panels.Entry := ⟨((161,-70,398),(-350,190,175),(202,385,-14)),1,2,12⟩
/-- Rotation entry 8956 in the three-prime certificates modulo 29. -/
noncomputable def o29x8956 : Panels.Entry := ⟨((415,10,130),(98,-310,-289),(-86,-305,298)),1,3,9⟩
/-- Rotation entry 8957 in the three-prime certificates modulo 29. -/
noncomputable def o29x8957 : Panels.Entry := ⟨((47,350,254),(46,250,-353),(430,-65,10)),1,3,26⟩
/-- Rotation entry 8958 in the three-prime certificates modulo 29. -/
noncomputable def o29x8958 : Panels.Entry := ⟨((305,290,-110),(178,-290,-271),(254,-145,322)),2,2,2⟩
/-- Rotation entry 8959 in the three-prime certificates modulo 29. -/
noncomputable def o29x8959 : Panels.Entry := ⟨((337,70,266),(-70,-385,190),(-266,190,287)),2,2,16⟩
/-- Rotation entry 8960 in the three-prime certificates modulo 29. -/
noncomputable def o29x8960 : Panels.Entry := ⟨((47,-46,430),(-350,250,65),(254,353,10)),2,4,15⟩
/-- Rotation entry 8961 in the three-prime certificates modulo 29. -/
noncomputable def o29x8961 : Panels.Entry := ⟨((-65,250,350),(-130,326,-257),(410,143,-26)),2,5,9⟩
/-- Rotation entry 8962 in the three-prime certificates modulo 29. -/
noncomputable def o29x8962 : Panels.Entry := ⟨((415,-98,86),(-10,-310,-305),(-130,-289,298)),2,5,21⟩
/-- Rotation entry 8963 in the three-prime certificates modulo 29. -/
noncomputable def o29x8963 : Panels.Entry := ⟨((385,70,-190),(-70,-337,-266),(190,-266,287)),2,5,24⟩
/-- Rotation entry 8964 in the three-prime certificates modulo 29. -/
noncomputable def o29x8964 : Panels.Entry := ⟨((305,254,178),(-110,322,-271),(-290,145,290)),2,6,7⟩
/-- Rotation entry 8965 in the three-prime certificates modulo 29. -/
noncomputable def o29x8965 : Panels.Entry := ⟨((175,166,362),(-310,305,10),(250,262,-241)),2,6,12⟩
/-- Rotation entry 8966 in the three-prime certificates modulo 29. -/
noncomputable def o29x8966 : Panels.Entry := ⟨((95,74,418),(-110,418,-49),(410,95,-110)),2,6,21⟩
/-- Rotation entry 8967 in the three-prime certificates modulo 29. -/
noncomputable def o29x8967 : Panels.Entry := ⟨((305,-110,290),(-254,-322,145),(-178,271,290)),3,1,1⟩
/-- Rotation entry 8968 in the three-prime certificates modulo 29. -/
noncomputable def o29x8968 : Panels.Entry := ⟨((367,206,-110),(-130,10,-415),(194,-383,-70)),3,1,15⟩
/-- Rotation entry 8969 in the three-prime certificates modulo 29. -/
noncomputable def o29x8969 : Panels.Entry := ⟨((161,70,398),(-202,385,14),(350,190,-175)),3,2,6⟩
/-- Rotation entry 8970 in the three-prime certificates modulo 29. -/
noncomputable def o29x8970 : Panels.Entry := ⟨((415,110,70),(10,206,-383),(130,-367,-194)),3,6,17⟩
/-- Rotation entry 8971 in the three-prime certificates modulo 29. -/
noncomputable def o29x8971 : Panels.Entry := ⟨((65,130,410),(-350,257,-26),(250,326,-143)),3,6,22⟩
/-- Rotation entry 8972 in the three-prime certificates modulo 29. -/
noncomputable def o29x8972 : Panels.Entry := ⟨((47,46,430),(-254,353,-10),(350,250,-65)),4,1,17⟩
/-- Rotation entry 8973 in the three-prime certificates modulo 29. -/
noncomputable def o29x8973 : Panels.Entry := ⟨((353,46,250),(10,-430,65),(-254,47,350)),4,4,8⟩
/-- Rotation entry 8974 in the three-prime certificates modulo 29. -/
noncomputable def o29x8974 : Panels.Entry := ⟨((289,98,-310),(130,-415,-10),(298,86,305)),4,4,19⟩
/-- Rotation entry 8975 in the three-prime certificates modulo 29. -/
noncomputable def o29x8975 : Panels.Entry := ⟨((145,290,290),(-322,271,-110),(254,178,-305)),4,4,24⟩
/-- Rotation entry 8976 in the three-prime certificates modulo 29. -/
noncomputable def o29x8976 : Panels.Entry := ⟨((145,-10,410),(-406,58,145),(58,431,-10)),4,4,30⟩
/-- Rotation entry 8977 in the three-prime certificates modulo 29. -/
noncomputable def o29x8977 : Panels.Entry := ⟨((415,-130,-10),(-110,-367,206),(70,194,383)),4,6,11⟩
/-- Rotation entry 8978 in the three-prime certificates modulo 29. -/
noncomputable def o29x8978 : Panels.Entry := ⟨((-145,290,290),(-290,145,-290),(290,290,-145)),1,0,0⟩
/-- Rotation entry 8979 in the three-prime certificates modulo 29. -/
noncomputable def o29x8979 : Panels.Entry := ⟨((145,-290,290),(-410,-95,110),(10,310,305)),2,0,21⟩
/-- Rotation entry 8980 in the three-prime certificates modulo 29. -/
noncomputable def o29x8980 : Panels.Entry := ⟨((175,-250,310),(-350,65,250),(190,350,175)),3,0,13⟩
/-- Rotation entry 8981 in the three-prime certificates modulo 29. -/
noncomputable def o29x8981 : Panels.Entry := ⟨((-45,144,408),(-360,-240,45),(-240,333,-144)),0,6,16⟩
/-- Rotation entry 8982 in the three-prime certificates modulo 29. -/
noncomputable def o29x8982 : Panels.Entry := ⟨((145,-290,290),(-58,290,319),(406,145,-58)),2,3,0⟩
/-- Rotation entry 8983 in the three-prime certificates modulo 29. -/
noncomputable def o29x8983 : Panels.Entry := ⟨((435,0,0),(0,348,-261),(0,-261,-348)),0,5,0⟩
/-- Rotation entry 8984 in the three-prime certificates modulo 29. -/
noncomputable def o29x8984 : Panels.Entry := ⟨((145,58,406),(-290,-290,145),(-290,319,58)),1,6,0⟩
/-- Rotation entry 8985 in the three-prime certificates modulo 29. -/
noncomputable def o29x8985 : Panels.Entry := ⟨((315,-300,0),(0,0,435),(300,315,0)),0,0,4⟩
/-- Rotation entry 8986 in the three-prime certificates modulo 29. -/
noncomputable def o29x8986 : Panels.Entry :=
  ⟨((315,-180,-240),(-240,-360,-45),(180,-165,360)),0,0,23⟩
/-- Rotation entry 8987 in the three-prime certificates modulo 29. -/
noncomputable def o29x8987 : Panels.Entry :=
  ⟨((305,-310,10),(-290,-290,-145),(-110,-95,410)),2,0,19⟩
/-- Rotation entry 8988 in the three-prime certificates modulo 29. -/
noncomputable def o29x8988 : Panels.Entry := ⟨((175,-310,250),(-190,175,350),(350,250,65)),3,0,18⟩
/-- Rotation entry 8989 in the three-prime certificates modulo 29. -/
noncomputable def o29x8989 : Panels.Entry := ⟨((189,300,252),(-180,315,-240),(348,0,-261)),0,2,15⟩
/-- Rotation entry 8990 in the three-prime certificates modulo 29. -/
noncomputable def o29x8990 : Panels.Entry :=
  ⟨((315,-240,-180),(-288,-315,-84),(84,-180,387)),0,2,21⟩
/-- Rotation entry 8991 in the three-prime certificates modulo 29. -/
noncomputable def o29x8991 : Panels.Entry := ⟨((315,-240,180),(-288,-315,84),(-84,180,387)),0,3,22⟩
/-- Rotation entry 8992 in the three-prime certificates modulo 29. -/
noncomputable def o29x8992 : Panels.Entry :=
  ⟨((219,108,-360),(-108,-381,-180),(360,-180,165)),0,4,10⟩
/-- Rotation entry 8993 in the three-prime certificates modulo 29. -/
noncomputable def o29x8993 : Panels.Entry := ⟨((319,250,-158),(-58,-175,-394),(290,-310,95)),1,2,30⟩
/-- Rotation entry 8994 in the three-prime certificates modulo 29. -/
noncomputable def o29x8994 : Panels.Entry := ⟨((191,238,-310),(262,-334,-95),(290,145,290)),3,1,10⟩
/-- Rotation entry 8995 in the three-prime certificates modulo 29. -/
noncomputable def o29x8995 : Panels.Entry := ⟨((319,-250,-158),(58,-175,394),(290,310,95)),3,2,29⟩
/-- Rotation entry 8996 in the three-prime certificates modulo 29. -/
noncomputable def o29x8996 : Panels.Entry := ⟨((385,-110,170),(190,70,-385),(-70,-415,-110)),2,0,6⟩
/-- Rotation entry 8997 in the three-prime certificates modulo 29. -/
noncomputable def o29x8997 : Panels.Entry := ⟨((165,-72,396),(180,396,-3),(360,-165,-180)),0,6,6⟩
/-- Rotation entry 8998 in the three-prime certificates modulo 29. -/
noncomputable def o29x8998 : Panels.Entry := ⟨((145,410,10),(-290,95,310),(-290,110,-305)),3,0,30⟩
/-- Rotation entry 8999 in the three-prime certificates modulo 29. -/
noncomputable def o29x8999 : Panels.Entry := ⟨((3,180,396),(-396,165,-72),(180,360,-165)),0,3,21⟩
/-- Rotation entry 9000 in the three-prime certificates modulo 29. -/
noncomputable def o29x9000 : Panels.Entry := ⟨((65,-430,-10),(130,10,415),(410,65,-130)),1,0,17⟩
/-- Rotation entry 9001 in the three-prime certificates modulo 29. -/
noncomputable def o29x9001 : Panels.Entry :=
  ⟨((145,-290,290),(-322,-271,-110),(-254,178,305)),2,1,26⟩
/-- Rotation entry 9002 in the three-prime certificates modulo 29. -/
noncomputable def o29x9002 : Panels.Entry := ⟨((319,-58,-290),(250,-175,310),(158,394,95)),3,1,6⟩
/-- Rotation entry 9003 in the three-prime certificates modulo 29. -/
noncomputable def o29x9003 : Panels.Entry := ⟨((47,-350,254),(-430,-65,-10),(-46,250,353)),3,3,24⟩
/-- Rotation entry 9004 in the three-prime certificates modulo 29. -/
noncomputable def o29x9004 : Panels.Entry := ⟨((-95,-334,262),(-310,238,191),(290,145,290)),3,6,16⟩
/-- Rotation entry 9005 in the three-prime certificates modulo 29. -/
noncomputable def o29x9005 : Panels.Entry := ⟨((165,180,360),(-180,-315,240),(-360,240,45)),0,0,18⟩
/-- Rotation entry 9006 in the three-prime certificates modulo 29. -/
noncomputable def o29x9006 : Panels.Entry := ⟨((261,-252,-240),(0,-300,315),(348,189,180)),0,1,29⟩
/-- Rotation entry 9007 in the three-prime certificates modulo 29. -/
noncomputable def o29x9007 : Panels.Entry := ⟨((261,0,-348),(252,-300,189),(240,315,180)),0,3,9⟩
/-- Rotation entry 9008 in the three-prime certificates modulo 29. -/
noncomputable def o29x9008 : Panels.Entry := ⟨((333,240,-144),(-240,360,45),(-144,-45,-408)),0,3,26⟩
/-- Rotation entry 9009 in the three-prime certificates modulo 29. -/
noncomputable def o29x9009 : Panels.Entry := ⟨((315,180,240),(0,-348,261),(-300,189,252)),0,5,26⟩
/-- Rotation entry 9010 in the three-prime certificates modulo 29. -/
noncomputable def o29x9010 : Panels.Entry := ⟨((415,122,46),(110,-410,95),(-70,79,422)),3,5,16⟩
/-- Rotation entry 9011 in the three-prime certificates modulo 29. -/
noncomputable def o29x9011 : Panels.Entry := ⟨((-145,-238,334),(-290,310,95),(290,191,262)),2,6,29⟩
/-- Rotation entry 9012 in the three-prime certificates modulo 29. -/
noncomputable def o29x9012 : Panels.Entry := ⟨((241,-262,250),(-362,-166,175),(10,305,310)),3,1,23⟩
/-- Rotation entry 9013 in the three-prime certificates modulo 29. -/
noncomputable def o29x9013 : Panels.Entry := ⟨((385,202,14),(190,-350,-175),(-70,161,-398)),2,6,20⟩
/-- Rotation entry 9014 in the three-prime certificates modulo 29. -/
noncomputable def o29x9014 : Panels.Entry := ⟨((95,-410,110),(-418,-110,-49),(-74,95,418)),3,2,10⟩
/-- Rotation entry 9015 in the three-prime certificates modulo 29. -/
noncomputable def o29x9015 : Panels.Entry := ⟨((305,290,110),(310,-290,-95),(-10,-145,410)),1,0,3⟩
/-- Rotation entry 9016 in the three-prime certificates modulo 29. -/
noncomputable def o29x9016 : Panels.Entry := ⟨((-145,-10,410),(-406,65,-142),(58,430,31)),1,3,30⟩
/-- Rotation entry 9017 in the three-prime certificates modulo 29. -/
noncomputable def o29x9017 : Panels.Entry :=
  ⟨((145,-290,-290),(-406,-58,-145),(-58,-319,290)),1,1,0⟩
/-- Rotation entry 9018 in the three-prime certificates modulo 29. -/
noncomputable def o29x9018 : Panels.Entry := ⟨((145,-406,-58),(-290,-145,290),(290,58,319)),4,5,0⟩
/-- Rotation entry 9019 in the three-prime certificates modulo 29. -/
noncomputable def o29x9019 : Panels.Entry := ⟨((385,70,190),(-110,415,70),(170,110,-385)),1,0,23⟩
/-- Rotation entry 9020 in the three-prime certificates modulo 29. -/
noncomputable def o29x9020 : Panels.Entry := ⟨((305,110,-290),(-310,95,-290),(10,-410,-145)),2,0,4⟩
/-- Rotation entry 9021 in the three-prime certificates modulo 29. -/
noncomputable def o29x9021 : Panels.Entry := ⟨((95,-290,-310),(-410,-145,10),(110,-290,305)),3,0,2⟩
/-- Rotation entry 9022 in the three-prime certificates modulo 29. -/
noncomputable def o29x9022 : Panels.Entry := ⟨((385,110,-170),(-70,415,110),(-190,70,-385)),3,0,11⟩
/-- Rotation entry 9023 in the three-prime certificates modulo 29. -/
noncomputable def o29x9023 : Panels.Entry := ⟨((51,-432,0),(0,0,435),(432,51,0)),0,1,1⟩
/-- Rotation entry 9024 in the three-prime certificates modulo 29. -/
noncomputable def o29x9024 : Panels.Entry := ⟨((3,-396,-180),(-180,-165,360),(396,-72,165)),0,1,26⟩
/-- Rotation entry 9025 in the three-prime certificates modulo 29. -/
noncomputable def o29x9025 : Panels.Entry := ⟨((189,-180,-348),(-300,-315,0),(252,-240,261)),0,2,4⟩
/-- Rotation entry 9026 in the three-prime certificates modulo 29. -/
noncomputable def o29x9026 : Panels.Entry := ⟨((243,-360,-24),(-360,-240,-45),(-24,-45,432)),0,3,15⟩
/-- Rotation entry 9027 in the three-prime certificates modulo 29. -/
noncomputable def o29x9027 : Panels.Entry := ⟨((-45,-240,-360),(-144,-333,240),(408,-144,45)),0,4,7⟩
/-- Rotation entry 9028 in the three-prime certificates modulo 29. -/
noncomputable def o29x9028 : Panels.Entry :=
  ⟨((165,-360,-180),(-360,-219,108),(180,-108,381)),0,5,13⟩
/-- Rotation entry 9029 in the three-prime certificates modulo 29. -/
noncomputable def o29x9029 : Panels.Entry := ⟨((435,0,0),(0,51,432),(0,432,-51)),0,6,30⟩
/-- Rotation entry 9030 in the three-prime certificates modulo 29. -/
noncomputable def o29x9030 : Panels.Entry :=
  ⟨((175,166,-362),(-250,-262,-241),(310,-305,10)),1,5,11⟩
/-- Rotation entry 9031 in the three-prime certificates modulo 29. -/
noncomputable def o29x9031 : Panels.Entry := ⟨((415,10,-130),(86,305,298),(-98,310,-289)),2,2,10⟩
/-- Rotation entry 9032 in the three-prime certificates modulo 29. -/
noncomputable def o29x9032 : Panels.Entry :=
  ⟨((271,-290,-178),(-322,-145,-254),(-110,-290,305)),2,3,3⟩
/-- Rotation entry 9033 in the three-prime certificates modulo 29. -/
noncomputable def o29x9033 : Panels.Entry := ⟨((415,70,110),(-130,194,367),(-10,383,-206)),2,5,14⟩
/-- Rotation entry 9034 in the three-prime certificates modulo 29. -/
noncomputable def o29x9034 : Panels.Entry := ⟨((415,-86,98),(-10,305,310),(130,298,-289)),2,6,26⟩
/-- Rotation entry 9035 in the three-prime certificates modulo 29. -/
noncomputable def o29x9035 : Panels.Entry := ⟨((415,-130,10),(-98,-289,310),(86,298,305)),3,1,12⟩
/-- Rotation entry 9036 in the three-prime certificates modulo 29. -/
noncomputable def o29x9036 : Panels.Entry :=
  ⟨((241,-10,-362),(-250,310,-175),(-262,-305,-166)),3,2,8⟩
/-- Rotation entry 9037 in the three-prime certificates modulo 29. -/
noncomputable def o29x9037 : Panels.Entry := ⟨((305,10,-310),(-298,130,-289),(-86,-415,-98)),3,2,16⟩
/-- Rotation entry 9038 in the three-prime certificates modulo 29. -/
noncomputable def o29x9038 : Panels.Entry := ⟨((353,10,254),(-46,430,47),(250,65,-350)),3,2,21⟩
/-- Rotation entry 9039 in the three-prime certificates modulo 29. -/
noncomputable def o29x9039 : Panels.Entry := ⟨((431,10,-58),(10,410,145),(-58,145,-406)),3,3,1⟩
/-- Rotation entry 9040 in the three-prime certificates modulo 29. -/
noncomputable def o29x9040 : Panels.Entry := ⟨((385,14,202),(70,398,-161),(190,-175,-350)),3,5,18⟩
/-- Rotation entry 9041 in the three-prime certificates modulo 29. -/
noncomputable def o29x9041 : Panels.Entry := ⟨((385,-190,70),(70,266,337),(-190,-287,266)),3,6,27⟩
/-- Rotation entry 9042 in the three-prime certificates modulo 29. -/
noncomputable def o29x9042 : Panels.Entry := ⟨((385,-190,-70),(-14,-175,398),(202,350,161)),4,2,28⟩
/-- Rotation entry 9043 in the three-prime certificates modulo 29. -/
noncomputable def o29x9043 : Panels.Entry := ⟨((385,110,170),(58,290,-319),(194,-305,-242)),4,3,12⟩
/-- Rotation entry 9044 in the three-prime certificates modulo 29. -/
noncomputable def o29x9044 : Panels.Entry :=
  ⟨((175,-310,-250),(-394,-95,-158),(-58,-290,319)),4,3,17⟩
/-- Rotation entry 9045 in the three-prime certificates modulo 29. -/
noncomputable def o29x9045 : Panels.Entry := ⟨((95,-110,-410),(-74,-418,95),(418,-49,110)),4,4,6⟩
/-- Rotation entry 9046 in the three-prime certificates modulo 29. -/
noncomputable def o29x9046 : Panels.Entry := ⟨((145,290,-290),(10,-310,-305),(410,-95,110)),3,0,28⟩
/-- Rotation entry 9047 in the three-prime certificates modulo 29. -/
noncomputable def o29x9047 : Panels.Entry := ⟨((-45,-360,-240),(24,-243,360),(432,-24,-45)),0,1,5⟩
/-- Rotation entry 9048 in the three-prime certificates modulo 29. -/
noncomputable def o29x9048 : Panels.Entry := ⟨((243,-360,24),(24,45,432),(360,240,-45)),0,2,16⟩
/-- Rotation entry 9049 in the three-prime certificates modulo 29. -/
noncomputable def o29x9049 : Panels.Entry := ⟨((219,-360,108),(-360,-165,180),(108,180,381)),0,3,12⟩
/-- Rotation entry 9050 in the three-prime certificates modulo 29. -/
noncomputable def o29x9050 : Panels.Entry := ⟨((415,-110,70),(-122,-410,79),(-46,95,422)),1,2,15⟩
/-- Rotation entry 9051 in the three-prime certificates modulo 29. -/
noncomputable def o29x9051 : Panels.Entry := ⟨((319,58,-290),(-250,-175,-310),(158,-394,95)),1,4,12⟩
/-- Rotation entry 9052 in the three-prime certificates modulo 29. -/
noncomputable def o29x9052 : Panels.Entry := ⟨((95,-310,-290),(158,-250,319),(394,175,-58)),2,2,1⟩
/-- Rotation entry 9053 in the three-prime certificates modulo 29. -/
noncomputable def o29x9053 : Panels.Entry := ⟨((305,194,-242),(-290,58,-319),(-110,385,170)),2,6,14⟩
/-- Rotation entry 9054 in the three-prime certificates modulo 29. -/
noncomputable def o29x9054 : Panels.Entry :=
  ⟨((191,-290,-262),(-238,145,-334),(-310,-290,95)),3,2,3⟩
/-- Rotation entry 9055 in the three-prime certificates modulo 29. -/
noncomputable def o29x9055 : Panels.Entry := ⟨((143,-170,374),(170,385,110),(374,-110,-193)),3,2,27⟩
/-- Rotation entry 9056 in the three-prime certificates modulo 29. -/
noncomputable def o29x9056 : Panels.Entry := ⟨((415,-10,130),(-98,-310,289),(-86,305,298)),3,3,7⟩
/-- Rotation entry 9057 in the three-prime certificates modulo 29. -/
noncomputable def o29x9057 : Panels.Entry := ⟨((161,-398,-70),(202,14,385),(350,175,-190)),3,4,8⟩
/-- Rotation entry 9058 in the three-prime certificates modulo 29. -/
noncomputable def o29x9058 : Panels.Entry := ⟨((175,350,-190),(14,202,385),(398,-161,70)),4,1,22⟩
/-- Rotation entry 9059 in the three-prime certificates modulo 29. -/
noncomputable def o29x9059 : Panels.Entry := ⟨((175,-250,-310),(58,-319,290),(394,158,95)),4,4,14⟩
/-- Rotation entry 9060 in the three-prime certificates modulo 29. -/
noncomputable def o29x9060 : Panels.Entry := ⟨((261,0,348),(240,315,-180),(252,-300,-189)),0,2,10⟩
/-- Rotation entry 9061 in the three-prime certificates modulo 29. -/
noncomputable def o29x9061 : Panels.Entry := ⟨((385,190,-70),(14,-175,-398),(202,-350,161)),2,2,22⟩
/-- Rotation entry 9062 in the three-prime certificates modulo 29. -/
noncomputable def o29x9062 : Panels.Entry := ⟨((383,70,194),(-10,415,-130),(-206,110,367)),3,2,22⟩
/-- Rotation entry 9063 in the three-prime certificates modulo 29. -/
noncomputable def o29x9063 : Panels.Entry := ⟨((415,98,86),(10,-310,305),(-130,289,298)),4,6,27⟩
/-- Rotation entry 9064 in the three-prime certificates modulo 29. -/
noncomputable def o29x9064 : Panels.Entry := ⟨((189,252,300),(-348,261,0),(180,240,-315)),0,1,13⟩
/-- Rotation entry 9065 in the three-prime certificates modulo 29. -/
noncomputable def o29x9065 : Panels.Entry := ⟨((-51,0,-432),(0,-435,0),(432,0,-51)),0,3,3⟩
/-- Rotation entry 9066 in the three-prime certificates modulo 29. -/
noncomputable def o29x9066 : Panels.Entry := ⟨((31,-58,-430),(142,-406,65),(410,145,10)),4,4,3⟩
/-- Rotation entry 9067 in the three-prime certificates modulo 29. -/
noncomputable def o29x9067 : Panels.Entry :=
  ⟨((261,-240,-252),(0,315,-300),(-348,-180,-189)),0,2,30⟩
/-- Rotation entry 9068 in the three-prime certificates modulo 29. -/
noncomputable def o29x9068 : Panels.Entry := ⟨((95,-290,310),(-394,58,175),(158,319,250)),4,1,3⟩
/-- Rotation entry 9069 in the three-prime certificates modulo 29. -/
noncomputable def o29x9069 : Panels.Entry :=
  ⟨((-45,240,-360),(-240,-315,-180),(360,-180,-165)),0,0,9⟩
/-- Rotation entry 9070 in the three-prime certificates modulo 29. -/
noncomputable def o29x9070 : Panels.Entry :=
  ⟨((-175,-310,-250),(-190,-175,350),(350,-250,65)),1,0,16⟩
/-- Rotation entry 9071 in the three-prime certificates modulo 29. -/
noncomputable def o29x9071 : Panels.Entry :=
  ⟨((-65,-250,-350),(-350,-175,190),(250,-310,175)),3,0,8⟩
/-- Rotation entry 9072 in the three-prime certificates modulo 29. -/
noncomputable def o29x9072 : Panels.Entry := ⟨((45,-408,144),(240,144,333),(360,-45,-240)),0,6,20⟩
/-- Rotation entry 9073 in the three-prime certificates modulo 29. -/
noncomputable def o29x9073 : Panels.Entry := ⟨((385,-110,-170),(194,305,242),(-58,290,-319)),1,2,5⟩
/-- Rotation entry 9074 in the three-prime certificates modulo 29. -/
noncomputable def o29x9074 : Panels.Entry := ⟨((65,10,-430),(-406,145,-58),(-142,-410,-31)),3,2,20⟩
/-- Rotation entry 9075 in the three-prime certificates modulo 29. -/
noncomputable def o29x9075 : Panels.Entry := ⟨((65,-130,410),(10,415,130),(430,10,-65)),1,0,28⟩
/-- Rotation entry 9076 in the three-prime certificates modulo 29. -/
noncomputable def o29x9076 : Panels.Entry :=
  ⟨((-3,-180,396),(-180,-360,-165),(396,-165,-72)),0,2,22⟩
/-- Rotation entry 9077 in the three-prime certificates modulo 29. -/
noncomputable def o29x9077 : Panels.Entry := ⟨((315,0,-300),(300,0,315),(0,435,0)),0,0,3⟩
/-- Rotation entry 9078 in the three-prime certificates modulo 29. -/
noncomputable def o29x9078 : Panels.Entry := ⟨((-65,-130,-410),(-430,10,65),(10,-415,130)),3,0,22⟩
/-- Rotation entry 9079 in the three-prime certificates modulo 29. -/
noncomputable def o29x9079 : Panels.Entry :=
  ⟨((143,-170,-374),(170,385,-110),(-374,110,-193)),4,3,28⟩
/-- Rotation entry 9080 in the three-prime certificates modulo 29. -/
noncomputable def o29x9080 : Panels.Entry := ⟨((319,-250,158),(290,310,-95),(58,-175,-394)),4,3,30⟩
/-- Rotation entry 9081 in the three-prime certificates modulo 29. -/
noncomputable def o29x9081 : Panels.Entry := ⟨((385,14,-202),(190,-175,350),(70,398,161)),4,6,17⟩
/-- Rotation entry 9082 in the three-prime certificates modulo 29. -/
noncomputable def o29x9082 : Panels.Entry := ⟨((333,144,-240),(240,45,360),(-144,408,45)),0,1,21⟩
/-- Rotation entry 9083 in the three-prime certificates modulo 29. -/
noncomputable def o29x9083 : Panels.Entry := ⟨((-95,-290,-310),(262,-290,191),(334,145,-238)),2,2,3⟩
/-- Rotation entry 9084 in the three-prime certificates modulo 29. -/
noncomputable def o29x9084 : Panels.Entry :=
  ⟨((-165,-360,-180),(-360,45,240),(180,-240,315)),0,0,20⟩
/-- Rotation entry 9085 in the three-prime certificates modulo 29. -/
noncomputable def o29x9085 : Panels.Entry :=
  ⟨((65,-250,-350),(-350,175,-190),(-250,-310,175)),2,0,9⟩
/-- Rotation entry 9086 in the three-prime certificates modulo 29. -/
noncomputable def o29x9086 : Panels.Entry := ⟨((305,-290,110),(310,290,-95),(10,-145,-410)),3,0,3⟩
/-- Rotation entry 9087 in the three-prime certificates modulo 29. -/
noncomputable def o29x9087 : Panels.Entry := ⟨((189,180,-348),(-300,315,0),(-252,-240,-261)),0,2,1⟩
/-- Rotation entry 9088 in the three-prime certificates modulo 29. -/
noncomputable def o29x9088 : Panels.Entry := ⟨((-145,-58,-406),(-410,10,145),(10,-431,58)),1,6,1⟩
/-- Rotation entry 9089 in the three-prime certificates modulo 29. -/
noncomputable def o29x9089 : Panels.Entry := ⟨((-241,-338,-130),(-130,-65,410),(338,-266,65)),3,1,7⟩
/-- Rotation entry 9090 in the three-prime certificates modulo 29. -/
noncomputable def o29x9090 : Panels.Entry := ⟨((-65,-10,-430),(-406,145,58),(-142,-410,31)),4,3,19⟩
/-- Rotation entry 9091 in the three-prime certificates modulo 29. -/
noncomputable def o29x9091 : Panels.Entry :=
  ⟨((-145,-290,-290),(-322,-110,271),(254,-305,178)),4,3,27⟩
/-- Rotation entry 9092 in the three-prime certificates modulo 29. -/
noncomputable def o29x9092 : Panels.Entry :=
  ⟨((-175,-14,-398),(-350,-202,161),(190,-385,-70)),4,6,10⟩
/-- Rotation entry 9093 in the three-prime certificates modulo 29. -/
noncomputable def o29x9093 : Panels.Entry := ⟨((45,240,-360),(-432,45,-24),(-24,-360,-243)),0,3,8⟩
/-- Rotation entry 9094 in the three-prime certificates modulo 29. -/
noncomputable def o29x9094 : Panels.Entry :=
  ⟨((-95,-262,-334),(290,-290,145),(310,191,-238)),4,6,13⟩
/-- Rotation entry 9095 in the three-prime certificates modulo 29. -/
noncomputable def o29x9095 : Panels.Entry := ⟨((-95,-290,310),(334,145,238),(262,-290,-191)),1,3,2⟩
/-- Rotation entry 9096 in the three-prime certificates modulo 29. -/
noncomputable def o29x9096 : Panels.Entry := ⟨((65,-10,-430),(130,415,10),(-410,130,-65)),1,0,14⟩
/-- Rotation entry 9097 in the three-prime certificates modulo 29. -/
noncomputable def o29x9097 : Panels.Entry := ⟨((305,298,86),(-10,130,-415),(310,-289,-98)),3,6,24⟩
/-- Rotation entry 9098 in the three-prime certificates modulo 29. -/
noncomputable def o29x9098 : Panels.Entry := ⟨((381,108,-180),(180,-360,165),(108,219,360)),0,1,28⟩
/-- Rotation entry 9099 in the three-prime certificates modulo 29. -/
noncomputable def o29x9099 : Panels.Entry :=
  ⟨((-315,-240,-180),(-84,-180,387),(288,-315,-84)),0,3,28⟩
/-- Rotation entry 9100 in the three-prime certificates modulo 29. -/
noncomputable def o29x9100 : Panels.Entry := ⟨((-165,-396,-72),(-360,180,-165),(-180,3,396)),0,6,10⟩
/-- Rotation entry 9101 in the three-prime certificates modulo 29. -/
noncomputable def o29x9101 : Panels.Entry :=
  ⟨((-175,-250,-310),(190,-350,175),(350,65,-250)),1,0,19⟩
/-- Rotation entry 9102 in the three-prime certificates modulo 29. -/
noncomputable def o29x9102 : Panels.Entry := ⟨((333,240,144),(-240,360,-45),(144,45,-408)),0,2,25⟩
/-- Rotation entry 9103 in the three-prime certificates modulo 29. -/
noncomputable def o29x9103 : Panels.Entry :=
  ⟨((381,-180,-108),(-108,-360,219),(180,165,360)),0,3,25⟩
/-- Rotation entry 9104 in the three-prime certificates modulo 29. -/
noncomputable def o29x9104 : Panels.Entry := ⟨((79,422,-70),(122,46,415),(410,-95,-110)),4,1,27⟩
/-- Rotation entry 9105 in the three-prime certificates modulo 29. -/
noncomputable def o29x9105 : Panels.Entry := ⟨((65,250,-350),(-410,143,26),(-130,-326,-257)),4,6,7⟩
/-- Rotation entry 9106 in the three-prime certificates modulo 29. -/
noncomputable def o29x9106 : Panels.Entry := ⟨((241,250,262),(10,310,-305),(362,-175,-166)),1,3,22⟩
/-- Rotation entry 9107 in the three-prime certificates modulo 29. -/
noncomputable def o29x9107 : Panels.Entry := ⟨((175,190,-350),(310,175,250),(-250,350,65)),1,0,24⟩
/-- Rotation entry 9108 in the three-prime certificates modulo 29. -/
noncomputable def o29x9108 : Panels.Entry :=
  ⟨((-95,410,-110),(-290,-145,-290),(310,-10,-305)),3,0,10⟩
/-- Rotation entry 9109 in the three-prime certificates modulo 29. -/
noncomputable def o29x9109 : Panels.Entry := ⟨((-95,-418,74),(110,49,418),(410,-110,-95)),4,6,24⟩
/-- Rotation entry 9110 in the three-prime certificates modulo 29. -/
noncomputable def o29x9110 : Panels.Entry := ⟨((271,-290,178),(110,290,305),(-322,-145,254)),1,2,2⟩
/-- Rotation entry 9111 in the three-prime certificates modulo 29. -/
noncomputable def o29x9111 : Panels.Entry := ⟨((383,-70,194),(206,110,-367),(-10,-415,-130)),1,2,28⟩
/-- Rotation entry 9112 in the three-prime certificates modulo 29. -/
noncomputable def o29x9112 : Panels.Entry :=
  ⟨((305,-178,254),(290,290,-145),(110,-271,-322)),1,6,11⟩
/-- Rotation entry 9113 in the three-prime certificates modulo 29. -/
noncomputable def o29x9113 : Panels.Entry :=
  ⟨((241,-262,-250),(10,305,-310),(-362,-166,-175)),4,1,24⟩
/-- Rotation entry 9114 in the three-prime certificates modulo 29. -/
noncomputable def o29x9114 : Panels.Entry := ⟨((337,-70,266),(266,190,-287),(70,-385,-190)),4,2,18⟩
/-- Rotation entry 9115 in the three-prime certificates modulo 29. -/
noncomputable def o29x9115 : Panels.Entry := ⟨((241,-10,362),(262,305,-166),(250,-310,-175)),4,3,7⟩
/-- Rotation entry 9116 in the three-prime certificates modulo 29. -/
noncomputable def o29x9116 : Panels.Entry := ⟨((189,180,348),(252,240,-261),(300,-315,0)),0,3,1⟩
/-- Rotation entry 9117 in the three-prime certificates modulo 29. -/
noncomputable def o29x9117 : Panels.Entry := ⟨((65,-250,350),(410,143,26),(130,-326,-257)),1,6,10⟩
/-- Rotation entry 9118 in the three-prime certificates modulo 29. -/
noncomputable def o29x9118 : Panels.Entry := ⟨((65,-266,338),(-410,65,130),(130,338,241)),3,6,15⟩
/-- Rotation entry 9119 in the three-prime certificates modulo 29. -/
noncomputable def o29x9119 : Panels.Entry :=
  ⟨((-145,-290,-290),(-410,110,95),(-10,-305,310)),4,0,24⟩
/-- Rotation entry 9120 in the three-prime certificates modulo 29. -/
noncomputable def o29x9120 : Panels.Entry := ⟨((175,-362,166),(250,241,262),(-310,-10,305)),1,6,8⟩
/-- Rotation entry 9121 in the three-prime certificates modulo 29. -/
noncomputable def o29x9121 : Panels.Entry :=
  ⟨((385,-170,110),(170,143,-374),(-110,-374,-193)),2,6,8⟩
/-- Rotation entry 9122 in the three-prime certificates modulo 29. -/
noncomputable def o29x9122 : Panels.Entry :=
  ⟨((305,-290,-110),(178,290,-271),(-254,-145,-322)),4,2,2⟩
/-- Rotation entry 9123 in the three-prime certificates modulo 29. -/
noncomputable def o29x9123 : Panels.Entry := ⟨((-45,-360,240),(-360,165,180),(240,180,315)),0,0,6⟩
/-- Rotation entry 9124 in the three-prime certificates modulo 29. -/
noncomputable def o29x9124 : Panels.Entry := ⟨((-65,-250,350),(-250,310,175),(350,175,190)),4,0,7⟩
/-- Rotation entry 9125 in the three-prime certificates modulo 29. -/
noncomputable def o29x9125 : Panels.Entry := ⟨((45,-24,432),(360,243,-24),(240,-360,-45)),0,6,26⟩
/-- Rotation entry 9126 in the three-prime certificates modulo 29. -/
noncomputable def o29x9126 : Panels.Entry := ⟨((385,-70,190),(-170,110,385),(110,415,-70)),3,0,25⟩
/-- Rotation entry 9127 in the three-prime certificates modulo 29. -/
noncomputable def o29x9127 : Panels.Entry := ⟨((261,240,-252),(-348,180,-189),(0,-315,-300)),0,2,29⟩
/-- Rotation entry 9128 in the three-prime certificates modulo 29. -/
noncomputable def o29x9128 : Panels.Entry := ⟨((165,396,-72),(-360,180,165),(-180,3,-396)),0,5,9⟩
/-- Rotation entry 9129 in the three-prime certificates modulo 29. -/
noncomputable def o29x9129 : Panels.Entry := ⟨((45,432,-24),(-360,24,-243),(240,-45,-360)),0,5,28⟩
/-- Rotation entry 9130 in the three-prime certificates modulo 29. -/
noncomputable def o29x9130 : Panels.Entry := ⟨((45,432,24),(-240,45,-360),(360,-24,-243)),0,6,27⟩
/-- Rotation entry 9131 in the three-prime certificates modulo 29. -/
noncomputable def o29x9131 : Panels.Entry := ⟨((95,74,-418),(110,-418,-49),(410,95,110)),1,5,22⟩
/-- Rotation entry 9132 in the three-prime certificates modulo 29. -/
noncomputable def o29x9132 : Panels.Entry := ⟨((305,-298,86),(10,130,415),(310,289,-98)),1,5,26⟩
/-- Rotation entry 9133 in the three-prime certificates modulo 29. -/
noncomputable def o29x9133 : Panels.Entry :=
  ⟨((385,-14,-202),(-190,-175,-350),(70,-398,161)),2,5,15⟩
/-- Rotation entry 9134 in the three-prime certificates modulo 29. -/
noncomputable def o29x9134 : Panels.Entry := ⟨((305,-166,262),(10,-362,-241),(310,175,-250)),2,5,23⟩
/-- Rotation entry 9135 in the three-prime certificates modulo 29. -/
noncomputable def o29x9135 : Panels.Entry := ⟨((65,410,130),(-250,143,-326),(350,26,-257)),2,5,25⟩
/-- Rotation entry 9136 in the three-prime certificates modulo 29. -/
noncomputable def o29x9136 : Panels.Entry := ⟨((175,-190,-350),(-14,-385,202),(398,70,161)),3,3,26⟩
/-- Rotation entry 9137 in the three-prime certificates modulo 29. -/
noncomputable def o29x9137 : Panels.Entry := ⟨((287,-266,-190),(190,-70,385),(266,337,-70)),3,4,11⟩
/-- Rotation entry 9138 in the three-prime certificates modulo 29. -/
noncomputable def o29x9138 : Panels.Entry :=
  ⟨((145,290,-290),(-254,-178,-305),(322,-271,-110)),3,4,23⟩
/-- Rotation entry 9139 in the three-prime certificates modulo 29. -/
noncomputable def o29x9139 : Panels.Entry := ⟨((415,-46,-122),(-70,-422,-79),(110,-95,410)),3,6,14⟩
/-- Rotation entry 9140 in the three-prime certificates modulo 29. -/
noncomputable def o29x9140 : Panels.Entry := ⟨((79,422,-70),(-122,-46,-415),(410,-95,-110)),4,1,27⟩
/-- Rotation entry 9141 in the three-prime certificates modulo 29. -/
noncomputable def o29x9141 : Panels.Entry := ⟨((289,-130,-298),(-98,-415,86),(310,-10,305)),4,2,9⟩
/-- Rotation entry 9142 in the three-prime certificates modulo 29. -/
noncomputable def o29x9142 : Panels.Entry := ⟨((175,-58,-394),(250,-319,158),(310,290,95)),4,5,2⟩
/-- Rotation entry 9143 in the three-prime certificates modulo 29. -/
noncomputable def o29x9143 : Panels.Entry := ⟨((-65,430,-10),(130,10,-415),(410,65,130)),2,0,18⟩
/-- Rotation entry 9144 in the three-prime certificates modulo 29. -/
noncomputable def o29x9144 : Panels.Entry := ⟨((45,360,-240),(-432,24,-45),(24,-243,-360)),0,1,6⟩
/-- Rotation entry 9145 in the three-prime certificates modulo 29. -/
noncomputable def o29x9145 : Panels.Entry := ⟨((189,348,-180),(-252,261,240),(-300,0,-315)),0,4,3⟩
/-- Rotation entry 9146 in the three-prime certificates modulo 29. -/
noncomputable def o29x9146 : Panels.Entry := ⟨((315,288,84),(240,-315,180),(-180,84,387)),0,5,7⟩
/-- Rotation entry 9147 in the three-prime certificates modulo 29. -/
noncomputable def o29x9147 : Panels.Entry := ⟨((-45,144,-408),(240,-333,-144),(360,240,45)),0,5,15⟩
/-- Rotation entry 9148 in the three-prime certificates modulo 29. -/
noncomputable def o29x9148 : Panels.Entry := ⟨((-165,396,72),(-180,-3,-396),(360,180,-165)),0,6,7⟩
/-- Rotation entry 9149 in the three-prime certificates modulo 29. -/
noncomputable def o29x9149 : Panels.Entry := ⟨((385,190,70),(202,-350,-161),(14,-175,398)),1,3,21⟩
/-- Rotation entry 9150 in the three-prime certificates modulo 29. -/
noncomputable def o29x9150 : Panels.Entry :=
  ⟨((145,322,-254),(-290,271,178),(-290,-110,-305)),1,5,29⟩
/-- Rotation entry 9151 in the three-prime certificates modulo 29. -/
noncomputable def o29x9151 : Panels.Entry := ⟨((271,110,322),(-290,290,145),(178,305,-254)),3,3,14⟩
/-- Rotation entry 9152 in the three-prime certificates modulo 29. -/
noncomputable def o29x9152 : Panels.Entry :=
  ⟨((385,-70,-190),(-202,-161,-350),(-14,398,-175)),4,1,26⟩
/-- Rotation entry 9153 in the three-prime certificates modulo 29. -/
noncomputable def o29x9153 : Panels.Entry := ⟨((271,290,-178),(-110,290,305),(-322,145,-254)),4,3,3⟩
/-- Rotation entry 9154 in the three-prime certificates modulo 29. -/
noncomputable def o29x9154 : Panels.Entry := ⟨((-145,322,-254),(-290,110,305),(290,271,178)),4,5,29⟩
/-- Rotation entry 9155 in the three-prime certificates modulo 29. -/
noncomputable def o29x9155 : Panels.Entry :=
  ⟨((305,178,-254),(290,-290,145),(-110,-271,-322)),4,6,6⟩
/-- Rotation entry 9156 in the three-prime certificates modulo 29. -/
noncomputable def o29x9156 : Panels.Entry := ⟨((145,290,290),(-58,-290,319),(-406,145,58)),4,3,0⟩
/-- Rotation entry 9157 in the three-prime certificates modulo 29. -/
noncomputable def o29x9157 : Panels.Entry := ⟨((-45,432,24),(-240,-45,360),(-360,-24,-243)),0,6,22⟩
/-- Rotation entry 9158 in the three-prime certificates modulo 29. -/
noncomputable def o29x9158 : Panels.Entry := ⟨((435,0,0),(0,315,300),(0,300,-315)),0,0,29⟩
/-- Rotation entry 9159 in the three-prime certificates modulo 29. -/
noncomputable def o29x9159 : Panels.Entry :=
  ⟨((-271,322,110),(-290,-145,-290),(178,254,-305)),3,1,16⟩
/-- Rotation entry 9160 in the three-prime certificates modulo 29. -/
noncomputable def o29x9160 : Panels.Entry :=
  ⟨((145,-10,-410),(-290,-310,-95),(290,-305,110)),3,0,29⟩
/-- Rotation entry 9161 in the three-prime certificates modulo 29. -/
noncomputable def o29x9161 : Panels.Entry := ⟨((161,350,-202),(70,190,385),(-398,175,-14)),1,2,13⟩
/-- Rotation entry 9162 in the three-prime certificates modulo 29. -/
noncomputable def o29x9162 : Panels.Entry := ⟨((31,142,-410),(-430,65,-10),(-58,-406,-145)),1,4,26⟩
/-- Rotation entry 9163 in the three-prime certificates modulo 29. -/
noncomputable def o29x9163 : Panels.Entry := ⟨((65,350,-250),(-130,257,326),(-410,-26,-143)),1,5,12⟩
/-- Rotation entry 9164 in the three-prime certificates modulo 29. -/
noncomputable def o29x9164 : Panels.Entry := ⟨((95,422,-46),(-110,70,415),(-410,79,-122)),1,6,21⟩
/-- Rotation entry 9165 in the three-prime certificates modulo 29. -/
noncomputable def o29x9165 : Panels.Entry :=
  ⟨((-145,290,-290),(-334,-262,-95),(238,-191,-310)),2,1,21⟩
/-- Rotation entry 9166 in the three-prime certificates modulo 29. -/
noncomputable def o29x9166 : Panels.Entry := ⟨((-95,158,-394),(310,-250,-175),(290,319,58)),4,6,22⟩
/-- Rotation entry 9167 in the three-prime certificates modulo 29. -/
noncomputable def o29x9167 : Panels.Entry := ⟨((175,350,-190),(250,65,350),(-310,250,175)),4,0,22⟩
/-- Rotation entry 9168 in the three-prime certificates modulo 29. -/
noncomputable def o29x9168 : Panels.Entry := ⟨((3,396,-180),(-180,165,360),(-396,-72,-165)),0,4,24⟩
/-- Rotation entry 9169 in the three-prime certificates modulo 29. -/
noncomputable def o29x9169 : Panels.Entry := ⟨((-45,-24,-432),(360,-243,-24),(240,360,-45)),0,5,24⟩
/-- Rotation entry 9170 in the three-prime certificates modulo 29. -/
noncomputable def o29x9170 : Panels.Entry :=
  ⟨((385,-58,-194),(-110,290,-305),(-170,-319,-242)),3,5,2⟩
/-- Rotation entry 9171 in the three-prime certificates modulo 29. -/
noncomputable def o29x9171 : Panels.Entry := ⟨((305,10,310),(86,415,-98),(298,-130,-289)),4,3,15⟩
/-- Rotation entry 9172 in the three-prime certificates modulo 29. -/
noncomputable def o29x9172 : Panels.Entry := ⟨((161,202,-350),(-70,385,190),(-398,14,-175)),4,4,18⟩
/-- Rotation entry 9173 in the three-prime certificates modulo 29. -/
noncomputable def o29x9173 : Panels.Entry := ⟨((315,288,-84),(240,-315,-180),(180,-84,387)),0,6,8⟩
/-- Rotation entry 9174 in the three-prime certificates modulo 29. -/
noncomputable def o29x9174 : Panels.Entry :=
  ⟨((385,-202,-14),(-190,-350,-175),(-70,-161,398)),3,6,13⟩
/-- Rotation entry 9175 in the three-prime certificates modulo 29. -/
noncomputable def o29x9175 : Panels.Entry :=
  ⟨((-95,290,-310),(-410,-145,-10),(110,-290,-305)),4,0,3⟩
/-- Rotation entry 9176 in the three-prime certificates modulo 29. -/
noncomputable def o29x9176 : Panels.Entry := ⟨((-165,-72,-396),(180,-396,-3),(360,165,-180)),0,5,12⟩
/-- Rotation entry 9177 in the three-prime certificates modulo 29. -/
noncomputable def o29x9177 : Panels.Entry := ⟨((415,70,-110),(46,-422,-95),(122,-79,410)),1,1,13⟩
/-- Rotation entry 9178 in the three-prime certificates modulo 29. -/
noncomputable def o29x9178 : Panels.Entry := ⟨((385,-170,-110),(170,143,374),(110,374,-193)),1,5,7⟩
/-- Rotation entry 9179 in the three-prime certificates modulo 29. -/
noncomputable def o29x9179 : Panels.Entry := ⟨((319,170,-242),(290,-110,305),(-58,385,194)),3,3,30⟩
/-- Rotation entry 9180 in the three-prime certificates modulo 29. -/
noncomputable def o29x9180 : Panels.Entry :=
  ⟨((-145,334,-238),(-290,-262,-191),(290,-95,-310)),3,5,30⟩
/-- Rotation entry 9181 in the three-prime certificates modulo 29. -/
noncomputable def o29x9181 : Panels.Entry := ⟨((381,108,180),(-108,-219,360),(-180,360,165)),0,1,27⟩
/-- Rotation entry 9182 in the three-prime certificates modulo 29. -/
noncomputable def o29x9182 : Panels.Entry := ⟨((-175,350,-190),(14,-202,-385),(398,161,-70)),1,4,27⟩
/-- Rotation entry 9183 in the three-prime certificates modulo 29. -/
noncomputable def o29x9183 : Panels.Entry := ⟨((161,-202,-350),(398,14,175),(70,385,-190)),2,1,16⟩
/-- Rotation entry 9184 in the three-prime certificates modulo 29. -/
noncomputable def o29x9184 : Panels.Entry := ⟨((95,290,-310),(110,290,305),(-410,145,10)),1,0,2⟩
/-- Rotation entry 9185 in the three-prime certificates modulo 29. -/
noncomputable def o29x9185 : Panels.Entry := ⟨((145,290,290),(-410,95,110),(-10,310,-305)),4,0,27⟩
/-- Rotation entry 9186 in the three-prime certificates modulo 29. -/
noncomputable def o29x9186 : Panels.Entry := ⟨((175,310,250),(-362,10,241),(-166,305,-262)),1,3,16⟩
/-- Rotation entry 9187 in the three-prime certificates modulo 29. -/
noncomputable def o29x9187 : Panels.Entry := ⟨((367,-206,-110),(130,10,415),(-194,-383,70)),1,4,17⟩
/-- Rotation entry 9188 in the three-prime certificates modulo 29. -/
noncomputable def o29x9188 : Panels.Entry := ⟨((175,-386,-98),(350,98,239),(190,175,-350)),1,5,16⟩
/-- Rotation entry 9189 in the three-prime certificates modulo 29. -/
noncomputable def o29x9189 : Panels.Entry := ⟨((-95,110,-410),(-418,49,110),(-74,-418,-95)),3,4,5⟩
/-- Rotation entry 9190 in the three-prime certificates modulo 29. -/
noncomputable def o29x9190 : Panels.Entry := ⟨((-305,10,-310),(86,-415,-98),(298,130,-289)),2,3,17⟩
/-- Rotation entry 9191 in the three-prime certificates modulo 29. -/
noncomputable def o29x9191 : Panels.Entry := ⟨((305,178,254),(110,271,-322),(290,-290,-145)),3,5,5⟩
/-- Rotation entry 9192 in the three-prime certificates modulo 29. -/
noncomputable def o29x9192 : Panels.Entry := ⟨((145,-406,58),(-10,58,431),(410,145,-10)),3,6,2⟩
/-- Rotation entry 9193 in the three-prime certificates modulo 29. -/
noncomputable def o29x9193 : Panels.Entry := ⟨((-315,0,-300),(0,-435,0),(300,0,-315)),0,0,2⟩
/-- Rotation entry 9194 in the three-prime certificates modulo 29. -/
noncomputable def o29x9194 : Panels.Entry := ⟨((47,-46,-430),(-350,250,-65),(-254,-353,10)),1,4,16⟩
/-- Rotation entry 9195 in the three-prime certificates modulo 29. -/
noncomputable def o29x9195 : Panels.Entry :=
  ⟨((-143,-250,-326),(26,-350,257),(410,-65,-130)),3,3,15⟩
/-- Rotation entry 9196 in the three-prime certificates modulo 29. -/
noncomputable def o29x9196 : Panels.Entry :=
  ⟨((-305,-86,-298),(-10,-415,130),(310,-98,-289)),2,5,27⟩
/-- Rotation entry 9197 in the three-prime certificates modulo 29. -/
noncomputable def o29x9197 : Panels.Entry :=
  ⟨((-145,290,-290),(-290,145,290),(-290,-290,-145)),2,0,0⟩
/-- Rotation entry 9198 in the three-prime certificates modulo 29. -/
noncomputable def o29x9198 : Panels.Entry := ⟨((-31,-410,-142),(58,-145,406),(430,-10,-65)),3,3,22⟩
/-- Rotation entry 9199 in the three-prime certificates modulo 29. -/
noncomputable def o29x9199 : Panels.Entry :=
  ⟨((-143,-26,-410),(250,-350,-65),(326,257,-130)),1,4,24⟩
/-- Rotation entry 9200 in the three-prime certificates modulo 29. -/
noncomputable def o29x9200 : Panels.Entry :=
  ⟨((305,-86,-298),(-10,415,-130),(-310,-98,-289)),3,5,22⟩
/-- Rotation entry 9201 in the three-prime certificates modulo 29. -/
noncomputable def o29x9201 : Panels.Entry := ⟨((165,-396,72),(-180,-3,396),(360,180,165)),0,5,8⟩
/-- Rotation entry 9202 in the three-prime certificates modulo 29. -/
noncomputable def o29x9202 : Panels.Entry :=
  ⟨((-305,310,-10),(-166,-175,-362),(262,250,-241)),2,3,19⟩
/-- Rotation entry 9203 in the three-prime certificates modulo 29. -/
noncomputable def o29x9203 : Panels.Entry :=
  ⟨((-315,240,-180),(-180,-360,-165),(240,45,-360)),0,0,22⟩
/-- Rotation entry 9204 in the three-prime certificates modulo 29. -/
noncomputable def o29x9204 : Panels.Entry := ⟨((-165,-180,-360),(72,-396,165),(396,-3,-180)),0,4,18⟩
/-- Rotation entry 9205 in the three-prime certificates modulo 29. -/
noncomputable def o29x9205 : Panels.Entry :=
  ⟨((-175,310,-250),(-362,-10,241),(-166,-305,-262)),3,3,18⟩
/-- Rotation entry 9206 in the three-prime certificates modulo 29. -/
noncomputable def o29x9206 : Panels.Entry :=
  ⟨((-257,326,-130),(-350,-250,65),(26,-143,-410)),4,4,17⟩
/-- Rotation entry 9207 in the three-prime certificates modulo 29. -/
noncomputable def o29x9207 : Panels.Entry :=
  ⟨((305,-178,-254),(-290,-290,-145),(110,-271,322)),2,5,12⟩
/-- Rotation entry 9208 in the three-prime certificates modulo 29. -/
noncomputable def o29x9208 : Panels.Entry := ⟨((95,410,-110),(290,-145,-290),(310,10,305)),2,0,7⟩
/-- Rotation entry 9209 in the three-prime certificates modulo 29. -/
noncomputable def o29x9209 : Panels.Entry := ⟨((-65,406,142),(10,145,-410),(430,58,31)),1,6,3⟩
/-- Rotation entry 9210 in the three-prime certificates modulo 29. -/
noncomputable def o29x9210 : Panels.Entry := ⟨((143,-326,250),(-26,257,350),(410,130,-65)),4,1,19⟩
/-- Rotation entry 9211 in the three-prime certificates modulo 29. -/
noncomputable def o29x9211 : Panels.Entry := ⟨((175,250,310),(-58,-319,290),(-394,158,95)),1,1,19⟩
/-- Rotation entry 9212 in the three-prime certificates modulo 29. -/
noncomputable def o29x9212 : Panels.Entry := ⟨((95,-158,-394),(310,-250,175),(290,319,-58)),3,5,21⟩
/-- Rotation entry 9213 in the three-prime certificates modulo 29. -/
noncomputable def o29x9213 : Panels.Entry := ⟨((385,170,-110),(70,110,415),(-190,385,-70)),3,0,9⟩
/-- Rotation entry 9214 in the three-prime certificates modulo 29. -/
noncomputable def o29x9214 : Panels.Entry := ⟨((289,-298,130),(-310,-305,-10),(-98,86,415)),3,1,5⟩
/-- Rotation entry 9215 in the three-prime certificates modulo 29. -/
noncomputable def o29x9215 : Panels.Entry := ⟨((429,72,0),(-72,429,0),(0,0,-435)),0,1,4⟩
/-- Rotation entry 9216 in the three-prime certificates modulo 29. -/
noncomputable def o29x9216 : Panels.Entry := ⟨((261,-348,0),(-240,-180,-315),(-252,-189,300)),0,4,6⟩
/-- Rotation entry 9217 in the three-prime certificates modulo 29. -/
noncomputable def o29x9217 : Panels.Entry := ⟨((431,-10,58),(-10,410,145),(58,145,-406)),2,2,4⟩
/-- Rotation entry 9218 in the three-prime certificates modulo 29. -/
noncomputable def o29x9218 : Panels.Entry := ⟨((175,-398,14),(-350,-161,-202),(-190,-70,385)),2,6,6⟩
/-- Rotation entry 9219 in the three-prime certificates modulo 29. -/
noncomputable def o29x9219 : Panels.Entry :=
  ⟨((257,-326,-130),(-350,-250,-65),(26,-143,410)),3,4,18⟩
/-- Rotation entry 9220 in the three-prime certificates modulo 29. -/
noncomputable def o29x9220 : Panels.Entry := ⟨((383,-206,10),(70,110,-415),(-194,-367,-130)),4,1,10⟩
/-- Rotation entry 9221 in the three-prime certificates modulo 29. -/
noncomputable def o29x9221 : Panels.Entry := ⟨((191,-290,262),(-310,-290,-95),(-238,145,334)),4,3,2⟩
/-- Rotation entry 9222 in the three-prime certificates modulo 29. -/
noncomputable def o29x9222 : Panels.Entry := ⟨((161,-398,70),(-350,-175,-190),(-202,-14,385)),4,4,7⟩
/-- Rotation entry 9223 in the three-prime certificates modulo 29. -/
noncomputable def o29x9223 : Panels.Entry := ⟨((65,350,250),(250,175,-310),(350,-190,175)),2,0,11⟩
/-- Rotation entry 9224 in the three-prime certificates modulo 29. -/
noncomputable def o29x9224 : Panels.Entry := ⟨((79,-422,70),(-410,-95,-110),(-122,46,415)),1,4,22⟩
/-- Rotation entry 9225 in the three-prime certificates modulo 29. -/
noncomputable def o29x9225 : Panels.Entry :=
  ⟨((319,-242,170),(58,-194,-385),(-290,-305,110)),2,4,29⟩
/-- Rotation entry 9226 in the three-prime certificates modulo 29. -/
noncomputable def o29x9226 : Panels.Entry := ⟨((367,110,-206),(130,-415,10),(194,70,383)),3,3,20⟩
/-- Rotation entry 9227 in the three-prime certificates modulo 29. -/
noncomputable def o29x9227 : Panels.Entry := ⟨((261,240,252),(348,-180,-189),(0,-315,300)),0,3,30⟩
/-- Rotation entry 9228 in the three-prime certificates modulo 29. -/
noncomputable def o29x9228 : Panels.Entry := ⟨((95,410,110),(422,-79,-70),(46,-122,415)),1,1,8⟩
/-- Rotation entry 9229 in the three-prime certificates modulo 29. -/
noncomputable def o29x9229 : Panels.Entry := ⟨((-261,-252,240),(0,300,315),(348,-189,180)),0,4,30⟩
/-- Rotation entry 9230 in the three-prime certificates modulo 29. -/
noncomputable def o29x9230 : Panels.Entry :=
  ⟨((305,-310,-10),(290,290,-145),(-110,-95,-410)),1,0,20⟩
/-- Rotation entry 9231 in the three-prime certificates modulo 29. -/
noncomputable def o29x9231 : Panels.Entry :=
  ⟨((-175,-250,310),(-350,-65,-250),(-190,350,175)),2,0,20⟩
/-- Rotation entry 9232 in the three-prime certificates modulo 29. -/
noncomputable def o29x9232 : Panels.Entry :=
  ⟨((241,-338,-130),(-130,65,-410),(-338,-266,65)),2,4,10⟩
/-- Rotation entry 9233 in the three-prime certificates modulo 29. -/
noncomputable def o29x9233 : Panels.Entry := ⟨((-47,-254,350),(-430,-10,-65),(46,-353,-250)),2,4,27⟩
/-- Rotation entry 9234 in the three-prime certificates modulo 29. -/
noncomputable def o29x9234 : Panels.Entry := ⟨((385,-190,70),(110,70,-415),(-170,-385,-110)),3,0,27⟩
/-- Rotation entry 9235 in the three-prime certificates modulo 29. -/
noncomputable def o29x9235 : Panels.Entry :=
  ⟨((165,-360,180),(180,-108,-381),(-360,-219,-108)),0,6,14⟩
/-- Rotation entry 9236 in the three-prime certificates modulo 29. -/
noncomputable def o29x9236 : Panels.Entry := ⟨((-65,-266,338),(130,-338,-241),(410,65,130)),2,6,18⟩
/-- Rotation entry 9237 in the three-prime certificates modulo 29. -/
noncomputable def o29x9237 : Panels.Entry := ⟨((45,-360,-240),(24,243,-360),(-432,-24,-45)),0,4,12⟩
/-- Rotation entry 9238 in the three-prime certificates modulo 29. -/
noncomputable def o29x9238 : Panels.Entry := ⟨((289,-98,310),(130,415,10),(-298,86,305)),1,1,14⟩
/-- Rotation entry 9239 in the three-prime certificates modulo 29. -/
noncomputable def o29x9239 : Panels.Entry := ⟨((305,-10,310),(110,410,-95),(-290,145,290)),2,0,17⟩
/-- Rotation entry 9240 in the three-prime certificates modulo 29. -/
noncomputable def o29x9240 : Panels.Entry := ⟨((367,-194,130),(206,383,-10),(110,-70,-415)),1,1,21⟩
/-- Rotation entry 9241 in the three-prime certificates modulo 29. -/
noncomputable def o29x9241 : Panels.Entry := ⟨((65,-430,10),(-142,-31,-410),(-406,-58,145)),2,1,18⟩
/-- Rotation entry 9242 in the three-prime certificates modulo 29. -/
noncomputable def o29x9242 : Panels.Entry := ⟨((175,-310,250),(58,290,319),(-394,-95,158)),3,2,18⟩
/-- Rotation entry 9243 in the three-prime certificates modulo 29. -/
noncomputable def o29x9243 : Panels.Entry := ⟨((271,110,322),(178,305,-254),(-290,290,145)),3,3,14⟩
/-- Rotation entry 9244 in the three-prime certificates modulo 29. -/
noncomputable def o29x9244 : Panels.Entry := ⟨((-145,-410,-10),(-58,10,431),(406,-145,58)),3,2,30⟩
/-- Rotation entry 9245 in the three-prime certificates modulo 29. -/
noncomputable def o29x9245 : Panels.Entry := ⟨((-261,0,348),(348,0,261),(0,-435,0)),0,3,0⟩
/-- Rotation entry 9246 in the three-prime certificates modulo 29. -/
noncomputable def o29x9246 : Panels.Entry := ⟨((-319,58,290),(290,145,290),(58,-406,145)),3,1,0⟩
/-- Rotation entry 9247 in the three-prime certificates modulo 29. -/
noncomputable def o29x9247 : Panels.Entry := ⟨((-415,-10,-130),(130,-65,-410),(10,430,-65)),1,0,9⟩
/-- Rotation entry 9248 in the three-prime certificates modulo 29. -/
noncomputable def o29x9248 : Panels.Entry := ⟨((-305,10,310),(290,-145,290),(-110,-410,-95)),1,0,18⟩
/-- Rotation entry 9249 in the three-prime certificates modulo 29. -/
noncomputable def o29x9249 : Panels.Entry :=
  ⟨((-305,-290,110),(-10,-145,-410),(-310,290,-95)),2,0,2⟩
/-- Rotation entry 9250 in the three-prime certificates modulo 29. -/
noncomputable def o29x9250 : Panels.Entry := ⟨((-385,-190,70),(-110,70,-415),(-170,385,110)),2,0,22⟩
/-- Rotation entry 9251 in the three-prime certificates modulo 29. -/
noncomputable def o29x9251 : Panels.Entry := ⟨((-175,350,190),(250,-65,350),(-310,-250,175)),2,0,28⟩
/-- Rotation entry 9252 in the three-prime certificates modulo 29. -/
noncomputable def o29x9252 : Panels.Entry := ⟨((-243,-24,360),(360,-45,240),(-24,-432,-45)),0,1,19⟩
/-- Rotation entry 9253 in the three-prime certificates modulo 29. -/
noncomputable def o29x9253 : Panels.Entry := ⟨((-165,360,180),(396,180,3),(72,-165,396)),0,2,13⟩
/-- Rotation entry 9254 in the three-prime certificates modulo 29. -/
noncomputable def o29x9254 : Panels.Entry := ⟨((-387,-84,-180),(84,288,-315),(-180,315,240)),0,4,16⟩
/-- Rotation entry 9255 in the three-prime certificates modulo 29. -/
noncomputable def o29x9255 : Panels.Entry := ⟨((-315,0,300),(240,-261,252),(-180,-348,-189)),0,5,3⟩
/-- Rotation entry 9256 in the three-prime certificates modulo 29. -/
noncomputable def o29x9256 : Panels.Entry :=
  ⟨((-315,-240,180),(0,-261,-348),(-300,252,-189)),0,5,27⟩
/-- Rotation entry 9257 in the three-prime certificates modulo 29. -/
noncomputable def o29x9257 : Panels.Entry := ⟨((-241,362,-10),(262,166,-305),(250,175,310)),1,1,12⟩
/-- Rotation entry 9258 in the three-prime certificates modulo 29. -/
noncomputable def o29x9258 : Panels.Entry :=
  ⟨((-383,-194,70),(206,-367,110),(-10,-130,-415)),1,1,26⟩
/-- Rotation entry 9259 in the three-prime certificates modulo 29. -/
noncomputable def o29x9259 : Panels.Entry := ⟨((-287,190,-266),(190,385,70),(-266,70,337)),1,2,7⟩
/-- Rotation entry 9260 in the three-prime certificates modulo 29. -/
noncomputable def o29x9260 : Panels.Entry := ⟨((-415,-70,-110),(122,-79,-410),(-46,422,-95)),2,1,14⟩
/-- Rotation entry 9261 in the three-prime certificates modulo 29. -/
noncomputable def o29x9261 : Panels.Entry := ⟨((-383,-194,-70),(10,130,-415),(-206,367,110)),2,1,25⟩
/-- Rotation entry 9262 in the three-prime certificates modulo 29. -/
noncomputable def o29x9262 : Panels.Entry := ⟨((-65,130,410),(338,-241,130),(-266,-338,65)),2,1,27⟩
/-- Rotation entry 9263 in the three-prime certificates modulo 29. -/
noncomputable def o29x9263 : Panels.Entry := ⟨((-319,290,58),(242,305,-194),(170,110,385)),2,2,24⟩
/-- Rotation entry 9264 in the three-prime certificates modulo 29. -/
noncomputable def o29x9264 : Panels.Entry := ⟨((-95,46,422),(110,-415,70),(-410,-122,-79)),2,6,24⟩
/-- Rotation entry 9265 in the three-prime certificates modulo 29. -/
noncomputable def o29x9265 : Panels.Entry := ⟨((-305,110,-290),(194,385,-58),(-242,170,319)),3,2,1⟩
/-- Rotation entry 9266 in the three-prime certificates modulo 29. -/
noncomputable def o29x9266 : Panels.Entry := ⟨((-289,310,98),(298,305,-86),(130,-10,415)),3,2,15⟩
/-- Rotation entry 9267 in the three-prime certificates modulo 29. -/
noncomputable def o29x9267 : Panels.Entry := ⟨((-353,254,10),(-46,-47,-430),(250,350,-65)),3,4,26⟩
/-- Rotation entry 9268 in the three-prime certificates modulo 29. -/
noncomputable def o29x9268 : Panels.Entry :=
  ⟨((-305,-262,166),(10,-241,-362),(-310,250,-175)),3,6,21⟩
/-- Rotation entry 9269 in the three-prime certificates modulo 29. -/
noncomputable def o29x9269 : Panels.Entry := ⟨((-415,10,130),(86,-305,298),(-98,-310,-289)),4,2,8⟩
/-- Rotation entry 9270 in the three-prime certificates modulo 29. -/
noncomputable def o29x9270 : Panels.Entry := ⟨((-175,310,250),(362,10,241),(-166,-305,262)),4,2,17⟩
/-- Rotation entry 9271 in the three-prime certificates modulo 29. -/
noncomputable def o29x9271 : Panels.Entry := ⟨((-367,-110,-206),(194,70,-383),(-130,415,10)),4,2,19⟩
/-- Rotation entry 9272 in the three-prime certificates modulo 29. -/
noncomputable def o29x9272 : Panels.Entry :=
  ⟨((-385,-170,-110),(170,-143,-374),(-110,374,-193)),4,5,10⟩
/-- Rotation entry 9273 in the three-prime certificates modulo 29. -/
noncomputable def o29x9273 : Panels.Entry :=
  ⟨((-385,202,-14),(-70,-161,-398),(190,350,-175)),4,5,14⟩
/-- Rotation entry 9274 in the three-prime certificates modulo 29. -/
noncomputable def o29x9274 : Panels.Entry := ⟨((-145,238,334),(290,-191,262),(-290,-310,95)),4,5,30⟩
/-- Rotation entry 9275 in the three-prime certificates modulo 29. -/
noncomputable def o29x9275 : Panels.Entry := ⟨((-45,360,-240),(360,165,180),(-240,180,315)),0,0,11⟩
/-- Rotation entry 9276 in the three-prime certificates modulo 29. -/
noncomputable def o29x9276 : Panels.Entry := ⟨((-145,410,10),(290,110,-305),(290,95,310)),2,0,30⟩
/-- Rotation entry 9277 in the three-prime certificates modulo 29. -/
noncomputable def o29x9277 : Panels.Entry := ⟨((-95,110,410),(-310,-305,10),(-290,290,-145)),4,0,6⟩
/-- Rotation entry 9278 in the three-prime certificates modulo 29. -/
noncomputable def o29x9278 : Panels.Entry := ⟨((-175,362,166),(-310,-10,-305),(250,241,-262)),2,5,7⟩
/-- Rotation entry 9279 in the three-prime certificates modulo 29. -/
noncomputable def o29x9279 : Panels.Entry := ⟨((175,-14,398),(-190,-385,70),(-350,202,161)),2,5,8⟩
/-- Rotation entry 9280 in the three-prime certificates modulo 29. -/
noncomputable def o29x9280 : Panels.Entry := ⟨((95,394,-158),(290,58,319),(-310,175,250)),4,5,25⟩
/-- Rotation entry 9281 in the three-prime certificates modulo 29. -/
noncomputable def o29x9281 : Panels.Entry := ⟨((-95,-46,422),(410,-122,79),(-110,-415,-70)),4,5,26⟩
/-- Rotation entry 9282 in the three-prime certificates modulo 29. -/
noncomputable def o29x9282 : Panels.Entry := ⟨((-385,190,70),(70,266,-337),(190,287,266)),4,5,28⟩
/-- Rotation entry 9283 in the three-prime certificates modulo 29. -/
noncomputable def o29x9283 : Panels.Entry := ⟨((-435,0,0),(0,435,0),(0,0,435)),0,0,0⟩
/-- Rotation entry 9284 in the three-prime certificates modulo 29. -/
noncomputable def o29x9284 : Panels.Entry := ⟨((-261,-348,0),(0,0,-435),(-348,261,0)),0,1,0⟩
/-- Rotation entry 9285 in the three-prime certificates modulo 29. -/
noncomputable def o29x9285 : Panels.Entry :=
  ⟨((-165,-180,360),(360,-240,45),(-180,-315,-240)),0,0,17⟩
/-- Rotation entry 9286 in the three-prime certificates modulo 29. -/
noncomputable def o29x9286 : Panels.Entry :=
  ⟨((-165,-360,180),(180,-240,-315),(-360,45,-240)),0,0,19⟩
/-- Rotation entry 9287 in the three-prime certificates modulo 29. -/
noncomputable def o29x9287 : Panels.Entry := ⟨((-385,70,190),(110,415,70),(170,-110,385)),4,0,26⟩
/-- Rotation entry 9288 in the three-prime certificates modulo 29. -/
noncomputable def o29x9288 : Panels.Entry := ⟨((-219,360,108),(360,165,180),(108,180,-381)),0,2,11⟩
/-- Rotation entry 9289 in the three-prime certificates modulo 29. -/
noncomputable def o29x9289 : Panels.Entry := ⟨((-429,72,0),(-72,-429,0),(0,0,-435)),0,4,1⟩
/-- Rotation entry 9290 in the three-prime certificates modulo 29. -/
noncomputable def o29x9290 : Panels.Entry := ⟨((-315,288,84),(180,84,387),(-240,-315,180)),0,5,10⟩
/-- Rotation entry 9291 in the three-prime certificates modulo 29. -/
noncomputable def o29x9291 : Panels.Entry := ⟨((-315,240,180),(300,252,189),(0,-261,348)),0,6,21⟩
/-- Rotation entry 9292 in the three-prime certificates modulo 29. -/
noncomputable def o29x9292 : Panels.Entry :=
  ⟨((-271,178,290),(110,-305,290),(-322,-254,-145)),3,4,4⟩
/-- Rotation entry 9293 in the three-prime certificates modulo 29. -/
noncomputable def o29x9293 : Panels.Entry := ⟨((-289,-98,-310),(298,86,-305),(-130,415,-10)),3,4,20⟩
/-- Rotation entry 9294 in the three-prime certificates modulo 29. -/
noncomputable def o29x9294 : Panels.Entry := ⟨((-383,194,70),(206,367,110),(10,-130,415)),3,4,24⟩
/-- Rotation entry 9295 in the three-prime certificates modulo 29. -/
noncomputable def o29x9295 : Panels.Entry :=
  ⟨((-145,-290,290),(-238,-191,-310),(-334,262,95)),3,4,28⟩
/-- Rotation entry 9296 in the three-prime certificates modulo 29. -/
noncomputable def o29x9296 : Panels.Entry := ⟨((-305,254,-178),(110,322,271),(-290,-145,290)),4,5,9⟩
/-- Rotation entry 9297 in the three-prime certificates modulo 29. -/
noncomputable def o29x9297 : Panels.Entry := ⟨((45,360,240),(-240,-180,315),(-360,165,-180)),0,0,5⟩
/-- Rotation entry 9298 in the three-prime certificates modulo 29. -/
noncomputable def o29x9298 : Panels.Entry := ⟨((-145,-290,-290),(-58,319,-290),(-406,58,145)),4,4,0⟩
/-- Rotation entry 9299 in the three-prime certificates modulo 29. -/
noncomputable def o29x9299 : Panels.Entry :=
  ⟨((-145,-290,290),(290,-290,-145),(-290,-145,-290)),3,0,0⟩
/-- Rotation entry 9300 in the three-prime certificates modulo 29. -/
noncomputable def o29x9300 : Panels.Entry :=
  ⟨((-415,70,-110),(-110,-385,170),(70,-190,-385)),4,0,20⟩
/-- Rotation entry 9301 in the three-prime certificates modulo 29. -/
noncomputable def o29x9301 : Panels.Entry :=
  ⟨((-65,-338,266),(-130,-241,-338),(-410,130,65)),2,5,13⟩
/-- Rotation entry 9302 in the three-prime certificates modulo 29. -/
noncomputable def o29x9302 : Panels.Entry := ⟨((-165,360,-180),(360,45,-240),(180,240,315)),0,0,14⟩
/-- Rotation entry 9303 in the three-prime certificates modulo 29. -/
noncomputable def o29x9303 : Panels.Entry :=
  ⟨((-381,108,-180),(-180,-360,165),(108,-219,-360)),0,4,21⟩
/-- Rotation entry 9304 in the three-prime certificates modulo 29. -/
noncomputable def o29x9304 : Panels.Entry :=
  ⟨((-145,322,-254),(290,-110,-305),(290,271,178)),4,5,29⟩
/-- Rotation entry 9305 in the three-prime certificates modulo 29. -/
noncomputable def o29x9305 : Panels.Entry := ⟨((-145,58,406),(290,319,58),(290,-290,145)),4,6,0⟩
/-- Rotation entry 9306 in the three-prime certificates modulo 29. -/
noncomputable def o29x9306 : Panels.Entry := ⟨((145,410,-10),(290,-95,310),(-290,110,305)),4,0,29⟩
/-- Rotation entry 9307 in the three-prime certificates modulo 29. -/
noncomputable def o29x9307 : Panels.Entry := ⟨((-315,-180,240),(-288,84,-315),(-84,387,180)),0,4,25⟩
/-- Rotation entry 9308 in the three-prime certificates modulo 29. -/
noncomputable def o29x9308 : Panels.Entry := ⟨((45,240,360),(-360,-180,165),(-240,315,-180)),0,0,7⟩
/-- Rotation entry 9309 in the three-prime certificates modulo 29. -/
noncomputable def o29x9309 : Panels.Entry := ⟨((-95,418,74),(-110,49,-418),(410,110,-95)),2,5,26⟩
/-- Rotation entry 9310 in the three-prime certificates modulo 29. -/
noncomputable def o29x9310 : Panels.Entry :=
  ⟨((-315,-180,-240),(-84,387,-180),(-288,84,315)),0,4,26⟩
/-- Rotation entry 9311 in the three-prime certificates modulo 29. -/
noncomputable def o29x9311 : Panels.Entry := ⟨((-319,58,-290),(58,-406,-145),(290,145,-290)),4,1,0⟩
/-- Rotation entry 9312 in the three-prime certificates modulo 29. -/
noncomputable def o29x9312 : Panels.Entry := ⟨((-385,110,170),(190,70,385),(-70,-415,110)),1,0,5⟩
/-- Rotation entry 9313 in the three-prime certificates modulo 29. -/
noncomputable def o29x9313 : Panels.Entry := ⟨((-385,170,110),(70,-110,415),(-190,-385,-70)),1,0,7⟩
/-- Rotation entry 9314 in the three-prime certificates modulo 29. -/
noncomputable def o29x9314 : Panels.Entry := ⟨((-65,250,-350),(250,310,175),(-350,175,190)),1,0,10⟩
/-- Rotation entry 9315 in the three-prime certificates modulo 29. -/
noncomputable def o29x9315 : Panels.Entry := ⟨((-175,190,-350),(310,-175,-250),(250,350,65)),4,0,25⟩
/-- Rotation entry 9316 in the three-prime certificates modulo 29. -/
noncomputable def o29x9316 : Panels.Entry := ⟨((-353,46,250),(-10,-430,65),(-254,-47,-350)),1,1,9⟩
/-- Rotation entry 9317 in the three-prime certificates modulo 29. -/
noncomputable def o29x9317 : Panels.Entry := ⟨((-65,430,10),(-142,-31,410),(-406,-58,-145)),1,1,17⟩
/-- Rotation entry 9318 in the three-prime certificates modulo 29. -/
noncomputable def o29x9318 : Panels.Entry := ⟨((-305,310,10),(298,289,130),(-86,-98,415)),1,1,20⟩
/-- Rotation entry 9319 in the three-prime certificates modulo 29. -/
noncomputable def o29x9319 : Panels.Entry :=
  ⟨((-305,-110,-290),(194,-385,-58),(242,170,-319)),1,2,4⟩
/-- Rotation entry 9320 in the three-prime certificates modulo 29. -/
noncomputable def o29x9320 : Panels.Entry :=
  ⟨((-305,-290,-110),(254,-145,-322),(-178,290,-271)),1,3,3⟩
/-- Rotation entry 9321 in the three-prime certificates modulo 29. -/
noncomputable def o29x9321 : Panels.Entry := ⟨((-95,310,-290),(334,238,145),(-262,191,290)),1,4,1⟩
/-- Rotation entry 9322 in the three-prime certificates modulo 29. -/
noncomputable def o29x9322 : Panels.Entry := ⟨((-241,338,-130),(338,266,65),(-130,65,410)),1,4,9⟩
/-- Rotation entry 9323 in the three-prime certificates modulo 29. -/
noncomputable def o29x9323 : Panels.Entry :=
  ⟨((-193,374,110),(-110,-170,385),(-374,-143,-170)),1,4,15⟩
/-- Rotation entry 9324 in the three-prime certificates modulo 29. -/
noncomputable def o29x9324 : Panels.Entry := ⟨((47,350,-254),(46,250,353),(-430,65,10)),2,2,25⟩
/-- Rotation entry 9325 in the three-prime certificates modulo 29. -/
noncomputable def o29x9325 : Panels.Entry := ⟨((-145,290,-290),(238,310,191),(-334,95,262)),2,3,26⟩
/-- Rotation entry 9326 in the three-prime certificates modulo 29. -/
noncomputable def o29x9326 : Panels.Entry := ⟨((-305,290,-110),(242,319,170),(-194,-58,385)),3,4,3⟩
/-- Rotation entry 9327 in the three-prime certificates modulo 29. -/
noncomputable def o29x9327 : Panels.Entry := ⟨((-257,26,-350),(326,-143,-250),(130,410,-65)),3,4,12⟩
/-- Rotation entry 9328 in the three-prime certificates modulo 29. -/
noncomputable def o29x9328 : Panels.Entry :=
  ⟨((-367,-194,-130),(-110,-70,415),(-206,383,10)),3,4,27⟩
/-- Rotation entry 9329 in the three-prime certificates modulo 29. -/
noncomputable def o29x9329 : Panels.Entry :=
  ⟨((-319,-58,-290),(-58,-406,145),(290,-145,-290)),2,4,0⟩
/-- Rotation entry 9330 in the three-prime certificates modulo 29. -/
noncomputable def o29x9330 : Panels.Entry :=
  ⟨((-315,180,-240),(-240,-360,45),(180,-165,-360)),0,0,24⟩
/-- Rotation entry 9331 in the three-prime certificates modulo 29. -/
noncomputable def o29x9331 : Panels.Entry := ⟨((-415,130,-10),(-130,-410,65),(-10,-65,-430)),3,0,12⟩
/-- Rotation entry 9332 in the three-prime certificates modulo 29. -/
noncomputable def o29x9332 : Panels.Entry :=
  ⟨((-175,190,350),(-250,-350,65),(-310,175,-250)),3,0,26⟩
/-- Rotation entry 9333 in the three-prime certificates modulo 29. -/
noncomputable def o29x9333 : Panels.Entry := ⟨((-261,0,-348),(252,300,-189),(-240,315,180)),0,2,8⟩
/-- Rotation entry 9334 in the three-prime certificates modulo 29. -/
noncomputable def o29x9334 : Panels.Entry :=
  ⟨((-387,180,-84),(-180,-240,315),(-84,-315,-288)),0,3,13⟩
/-- Rotation entry 9335 in the three-prime certificates modulo 29. -/
noncomputable def o29x9335 : Panels.Entry :=
  ⟨((-385,170,-110),(-194,-242,305),(-58,-319,-290)),2,1,8⟩
/-- Rotation entry 9336 in the three-prime certificates modulo 29. -/
noncomputable def o29x9336 : Panels.Entry := ⟨((-145,-10,-410),(58,430,-31),(-406,65,142)),2,2,29⟩
/-- Rotation entry 9337 in the three-prime certificates modulo 29. -/
noncomputable def o29x9337 : Panels.Entry := ⟨((65,430,-10),(-250,46,353),(-350,47,-254)),3,5,15⟩
/-- Rotation entry 9338 in the three-prime certificates modulo 29. -/
noncomputable def o29x9338 : Panels.Entry := ⟨((145,58,-406),(290,290,145),(-290,319,-58)),2,5,0⟩
/-- Rotation entry 9339 in the three-prime certificates modulo 29. -/
noncomputable def o29x9339 : Panels.Entry := ⟨((-319,-290,-58),(-58,145,-406),(-290,290,145)),3,3,0⟩
/-- Rotation entry 9340 in the three-prime certificates modulo 29. -/
noncomputable def o29x9340 : Panels.Entry := ⟨((145,290,-290),(406,-145,58),(58,290,319)),3,2,0⟩
/-- Rotation entry 9341 in the three-prime certificates modulo 29. -/
noncomputable def o29x9341 : Panels.Entry := ⟨((175,310,-250),(-166,305,262),(-362,10,-241)),2,2,15⟩
/-- Rotation entry 9342 in the three-prime certificates modulo 29. -/
noncomputable def o29x9342 : Panels.Entry :=
  ⟨((-143,326,250),(-410,-130,-65),(-26,257,-350)),3,1,20⟩
/-- Rotation entry 9343 in the three-prime certificates modulo 29. -/
noncomputable def o29x9343 : Panels.Entry := ⟨((-385,14,202),(-190,-175,-350),(70,-398,161)),2,5,15⟩
/-- Rotation entry 9344 in the three-prime certificates modulo 29. -/
noncomputable def o29x9344 : Panels.Entry := ⟨((-415,-130,-10),(10,-65,430),(130,-410,-65)),1,0,6⟩
/-- Rotation entry 9345 in the three-prime certificates modulo 29. -/
noncomputable def o29x9345 : Panels.Entry := ⟨((-95,-410,-110),(310,10,-305),(-290,145,-290)),1,0,8⟩
/-- Rotation entry 9346 in the three-prime certificates modulo 29. -/
noncomputable def o29x9346 : Panels.Entry := ⟨((3,180,-396),(396,-165,-72),(180,360,165)),0,2,22⟩
/-- Rotation entry 9347 in the three-prime certificates modulo 29. -/
noncomputable def o29x9347 : Panels.Entry := ⟨((-367,194,-130),(-110,70,415),(206,383,-10)),1,1,21⟩
/-- Rotation entry 9348 in the three-prime certificates modulo 29. -/
noncomputable def o29x9348 : Panels.Entry :=
  ⟨((-143,-170,-374),(170,-385,110),(374,110,-193)),1,2,21⟩
/-- Rotation entry 9349 in the three-prime certificates modulo 29. -/
noncomputable def o29x9349 : Panels.Entry :=
  ⟨((-305,-194,-242),(110,-385,170),(290,-58,-319)),1,5,13⟩
/-- Rotation entry 9350 in the three-prime certificates modulo 29. -/
noncomputable def o29x9350 : Panels.Entry :=
  ⟨((-385,70,-190),(-202,-161,350),(14,-398,-175)),3,1,25⟩
/-- Rotation entry 9351 in the three-prime certificates modulo 29. -/
noncomputable def o29x9351 : Panels.Entry := ⟨((-95,110,-410),(422,70,-79),(46,-415,-122)),3,2,5⟩
/-- Rotation entry 9352 in the three-prime certificates modulo 29. -/
noncomputable def o29x9352 : Panels.Entry := ⟨((65,10,-430),(406,-145,58),(-142,-410,-31)),3,2,20⟩
/-- Rotation entry 9353 in the three-prime certificates modulo 29. -/
noncomputable def o29x9353 : Panels.Entry :=
  ⟨((-241,-362,-10),(262,-166,-305),(-250,175,-310)),3,4,6⟩
/-- Rotation entry 9354 in the three-prime certificates modulo 29. -/
noncomputable def o29x9354 : Panels.Entry := ⟨((65,130,-410),(338,241,130),(-266,338,65)),4,4,21⟩
/-- Rotation entry 9355 in the three-prime certificates modulo 29. -/
noncomputable def o29x9355 : Panels.Entry :=
  ⟨((-95,-334,-262),(290,145,-290),(-310,238,-191)),4,5,15⟩
/-- Rotation entry 9356 in the three-prime certificates modulo 29. -/
noncomputable def o29x9356 : Panels.Entry :=
  ⟨((-175,-386,-98),(350,-98,-239),(-190,175,-350)),4,5,17⟩
/-- Rotation entry 9357 in the three-prime certificates modulo 29. -/
noncomputable def o29x9357 : Panels.Entry := ⟨((165,180,-360),(396,-3,180),(-72,396,165)),0,4,17⟩
/-- Rotation entry 9358 in the three-prime certificates modulo 29. -/
noncomputable def o29x9358 : Panels.Entry := ⟨((-65,350,-250),(250,-175,-310),(350,190,175)),4,0,5⟩
/-- Rotation entry 9359 in the three-prime certificates modulo 29. -/
noncomputable def o29x9359 : Panels.Entry := ⟨((-95,310,290),(-110,-305,290),(-410,10,-145)),2,0,1⟩
/-- Rotation entry 9360 in the three-prime certificates modulo 29. -/
noncomputable def o29x9360 : Panels.Entry := ⟨((65,-130,-410),(430,10,65),(10,415,-130)),2,0,27⟩
/-- Rotation entry 9361 in the three-prime certificates modulo 29. -/
noncomputable def o29x9361 : Panels.Entry := ⟨((-45,360,240),(-144,-240,333),(-408,45,-144)),0,2,12⟩
/-- Rotation entry 9362 in the three-prime certificates modulo 29. -/
noncomputable def o29x9362 : Panels.Entry :=
  ⟨((-145,290,290),(-334,-262,95),(-238,191,-310)),1,1,22⟩
/-- Rotation entry 9363 in the three-prime certificates modulo 29. -/
noncomputable def o29x9363 : Panels.Entry := ⟨((-95,410,110),(-422,-79,-70),(46,122,-415)),4,4,9⟩
/-- Rotation entry 9364 in the three-prime certificates modulo 29. -/
noncomputable def o29x9364 : Panels.Entry := ⟨((-415,70,110),(110,385,170),(70,-190,385)),3,0,19⟩
/-- Rotation entry 9365 in the three-prime certificates modulo 29. -/
noncomputable def o29x9365 : Panels.Entry := ⟨((-243,-360,24),(24,-45,-432),(-360,240,-45)),0,3,17⟩
/-- Rotation entry 9366 in the three-prime certificates modulo 29. -/
noncomputable def o29x9366 : Panels.Entry := ⟨((-319,170,242),(290,110,305),(-58,-385,194)),1,3,29⟩
/-- Rotation entry 9367 in the three-prime certificates modulo 29. -/
noncomputable def o29x9367 : Panels.Entry :=
  ⟨((-319,242,170),(58,-194,385),(-290,-305,-110)),1,4,30⟩
/-- Rotation entry 9368 in the three-prime certificates modulo 29. -/
noncomputable def o29x9368 : Panels.Entry := ⟨((-385,110,-170),(194,305,-242),(-58,290,319)),2,3,6⟩
/-- Rotation entry 9369 in the three-prime certificates modulo 29. -/
noncomputable def o29x9369 : Panels.Entry :=
  ⟨((-175,-310,250),(58,-290,-319),(-394,95,-158)),2,3,15⟩
/-- Rotation entry 9370 in the three-prime certificates modulo 29. -/
noncomputable def o29x9370 : Panels.Entry := ⟨((-145,-410,-10),(-58,10,431),(-406,145,-58)),3,2,30⟩
/-- Rotation entry 9371 in the three-prime certificates modulo 29. -/
noncomputable def o29x9371 : Panels.Entry :=
  ⟨((-305,-10,310),(262,-241,250),(-166,-362,-175)),3,4,16⟩
/-- Rotation entry 9372 in the three-prime certificates modulo 29. -/
noncomputable def o29x9372 : Panels.Entry :=
  ⟨((-271,-110,322),(-178,-305,-254),(-290,290,-145)),4,2,13⟩
/-- Rotation entry 9373 in the three-prime certificates modulo 29. -/
noncomputable def o29x9373 : Panels.Entry :=
  ⟨((-175,-398,-14),(190,-70,-385),(-350,161,-202)),4,5,12⟩
/-- Rotation entry 9374 in the three-prime certificates modulo 29. -/
noncomputable def o29x9374 : Panels.Entry :=
  ⟨((-145,-254,-322),(290,-305,110),(-290,-178,271)),3,5,29⟩
/-- Rotation entry 9375 in the three-prime certificates modulo 29. -/
noncomputable def o29x9375 : Panels.Entry :=
  ⟨((-385,-110,-170),(-70,415,-110),(-190,70,385)),4,0,12⟩
/-- Rotation entry 9376 in the three-prime certificates modulo 29. -/
noncomputable def o29x9376 : Panels.Entry := ⟨((-435,0,0),(0,72,-429),(0,429,72)),0,5,30⟩
/-- Rotation entry 9377 in the three-prime certificates modulo 29. -/
noncomputable def o29x9377 : Panels.Entry := ⟨((-315,84,288),(180,387,84),(240,-180,315)),0,6,12⟩
/-- Rotation entry 9378 in the three-prime certificates modulo 29. -/
noncomputable def o29x9378 : Panels.Entry :=
  ⟨((-305,-254,178),(290,-145,290),(110,-322,-271)),1,5,8⟩
/-- Rotation entry 9379 in the three-prime certificates modulo 29. -/
noncomputable def o29x9379 : Panels.Entry := ⟨((-415,122,-46),(110,410,95),(-70,-79,422)),1,6,18⟩
/-- Rotation entry 9380 in the three-prime certificates modulo 29. -/
noncomputable def o29x9380 : Panels.Entry := ⟨((-95,-410,110),(46,-122,-415),(-422,79,-70)),2,1,7⟩
/-- Rotation entry 9381 in the three-prime certificates modulo 29. -/
noncomputable def o29x9381 : Panels.Entry := ⟨((-289,98,310),(130,415,-10),(298,-86,305)),2,1,13⟩
/-- Rotation entry 9382 in the three-prime certificates modulo 29. -/
noncomputable def o29x9382 : Panels.Entry := ⟨((-367,194,130),(206,383,10),(110,-70,415)),2,1,22⟩
/-- Rotation entry 9383 in the three-prime certificates modulo 29. -/
noncomputable def o29x9383 : Panels.Entry := ⟨((-431,58,-10),(58,406,-145),(10,145,410)),2,4,2⟩
/-- Rotation entry 9384 in the three-prime certificates modulo 29. -/
noncomputable def o29x9384 : Panels.Entry := ⟨((-95,-310,290),(262,191,290),(-334,238,145)),4,1,4⟩
/-- Rotation entry 9385 in the three-prime certificates modulo 29. -/
noncomputable def o29x9385 : Panels.Entry := ⟨((-143,-250,326),(410,-65,130),(26,-350,-257)),4,2,16⟩
/-- Rotation entry 9386 in the three-prime certificates modulo 29. -/
noncomputable def o29x9386 : Panels.Entry := ⟨((-31,-410,142),(58,-145,-406),(-430,10,-65)),4,2,21⟩
/-- Rotation entry 9387 in the three-prime certificates modulo 29. -/
noncomputable def o29x9387 : Panels.Entry := ⟨((-175,-350,190),(386,-98,175),(98,-239,-350)),4,4,22⟩
/-- Rotation entry 9388 in the three-prime certificates modulo 29. -/
noncomputable def o29x9388 : Panels.Entry := ⟨((165,360,-180),(360,-219,-108),(180,108,381)),0,6,19⟩
/-- Rotation entry 9389 in the three-prime certificates modulo 29. -/
noncomputable def o29x9389 : Panels.Entry := ⟨((-79,410,-122),(70,-110,-415),(422,95,46)),2,2,8⟩
/-- Rotation entry 9390 in the three-prime certificates modulo 29. -/
noncomputable def o29x9390 : Panels.Entry := ⟨((-49,110,418),(-418,95,-74),(110,410,-95)),2,2,17⟩
/-- Rotation entry 9391 in the three-prime certificates modulo 29. -/
noncomputable def o29x9391 : Panels.Entry := ⟨((175,190,350),(14,-385,202),(-398,70,161)),2,2,23⟩
/-- Rotation entry 9392 in the three-prime certificates modulo 29. -/
noncomputable def o29x9392 : Panels.Entry := ⟨((271,322,110),(290,-145,-290),(178,-254,305)),2,4,17⟩
/-- Rotation entry 9393 in the three-prime certificates modulo 29. -/
noncomputable def o29x9393 : Panels.Entry := ⟨((-175,394,-58),(-250,-158,-319),(310,95,-290)),3,5,1⟩
/-- Rotation entry 9394 in the three-prime certificates modulo 29. -/
noncomputable def o29x9394 : Panels.Entry := ⟨((191,310,238),(290,-290,145),(-262,-95,334)),4,2,6⟩
/-- Rotation entry 9395 in the three-prime certificates modulo 29. -/
noncomputable def o29x9395 : Panels.Entry := ⟨((305,310,10),(298,-289,-130),(86,-98,415)),4,4,13⟩
/-- Rotation entry 9396 in the three-prime certificates modulo 29. -/
noncomputable def o29x9396 : Panels.Entry :=
  ⟨((-145,334,238),(-290,-262,191),(-290,95,-310)),4,6,29⟩
/-- Rotation entry 9397 in the three-prime certificates modulo 29. -/
noncomputable def o29x9397 : Panels.Entry := ⟨((-145,10,410),(-406,-65,-142),(-58,430,-31)),3,3,29⟩
/-- Rotation entry 9398 in the three-prime certificates modulo 29. -/
noncomputable def o29x9398 : Panels.Entry := ⟨((-175,386,-98),(350,98,-239),(190,175,350)),2,6,15⟩
/-- Rotation entry 9399 in the three-prime certificates modulo 29. -/
noncomputable def o29x9399 : Panels.Entry :=
  ⟨((-193,374,-110),(-110,-170,-385),(374,143,-170)),2,4,16⟩
/-- Rotation entry 9400 in the three-prime certificates modulo 29. -/
noncomputable def o29x9400 : Panels.Entry := ⟨((-65,250,350),(-410,-143,26),(130,-326,257)),2,5,9⟩
/-- Rotation entry 9401 in the three-prime certificates modulo 29. -/
noncomputable def o29x9401 : Panels.Entry := ⟨((95,394,158),(310,-175,250),(-290,-58,319)),3,6,26⟩
/-- Rotation entry 9402 in the three-prime certificates modulo 29. -/
noncomputable def o29x9402 : Panels.Entry := ⟨((305,-86,298),(310,98,-289),(-10,415,130)),4,6,21⟩
/-- Rotation entry 9403 in the three-prime certificates modulo 29. -/
noncomputable def o29x9403 : Panels.Entry := ⟨((79,410,122),(422,-95,46),(-70,-110,415)),4,2,10⟩
/-- Rotation entry 9404 in the three-prime certificates modulo 29. -/
noncomputable def o29x9404 : Panels.Entry := ⟨((65,130,-410),(-250,-326,-143),(-350,257,26)),4,5,21⟩
/-- Rotation entry 9405 in the three-prime certificates modulo 29. -/
noncomputable def o29x9405 : Panels.Entry :=
  ⟨((-305,290,110),(-242,-319,170),(-194,-58,-385)),4,4,2⟩
/-- Rotation entry 9406 in the three-prime certificates modulo 29. -/
noncomputable def o29x9406 : Panels.Entry := ⟨((385,170,110),(-194,242,305),(-58,319,-290)),4,4,10⟩
/-- Rotation entry 9407 in the three-prime certificates modulo 29. -/
noncomputable def o29x9407 : Panels.Entry := ⟨((-161,70,398),(-350,190,-175),(202,385,14)),2,3,11⟩
/-- Rotation entry 9408 in the three-prime certificates modulo 29. -/
noncomputable def o29x9408 : Panels.Entry :=
  ⟨((-145,254,322),(-290,178,-271),(-290,-305,110)),2,5,29⟩
/-- Rotation entry 9409 in the three-prime certificates modulo 29. -/
noncomputable def o29x9409 : Panels.Entry := ⟨((-95,-110,410),(-46,-415,-122),(-422,70,-79)),2,3,12⟩
/-- Rotation entry 9410 in the three-prime certificates modulo 29. -/
noncomputable def o29x9410 : Panels.Entry := ⟨((243,360,24),(360,-240,-45),(24,-45,432)),0,2,18⟩
/-- Rotation entry 9411 in the three-prime certificates modulo 29. -/
noncomputable def o29x9411 : Panels.Entry := ⟨((-189,300,252),(-348,0,-261),(180,315,-240)),0,3,18⟩
/-- Rotation entry 9412 in the three-prime certificates modulo 29. -/
noncomputable def o29x9412 : Panels.Entry := ⟨((315,300,0),(180,-189,348),(-240,252,261)),0,5,1⟩
/-- Rotation entry 9413 in the three-prime certificates modulo 29. -/
noncomputable def o29x9413 : Panels.Entry := ⟨((257,350,-26),(326,-250,-143),(130,-65,410)),2,3,10⟩
/-- Rotation entry 9414 in the three-prime certificates modulo 29. -/
noncomputable def o29x9414 : Panels.Entry := ⟨((-65,410,130),(-338,-130,241),(-266,65,-338)),3,2,24⟩
/-- Rotation entry 9415 in the three-prime certificates modulo 29. -/
noncomputable def o29x9415 : Panels.Entry :=
  ⟨((-143,410,-26),(-250,-65,350),(-326,-130,-257)),3,3,21⟩
/-- Rotation entry 9416 in the three-prime certificates modulo 29. -/
noncomputable def o29x9416 : Panels.Entry := ⟨((385,194,58),(-170,242,319),(-110,305,-290)),3,6,4⟩
/-- Rotation entry 9417 in the three-prime certificates modulo 29. -/
noncomputable def o29x9417 : Panels.Entry := ⟨((-257,350,26),(-130,-65,-410),(326,250,-143)),4,3,8⟩
/-- Rotation entry 9418 in the three-prime certificates modulo 29. -/
noncomputable def o29x9418 : Panels.Entry := ⟨((243,-24,-360),(360,45,240),(-24,432,-45)),0,4,13⟩
/-- Rotation entry 9419 in the three-prime certificates modulo 29. -/
noncomputable def o29x9419 : Panels.Entry := ⟨((-191,310,-238),(262,-95,-334),(290,290,145)),2,2,12⟩
/-- Rotation entry 9420 in the three-prime certificates modulo 29. -/
noncomputable def o29x9420 : Panels.Entry := ⟨((305,-110,-290),(-178,271,-290),(254,322,145)),4,1,1⟩
/-- Rotation entry 9421 in the three-prime certificates modulo 29. -/
noncomputable def o29x9421 : Panels.Entry := ⟨((-47,350,-254),(46,-250,-353),(-430,-65,-10)),3,3,24⟩
/-- Rotation entry 9422 in the three-prime certificates modulo 29. -/
noncomputable def o29x9422 : Panels.Entry := ⟨((31,-142,-410),(58,-406,145),(430,65,10)),3,1,24⟩
/-- Rotation entry 9423 in the three-prime certificates modulo 29. -/
noncomputable def o29x9423 : Panels.Entry := ⟨((95,418,74),(410,-110,95),(-110,-49,418)),3,5,23⟩
/-- Rotation entry 9424 in the three-prime certificates modulo 29. -/
noncomputable def o29x9424 : Panels.Entry := ⟨((51,0,-432),(432,0,51),(0,435,0)),0,2,2⟩
/-- Rotation entry 9425 in the three-prime certificates modulo 29. -/
noncomputable def o29x9425 : Panels.Entry := ⟨((-315,84,-288),(240,-180,-315),(180,387,-84)),0,5,11⟩
/-- Rotation entry 9426 in the three-prime certificates modulo 29. -/
noncomputable def o29x9426 : Panels.Entry := ⟨((45,408,144),(240,-144,333),(-360,-45,240)),0,5,14⟩
/-- Rotation entry 9427 in the three-prime certificates modulo 29. -/
noncomputable def o29x9427 : Panels.Entry := ⟨((-385,194,58),(-170,-242,-319),(110,305,-290)),2,6,1⟩
/-- Rotation entry 9428 in the three-prime certificates modulo 29. -/
noncomputable def o29x9428 : Panels.Entry :=
  ⟨((-239,350,-98),(-350,-190,175),(-98,-175,-386)),3,3,6⟩
/-- Rotation entry 9429 in the three-prime certificates modulo 29. -/
noncomputable def o29x9429 : Panels.Entry := ⟨((-175,166,-362),(-250,262,241),(310,305,-10)),4,5,6⟩
/-- Rotation entry 9430 in the three-prime certificates modulo 29. -/
noncomputable def o29x9430 : Panels.Entry :=
  ⟨((-381,180,-108),(-108,-360,-219),(180,165,-360)),0,2,26⟩
/-- Rotation entry 9431 in the three-prime certificates modulo 29. -/
noncomputable def o29x9431 : Panels.Entry :=
  ⟨((-165,180,360),(-180,-381,108),(-360,108,-219)),0,6,15⟩
/-- Rotation entry 9432 in the three-prime certificates modulo 29. -/
noncomputable def o29x9432 : Panels.Entry :=
  ⟨((-261,252,-240),(-348,-189,180),(0,-300,-315)),0,1,30⟩
/-- Rotation entry 9433 in the three-prime certificates modulo 29. -/
noncomputable def o29x9433 : Panels.Entry := ⟨((-387,180,84),(-180,-240,-315),(84,315,-288)),0,2,14⟩
/-- Rotation entry 9434 in the three-prime certificates modulo 29. -/
noncomputable def o29x9434 : Panels.Entry := ⟨((-315,300,0),(-180,-189,348),(-240,-252,-261)),0,5,4⟩
/-- Rotation entry 9435 in the three-prime certificates modulo 29. -/
noncomputable def o29x9435 : Panels.Entry := ⟨((-315,180,240),(-300,-189,-252),(0,348,-261)),0,5,23⟩
/-- Rotation entry 9436 in the three-prime certificates modulo 29. -/
noncomputable def o29x9436 : Panels.Entry := ⟨((161,398,70),(350,-175,190),(202,-14,-385)),2,1,9⟩
/-- Rotation entry 9437 in the three-prime certificates modulo 29. -/
noncomputable def o29x9437 : Panels.Entry := ⟨((31,430,-58),(410,-10,145),(-142,65,406)),2,3,1⟩
/-- Rotation entry 9438 in the three-prime certificates modulo 29. -/
noncomputable def o29x9438 : Panels.Entry := ⟨((145,406,-58),(10,58,431),(-410,145,-10)),2,6,3⟩
/-- Rotation entry 9439 in the three-prime certificates modulo 29. -/
noncomputable def o29x9439 : Panels.Entry := ⟨((175,362,166),(-310,10,305),(-250,241,-262)),3,5,10⟩
/-- Rotation entry 9440 in the three-prime certificates modulo 29. -/
noncomputable def o29x9440 : Panels.Entry :=
  ⟨((-305,242,194),(-290,-319,-58),(-110,170,-385)),4,6,18⟩
/-- Rotation entry 9441 in the three-prime certificates modulo 29. -/
noncomputable def o29x9441 : Panels.Entry := ⟨((-45,240,360),(-432,-45,-24),(-24,360,-243)),0,3,10⟩
/-- Rotation entry 9442 in the three-prime certificates modulo 29. -/
noncomputable def o29x9442 : Panels.Entry :=
  ⟨((-415,-10,130),(-110,-206,-367),(-70,383,-194)),2,6,10⟩
/-- Rotation entry 9443 in the three-prime certificates modulo 29. -/
noncomputable def o29x9443 : Panels.Entry :=
  ⟨((-175,250,-310),(-394,-158,95),(58,-319,-290)),3,4,13⟩
/-- Rotation entry 9444 in the three-prime certificates modulo 29. -/
noncomputable def o29x9444 : Panels.Entry := ⟨((161,350,202),(398,-175,-14),(-70,-190,385)),2,3,14⟩
/-- Rotation entry 9445 in the three-prime certificates modulo 29. -/
noncomputable def o29x9445 : Panels.Entry := ⟨((-385,58,194),(170,319,242),(-110,290,-305)),3,5,2⟩
/-- Rotation entry 9446 in the three-prime certificates modulo 29. -/
noncomputable def o29x9446 : Panels.Entry := ⟨((145,-58,-406),(410,31,142),(-10,430,-65)),4,6,8⟩
/-- Rotation entry 9447 in the three-prime certificates modulo 29. -/
noncomputable def o29x9447 : Panels.Entry :=
  ⟨((-415,-86,98),(-10,-305,-310),(-130,298,-289)),3,6,23⟩
/-- Rotation entry 9448 in the three-prime certificates modulo 29. -/
noncomputable def o29x9448 : Panels.Entry := ⟨((353,46,-250),(-10,430,65),(-254,47,-350)),3,4,7⟩
/-- Rotation entry 9449 in the three-prime certificates modulo 29. -/
noncomputable def o29x9449 : Panels.Entry :=
  ⟨((-219,108,360),(-360,-180,-165),(-108,381,-180)),0,1,8⟩
/-- Rotation entry 9450 in the three-prime certificates modulo 29. -/
noncomputable def o29x9450 : Panels.Entry := ⟨((145,406,58),(290,-58,-319),(290,-145,290)),1,5,0⟩
/-- Rotation entry 9451 in the three-prime certificates modulo 29. -/
noncomputable def o29x9451 : Panels.Entry :=
  ⟨((-385,-70,190),(-170,-110,-385),(-110,415,-70)),2,0,24⟩
/-- Rotation entry 9452 in the three-prime certificates modulo 29. -/
noncomputable def o29x9452 : Panels.Entry := ⟨((-145,410,-10),(58,10,-431),(406,145,58)),1,2,29⟩
/-- Rotation entry 9453 in the three-prime certificates modulo 29. -/
noncomputable def o29x9453 : Panels.Entry :=
  ⟨((-193,110,374),(-374,-170,-143),(-110,385,-170)),1,3,13⟩
/-- Rotation entry 9454 in the three-prime certificates modulo 29. -/
noncomputable def o29x9454 : Panels.Entry := ⟨((-319,158,250),(-290,-95,-310),(58,394,-175)),2,1,30⟩
/-- Rotation entry 9455 in the three-prime certificates modulo 29. -/
noncomputable def o29x9455 : Panels.Entry := ⟨((-257,350,-26),(-326,-250,-143),(130,65,-410)),3,2,7⟩
/-- Rotation entry 9456 in the three-prime certificates modulo 29. -/
noncomputable def o29x9456 : Panels.Entry := ⟨((-353,254,-10),(-250,-350,-65),(46,47,-430)),4,4,25⟩
/-- Rotation entry 9457 in the three-prime certificates modulo 29. -/
noncomputable def o29x9457 : Panels.Entry := ⟨((305,110,290),(10,-410,145),(-310,95,290)),1,0,4⟩
/-- Rotation entry 9458 in the three-prime certificates modulo 29. -/
noncomputable def o29x9458 : Panels.Entry :=
  ⟨((-305,242,-194),(110,-170,-385),(-290,-319,58)),3,5,17⟩
/-- Rotation entry 9459 in the three-prime certificates modulo 29. -/
noncomputable def o29x9459 : Panels.Entry := ⟨((-45,240,-360),(-408,-144,-45),(-144,333,240)),0,1,9⟩
/-- Rotation entry 9460 in the three-prime certificates modulo 29. -/
noncomputable def o29x9460 : Panels.Entry := ⟨((95,310,-290),(262,191,290),(-334,238,145)),4,1,4⟩
/-- Rotation entry 9461 in the three-prime certificates modulo 29. -/
noncomputable def o29x9461 : Panels.Entry := ⟨((175,350,190),(398,-161,-70),(-14,-202,385)),3,1,21⟩
/-- Rotation entry 9462 in the three-prime certificates modulo 29. -/
noncomputable def o29x9462 : Panels.Entry := ⟨((95,310,290),(262,191,-290),(334,-238,145)),3,1,4⟩
/-- Rotation entry 9463 in the three-prime certificates modulo 29. -/
noncomputable def o29x9463 : Panels.Entry := ⟨((337,-266,70),(266,287,-190),(-70,-190,-385)),1,4,13⟩
/-- Rotation entry 9464 in the three-prime certificates modulo 29. -/
noncomputable def o29x9464 : Panels.Entry := ⟨((-161,-398,-70),(-202,14,385),(350,-175,190)),2,1,9⟩
/-- Rotation entry 9465 in the three-prime certificates modulo 29. -/
noncomputable def o29x9465 : Panels.Entry := ⟨((319,-290,-58),(250,310,-175),(-158,-95,-394)),2,2,9⟩
/-- Rotation entry 9466 in the three-prime certificates modulo 29. -/
noncomputable def o29x9466 : Panels.Entry := ⟨((95,-310,-290),(334,238,-145),(262,-191,290)),2,4,1⟩
/-- Rotation entry 9467 in the three-prime certificates modulo 29. -/
noncomputable def o29x9467 : Panels.Entry := ⟨((-289,-298,130),(98,86,415),(310,-305,-10)),2,4,12⟩
/-- Rotation entry 9468 in the three-prime certificates modulo 29. -/
noncomputable def o29x9468 : Panels.Entry :=
  ⟨((337,-266,-70),(70,190,-385),(-266,-287,-190)),2,4,14⟩
/-- Rotation entry 9469 in the three-prime certificates modulo 29. -/
noncomputable def o29x9469 : Panels.Entry := ⟨((95,-262,334),(-310,191,238),(290,290,145)),2,5,19⟩
/-- Rotation entry 9470 in the three-prime certificates modulo 29. -/
noncomputable def o29x9470 : Panels.Entry := ⟨((415,46,122),(110,95,-410),(70,-422,-79)),2,6,19⟩
/-- Rotation entry 9471 in the three-prime certificates modulo 29. -/
noncomputable def o29x9471 : Panels.Entry := ⟨((31,-430,58),(-142,-65,-406),(-410,-10,145)),3,2,4⟩
/-- Rotation entry 9472 in the three-prime certificates modulo 29. -/
noncomputable def o29x9472 : Panels.Entry := ⟨((-175,-350,-190),(-386,98,175),(98,-239,350)),3,4,21⟩
/-- Rotation entry 9473 in the three-prime certificates modulo 29. -/
noncomputable def o29x9473 : Panels.Entry := ⟨((145,-58,406),(410,31,-142),(10,-430,-65)),3,5,7⟩
/-- Rotation entry 9474 in the three-prime certificates modulo 29. -/
noncomputable def o29x9474 : Panels.Entry := ⟨((31,-430,-58),(142,65,-406),(-410,-10,-145)),4,3,4⟩
/-- Rotation entry 9475 in the three-prime certificates modulo 29. -/
noncomputable def o29x9475 : Panels.Entry := ⟨((241,130,338),(338,65,-266),(130,-410,65)),2,2,5⟩
/-- Rotation entry 9476 in the three-prime certificates modulo 29. -/
noncomputable def o29x9476 : Panels.Entry := ⟨((-145,-406,58),(-10,65,430),(410,-142,31)),2,6,5⟩
/-- Rotation entry 9477 in the three-prime certificates modulo 29. -/
noncomputable def o29x9477 : Panels.Entry :=
  ⟨((305,-298,-86),(-310,-289,-98),(-10,-130,415)),2,6,25⟩
/-- Rotation entry 9478 in the three-prime certificates modulo 29. -/
noncomputable def o29x9478 : Panels.Entry := ⟨((-65,-350,250),(10,-254,-353),(-430,47,-46)),1,6,12⟩
/-- Rotation entry 9479 in the three-prime certificates modulo 29. -/
noncomputable def o29x9479 : Panels.Entry := ⟨((-385,-110,170),(58,290,319),(194,-305,242)),3,2,11⟩
/-- Rotation entry 9480 in the three-prime certificates modulo 29. -/
noncomputable def o29x9480 : Panels.Entry := ⟨((-65,-430,-10),(130,-10,-415),(-410,65,-130)),4,0,16⟩
/-- Rotation entry 9481 in the three-prime certificates modulo 29. -/
noncomputable def o29x9481 : Panels.Entry :=
  ⟨((145,-290,-290),(-10,305,-310),(-410,-110,-95)),1,0,25⟩
/-- Rotation entry 9482 in the three-prime certificates modulo 29. -/
noncomputable def o29x9482 : Panels.Entry := ⟨((-387,-84,180),(84,288,315),(180,-315,240)),0,4,15⟩
/-- Rotation entry 9483 in the three-prime certificates modulo 29. -/
noncomputable def o29x9483 : Panels.Entry := ⟨((-65,-142,406),(430,-31,58),(-10,-410,-145)),3,6,1⟩
/-- Rotation entry 9484 in the three-prime certificates modulo 29. -/
noncomputable def o29x9484 : Panels.Entry := ⟨((-305,-110,290),(-254,322,-145),(178,271,290)),2,4,4⟩
/-- Rotation entry 9485 in the three-prime certificates modulo 29. -/
noncomputable def o29x9485 : Panels.Entry := ⟨((191,-262,-290),(-238,-334,145),(310,-95,290)),2,1,4⟩
/-- Rotation entry 9486 in the three-prime certificates modulo 29. -/
noncomputable def o29x9486 : Panels.Entry :=
  ⟨((-191,-262,-290),(-310,-95,290),(238,-334,145)),3,4,1⟩
/-- Rotation entry 9487 in the three-prime certificates modulo 29. -/
noncomputable def o29x9487 : Panels.Entry :=
  ⟨((305,-110,-290),(-178,271,-290),(-254,-322,-145)),4,1,1⟩
/-- Rotation entry 9488 in the three-prime certificates modulo 29. -/
noncomputable def o29x9488 : Panels.Entry := ⟨((65,-350,250),(-10,-254,-353),(-430,-47,46)),4,6,5⟩
/-- Rotation entry 9489 in the three-prime certificates modulo 29. -/
noncomputable def o29x9489 : Panels.Entry :=
  ⟨((-305,-310,-10),(-262,250,241),(166,-175,362)),4,3,13⟩
/-- Rotation entry 9490 in the three-prime certificates modulo 29. -/
noncomputable def o29x9490 : Panels.Entry := ⟨((-79,-70,-422),(-410,-110,95),(122,-415,46)),2,2,26⟩
/-- Rotation entry 9491 in the three-prime certificates modulo 29. -/
noncomputable def o29x9491 : Panels.Entry := ⟨((-65,-130,410),(430,-10,65),(10,-415,-130)),4,0,21⟩
/-- Rotation entry 9492 in the three-prime certificates modulo 29. -/
noncomputable def o29x9492 : Panels.Entry :=
  ⟨((165,-180,360),(360,-108,-219),(-180,-381,-108)),0,5,16⟩
/-- Rotation entry 9493 in the three-prime certificates modulo 29. -/
noncomputable def o29x9493 : Panels.Entry := ⟨((241,-338,130),(130,-65,-410),(338,266,65)),1,4,9⟩
/-- Rotation entry 9494 in the three-prime certificates modulo 29. -/
noncomputable def o29x9494 : Panels.Entry :=
  ⟨((-289,-298,-130),(-310,305,-10),(-98,-86,415)),1,4,11⟩
/-- Rotation entry 9495 in the three-prime certificates modulo 29. -/
noncomputable def o29x9495 : Panels.Entry := ⟨((-65,-350,-250),(-10,254,-353),(-430,47,46)),2,5,11⟩
/-- Rotation entry 9496 in the three-prime certificates modulo 29. -/
noncomputable def o29x9496 : Panels.Entry := ⟨((65,-410,-130),(250,143,-326),(-350,26,-257)),3,5,24⟩
/-- Rotation entry 9497 in the three-prime certificates modulo 29. -/
noncomputable def o29x9497 : Panels.Entry := ⟨((31,-142,410),(430,65,-10),(58,-406,-145)),4,1,23⟩
/-- Rotation entry 9498 in the three-prime certificates modulo 29. -/
noncomputable def o29x9498 : Panels.Entry :=
  ⟨((319,-58,290),(242,-194,-305),(-170,-385,110)),4,1,28⟩
/-- Rotation entry 9499 in the three-prime certificates modulo 29. -/
noncomputable def o29x9499 : Panels.Entry := ⟨((95,-410,-110),(418,110,-49),(-74,95,-418)),4,3,9⟩
/-- Rotation entry 9500 in the three-prime certificates modulo 29. -/
noncomputable def o29x9500 : Panels.Entry := ⟨((-367,-194,130),(110,70,415),(206,-383,10)),4,4,28⟩
/-- Rotation entry 9501 in the three-prime certificates modulo 29. -/
noncomputable def o29x9501 : Panels.Entry := ⟨((-305,-298,86),(-310,289,-98),(-10,130,415)),4,5,23⟩
/-- Rotation entry 9502 in the three-prime certificates modulo 29. -/
noncomputable def o29x9502 : Panels.Entry := ⟨((385,-190,-70),(70,266,-337),(190,287,266)),4,5,28⟩
/-- Rotation entry 9503 in the three-prime certificates modulo 29. -/
noncomputable def o29x9503 : Panels.Entry :=
  ⟨((-257,-326,-130),(-26,-143,410),(350,-250,-65)),2,1,15⟩
/-- Rotation entry 9504 in the three-prime certificates modulo 29. -/
noncomputable def o29x9504 : Panels.Entry :=
  ⟨((-191,-262,290),(-310,-95,-290),(-238,334,145)),4,4,1⟩
/-- Rotation entry 9505 in the three-prime certificates modulo 29. -/
noncomputable def o29x9505 : Panels.Entry := ⟨((319,-290,58),(-170,-110,385),(242,305,194)),1,3,23⟩
/-- Rotation entry 9506 in the three-prime certificates modulo 29. -/
noncomputable def o29x9506 : Panels.Entry := ⟨((415,-70,-110),(46,422,-95),(-122,-79,-410)),3,4,19⟩
/-- Rotation entry 9507 in the three-prime certificates modulo 29. -/
noncomputable def o29x9507 : Panels.Entry := ⟨((-383,-10,206),(194,130,367),(70,-415,110)),4,2,12⟩
/-- Rotation entry 9508 in the three-prime certificates modulo 29. -/
noncomputable def o29x9508 : Panels.Entry := ⟨((-95,-310,290),(410,10,145),(110,-305,-290)),4,0,4⟩
/-- Rotation entry 9509 in the three-prime certificates modulo 29. -/
noncomputable def o29x9509 : Panels.Entry := ⟨((45,-432,24),(360,24,-243),(-240,-45,-360)),0,5,21⟩
/-- Rotation entry 9510 in the three-prime certificates modulo 29. -/
noncomputable def o29x9510 : Panels.Entry := ⟨((385,-194,58),(110,305,290),(170,242,-319)),1,5,1⟩
/-- Rotation entry 9511 in the three-prime certificates modulo 29. -/
noncomputable def o29x9511 : Panels.Entry :=
  ⟨((-385,-110,170),(-110,-193,-374),(170,-374,143)),3,5,11⟩
/-- Rotation entry 9512 in the three-prime certificates modulo 29. -/
noncomputable def o29x9512 : Panels.Entry :=
  ⟨((-319,-242,-170),(-290,305,110),(-58,-194,385)),4,1,30⟩
/-- Rotation entry 9513 in the three-prime certificates modulo 29. -/
noncomputable def o29x9513 : Panels.Entry := ⟨((65,142,406),(430,-31,-58),(-10,-410,145)),4,5,1⟩
/-- Rotation entry 9514 in the three-prime certificates modulo 29. -/
noncomputable def o29x9514 : Panels.Entry := ⟨((-385,-194,58),(-110,305,290),(170,-242,319)),4,5,4⟩
/-- Rotation entry 9515 in the three-prime certificates modulo 29. -/
noncomputable def o29x9515 : Panels.Entry := ⟨((65,10,430),(350,-254,-47),(-250,-353,46)),4,5,19⟩
/-- Rotation entry 9516 in the three-prime certificates modulo 29. -/
noncomputable def o29x9516 : Panels.Entry := ⟨((65,-10,430),(410,-130,-65),(-130,-415,10)),2,0,13⟩
/-- Rotation entry 9517 in the three-prime certificates modulo 29. -/
noncomputable def o29x9517 : Panels.Entry := ⟨((65,-410,130),(10,-130,-415),(-430,-65,10)),4,0,23⟩
/-- Rotation entry 9518 in the three-prime certificates modulo 29. -/
noncomputable def o29x9518 : Panels.Entry := ⟨((95,-418,74),(410,110,95),(110,-49,-418)),1,6,25⟩
/-- Rotation entry 9519 in the three-prime certificates modulo 29. -/
noncomputable def o29x9519 : Panels.Entry := ⟨((-145,-58,406),(10,430,65),(410,-31,142)),2,5,10⟩
/-- Rotation entry 9520 in the three-prime certificates modulo 29. -/
noncomputable def o29x9520 : Panels.Entry := ⟨((-305,-242,194),(-290,319,-58),(110,170,385)),2,5,16⟩
/-- Rotation entry 9521 in the three-prime certificates modulo 29. -/
noncomputable def o29x9521 : Panels.Entry := ⟨((305,-290,-110),(194,58,385),(-242,-319,170)),4,4,2⟩
/-- Rotation entry 9522 in the three-prime certificates modulo 29. -/
noncomputable def o29x9522 : Panels.Entry := ⟨((45,-360,240),(432,24,-45),(-24,-243,-360)),0,4,11⟩
/-- Rotation entry 9523 in the three-prime certificates modulo 29. -/
noncomputable def o29x9523 : Panels.Entry := ⟨((175,-350,190),(98,239,350),(386,98,-175)),1,1,27⟩
/-- Rotation entry 9524 in the three-prime certificates modulo 29. -/
noncomputable def o29x9524 : Panels.Entry :=
  ⟨((145,-290,-290),(254,305,-178),(-322,110,-271)),1,2,22⟩
/-- Rotation entry 9525 in the three-prime certificates modulo 29. -/
noncomputable def o29x9525 : Panels.Entry :=
  ⟨((-239,-350,-98),(98,-175,386),(350,-190,-175)),1,3,12⟩
/-- Rotation entry 9526 in the three-prime certificates modulo 29. -/
noncomputable def o29x9526 : Panels.Entry :=
  ⟨((367,-206,-110),(194,383,-70),(-130,-10,-415)),1,4,17⟩
/-- Rotation entry 9527 in the three-prime certificates modulo 29. -/
noncomputable def o29x9527 : Panels.Entry := ⟨((415,-110,-70),(-46,95,-422),(-122,-410,-79)),2,3,16⟩
/-- Rotation entry 9528 in the three-prime certificates modulo 29. -/
noncomputable def o29x9528 : Panels.Entry := ⟨((-145,-290,290),(334,95,262),(238,-310,-191)),3,2,23⟩
/-- Rotation entry 9529 in the three-prime certificates modulo 29. -/
noncomputable def o29x9529 : Panels.Entry := ⟨((-65,-406,142),(-10,145,410),(430,-58,31)),3,5,3⟩
/-- Rotation entry 9530 in the three-prime certificates modulo 29. -/
noncomputable def o29x9530 : Panels.Entry :=
  ⟨((385,-70,-190),(-14,398,-175),(-202,-161,-350)),4,1,26⟩
/-- Rotation entry 9531 in the three-prime certificates modulo 29. -/
noncomputable def o29x9531 : Panels.Entry :=
  ⟨((-65,-410,130),(-350,-26,-257),(-250,143,326)),1,6,26⟩
/-- Rotation entry 9532 in the three-prime certificates modulo 29. -/
noncomputable def o29x9532 : Panels.Entry := ⟨((175,-98,-386),(350,239,98),(-190,350,-175)),1,6,19⟩
/-- Rotation entry 9533 in the three-prime certificates modulo 29. -/
noncomputable def o29x9533 : Panels.Entry := ⟨((287,-190,-266),(266,-70,337),(190,385,-70)),2,3,8⟩
/-- Rotation entry 9534 in the three-prime certificates modulo 29. -/
noncomputable def o29x9534 : Panels.Entry :=
  ⟨((-193,-374,-110),(110,-170,385),(374,-143,-170)),4,1,18⟩
/-- Rotation entry 9535 in the three-prime certificates modulo 29. -/
noncomputable def o29x9535 : Panels.Entry := ⟨((95,110,-410),(-74,418,95),(-418,-49,-110)),2,1,12⟩
/-- Rotation entry 9536 in the three-prime certificates modulo 29. -/
noncomputable def o29x9536 : Panels.Entry :=
  ⟨((-305,-10,-310),(-110,410,95),(-290,-145,290)),4,0,15⟩
/-- Rotation entry 9537 in the three-prime certificates modulo 29. -/
noncomputable def o29x9537 : Panels.Entry :=
  ⟨((-385,-70,-190),(-190,266,287),(-70,-337,266)),1,6,23⟩
/-- Rotation entry 9538 in the three-prime certificates modulo 29. -/
noncomputable def o29x9538 : Panels.Entry := ⟨((-415,-122,46),(70,-79,422),(110,-410,-95)),4,6,15⟩
/-- Rotation entry 9539 in the three-prime certificates modulo 29. -/
noncomputable def o29x9539 : Panels.Entry := ⟨((-175,-190,350),(398,-70,161),(14,-385,-202)),1,3,24⟩
/-- Rotation entry 9540 in the three-prime certificates modulo 29. -/
noncomputable def o29x9540 : Panels.Entry :=
  ⟨((-175,-250,-310),(-362,241,10),(166,262,-305)),1,4,19⟩
/-- Rotation entry 9541 in the three-prime certificates modulo 29. -/
noncomputable def o29x9541 : Panels.Entry := ⟨((145,-410,10),(58,31,430),(406,142,-65)),1,4,29⟩
/-- Rotation entry 9542 in the three-prime certificates modulo 29. -/
noncomputable def o29x9542 : Panels.Entry :=
  ⟨((-145,-238,-334),(-290,310,-95),(-290,-191,262)),1,5,30⟩
/-- Rotation entry 9543 in the three-prime certificates modulo 29. -/
noncomputable def o29x9543 : Panels.Entry := ⟨((175,-350,-190),(386,98,175),(98,239,-350)),2,1,28⟩
/-- Rotation entry 9544 in the three-prime certificates modulo 29. -/
noncomputable def o29x9544 : Panels.Entry :=
  ⟨((-385,-170,110),(170,-143,374),(110,-374,-193)),3,6,9⟩
/-- Rotation entry 9545 in the three-prime certificates modulo 29. -/
noncomputable def o29x9545 : Panels.Entry :=
  ⟨((-305,-310,10),(-262,250,-241),(-166,175,362)),3,2,14⟩
/-- Rotation entry 9546 in the three-prime certificates modulo 29. -/
noncomputable def o29x9546 : Panels.Entry :=
  ⟨((-145,-334,-238),(290,95,-310),(-290,262,-191)),1,6,29⟩
/-- Rotation entry 9547 in the three-prime certificates modulo 29. -/
noncomputable def o29x9547 : Panels.Entry := ⟨((257,26,-350),(-130,410,-65),(-326,-143,-250)),2,1,5⟩
/-- Rotation entry 9548 in the three-prime certificates modulo 29. -/
noncomputable def o29x9548 : Panels.Entry := ⟨((-385,-190,-70),(-190,287,266),(70,-266,337)),1,5,21⟩
/-- Rotation entry 9549 in the three-prime certificates modulo 29. -/
noncomputable def o29x9549 : Panels.Entry := ⟨((-289,-130,-298),(-98,415,-86),(-310,-10,305)),1,3,8⟩
/-- Rotation entry 9550 in the three-prime certificates modulo 29. -/
noncomputable def o29x9550 : Panels.Entry := ⟨((-65,-410,-130),(338,-130,241),(266,65,-338)),2,3,25⟩
/-- Rotation entry 9551 in the three-prime certificates modulo 29. -/
noncomputable def o29x9551 : Panels.Entry := ⟨((65,-410,-130),(350,-26,257),(-250,-143,326)),3,5,24⟩
/-- Rotation entry 9552 in the three-prime certificates modulo 29. -/
noncomputable def o29x9552 : Panels.Entry :=
  ⟨((-367,-206,-110),(-194,383,-70),(-130,10,415)),4,1,16⟩
/-- Rotation entry 9553 in the three-prime certificates modulo 29. -/
noncomputable def o29x9553 : Panels.Entry := ⟨((165,-180,-360),(72,396,-165),(-396,-3,-180)),0,1,15⟩
/-- Rotation entry 9554 in the three-prime certificates modulo 29. -/
noncomputable def o29x9554 : Panels.Entry := ⟨((-435,0,0),(0,72,429),(0,-429,72)),0,6,29⟩
/-- Rotation entry 9555 in the three-prime certificates modulo 29. -/
noncomputable def o29x9555 : Panels.Entry := ⟨((-289,98,-310),(-298,86,305),(-130,-415,-10)),1,1,14⟩
/-- Rotation entry 9556 in the three-prime certificates modulo 29. -/
noncomputable def o29x9556 : Panels.Entry :=
  ⟨((-257,130,-326),(-350,-65,250),(-26,-410,-143)),1,2,19⟩
/-- Rotation entry 9557 in the three-prime certificates modulo 29. -/
noncomputable def o29x9557 : Panels.Entry := ⟨((145,-254,322),(290,305,110),(290,-178,-271)),1,6,30⟩
/-- Rotation entry 9558 in the three-prime certificates modulo 29. -/
noncomputable def o29x9558 : Panels.Entry :=
  ⟨((-385,-14,-202),(70,398,-161),(190,-175,-350)),3,5,18⟩
/-- Rotation entry 9559 in the three-prime certificates modulo 29. -/
noncomputable def o29x9559 : Panels.Entry :=
  ⟨((-65,130,-410),(-250,326,143),(-350,-257,-26)),1,5,28⟩
/-- Rotation entry 9560 in the three-prime certificates modulo 29. -/
noncomputable def o29x9560 : Panels.Entry := ⟨((-415,-110,70),(-122,410,-79),(46,95,422)),4,3,18⟩
/-- Rotation entry 9561 in the three-prime certificates modulo 29. -/
noncomputable def o29x9561 : Panels.Entry := ⟨((95,158,-394),(-290,319,58),(-310,-250,-175)),1,6,27⟩
/-- Rotation entry 9562 in the three-prime certificates modulo 29. -/
noncomputable def o29x9562 : Panels.Entry := ⟨((-145,-410,10),(406,-142,65),(58,-31,-430)),4,1,29⟩
/-- Rotation entry 9563 in the three-prime certificates modulo 29. -/
noncomputable def o29x9563 : Panels.Entry := ⟨((-241,-338,130),(-338,266,65),(130,65,410)),4,1,8⟩
/-- Rotation entry 9564 in the three-prime certificates modulo 29. -/
noncomputable def o29x9564 : Panels.Entry :=
  ⟨((-241,-262,-250),(-362,166,175),(10,-305,310)),1,4,25⟩
/-- Rotation entry 9565 in the three-prime certificates modulo 29. -/
noncomputable def o29x9565 : Panels.Entry := ⟨((-415,-70,110),(-10,383,206),(130,-194,367)),1,6,13⟩
/-- Rotation entry 9566 in the three-prime certificates modulo 29. -/
noncomputable def o29x9566 : Panels.Entry := ⟨((-383,-206,-10),(-194,367,-130),(-70,110,415)),2,4,8⟩
/-- Rotation entry 9567 in the three-prime certificates modulo 29. -/
noncomputable def o29x9567 : Panels.Entry := ⟨((145,-410,-10),(58,31,-430),(-406,-142,-65)),2,4,30⟩
/-- Rotation entry 9568 in the three-prime certificates modulo 29. -/
noncomputable def o29x9568 : Panels.Entry :=
  ⟨((-319,-290,58),(-170,110,-385),(-242,305,194)),4,2,26⟩
/-- Rotation entry 9569 in the three-prime certificates modulo 29. -/
noncomputable def o29x9569 : Panels.Entry := ⟨((145,10,410),(290,305,-110),(290,-310,-95)),2,0,29⟩
/-- Rotation entry 9570 in the three-prime certificates modulo 29. -/
noncomputable def o29x9570 : Panels.Entry :=
  ⟨((-65,-266,-338),(-410,-65,130),(130,-338,241)),1,5,17⟩
/-- Rotation entry 9571 in the three-prime certificates modulo 29. -/
noncomputable def o29x9571 : Panels.Entry := ⟨((65,-338,266),(-130,241,338),(410,130,65)),3,5,20⟩
/-- Rotation entry 9572 in the three-prime certificates modulo 29. -/
noncomputable def o29x9572 : Panels.Entry := ⟨((-175,-362,166),(-310,10,-305),(-250,241,262)),4,6,9⟩
/-- Rotation entry 9573 in the three-prime certificates modulo 29. -/
noncomputable def o29x9573 : Panels.Entry := ⟨((45,-240,360),(-408,-144,-45),(-144,333,240)),0,1,9⟩
/-- Rotation entry 9574 in the three-prime certificates modulo 29. -/
noncomputable def o29x9574 : Panels.Entry := ⟨((-257,130,326),(26,410,-143),(350,65,250)),2,3,20⟩
/-- Rotation entry 9575 in the three-prime certificates modulo 29. -/
noncomputable def o29x9575 : Panels.Entry := ⟨((95,290,310),(-158,319,-250),(394,58,-175)),2,4,3⟩
/-- Rotation entry 9576 in the three-prime certificates modulo 29. -/
noncomputable def o29x9576 : Panels.Entry := ⟨((319,58,290),(158,-394,-95),(-250,-175,310)),2,4,11⟩
/-- Rotation entry 9577 in the three-prime certificates modulo 29. -/
noncomputable def o29x9577 : Panels.Entry := ⟨((65,250,350),(-430,46,47),(10,353,-254)),3,6,8⟩
/-- Rotation entry 9578 in the three-prime certificates modulo 29. -/
noncomputable def o29x9578 : Panels.Entry :=
  ⟨((-143,170,374),(-374,110,-193),(-170,-385,110)),4,3,28⟩
/-- Rotation entry 9579 in the three-prime certificates modulo 29. -/
noncomputable def o29x9579 : Panels.Entry := ⟨((219,360,-108),(360,-165,180),(-108,180,381)),0,2,5⟩
/-- Rotation entry 9580 in the three-prime certificates modulo 29. -/
noncomputable def o29x9580 : Panels.Entry := ⟨((-31,-58,430),(410,-145,10),(-142,-406,-65)),2,1,3⟩
/-- Rotation entry 9581 in the three-prime certificates modulo 29. -/
noncomputable def o29x9581 : Panels.Entry := ⟨((-161,202,350),(70,385,-190),(-398,-14,-175)),2,1,16⟩
/-- Rotation entry 9582 in the three-prime certificates modulo 29. -/
noncomputable def o29x9582 : Panels.Entry := ⟨((31,-410,142),(-430,-10,65),(58,145,406)),1,3,28⟩
/-- Rotation entry 9583 in the three-prime certificates modulo 29. -/
noncomputable def o29x9583 : Panels.Entry := ⟨((257,130,326),(-26,410,-143),(350,-65,-250)),3,2,13⟩
/-- Rotation entry 9584 in the three-prime certificates modulo 29. -/
noncomputable def o29x9584 : Panels.Entry :=
  ⟨((319,-158,250),(-58,-394,-175),(-290,-95,310)),1,1,29⟩
/-- Rotation entry 9585 in the three-prime certificates modulo 29. -/
noncomputable def o29x9585 : Panels.Entry := ⟨((-145,290,290),(238,310,-191),(334,-95,262)),1,2,25⟩
/-- Rotation entry 9586 in the three-prime certificates modulo 29. -/
noncomputable def o29x9586 : Panels.Entry := ⟨((-65,142,406),(-430,-31,-58),(-10,410,-145)),1,5,4⟩
/-- Rotation entry 9587 in the three-prime certificates modulo 29. -/
noncomputable def o29x9587 : Panels.Entry := ⟨((95,-422,-46),(-410,-79,-122),(-110,-70,415)),3,5,27⟩
/-- Rotation entry 9588 in the three-prime certificates modulo 29. -/
noncomputable def o29x9588 : Panels.Entry := ⟨((353,-10,254),(-46,-430,47),(-250,65,350)),1,2,27⟩
/-- Rotation entry 9589 in the three-prime certificates modulo 29. -/
noncomputable def o29x9589 : Panels.Entry :=
  ⟨((-45,-240,360),(408,-144,-45),(-144,-333,-240)),0,4,8⟩
/-- Rotation entry 9590 in the three-prime certificates modulo 29. -/
noncomputable def o29x9590 : Panels.Entry := ⟨((145,322,254),(290,-271,178),(-290,-110,305)),2,6,30⟩
/-- Rotation entry 9591 in the three-prime certificates modulo 29. -/
noncomputable def o29x9591 : Panels.Entry :=
  ⟨((-45,-408,144),(240,-144,-333),(-360,-45,-240)),0,6,13⟩
/-- Rotation entry 9592 in the three-prime certificates modulo 29. -/
noncomputable def o29x9592 : Panels.Entry := ⟨((79,-422,-70),(410,95,-110),(122,-46,415)),2,4,21⟩
/-- Rotation entry 9593 in the three-prime certificates modulo 29. -/
noncomputable def o29x9593 : Panels.Entry := ⟨((65,-350,-250),(-430,-47,-46),(-10,-254,353)),3,5,6⟩
/-- Rotation entry 9594 in the three-prime certificates modulo 29. -/
noncomputable def o29x9594 : Panels.Entry := ⟨((-315,-300,0),(-240,252,-261),(-180,189,348)),0,6,1⟩
/-- Rotation entry 9595 in the three-prime certificates modulo 29. -/
noncomputable def o29x9595 : Panels.Entry := ⟨((-415,-130,10),(-98,289,-310),(-86,298,305)),2,4,5⟩
/-- Rotation entry 9596 in the three-prime certificates modulo 29. -/
noncomputable def o29x9596 : Panels.Entry := ⟨((-175,-58,394),(310,-290,95),(-250,-319,-158)),2,6,2⟩
/-- Rotation entry 9597 in the three-prime certificates modulo 29. -/
noncomputable def o29x9597 : Panels.Entry := ⟨((-65,-10,430),(350,-254,47),(-250,-353,-46)),3,6,20⟩
/-- Rotation entry 9598 in the three-prime certificates modulo 29. -/
noncomputable def o29x9598 : Panels.Entry := ⟨((-289,298,130),(-98,86,-415),(310,305,-10)),4,1,6⟩
/-- Rotation entry 9599 in the three-prime certificates modulo 29. -/
noncomputable def o29x9599 : Panels.Entry := ⟨((-95,290,310),(-394,58,-175),(158,319,-250)),3,1,2⟩
/-- Rotation entry 9600 in the three-prime certificates modulo 29. -/
noncomputable def o29x9600 : Panels.Entry := ⟨((-191,290,262),(310,290,-95),(-238,145,-334)),3,2,3⟩
/-- Rotation entry 9601 in the three-prime certificates modulo 29. -/
noncomputable def o29x9601 : Panels.Entry := ⟨((-385,190,-70),(190,287,-266),(70,266,337)),3,6,27⟩
/-- Rotation entry 9602 in the three-prime certificates modulo 29. -/
noncomputable def o29x9602 : Panels.Entry := ⟨((-143,250,326),(-410,-65,-130),(26,350,-257)),2,2,18⟩
/-- Rotation entry 9603 in the three-prime certificates modulo 29. -/
noncomputable def o29x9603 : Panels.Entry := ⟨((305,254,178),(110,-322,271),(-290,145,290)),2,6,7⟩
/-- Rotation entry 9604 in the three-prime certificates modulo 29. -/
noncomputable def o29x9604 : Panels.Entry :=
  ⟨((-175,-190,-350),(250,-350,65),(310,175,-250)),2,0,23⟩
/-- Rotation entry 9605 in the three-prime certificates modulo 29. -/
noncomputable def o29x9605 : Panels.Entry :=
  ⟨((-193,110,-374),(-374,-170,143),(110,-385,-170)),2,2,14⟩
/-- Rotation entry 9606 in the three-prime certificates modulo 29. -/
noncomputable def o29x9606 : Panels.Entry := ⟨((47,254,-350),(-46,353,250),(-430,-10,-65)),2,4,27⟩
/-- Rotation entry 9607 in the three-prime certificates modulo 29. -/
noncomputable def o29x9607 : Panels.Entry := ⟨((319,290,58),(-242,305,-194),(170,-110,-385)),3,3,25⟩
/-- Rotation entry 9608 in the three-prime certificates modulo 29. -/
noncomputable def o29x9608 : Panels.Entry := ⟨((-65,-338,-266),(410,-130,65),(130,241,-338)),1,6,14⟩
/-- Rotation entry 9609 in the three-prime certificates modulo 29. -/
noncomputable def o29x9609 : Panels.Entry :=
  ⟨((-415,110,-70),(-70,-385,-190),(110,170,-385)),1,0,15⟩
/-- Rotation entry 9610 in the three-prime certificates modulo 29. -/
noncomputable def o29x9610 : Panels.Entry := ⟨((-95,422,-46),(-410,-79,122),(-110,-70,-415)),4,6,28⟩
/-- Rotation entry 9611 in the three-prime certificates modulo 29. -/
noncomputable def o29x9611 : Panels.Entry := ⟨((-305,-110,-290),(-194,385,58),(242,170,-319)),1,2,4⟩
/-- Rotation entry 9612 in the three-prime certificates modulo 29. -/
noncomputable def o29x9612 : Panels.Entry := ⟨((305,-10,-310),(298,130,289),(-86,415,-98)),1,2,18⟩
/-- Rotation entry 9613 in the three-prime certificates modulo 29. -/
noncomputable def o29x9613 : Panels.Entry := ⟨((-145,58,-406),(-10,-431,-58),(-410,-10,145)),3,5,4⟩
/-- Rotation entry 9614 in the three-prime certificates modulo 29. -/
noncomputable def o29x9614 : Panels.Entry := ⟨((-95,-310,-290),(-158,-250,319),(394,-175,58)),3,3,4⟩
/-- Rotation entry 9615 in the three-prime certificates modulo 29. -/
noncomputable def o29x9615 : Panels.Entry := ⟨((79,-70,-422),(122,415,-46),(-410,110,-95)),3,3,23⟩
/-- Rotation entry 9616 in the three-prime certificates modulo 29. -/
noncomputable def o29x9616 : Panels.Entry :=
  ⟨((-165,180,-360),(-396,-3,180),(-72,-396,-165)),0,1,16⟩
/-- Rotation entry 9617 in the three-prime certificates modulo 29. -/
noncomputable def o29x9617 : Panels.Entry := ⟨((-189,348,-180),(-300,0,315),(-252,-261,-240)),0,1,2⟩
/-- Rotation entry 9618 in the three-prime certificates modulo 29. -/
noncomputable def o29x9618 : Panels.Entry := ⟨((45,-240,-360),(408,144,-45),(-144,333,-240)),0,1,10⟩
/-- Rotation entry 9619 in the three-prime certificates modulo 29. -/
noncomputable def o29x9619 : Panels.Entry := ⟨((-353,250,-46),(-254,-350,47),(10,-65,-430)),2,3,5⟩
/-- Rotation entry 9620 in the three-prime certificates modulo 29. -/
noncomputable def o29x9620 : Panels.Entry := ⟨((-49,418,-110),(-110,95,410),(-418,-74,-95)),4,1,13⟩
/-- Rotation entry 9621 in the three-prime certificates modulo 29. -/
noncomputable def o29x9621 : Panels.Entry := ⟨((-261,348,0),(-252,-189,-300),(240,180,-315)),0,4,5⟩
/-- Rotation entry 9622 in the three-prime certificates modulo 29. -/
noncomputable def o29x9622 : Panels.Entry :=
  ⟨((-385,-70,-190),(-70,-337,266),(-190,266,287)),1,6,23⟩
/-- Rotation entry 9623 in the three-prime certificates modulo 29. -/
noncomputable def o29x9623 : Panels.Entry := ⟨((-383,194,-70),(-206,-367,110),(-10,130,415)),4,4,23⟩
/-- Rotation entry 9624 in the three-prime certificates modulo 29. -/
noncomputable def o29x9624 : Panels.Entry :=
  ⟨((-287,-266,190),(266,-337,-70),(-190,-70,-385)),1,1,5⟩
/-- Rotation entry 9625 in the three-prime certificates modulo 29. -/
noncomputable def o29x9625 : Panels.Entry := ⟨((-31,-58,-430),(410,-145,-10),(142,406,-65)),1,1,2⟩
/-- Rotation entry 9626 in the three-prime certificates modulo 29. -/
noncomputable def o29x9626 : Panels.Entry := ⟨((-257,-26,-350),(-130,410,65),(-326,-143,250)),1,1,6⟩
/-- Rotation entry 9627 in the three-prime certificates modulo 29. -/
noncomputable def o29x9627 : Panels.Entry := ⟨((-145,58,-406),(410,10,-145),(10,431,58)),3,5,4⟩
/-- Rotation entry 9628 in the three-prime certificates modulo 29. -/
noncomputable def o29x9628 : Panels.Entry := ⟨((175,14,-398),(190,-385,70),(350,202,161)),3,5,9⟩
/-- Rotation entry 9629 in the three-prime certificates modulo 29. -/
noncomputable def o29x9629 : Panels.Entry :=
  ⟨((-271,-178,290),(322,-254,145),(-110,-305,-290)),1,1,1⟩
/-- Rotation entry 9630 in the three-prime certificates modulo 29. -/
noncomputable def o29x9630 : Panels.Entry :=
  ⟨((-319,290,-58),(-158,-95,394),(-250,-310,-175)),1,3,10⟩
/-- Rotation entry 9631 in the three-prime certificates modulo 29. -/
noncomputable def o29x9631 : Panels.Entry :=
  ⟨((-239,-98,-350),(350,-175,-190),(98,386,-175)),1,4,10⟩
/-- Rotation entry 9632 in the three-prime certificates modulo 29. -/
noncomputable def o29x9632 : Panels.Entry := ⟨((79,122,-410),(-422,-46,-95),(70,-415,-110)),3,1,11⟩
/-- Rotation entry 9633 in the three-prime certificates modulo 29. -/
noncomputable def o29x9633 : Panels.Entry := ⟨((383,-206,10),(70,110,-415),(194,367,130)),4,1,10⟩
/-- Rotation entry 9634 in the three-prime certificates modulo 29. -/
noncomputable def o29x9634 : Panels.Entry := ⟨((415,-70,110),(-130,-194,367),(10,383,206)),4,6,20⟩
/-- Rotation entry 9635 in the three-prime certificates modulo 29. -/
noncomputable def o29x9635 : Panels.Entry := ⟨((-305,110,290),(10,410,-145),(310,95,290)),4,0,1⟩
/-- Rotation entry 9636 in the three-prime certificates modulo 29. -/
noncomputable def o29x9636 : Panels.Entry := ⟨((289,298,-130),(310,-305,-10),(-98,-86,-415)),2,4,12⟩
/-- Rotation entry 9637 in the three-prime certificates modulo 29. -/
noncomputable def o29x9637 : Panels.Entry :=
  ⟨((175,250,-310),(-166,-262,-305),(362,-241,10)),2,4,20⟩
/-- Rotation entry 9638 in the three-prime certificates modulo 29. -/
noncomputable def o29x9638 : Panels.Entry := ⟨((191,238,310),(290,145,-290),(262,-334,95)),4,1,9⟩
/-- Rotation entry 9639 in the three-prime certificates modulo 29. -/
noncomputable def o29x9639 : Panels.Entry :=
  ⟨((415,-10,-130),(-110,206,-367),(-70,-383,-194)),4,5,8⟩
/-- Rotation entry 9640 in the three-prime certificates modulo 29. -/
noncomputable def o29x9640 : Panels.Entry := ⟨((-65,410,130),(-266,65,-338),(-338,-130,241)),3,2,24⟩
/-- Rotation entry 9641 in the three-prime certificates modulo 29. -/
noncomputable def o29x9641 : Panels.Entry := ⟨((305,-290,110),(254,145,-322),(178,290,271)),3,3,3⟩
/-- Rotation entry 9642 in the three-prime certificates modulo 29. -/
noncomputable def o29x9642 : Panels.Entry := ⟨((415,130,10),(-70,194,383),(-110,367,-206)),1,6,6⟩
/-- Rotation entry 9643 in the three-prime certificates modulo 29. -/
noncomputable def o29x9643 : Panels.Entry :=
  ⟨((385,-110,-170),(58,-290,319),(-194,-305,-242)),1,2,5⟩
/-- Rotation entry 9644 in the three-prime certificates modulo 29. -/
noncomputable def o29x9644 : Panels.Entry :=
  ⟨((189,-252,-300),(-180,240,-315),(-348,-261,0)),0,4,20⟩
/-- Rotation entry 9645 in the three-prime certificates modulo 29. -/
noncomputable def o29x9645 : Panels.Entry := ⟨((239,-350,98),(98,175,386),(-350,-190,175)),3,3,6⟩
/-- Rotation entry 9646 in the three-prime certificates modulo 29. -/
noncomputable def o29x9646 : Panels.Entry := ⟨((305,-110,-290),(194,385,58),(242,-170,319)),4,3,1⟩
/-- Rotation entry 9647 in the three-prime certificates modulo 29. -/
noncomputable def o29x9647 : Panels.Entry := ⟨((385,190,70),(-202,350,161),(14,-175,398)),1,3,21⟩
/-- Rotation entry 9648 in the three-prime certificates modulo 29. -/
noncomputable def o29x9648 : Panels.Entry :=
  ⟨((-305,-10,-310),(166,362,-175),(262,-241,-250)),4,4,15⟩
/-- Rotation entry 9649 in the three-prime certificates modulo 29. -/
noncomputable def o29x9649 : Panels.Entry :=
  ⟨((161,-70,-398),(-202,-385,-14),(-350,190,-175)),2,3,11⟩
/-- Rotation entry 9650 in the three-prime certificates modulo 29. -/
noncomputable def o29x9650 : Panels.Entry := ⟨((-45,360,-240),(144,240,333),(408,-45,-144)),0,3,11⟩
/-- Rotation entry 9651 in the three-prime certificates modulo 29. -/
noncomputable def o29x9651 : Panels.Entry := ⟨((305,-310,10),(86,98,415),(-298,-289,130)),2,1,19⟩
/-- Rotation entry 9652 in the three-prime certificates modulo 29. -/
noncomputable def o29x9652 : Panels.Entry :=
  ⟨((-175,-250,-310),(350,65,-250),(190,-350,175)),1,0,19⟩
/-- Rotation entry 9653 in the three-prime certificates modulo 29. -/
noncomputable def o29x9653 : Panels.Entry := ⟨((415,130,-10),(70,-194,383),(-110,367,206)),2,5,5⟩
/-- Rotation entry 9654 in the three-prime certificates modulo 29. -/
noncomputable def o29x9654 : Panels.Entry := ⟨((-65,338,266),(-410,-130,65),(-130,241,-338)),4,6,19⟩
/-- Rotation entry 9655 in the three-prime certificates modulo 29. -/
noncomputable def o29x9655 : Panels.Entry := ⟨((-95,-110,-410),(46,415,-122),(422,-70,-79)),1,2,11⟩
/-- Rotation entry 9656 in the three-prime certificates modulo 29. -/
noncomputable def o29x9656 : Panels.Entry := ⟨((241,362,-10),(262,-166,305),(-250,175,310)),4,4,5⟩
/-- Rotation entry 9657 in the three-prime certificates modulo 29. -/
noncomputable def o29x9657 : Panels.Entry := ⟨((65,406,142),(-10,145,-410),(430,-58,-31)),4,6,2⟩
/-- Rotation entry 9658 in the three-prime certificates modulo 29. -/
noncomputable def o29x9658 : Panels.Entry :=
  ⟨((-271,-110,322),(-178,-305,-254),(290,-290,145)),4,2,13⟩
/-- Rotation entry 9659 in the three-prime certificates modulo 29. -/
noncomputable def o29x9659 : Panels.Entry :=
  ⟨((-305,-262,166),(10,-241,-362),(310,-250,175)),3,6,21⟩
/-- Rotation entry 9660 in the three-prime certificates modulo 29. -/
noncomputable def o29x9660 : Panels.Entry := ⟨((-353,250,46),(254,350,47),(-10,65,-430)),1,2,6⟩
/-- Rotation entry 9661 in the three-prime certificates modulo 29. -/
noncomputable def o29x9661 : Panels.Entry :=
  ⟨((-385,-70,190),(-14,-398,-175),(202,-161,350)),2,4,24⟩
/-- Rotation entry 9662 in the three-prime certificates modulo 29. -/
noncomputable def o29x9662 : Panels.Entry := ⟨((-161,350,202),(398,175,14),(-70,190,-385)),3,2,19⟩
/-- Rotation entry 9663 in the three-prime certificates modulo 29. -/
noncomputable def o29x9663 : Panels.Entry :=
  ⟨((-415,-110,-70),(-70,385,-190),(-110,170,385)),3,0,17⟩
/-- Rotation entry 9664 in the three-prime certificates modulo 29. -/
noncomputable def o29x9664 : Panels.Entry := ⟨((-305,310,10),(262,250,241),(166,175,-362)),1,2,20⟩
/-- Rotation entry 9665 in the three-prime certificates modulo 29. -/
noncomputable def o29x9665 : Panels.Entry := ⟨((-239,350,98),(-350,-190,-175),(98,175,-386)),4,2,5⟩
/-- Rotation entry 9666 in the three-prime certificates modulo 29. -/
noncomputable def o29x9666 : Panels.Entry :=
  ⟨((-175,250,310),(-190,-350,175),(-350,65,-250)),4,0,14⟩
/-- Rotation entry 9667 in the three-prime certificates modulo 29. -/
noncomputable def o29x9667 : Panels.Entry := ⟨((-319,-290,58),(250,-310,-175),(158,-95,394)),4,2,7⟩
/-- Rotation entry 9668 in the three-prime certificates modulo 29. -/
noncomputable def o29x9668 : Panels.Entry :=
  ⟨((-333,-240,-144),(-144,-45,408),(-240,360,-45)),0,2,25⟩
/-- Rotation entry 9669 in the three-prime certificates modulo 29. -/
noncomputable def o29x9669 : Panels.Entry := ⟨((-239,-98,350),(-98,-386,-175),(350,-175,190)),2,4,9⟩
/-- Rotation entry 9670 in the three-prime certificates modulo 29. -/
noncomputable def o29x9670 : Panels.Entry := ⟨((-305,-10,310),(-86,-415,-98),(298,-130,289)),3,2,16⟩
/-- Rotation entry 9671 in the three-prime certificates modulo 29. -/
noncomputable def o29x9671 : Panels.Entry := ⟨((-95,410,110),(422,79,70),(46,122,-415)),4,4,9⟩
/-- Rotation entry 9672 in the three-prime certificates modulo 29. -/
noncomputable def o29x9672 : Panels.Entry :=
  ⟨((-319,-58,290),(-242,-194,-305),(-170,385,-110)),1,4,21⟩
/-- Rotation entry 9673 in the three-prime certificates modulo 29. -/
noncomputable def o29x9673 : Panels.Entry := ⟨((-431,10,-58),(-58,-145,406),(-10,410,145)),2,2,4⟩
/-- Rotation entry 9674 in the three-prime certificates modulo 29. -/
noncomputable def o29x9674 : Panels.Entry := ⟨((-161,398,70),(202,14,385),(350,175,-190)),3,4,8⟩
/-- Rotation entry 9675 in the three-prime certificates modulo 29. -/
noncomputable def o29x9675 : Panels.Entry := ⟨((-161,202,-350),(398,14,-175),(70,385,190)),1,1,15⟩
/-- Rotation entry 9676 in the three-prime certificates modulo 29. -/
noncomputable def o29x9676 : Panels.Entry := ⟨((-415,98,86),(130,289,298),(-10,-310,305)),1,6,22⟩
/-- Rotation entry 9677 in the three-prime certificates modulo 29. -/
noncomputable def o29x9677 : Panels.Entry := ⟨((-353,10,254),(-46,-430,-47),(-250,65,-350)),2,3,28⟩
/-- Rotation entry 9678 in the three-prime certificates modulo 29. -/
noncomputable def o29x9678 : Panels.Entry := ⟨((-305,262,-166),(310,250,-175),(10,241,362)),2,6,28⟩
/-- Rotation entry 9679 in the three-prime certificates modulo 29. -/
noncomputable def o29x9679 : Panels.Entry := ⟨((-145,406,-58),(10,65,430),(-410,-142,31)),3,6,12⟩
/-- Rotation entry 9680 in the three-prime certificates modulo 29. -/
noncomputable def o29x9680 : Panels.Entry := ⟨((-431,-10,-58),(58,-145,-406),(-10,-410,145)),4,2,1⟩
/-- Rotation entry 9681 in the three-prime certificates modulo 29. -/
noncomputable def o29x9681 : Panels.Entry := ⟨((-65,410,-130),(266,-65,-338),(338,130,241)),4,3,23⟩
/-- Rotation entry 9682 in the three-prime certificates modulo 29. -/
noncomputable def o29x9682 : Panels.Entry :=
  ⟨((-387,-180,-84),(-84,315,-288),(-180,240,315)),0,3,19⟩
/-- Rotation entry 9683 in the three-prime certificates modulo 29. -/
noncomputable def o29x9683 : Panels.Entry :=
  ⟨((241,250,-262),(-10,-310,-305),(-362,175,-166)),2,2,21⟩
/-- Rotation entry 9684 in the three-prime certificates modulo 29. -/
noncomputable def o29x9684 : Panels.Entry := ⟨((65,250,-350),(430,-46,47),(-10,-353,-254)),4,5,7⟩
/-- Rotation entry 9685 in the three-prime certificates modulo 29. -/
noncomputable def o29x9685 : Panels.Entry := ⟨((-49,-110,-418),(418,95,-74),(-110,410,-95)),3,3,16⟩
/-- Rotation entry 9686 in the three-prime certificates modulo 29. -/
noncomputable def o29x9686 : Panels.Entry := ⟨((-415,-10,-130),(-86,-305,298),(-98,310,289)),1,3,9⟩
/-- Rotation entry 9687 in the three-prime certificates modulo 29. -/
noncomputable def o29x9687 : Panels.Entry :=
  ⟨((-143,-410,-26),(250,-65,-350),(-326,130,-257)),1,3,27⟩
/-- Rotation entry 9688 in the three-prime certificates modulo 29. -/
noncomputable def o29x9688 : Panels.Entry := ⟨((-415,-98,-86),(-130,289,298),(-10,310,-305)),4,6,27⟩
/-- Rotation entry 9689 in the three-prime certificates modulo 29. -/
noncomputable def o29x9689 : Panels.Entry := ⟨((-289,-298,-130),(310,-305,10),(-98,-86,415)),1,4,11⟩
/-- Rotation entry 9690 in the three-prime certificates modulo 29. -/
noncomputable def o29x9690 : Panels.Entry := ⟨((-385,-58,-194),(110,290,-305),(-170,319,242)),2,5,3⟩
/-- Rotation entry 9691 in the three-prime certificates modulo 29. -/
noncomputable def o29x9691 : Panels.Entry := ⟨((-415,86,-98),(130,298,-289),(10,-305,-310)),2,6,26⟩
/-- Rotation entry 9692 in the three-prime certificates modulo 29. -/
noncomputable def o29x9692 : Panels.Entry := ⟨((145,406,-58),(-10,-58,-431),(-410,145,-10)),2,6,3⟩
/-- Rotation entry 9693 in the three-prime certificates modulo 29. -/
noncomputable def o29x9693 : Panels.Entry := ⟨((-145,-58,406),(410,-31,142),(10,430,65)),2,5,10⟩
/-- Rotation entry 9694 in the three-prime certificates modulo 29. -/
noncomputable def o29x9694 : Panels.Entry := ⟨((-145,406,58),(-10,-65,430),(-410,-142,-31)),4,5,11⟩
/-- Rotation entry 9695 in the three-prime certificates modulo 29. -/
noncomputable def o29x9695 : Panels.Entry := ⟨((31,142,410),(430,-65,-10),(-58,-406,145)),2,4,25⟩
/-- Rotation entry 9696 in the three-prime certificates modulo 29. -/
noncomputable def o29x9696 : Panels.Entry := ⟨((415,110,-70),(130,-367,194),(10,206,383)),4,5,18⟩
/-- Rotation entry 9697 in the three-prime certificates modulo 29. -/
noncomputable def o29x9697 : Panels.Entry := ⟨((-415,130,10),(-130,-410,-65),(10,65,-430)),4,0,11⟩
/-- Rotation entry 9698 in the three-prime certificates modulo 29. -/
noncomputable def o29x9698 : Panels.Entry :=
  ⟨((-219,360,108),(-108,-180,381),(-360,-165,-180)),0,2,11⟩
/-- Rotation entry 9699 in the three-prime certificates modulo 29. -/
noncomputable def o29x9699 : Panels.Entry :=
  ⟨((-271,290,-178),(-322,-145,254),(-110,-290,-305)),1,2,2⟩
/-- Rotation entry 9700 in the three-prime certificates modulo 29. -/
noncomputable def o29x9700 : Panels.Entry := ⟨((-431,58,-10),(10,145,410),(58,406,-145)),2,4,2⟩
/-- Rotation entry 9701 in the three-prime certificates modulo 29. -/
noncomputable def o29x9701 : Panels.Entry := ⟨((-191,310,238),(262,-95,334),(-290,-290,145)),1,3,11⟩
/-- Rotation entry 9702 in the three-prime certificates modulo 29. -/
noncomputable def o29x9702 : Panels.Entry := ⟨((65,430,10),(350,-47,-254),(250,-46,353)),4,6,16⟩
/-- Rotation entry 9703 in the three-prime certificates modulo 29. -/
noncomputable def o29x9703 : Panels.Entry := ⟨((-65,350,250),(410,-26,143),(-130,-257,326)),3,6,6⟩
/-- Rotation entry 9704 in the three-prime certificates modulo 29. -/
noncomputable def o29x9704 : Panels.Entry := ⟨((-353,46,-250),(-254,-47,350),(-10,-430,-65)),2,1,10⟩
/-- Rotation entry 9705 in the three-prime certificates modulo 29. -/
noncomputable def o29x9705 : Panels.Entry := ⟨((65,430,10),(406,-58,-145),(-142,31,-410)),4,4,16⟩
/-- Rotation entry 9706 in the three-prime certificates modulo 29. -/
noncomputable def o29x9706 : Panels.Entry := ⟨((241,10,362),(250,310,-175),(-262,305,166)),2,3,9⟩
/-- Rotation entry 9707 in the three-prime certificates modulo 29. -/
noncomputable def o29x9707 : Panels.Entry := ⟨((-383,206,10),(70,110,415),(194,367,-130)),3,1,9⟩
/-- Rotation entry 9708 in the three-prime certificates modulo 29. -/
noncomputable def o29x9708 : Panels.Entry :=
  ⟨((-305,10,-310),(166,-362,-175),(-262,-241,250)),2,1,17⟩
/-- Rotation entry 9709 in the three-prime certificates modulo 29. -/
noncomputable def o29x9709 : Panels.Entry := ⟨((95,-410,110),(46,122,415),(-422,-79,70)),3,4,10⟩
/-- Rotation entry 9710 in the three-prime certificates modulo 29. -/
noncomputable def o29x9710 : Panels.Entry := ⟨((-161,-350,202),(70,190,385),(-398,175,-14)),1,2,13⟩
/-- Rotation entry 9711 in the three-prime certificates modulo 29. -/
noncomputable def o29x9711 : Panels.Entry :=
  ⟨((-143,-170,-374),(374,110,-193),(170,-385,110)),1,2,21⟩
/-- Rotation entry 9712 in the three-prime certificates modulo 29. -/
noncomputable def o29x9712 : Panels.Entry := ⟨((175,-310,-250),(166,305,-262),(362,10,241)),4,2,17⟩
/-- Rotation entry 9713 in the three-prime certificates modulo 29. -/
noncomputable def o29x9713 : Panels.Entry := ⟨((-287,-190,266),(-190,385,70),(266,70,337)),4,3,10⟩
/-- Rotation entry 9714 in the three-prime certificates modulo 29. -/
noncomputable def o29x9714 : Panels.Entry := ⟨((47,-430,-46),(254,-10,353),(-350,-65,250)),1,3,19⟩
/-- Rotation entry 9715 in the three-prime certificates modulo 29. -/
noncomputable def o29x9715 : Panels.Entry :=
  ⟨((-145,-290,290),(-238,-191,-310),(334,-262,-95)),3,4,28⟩
/-- Rotation entry 9716 in the three-prime certificates modulo 29. -/
noncomputable def o29x9716 : Panels.Entry :=
  ⟨((-387,-180,-84),(-84,315,-288),(180,-240,-315)),0,3,19⟩
/-- Rotation entry 9717 in the three-prime certificates modulo 29. -/
noncomputable def o29x9717 : Panels.Entry :=
  ⟨((-385,-170,-110),(-110,374,-193),(170,-143,-374)),4,5,10⟩
/-- Rotation entry 9718 in the three-prime certificates modulo 29. -/
noncomputable def o29x9718 : Panels.Entry := ⟨((-95,74,-418),(410,-95,-110),(-110,-418,-49)),4,5,27⟩
/-- Rotation entry 9719 in the three-prime certificates modulo 29. -/
noncomputable def o29x9719 : Panels.Entry := ⟨((-305,86,298),(-310,-98,-289),(10,-415,130)),3,5,22⟩
/-- Rotation entry 9720 in the three-prime certificates modulo 29. -/
noncomputable def o29x9720 : Panels.Entry := ⟨((-47,-254,350),(430,10,65),(-46,353,250)),2,4,27⟩
/-- Rotation entry 9721 in the three-prime certificates modulo 29. -/
noncomputable def o29x9721 : Panels.Entry := ⟨((175,-190,350),(98,-350,-239),(-386,-175,98)),4,3,25⟩
/-- Rotation entry 9722 in the three-prime certificates modulo 29. -/
noncomputable def o29x9722 : Panels.Entry := ⟨((143,-26,410),(250,350,-65),(-326,257,130)),3,1,26⟩
/-- Rotation entry 9723 in the three-prime certificates modulo 29. -/
noncomputable def o29x9723 : Panels.Entry :=
  ⟨((-305,-166,262),(-10,-362,-241),(310,-175,250)),3,5,26⟩
/-- Rotation entry 9724 in the three-prime certificates modulo 29. -/
noncomputable def o29x9724 : Panels.Entry := ⟨((305,-298,-86),(310,289,98),(-10,-130,415)),2,6,25⟩
/-- Rotation entry 9725 in the three-prime certificates modulo 29. -/
noncomputable def o29x9725 : Panels.Entry := ⟨((175,394,58),(310,-95,-290),(250,-158,319)),1,6,4⟩
/-- Rotation entry 9726 in the three-prime certificates modulo 29. -/
noncomputable def o29x9726 : Panels.Entry :=
  ⟨((191,-290,262),(-310,-290,-95),(238,-145,-334)),4,3,2⟩
/-- Rotation entry 9727 in the three-prime certificates modulo 29. -/
noncomputable def o29x9727 : Panels.Entry :=
  ⟨((-175,250,310),(-166,262,-305),(-362,-241,-10)),4,1,14⟩
/-- Rotation entry 9728 in the three-prime certificates modulo 29. -/
noncomputable def o29x9728 : Panels.Entry :=
  ⟨((-143,-170,374),(170,-385,-110),(-374,-110,-193)),2,3,22⟩
/-- Rotation entry 9729 in the three-prime certificates modulo 29. -/
noncomputable def o29x9729 : Panels.Entry := ⟨((367,-130,-194),(-110,-415,70),(206,10,383)),3,2,25⟩
/-- Rotation entry 9730 in the three-prime certificates modulo 29. -/
noncomputable def o29x9730 : Panels.Entry := ⟨((241,-130,-338),(130,410,-65),(338,-65,266)),3,3,12⟩
/-- Rotation entry 9731 in the three-prime certificates modulo 29. -/
noncomputable def o29x9731 : Panels.Entry := ⟨((-145,-406,-58),(410,-142,-31),(-10,65,-430)),1,5,6⟩
/-- Rotation entry 9732 in the three-prime certificates modulo 29. -/
noncomputable def o29x9732 : Panels.Entry :=
  ⟨((-241,-362,-10),(-250,175,-310),(262,-166,-305)),3,4,6⟩
/-- Rotation entry 9733 in the three-prime certificates modulo 29. -/
noncomputable def o29x9733 : Panels.Entry :=
  ⟨((-175,190,-350),(398,70,-161),(-14,-385,-202)),4,2,25⟩
/-- Rotation entry 9734 in the three-prime certificates modulo 29. -/
noncomputable def o29x9734 : Panels.Entry := ⟨((-175,-386,98),(-190,175,350),(-350,98,-239)),3,6,18⟩
/-- Rotation entry 9735 in the three-prime certificates modulo 29. -/
noncomputable def o29x9735 : Panels.Entry :=
  ⟨((-257,-26,-350),(130,-410,-65),(-326,-143,250)),1,1,6⟩
/-- Rotation entry 9736 in the three-prime certificates modulo 29. -/
noncomputable def o29x9736 : Panels.Entry := ⟨((-145,10,-410),(406,65,-142),(-58,430,31)),4,2,30⟩
/-- Rotation entry 9737 in the three-prime certificates modulo 29. -/
noncomputable def o29x9737 : Panels.Entry := ⟨((-175,362,-166),(250,241,262),(310,10,-305)),1,6,8⟩
/-- Rotation entry 9738 in the three-prime certificates modulo 29. -/
noncomputable def o29x9738 : Panels.Entry := ⟨((145,290,-290),(322,110,271),(254,-305,-178)),3,2,28⟩
/-- Rotation entry 9739 in the three-prime certificates modulo 29. -/
noncomputable def o29x9739 : Panels.Entry :=
  ⟨((-145,-322,254),(-290,271,178),(-290,-110,-305)),1,5,29⟩
/-- Rotation entry 9740 in the three-prime certificates modulo 29. -/
noncomputable def o29x9740 : Panels.Entry := ⟨((319,58,290),(-58,-406,145),(-290,145,290)),2,4,0⟩
/-- Rotation entry 9741 in the three-prime certificates modulo 29. -/
noncomputable def o29x9741 : Panels.Entry := ⟨((45,360,240),(-360,165,-180),(240,180,-315)),0,0,5⟩
/-- Rotation entry 9742 in the three-prime certificates modulo 29. -/
noncomputable def o29x9742 : Panels.Entry := ⟨((415,70,110),(110,-385,-170),(-70,-190,385)),2,0,14⟩
/-- Rotation entry 9743 in the three-prime certificates modulo 29. -/
noncomputable def o29x9743 : Panels.Entry := ⟨((175,190,350),(-310,-175,250),(-250,350,-65)),2,0,23⟩
/-- Rotation entry 9744 in the three-prime certificates modulo 29. -/
noncomputable def o29x9744 : Panels.Entry := ⟨((65,250,350),(-250,310,-175),(350,175,-190)),3,0,8⟩
/-- Rotation entry 9745 in the three-prime certificates modulo 29. -/
noncomputable def o29x9745 : Panels.Entry := ⟨((385,170,-110),(-70,-110,-415),(190,-385,70)),3,0,9⟩
/-- Rotation entry 9746 in the three-prime certificates modulo 29. -/
noncomputable def o29x9746 : Panels.Entry := ⟨((385,110,-170),(-190,70,-385),(70,-415,-110)),3,0,11⟩
/-- Rotation entry 9747 in the three-prime certificates modulo 29. -/
noncomputable def o29x9747 : Panels.Entry := ⟨((315,288,-84),(-180,84,-387),(240,-315,-180)),0,6,8⟩
/-- Rotation entry 9748 in the three-prime certificates modulo 29. -/
noncomputable def o29x9748 : Panels.Entry := ⟨((315,-240,-180),(0,-261,348),(300,252,189)),0,6,21⟩
/-- Rotation entry 9749 in the three-prime certificates modulo 29. -/
noncomputable def o29x9749 : Panels.Entry := ⟨((305,290,110),(-242,319,-170),(194,-58,-385)),1,1,3⟩
/-- Rotation entry 9750 in the three-prime certificates modulo 29. -/
noncomputable def o29x9750 : Panels.Entry := ⟨((257,26,350),(-326,-143,250),(-130,410,65)),1,1,6⟩
/-- Rotation entry 9751 in the three-prime certificates modulo 29. -/
noncomputable def o29x9751 : Panels.Entry :=
  ⟨((383,194,-70),(-206,367,-110),(-10,-130,-415)),1,1,26⟩
/-- Rotation entry 9752 in the three-prime certificates modulo 29. -/
noncomputable def o29x9752 : Panels.Entry := ⟨((145,406,58),(-10,65,-430),(410,-142,-31)),1,5,6⟩
/-- Rotation entry 9753 in the three-prime certificates modulo 29. -/
noncomputable def o29x9753 : Panels.Entry := ⟨((415,-86,-98),(10,-305,310),(130,298,289)),1,5,25⟩
/-- Rotation entry 9754 in the three-prime certificates modulo 29. -/
noncomputable def o29x9754 : Panels.Entry := ⟨((305,-262,-166),(-10,-241,362),(310,250,175)),1,5,27⟩
/-- Rotation entry 9755 in the three-prime certificates modulo 29. -/
noncomputable def o29x9755 : Panels.Entry := ⟨((145,58,406),(-410,10,145),(-10,431,-58)),1,6,1⟩
/-- Rotation entry 9756 in the three-prime certificates modulo 29. -/
noncomputable def o29x9756 : Panels.Entry := ⟨((415,10,-130),(-86,-305,-298),(98,-310,289)),2,2,10⟩
/-- Rotation entry 9757 in the three-prime certificates modulo 29. -/
noncomputable def o29x9757 : Panels.Entry := ⟨((145,10,410),(-406,65,142),(58,430,-31)),2,2,29⟩
/-- Rotation entry 9758 in the three-prime certificates modulo 29. -/
noncomputable def o29x9758 : Panels.Entry := ⟨((95,310,290),(-334,238,-145),(262,191,-290)),3,1,4⟩
/-- Rotation entry 9759 in the three-prime certificates modulo 29. -/
noncomputable def o29x9759 : Panels.Entry := ⟨((305,-110,290),(-194,-385,58),(-242,170,319)),3,2,1⟩
/-- Rotation entry 9760 in the three-prime certificates modulo 29. -/
noncomputable def o29x9760 : Panels.Entry := ⟨((305,310,-10),(-298,289,-130),(86,-98,-415)),3,4,14⟩
/-- Rotation entry 9761 in the three-prime certificates modulo 29. -/
noncomputable def o29x9761 : Panels.Entry := ⟨((65,430,-10),(142,-31,-410),(406,-58,145)),3,4,15⟩
/-- Rotation entry 9762 in the three-prime certificates modulo 29. -/
noncomputable def o29x9762 : Panels.Entry :=
  ⟨((383,-194,-70),(-206,-367,-110),(10,-130,415)),3,4,24⟩
/-- Rotation entry 9763 in the three-prime certificates modulo 29. -/
noncomputable def o29x9763 : Panels.Entry := ⟨((415,98,-86),(-130,289,-298),(10,-310,-305)),3,5,28⟩
/-- Rotation entry 9764 in the three-prime certificates modulo 29. -/
noncomputable def o29x9764 : Panels.Entry := ⟨((-47,350,254),(-46,250,-353),(430,65,-10)),4,2,23⟩
/-- Rotation entry 9765 in the three-prime certificates modulo 29. -/
noncomputable def o29x9765 : Panels.Entry := ⟨((305,10,310),(-86,-415,98),(-298,130,289)),4,3,15⟩
/-- Rotation entry 9766 in the three-prime certificates modulo 29. -/
noncomputable def o29x9766 : Panels.Entry := ⟨((353,10,-254),(46,-430,47),(250,65,350)),4,3,22⟩
/-- Rotation entry 9767 in the three-prime certificates modulo 29. -/
noncomputable def o29x9767 : Panels.Entry := ⟨((145,290,290),(-238,310,-191),(334,95,-262)),4,3,24⟩
/-- Rotation entry 9768 in the three-prime certificates modulo 29. -/
noncomputable def o29x9768 : Panels.Entry := ⟨((305,310,10),(-86,98,-415),(-298,289,130)),4,4,13⟩
/-- Rotation entry 9769 in the three-prime certificates modulo 29. -/
noncomputable def o29x9769 : Panels.Entry := ⟨((415,110,-70),(-10,-206,-383),(130,-367,194)),4,5,18⟩
/-- Rotation entry 9770 in the three-prime certificates modulo 29. -/
noncomputable def o29x9770 : Panels.Entry := ⟨((305,262,166),(-310,250,175),(-10,241,-362)),4,5,22⟩
/-- Rotation entry 9771 in the three-prime certificates modulo 29. -/
noncomputable def o29x9771 : Panels.Entry := ⟨((-145,290,290),(-406,-145,-58),(-58,290,-319)),1,2,0⟩
/-- Rotation entry 9772 in the three-prime certificates modulo 29. -/
noncomputable def o29x9772 : Panels.Entry := ⟨((319,-58,290),(58,-406,-145),(-290,-145,290)),4,1,0⟩
/-- Rotation entry 9773 in the three-prime certificates modulo 29. -/
noncomputable def o29x9773 : Panels.Entry := ⟨((-145,58,406),(-290,290,-145),(290,319,58)),4,6,0⟩
/-- Rotation entry 9774 in the three-prime certificates modulo 29. -/
noncomputable def o29x9774 : Panels.Entry := ⟨((315,0,300),(0,-435,0),(-300,0,315)),0,0,2⟩
/-- Rotation entry 9775 in the three-prime certificates modulo 29. -/
noncomputable def o29x9775 : Panels.Entry := ⟨((-45,360,-240),(240,-180,-315),(360,165,180)),0,0,11⟩
/-- Rotation entry 9776 in the three-prime certificates modulo 29. -/
noncomputable def o29x9776 : Panels.Entry := ⟨((165,360,180),(-360,45,240),(-180,240,-315)),0,0,20⟩
/-- Rotation entry 9777 in the three-prime certificates modulo 29. -/
noncomputable def o29x9777 : Panels.Entry := ⟨((315,180,240),(240,-360,-45),(-180,-165,360)),0,0,26⟩
/-- Rotation entry 9778 in the three-prime certificates modulo 29. -/
noncomputable def o29x9778 : Panels.Entry := ⟨((415,130,10),(130,-410,-65),(10,-65,430)),1,0,6⟩
/-- Rotation entry 9779 in the three-prime certificates modulo 29. -/
noncomputable def o29x9779 : Panels.Entry := ⟨((175,190,-350),(250,-350,-65),(310,175,250)),1,0,24⟩
/-- Rotation entry 9780 in the three-prime certificates modulo 29. -/
noncomputable def o29x9780 : Panels.Entry := ⟨((-145,410,-10),(290,95,-310),(290,110,305)),1,0,29⟩
/-- Rotation entry 9781 in the three-prime certificates modulo 29. -/
noncomputable def o29x9781 : Panels.Entry := ⟨((95,310,-290),(110,-305,-290),(410,10,145)),4,0,4⟩
/-- Rotation entry 9782 in the three-prime certificates modulo 29. -/
noncomputable def o29x9782 : Panels.Entry := ⟨((-65,-130,410),(-430,10,-65),(-10,415,130)),4,0,21⟩
/-- Rotation entry 9783 in the three-prime certificates modulo 29. -/
noncomputable def o29x9783 : Panels.Entry := ⟨((-165,180,360),(-396,-3,-180),(72,396,-165)),0,1,15⟩
/-- Rotation entry 9784 in the three-prime certificates modulo 29. -/
noncomputable def o29x9784 : Panels.Entry :=
  ⟨((381,108,180),(180,-360,-165),(-108,-219,360)),0,1,27⟩
/-- Rotation entry 9785 in the three-prime certificates modulo 29. -/
noncomputable def o29x9785 : Panels.Entry := ⟨((387,180,84),(180,-240,-315),(84,-315,288)),0,3,19⟩
/-- Rotation entry 9786 in the three-prime certificates modulo 29. -/
noncomputable def o29x9786 : Panels.Entry := ⟨((165,180,-360),(180,-381,-108),(360,108,219)),0,5,17⟩
/-- Rotation entry 9787 in the three-prime certificates modulo 29. -/
noncomputable def o29x9787 : Panels.Entry := ⟨((315,240,-180),(-300,252,-189),(0,-261,-348)),0,5,27⟩
/-- Rotation entry 9788 in the three-prime certificates modulo 29. -/
noncomputable def o29x9788 : Panels.Entry := ⟨((435,0,0),(0,72,-429),(0,-429,-72)),0,5,30⟩
/-- Rotation entry 9789 in the three-prime certificates modulo 29. -/
noncomputable def o29x9789 : Panels.Entry := ⟨((385,70,190),(202,-161,-350),(-14,-398,175)),1,4,23⟩
/-- Rotation entry 9790 in the three-prime certificates modulo 29. -/
noncomputable def o29x9790 : Panels.Entry := ⟨((305,242,-194),(290,-319,58),(110,170,385)),2,5,16⟩
/-- Rotation entry 9791 in the three-prime certificates modulo 29. -/
noncomputable def o29x9791 : Panels.Entry := ⟨((-175,386,-98),(-350,-98,239),(190,175,350)),2,6,15⟩
/-- Rotation entry 9792 in the three-prime certificates modulo 29. -/
noncomputable def o29x9792 : Panels.Entry :=
  ⟨((319,242,-170),(-58,-194,-385),(290,-305,110)),3,1,29⟩
/-- Rotation entry 9793 in the three-prime certificates modulo 29. -/
noncomputable def o29x9793 : Panels.Entry := ⟨((-175,-98,386),(-350,239,-98),(190,350,175)),3,5,13⟩
/-- Rotation entry 9794 in the three-prime certificates modulo 29. -/
noncomputable def o29x9794 : Panels.Entry :=
  ⟨((305,-194,242),(-110,-385,-170),(-290,-58,319)),3,6,19⟩
/-- Rotation entry 9795 in the three-prime certificates modulo 29. -/
noncomputable def o29x9795 : Panels.Entry := ⟨((385,170,110),(194,-242,-305),(58,-319,290)),4,4,10⟩
/-- Rotation entry 9796 in the three-prime certificates modulo 29. -/
noncomputable def o29x9796 : Panels.Entry := ⟨((415,-130,10),(-10,-65,-430),(-130,-410,65)),3,0,12⟩
/-- Rotation entry 9797 in the three-prime certificates modulo 29. -/
noncomputable def o29x9797 : Panels.Entry := ⟨((-189,348,180),(252,261,-240),(300,0,315)),0,1,3⟩
/-- Rotation entry 9798 in the three-prime certificates modulo 29. -/
noncomputable def o29x9798 : Panels.Entry := ⟨((51,0,432),(0,-435,0),(-432,0,51)),0,3,3⟩
/-- Rotation entry 9799 in the three-prime certificates modulo 29. -/
noncomputable def o29x9799 : Panels.Entry :=
  ⟨((-165,360,180),(-360,-219,108),(-180,108,-381)),0,5,13⟩
/-- Rotation entry 9800 in the three-prime certificates modulo 29. -/
noncomputable def o29x9800 : Panels.Entry := ⟨((315,180,-240),(300,-189,252),(0,348,261)),0,6,25⟩
/-- Rotation entry 9801 in the three-prime certificates modulo 29. -/
noncomputable def o29x9801 : Panels.Entry := ⟨((239,350,98),(350,-190,-175),(98,-175,386)),1,3,12⟩
/-- Rotation entry 9802 in the three-prime certificates modulo 29. -/
noncomputable def o29x9802 : Panels.Entry :=
  ⟨((143,-170,374),(-170,-385,-110),(-374,110,193)),3,2,27⟩
/-- Rotation entry 9803 in the three-prime certificates modulo 29. -/
noncomputable def o29x9803 : Panels.Entry := ⟨((415,122,46),(-110,410,-95),(70,-79,-422)),3,5,16⟩
/-- Rotation entry 9804 in the three-prime certificates modulo 29. -/
noncomputable def o29x9804 : Panels.Entry :=
  ⟨((175,-250,310),(-190,-350,-175),(-350,65,250)),3,0,13⟩
/-- Rotation entry 9805 in the three-prime certificates modulo 29. -/
noncomputable def o29x9805 : Panels.Entry := ⟨((-243,-24,360),(-360,45,-240),(24,432,45)),0,1,19⟩
/-- Rotation entry 9806 in the three-prime certificates modulo 29. -/
noncomputable def o29x9806 : Panels.Entry := ⟨((65,338,-266),(410,-130,-65),(130,241,338)),2,5,13⟩
/-- Rotation entry 9807 in the three-prime certificates modulo 29. -/
noncomputable def o29x9807 : Panels.Entry := ⟨((385,-70,190),(190,266,-287),(70,-337,-266)),3,5,25⟩
/-- Rotation entry 9808 in the three-prime certificates modulo 29. -/
noncomputable def o29x9808 : Panels.Entry := ⟨((261,-348,0),(0,0,435),(348,261,0)),0,4,0⟩
/-- Rotation entry 9809 in the three-prime certificates modulo 29. -/
noncomputable def o29x9809 : Panels.Entry :=
  ⟨((415,70,-110),(-110,385,-170),(-70,-190,-385)),1,0,13⟩
/-- Rotation entry 9810 in the three-prime certificates modulo 29. -/
noncomputable def o29x9810 : Panels.Entry := ⟨((315,0,-300),(-240,-261,-252),(180,-348,189)),0,6,3⟩
/-- Rotation entry 9811 in the three-prime certificates modulo 29. -/
noncomputable def o29x9811 : Panels.Entry := ⟨((143,326,-250),(410,-130,65),(26,257,350)),1,4,14⟩
/-- Rotation entry 9812 in the three-prime certificates modulo 29. -/
noncomputable def o29x9812 : Panels.Entry := ⟨((95,-410,110),(-310,10,305),(290,145,290)),3,0,10⟩
/-- Rotation entry 9813 in the three-prime certificates modulo 29. -/
noncomputable def o29x9813 : Panels.Entry := ⟨((-79,-70,422),(-122,415,46),(410,110,95)),1,3,25⟩
/-- Rotation entry 9814 in the three-prime certificates modulo 29. -/
noncomputable def o29x9814 : Panels.Entry :=
  ⟨((95,-262,334),(-290,-290,-145),(-310,191,238)),2,5,19⟩
/-- Rotation entry 9815 in the three-prime certificates modulo 29. -/
noncomputable def o29x9815 : Panels.Entry := ⟨((305,10,-310),(-290,-145,-290),(110,-410,95)),3,0,16⟩
/-- Rotation entry 9816 in the three-prime certificates modulo 29. -/
noncomputable def o29x9816 : Panels.Entry := ⟨((45,360,-240),(144,-240,-333),(408,45,144)),0,2,6⟩
/-- Rotation entry 9817 in the three-prime certificates modulo 29. -/
noncomputable def o29x9817 : Panels.Entry := ⟨((261,0,348),(-252,300,189),(240,315,-180)),0,2,10⟩
/-- Rotation entry 9818 in the three-prime certificates modulo 29. -/
noncomputable def o29x9818 : Panels.Entry := ⟨((385,190,70),(-190,287,266),(-70,266,-337)),1,5,21⟩
/-- Rotation entry 9819 in the three-prime certificates modulo 29. -/
noncomputable def o29x9819 : Panels.Entry := ⟨((367,-110,206),(-194,70,383),(130,415,-10)),2,2,13⟩
/-- Rotation entry 9820 in the three-prime certificates modulo 29. -/
noncomputable def o29x9820 : Panels.Entry :=
  ⟨((145,322,254),(-290,-110,305),(-290,271,-178)),2,6,30⟩
/-- Rotation entry 9821 in the three-prime certificates modulo 29. -/
noncomputable def o29x9821 : Panels.Entry := ⟨((429,72,0),(72,-429,0),(0,0,435)),0,1,4⟩
/-- Rotation entry 9822 in the three-prime certificates modulo 29. -/
noncomputable def o29x9822 : Panels.Entry := ⟨((45,144,408),(-240,-333,144),(-360,240,-45)),0,6,17⟩
/-- Rotation entry 9823 in the three-prime certificates modulo 29. -/
noncomputable def o29x9823 : Panels.Entry := ⟨((175,-386,98),(-350,-98,239),(190,175,350)),2,6,15⟩
/-- Rotation entry 9824 in the three-prime certificates modulo 29. -/
noncomputable def o29x9824 : Panels.Entry := ⟨((145,-290,290),(58,319,290),(406,58,-145)),2,1,0⟩
/-- Rotation entry 9825 in the three-prime certificates modulo 29. -/
noncomputable def o29x9825 : Panels.Entry := ⟨((435,0,0),(0,435,0),(0,0,-435)),0,0,0⟩
/-- Rotation entry 9826 in the three-prime certificates modulo 29. -/
noncomputable def o29x9826 : Panels.Entry := ⟨((315,240,180),(180,-360,165),(-240,45,360)),0,0,28⟩
/-- Rotation entry 9827 in the three-prime certificates modulo 29. -/
noncomputable def o29x9827 : Panels.Entry := ⟨((387,-84,180),(-84,288,315),(180,315,-240)),0,1,18⟩
/-- Rotation entry 9828 in the three-prime certificates modulo 29. -/
noncomputable def o29x9828 : Panels.Entry := ⟨((381,180,108),(108,-360,219),(-180,165,360)),0,2,24⟩
/-- Rotation entry 9829 in the three-prime certificates modulo 29. -/
noncomputable def o29x9829 : Panels.Entry := ⟨((289,-98,310),(-298,86,305),(130,415,10)),1,1,14⟩
/-- Rotation entry 9830 in the three-prime certificates modulo 29. -/
noncomputable def o29x9830 : Panels.Entry := ⟨((289,310,-98),(-298,305,86),(-130,-10,-415)),1,2,17⟩
/-- Rotation entry 9831 in the three-prime certificates modulo 29. -/
noncomputable def o29x9831 : Panels.Entry := ⟨((-65,430,10),(250,46,-353),(350,47,254)),1,6,17⟩
/-- Rotation entry 9832 in the three-prime certificates modulo 29. -/
noncomputable def o29x9832 : Panels.Entry := ⟨((65,410,130),(-266,-65,338),(-338,130,-241)),2,3,25⟩
/-- Rotation entry 9833 in the three-prime certificates modulo 29. -/
noncomputable def o29x9833 : Panels.Entry :=
  ⟨((65,350,-250),(-410,-26,-143),(130,-257,-326)),1,5,12⟩
/-- Rotation entry 9834 in the three-prime certificates modulo 29. -/
noncomputable def o29x9834 : Panels.Entry := ⟨((-145,290,-290),(58,-290,-319),(406,145,-58)),2,3,0⟩
/-- Rotation entry 9835 in the three-prime certificates modulo 29. -/
noncomputable def o29x9835 : Panels.Entry := ⟨((175,250,310),(394,-158,-95),(-58,-319,290)),1,1,19⟩
/-- Rotation entry 9836 in the three-prime certificates modulo 29. -/
noncomputable def o29x9836 : Panels.Entry := ⟨((145,290,290),(290,145,-290),(290,-290,145)),4,0,0⟩
/-- Rotation entry 9837 in the three-prime certificates modulo 29. -/
noncomputable def o29x9837 : Panels.Entry := ⟨((-65,-10,430),(-130,415,-10),(410,130,65)),3,0,20⟩
/-- Rotation entry 9838 in the three-prime certificates modulo 29. -/
noncomputable def o29x9838 : Panels.Entry := ⟨((315,-240,180),(84,-180,-387),(-288,-315,84)),0,3,22⟩
/-- Rotation entry 9839 in the three-prime certificates modulo 29. -/
noncomputable def o29x9839 : Panels.Entry := ⟨((415,-122,-46),(-70,-79,-422),(-110,-410,95)),2,5,17⟩
/-- Rotation entry 9840 in the three-prime certificates modulo 29. -/
noncomputable def o29x9840 : Panels.Entry := ⟨((95,-334,262),(-290,145,290),(310,238,191)),2,6,17⟩
/-- Rotation entry 9841 in the three-prime certificates modulo 29. -/
noncomputable def o29x9841 : Panels.Entry := ⟨((-95,422,46),(110,70,-415),(410,79,122)),3,5,27⟩
/-- Rotation entry 9842 in the three-prime certificates modulo 29. -/
noncomputable def o29x9842 : Panels.Entry := ⟨((-145,-58,406),(-410,31,-142),(10,430,65)),2,5,10⟩
/-- Rotation entry 9843 in the three-prime certificates modulo 29. -/
noncomputable def o29x9843 : Panels.Entry := ⟨((-161,350,202),(-70,190,-385),(398,175,14)),3,2,19⟩
/-- Rotation entry 9844 in the three-prime certificates modulo 29. -/
noncomputable def o29x9844 : Panels.Entry := ⟨((175,310,250),(362,-10,-241),(166,-305,262)),1,3,16⟩
/-- Rotation entry 9845 in the three-prime certificates modulo 29. -/
noncomputable def o29x9845 : Panels.Entry := ⟨((-189,180,348),(300,315,0),(252,-240,261)),0,2,4⟩
/-- Rotation entry 9846 in the three-prime certificates modulo 29. -/
noncomputable def o29x9846 : Panels.Entry := ⟨((65,130,410),(250,326,-143),(350,-257,26)),3,6,22⟩
/-- Rotation entry 9847 in the three-prime certificates modulo 29. -/
noncomputable def o29x9847 : Panels.Entry := ⟨((261,0,-348),(-348,0,-261),(0,-435,0)),0,3,0⟩
/-- Rotation entry 9848 in the three-prime certificates modulo 29. -/
noncomputable def o29x9848 : Panels.Entry := ⟨((165,-360,-180),(-180,-240,315),(360,45,240)),0,0,13⟩
/-- Rotation entry 9849 in the three-prime certificates modulo 29. -/
noncomputable def o29x9849 : Panels.Entry := ⟨((385,-110,170),(70,415,110),(190,70,-385)),2,0,6⟩
/-- Rotation entry 9850 in the three-prime certificates modulo 29. -/
noncomputable def o29x9850 : Panels.Entry :=
  ⟨((385,70,-190),(-110,415,-70),(-170,-110,-385)),2,0,24⟩
/-- Rotation entry 9851 in the three-prime certificates modulo 29. -/
noncomputable def o29x9851 : Panels.Entry := ⟨((415,-10,130),(-130,-65,410),(-10,430,65)),3,0,7⟩
/-- Rotation entry 9852 in the three-prime certificates modulo 29. -/
noncomputable def o29x9852 : Panels.Entry := ⟨((315,-180,240),(84,387,180),(288,84,-315)),0,1,24⟩
/-- Rotation entry 9853 in the three-prime certificates modulo 29. -/
noncomputable def o29x9853 : Panels.Entry := ⟨((315,84,-288),(-180,387,-84),(-240,-180,-315)),0,5,6⟩
/-- Rotation entry 9854 in the three-prime certificates modulo 29. -/
noncomputable def o29x9854 : Panels.Entry := ⟨((45,-408,-144),(-240,-144,333),(360,-45,240)),0,5,19⟩
/-- Rotation entry 9855 in the three-prime certificates modulo 29. -/
noncomputable def o29x9855 : Panels.Entry := ⟨((45,-144,-408),(-240,333,-144),(360,240,-45)),0,6,16⟩
/-- Rotation entry 9856 in the three-prime certificates modulo 29. -/
noncomputable def o29x9856 : Panels.Entry := ⟨((435,0,0),(0,72,429),(0,429,-72)),0,6,29⟩
/-- Rotation entry 9857 in the three-prime certificates modulo 29. -/
noncomputable def o29x9857 : Panels.Entry :=
  ⟨((175,-350,-190),(-386,-98,-175),(-98,-239,350)),2,1,28⟩
/-- Rotation entry 9858 in the three-prime certificates modulo 29. -/
noncomputable def o29x9858 : Panels.Entry :=
  ⟨((143,-250,-326),(-410,-65,-130),(-26,-350,257)),2,2,18⟩
/-- Rotation entry 9859 in the three-prime certificates modulo 29. -/
noncomputable def o29x9859 : Panels.Entry := ⟨((305,254,178),(-110,322,-271),(290,-145,-290)),2,6,7⟩
/-- Rotation entry 9860 in the three-prime certificates modulo 29. -/
noncomputable def o29x9860 : Panels.Entry :=
  ⟨((143,-326,-250),(-410,-130,-65),(-26,257,-350)),3,1,20⟩
/-- Rotation entry 9861 in the three-prime certificates modulo 29. -/
noncomputable def o29x9861 : Panels.Entry :=
  ⟨((175,-190,-350),(-386,-175,-98),(-98,350,-239)),3,2,26⟩
/-- Rotation entry 9862 in the three-prime certificates modulo 29. -/
noncomputable def o29x9862 : Panels.Entry :=
  ⟨((305,-254,-178),(-290,-145,-290),(-110,-322,271)),3,6,10⟩
/-- Rotation entry 9863 in the three-prime certificates modulo 29. -/
noncomputable def o29x9863 : Panels.Entry := ⟨((431,58,10),(-58,406,145),(-10,145,-410)),4,1,2⟩
/-- Rotation entry 9864 in the three-prime certificates modulo 29. -/
noncomputable def o29x9864 : Panels.Entry := ⟨((175,-58,-394),(-310,-290,-95),(250,-319,158)),4,5,2⟩
/-- Rotation entry 9865 in the three-prime certificates modulo 29. -/
noncomputable def o29x9865 : Panels.Entry := ⟨((385,-58,194),(-110,290,305),(170,319,-242)),4,6,3⟩
/-- Rotation entry 9866 in the three-prime certificates modulo 29. -/
noncomputable def o29x9866 : Panels.Entry := ⟨((-315,-300,0),(0,0,-435),(-300,315,0)),0,0,1⟩
/-- Rotation entry 9867 in the three-prime certificates modulo 29. -/
noncomputable def o29x9867 : Panels.Entry :=
  ⟨((-145,290,290),(-10,-310,305),(-410,-95,-110)),1,0,22⟩
/-- Rotation entry 9868 in the three-prime certificates modulo 29. -/
noncomputable def o29x9868 : Panels.Entry := ⟨((-385,-70,-190),(170,110,-385),(-110,415,70)),1,0,23⟩
/-- Rotation entry 9869 in the three-prime certificates modulo 29. -/
noncomputable def o29x9869 : Panels.Entry := ⟨((-385,70,-190),(110,415,-70),(-170,110,385)),3,0,25⟩
/-- Rotation entry 9870 in the three-prime certificates modulo 29. -/
noncomputable def o29x9870 : Panels.Entry := ⟨((-189,300,-252),(180,315,240),(-348,0,261)),0,2,17⟩
/-- Rotation entry 9871 in the three-prime certificates modulo 29. -/
noncomputable def o29x9871 : Panels.Entry := ⟨((-261,240,252),(348,180,189),(0,-315,300)),0,2,30⟩
/-- Rotation entry 9872 in the three-prime certificates modulo 29. -/
noncomputable def o29x9872 : Panels.Entry := ⟨((-165,360,-180),(396,180,-3),(-72,165,396)),0,3,14⟩
/-- Rotation entry 9873 in the three-prime certificates modulo 29. -/
noncomputable def o29x9873 : Panels.Entry :=
  ⟨((-381,-180,108),(108,-360,-219),(-180,165,-360)),0,3,23⟩
/-- Rotation entry 9874 in the three-prime certificates modulo 29. -/
noncomputable def o29x9874 : Panels.Entry :=
  ⟨((-261,-252,240),(0,-300,-315),(-348,189,-180)),0,4,30⟩
/-- Rotation entry 9875 in the three-prime certificates modulo 29. -/
noncomputable def o29x9875 : Panels.Entry := ⟨((-45,432,-24),(240,45,360),(-360,-24,243)),0,5,21⟩
/-- Rotation entry 9876 in the three-prime certificates modulo 29. -/
noncomputable def o29x9876 : Panels.Entry := ⟨((-165,396,72),(360,180,-165),(180,3,396)),0,6,7⟩
/-- Rotation entry 9877 in the three-prime certificates modulo 29. -/
noncomputable def o29x9877 : Panels.Entry := ⟨((-45,432,24),(360,24,243),(-240,-45,360)),0,6,22⟩
/-- Rotation entry 9878 in the three-prime certificates modulo 29. -/
noncomputable def o29x9878 : Panels.Entry := ⟨((-287,-266,190),(-190,-70,-385),(-266,337,70)),1,1,5⟩
/-- Rotation entry 9879 in the three-prime certificates modulo 29. -/
noncomputable def o29x9879 : Panels.Entry := ⟨((-353,10,-254),(46,430,-47),(-250,65,350)),1,2,27⟩
/-- Rotation entry 9880 in the three-prime certificates modulo 29. -/
noncomputable def o29x9880 : Panels.Entry := ⟨((-415,-10,-130),(98,-310,-289),(86,305,-298)),1,3,9⟩
/-- Rotation entry 9881 in the three-prime certificates modulo 29. -/
noncomputable def o29x9881 : Panels.Entry :=
  ⟨((-175,-190,350),(14,-385,-202),(-398,70,-161)),1,3,24⟩
/-- Rotation entry 9882 in the three-prime certificates modulo 29. -/
noncomputable def o29x9882 : Panels.Entry := ⟨((-415,-46,122),(70,-422,79),(-110,-95,-410)),1,5,20⟩
/-- Rotation entry 9883 in the three-prime certificates modulo 29. -/
noncomputable def o29x9883 : Panels.Entry := ⟨((-289,-130,298),(98,-415,-86),(-310,-10,-305)),2,2,7⟩
/-- Rotation entry 9884 in the three-prime certificates modulo 29. -/
noncomputable def o29x9884 : Panels.Entry :=
  ⟨((-415,-70,-110),(130,-194,-367),(-10,383,-206)),2,5,14⟩
/-- Rotation entry 9885 in the three-prime certificates modulo 29. -/
noncomputable def o29x9885 : Panels.Entry :=
  ⟨((-145,254,322),(290,-178,271),(-290,-305,110)),2,5,29⟩
/-- Rotation entry 9886 in the three-prime certificates modulo 29. -/
noncomputable def o29x9886 : Panels.Entry := ⟨((-319,58,290),(250,-175,310),(-158,-394,-95)),3,1,6⟩
/-- Rotation entry 9887 in the three-prime certificates modulo 29. -/
noncomputable def o29x9887 : Panels.Entry :=
  ⟨((-385,-194,-58),(-110,305,-290),(-170,242,319)),3,6,4⟩
/-- Rotation entry 9888 in the three-prime certificates modulo 29. -/
noncomputable def o29x9888 : Panels.Entry := ⟨((-305,-298,-86),(-10,130,-415),(-310,289,98)),3,6,24⟩
/-- Rotation entry 9889 in the three-prime certificates modulo 29. -/
noncomputable def o29x9889 : Panels.Entry := ⟨((-95,74,418),(-110,-418,49),(-410,95,-110)),3,6,28⟩
/-- Rotation entry 9890 in the three-prime certificates modulo 29. -/
noncomputable def o29x9890 : Panels.Entry := ⟨((-415,-86,-98),(10,305,-310),(-130,298,289)),4,5,24⟩
/-- Rotation entry 9891 in the three-prime certificates modulo 29. -/
noncomputable def o29x9891 : Panels.Entry := ⟨((-415,130,10),(-70,-194,-383),(110,367,-206)),4,6,11⟩
/-- Rotation entry 9892 in the three-prime certificates modulo 29. -/
noncomputable def o29x9892 : Panels.Entry :=
  ⟨((-385,-14,202),(190,-175,350),(-70,-398,-161)),4,6,17⟩
/-- Rotation entry 9893 in the three-prime certificates modulo 29. -/
noncomputable def o29x9893 : Panels.Entry := ⟨((-415,-98,-86),(10,-310,305),(-130,289,298)),4,6,27⟩
/-- Rotation entry 9894 in the three-prime certificates modulo 29. -/
noncomputable def o29x9894 : Panels.Entry := ⟨((-315,0,300),(-300,0,-315),(0,435,0)),0,0,3⟩
/-- Rotation entry 9895 in the three-prime certificates modulo 29. -/
noncomputable def o29x9895 : Panels.Entry := ⟨((45,240,360),(240,-315,180),(-360,-180,165)),0,0,7⟩
/-- Rotation entry 9896 in the three-prime certificates modulo 29. -/
noncomputable def o29x9896 : Panels.Entry :=
  ⟨((-315,240,180),(-180,-360,165),(-240,-45,-360)),0,0,21⟩
/-- Rotation entry 9897 in the three-prime certificates modulo 29. -/
noncomputable def o29x9897 : Panels.Entry := ⟨((-315,240,-180),(240,45,-360),(180,360,165)),0,0,22⟩
/-- Rotation entry 9898 in the three-prime certificates modulo 29. -/
noncomputable def o29x9898 : Panels.Entry := ⟨((-435,0,0),(0,315,-300),(0,300,315)),0,0,30⟩
/-- Rotation entry 9899 in the three-prime certificates modulo 29. -/
noncomputable def o29x9899 : Panels.Entry := ⟨((95,410,110),(290,-145,290),(-310,-10,305)),1,0,8⟩
/-- Rotation entry 9900 in the three-prime certificates modulo 29. -/
noncomputable def o29x9900 : Panels.Entry := ⟨((-175,350,190),(-250,65,-350),(310,250,-175)),2,0,28⟩
/-- Rotation entry 9901 in the three-prime certificates modulo 29. -/
noncomputable def o29x9901 : Panels.Entry :=
  ⟨((-219,108,360),(108,-381,180),(-360,-180,-165)),0,1,8⟩
/-- Rotation entry 9902 in the three-prime certificates modulo 29. -/
noncomputable def o29x9902 : Panels.Entry := ⟨((-3,396,180),(180,165,-360),(396,-72,165)),0,1,26⟩
/-- Rotation entry 9903 in the three-prime certificates modulo 29. -/
noncomputable def o29x9903 : Panels.Entry :=
  ⟨((-219,360,108),(-360,-165,-180),(108,180,-381)),0,2,11⟩
/-- Rotation entry 9904 in the three-prime certificates modulo 29. -/
noncomputable def o29x9904 : Panels.Entry := ⟨((-261,348,0),(240,180,315),(-252,-189,300)),0,4,6⟩
/-- Rotation entry 9905 in the three-prime certificates modulo 29. -/
noncomputable def o29x9905 : Panels.Entry := ⟨((-45,360,240),(432,24,45),(-24,-243,360)),0,4,12⟩
/-- Rotation entry 9906 in the three-prime certificates modulo 29. -/
noncomputable def o29x9906 : Panels.Entry := ⟨((-189,252,-300),(348,261,0),(-180,240,315)),0,4,19⟩
/-- Rotation entry 9907 in the three-prime certificates modulo 29. -/
noncomputable def o29x9907 : Panels.Entry := ⟨((165,-72,396),(-180,-396,3),(-360,165,180)),0,6,6⟩
/-- Rotation entry 9908 in the three-prime certificates modulo 29. -/
noncomputable def o29x9908 : Panels.Entry := ⟨((45,-24,432),(-360,-243,24),(-240,360,45)),0,6,26⟩
/-- Rotation entry 9909 in the three-prime certificates modulo 29. -/
noncomputable def o29x9909 : Panels.Entry := ⟨((-305,310,10),(298,289,130),(86,98,-415)),1,1,20⟩
/-- Rotation entry 9910 in the three-prime certificates modulo 29. -/
noncomputable def o29x9910 : Panels.Entry := ⟨((-305,10,310),(298,130,289),(86,-415,98)),1,2,18⟩
/-- Rotation entry 9911 in the three-prime certificates modulo 29. -/
noncomputable def o29x9911 : Panels.Entry :=
  ⟨((-271,110,-322),(290,290,-145),(-178,305,254)),1,3,20⟩
/-- Rotation entry 9912 in the three-prime certificates modulo 29. -/
noncomputable def o29x9912 : Panels.Entry := ⟨((-31,-142,410),(-58,-406,-145),(-430,65,-10)),1,4,26⟩
/-- Rotation entry 9913 in the three-prime certificates modulo 29. -/
noncomputable def o29x9913 : Panels.Entry :=
  ⟨((-95,-158,394),(-310,-250,-175),(-290,319,58)),1,6,27⟩
/-- Rotation entry 9914 in the three-prime certificates modulo 29. -/
noncomputable def o29x9914 : Panels.Entry :=
  ⟨((-241,362,10),(-262,-166,-305),(250,175,-310)),2,1,11⟩
/-- Rotation entry 9915 in the three-prime certificates modulo 29. -/
noncomputable def o29x9915 : Panels.Entry := ⟨((-95,-110,410),(74,-418,-95),(-418,-49,-110)),2,1,12⟩
/-- Rotation entry 9916 in the three-prime certificates modulo 29. -/
noncomputable def o29x9916 : Panels.Entry := ⟨((-289,98,310),(-130,-415,10),(-298,86,-305)),2,1,13⟩
/-- Rotation entry 9917 in the three-prime certificates modulo 29. -/
noncomputable def o29x9917 : Panels.Entry :=
  ⟨((-175,-250,310),(-58,-319,-290),(-394,158,-95)),2,1,20⟩
/-- Rotation entry 9918 in the three-prime certificates modulo 29. -/
noncomputable def o29x9918 : Panels.Entry :=
  ⟨((-385,14,202),(-190,-175,-350),(-70,398,-161)),2,5,15⟩
/-- Rotation entry 9919 in the three-prime certificates modulo 29. -/
noncomputable def o29x9919 : Panels.Entry :=
  ⟨((-415,110,70),(-130,-367,-194),(-10,206,-383)),2,6,16⟩
/-- Rotation entry 9920 in the three-prime certificates modulo 29. -/
noncomputable def o29x9920 : Panels.Entry := ⟨((-31,142,410),(430,65,10),(58,-406,145)),3,1,24⟩
/-- Rotation entry 9921 in the three-prime certificates modulo 29. -/
noncomputable def o29x9921 : Panels.Entry := ⟨((-415,130,-10),(70,194,-383),(110,367,206)),3,5,12⟩
/-- Rotation entry 9922 in the three-prime certificates modulo 29. -/
noncomputable def o29x9922 : Panels.Entry :=
  ⟨((-385,-170,110),(-170,143,-374),(-110,374,193)),3,6,9⟩
/-- Rotation entry 9923 in the three-prime certificates modulo 29. -/
noncomputable def o29x9923 : Panels.Entry := ⟨((193,374,110),(110,-170,385),(-374,143,170)),4,1,18⟩
/-- Rotation entry 9924 in the three-prime certificates modulo 29. -/
noncomputable def o29x9924 : Panels.Entry := ⟨((-415,10,130),(-86,305,-298),(98,310,289)),4,2,8⟩
/-- Rotation entry 9925 in the three-prime certificates modulo 29. -/
noncomputable def o29x9925 : Panels.Entry := ⟨((79,410,122),(-70,-110,415),(-422,95,-46)),4,2,10⟩
/-- Rotation entry 9926 in the three-prime certificates modulo 29. -/
noncomputable def o29x9926 : Panels.Entry := ⟨((-161,350,-202),(-398,-175,14),(-70,190,385)),4,3,20⟩
/-- Rotation entry 9927 in the three-prime certificates modulo 29. -/
noncomputable def o29x9927 : Panels.Entry := ⟨((-161,-202,350),(-398,14,-175),(-70,385,190)),4,4,18⟩
/-- Rotation entry 9928 in the three-prime certificates modulo 29. -/
noncomputable def o29x9928 : Panels.Entry := ⟨((145,290,290),(334,-262,95),(-238,-191,310)),4,4,27⟩
/-- Rotation entry 9929 in the three-prime certificates modulo 29. -/
noncomputable def o29x9929 : Panels.Entry := ⟨((-175,166,-362),(310,305,-10),(-250,262,241)),4,5,6⟩
/-- Rotation entry 9930 in the three-prime certificates modulo 29. -/
noncomputable def o29x9930 : Panels.Entry := ⟨((-415,70,-110),(130,194,-367),(10,383,206)),4,6,20⟩
/-- Rotation entry 9931 in the three-prime certificates modulo 29. -/
noncomputable def o29x9931 : Panels.Entry := ⟨((-319,290,58),(290,290,145),(-58,-145,406)),2,2,0⟩
/-- Rotation entry 9932 in the three-prime certificates modulo 29. -/
noncomputable def o29x9932 : Panels.Entry :=
  ⟨((-315,288,84),(-240,-315,180),(-180,-84,-387)),0,5,10⟩
/-- Rotation entry 9933 in the three-prime certificates modulo 29. -/
noncomputable def o29x9933 : Panels.Entry := ⟨((-315,288,-84),(-240,-315,-180),(180,84,-387)),0,6,9⟩
/-- Rotation entry 9934 in the three-prime certificates modulo 29. -/
noncomputable def o29x9934 : Panels.Entry := ⟨((257,350,26),(326,-250,143),(-130,65,410)),1,2,9⟩
/-- Rotation entry 9935 in the three-prime certificates modulo 29. -/
noncomputable def o29x9935 : Panels.Entry := ⟨((-65,10,430),(406,145,58),(142,-410,31)),1,2,14⟩
/-- Rotation entry 9936 in the three-prime certificates modulo 29. -/
noncomputable def o29x9936 : Panels.Entry := ⟨((-65,130,410),(-266,-338,65),(338,-241,130)),2,1,27⟩
/-- Rotation entry 9937 in the three-prime certificates modulo 29. -/
noncomputable def o29x9937 : Panels.Entry := ⟨((-65,410,130),(-266,65,-338),(338,130,-241)),3,2,24⟩
/-- Rotation entry 9938 in the three-prime certificates modulo 29. -/
noncomputable def o29x9938 : Panels.Entry := ⟨((65,350,250),(-250,-175,310),(-350,190,-175)),2,0,11⟩
/-- Rotation entry 9939 in the three-prime certificates modulo 29. -/
noncomputable def o29x9939 : Panels.Entry := ⟨((257,326,130),(350,-250,-65),(-26,-143,410)),2,1,15⟩
/-- Rotation entry 9940 in the three-prime certificates modulo 29. -/
noncomputable def o29x9940 : Panels.Entry := ⟨((-415,-46,-122),(-70,422,79),(-110,-95,410)),2,6,19⟩
/-- Rotation entry 9941 in the three-prime certificates modulo 29. -/
noncomputable def o29x9941 : Panels.Entry := ⟨((-415,-122,-46),(-70,79,422),(-110,410,-95)),3,5,16⟩
/-- Rotation entry 9942 in the three-prime certificates modulo 29. -/
noncomputable def o29x9942 : Panels.Entry :=
  ⟨((-315,-240,180),(288,-315,84),(-84,-180,-387)),0,2,27⟩
/-- Rotation entry 9943 in the three-prime certificates modulo 29. -/
noncomputable def o29x9943 : Panels.Entry := ⟨((-333,240,144),(240,360,-45),(144,-45,408)),0,3,24⟩
/-- Rotation entry 9944 in the three-prime certificates modulo 29. -/
noncomputable def o29x9944 : Panels.Entry := ⟨((-315,180,-240),(0,-348,-261),(300,189,-252)),0,6,24⟩
/-- Rotation entry 9945 in the three-prime certificates modulo 29. -/
noncomputable def o29x9945 : Panels.Entry := ⟨((-161,-398,70),(-202,14,-385),(-350,175,190)),1,1,10⟩
/-- Rotation entry 9946 in the three-prime certificates modulo 29. -/
noncomputable def o29x9946 : Panels.Entry := ⟨((-161,70,-398),(202,385,-14),(-350,190,175)),1,2,12⟩
/-- Rotation entry 9947 in the three-prime certificates modulo 29. -/
noncomputable def o29x9947 : Panels.Entry := ⟨((-257,130,-326),(26,410,143),(-350,-65,250)),1,2,19⟩
/-- Rotation entry 9948 in the three-prime certificates modulo 29. -/
noncomputable def o29x9948 : Panels.Entry := ⟨((-385,-202,14),(190,-350,175),(70,-161,-398)),1,5,19⟩
/-- Rotation entry 9949 in the three-prime certificates modulo 29. -/
noncomputable def o29x9949 : Panels.Entry := ⟨((-385,14,-202),(190,175,-350),(70,-398,-161)),1,6,16⟩
/-- Rotation entry 9950 in the three-prime certificates modulo 29. -/
noncomputable def o29x9950 : Panels.Entry := ⟨((-175,310,-250),(362,10,-241),(166,305,262)),3,3,18⟩
/-- Rotation entry 9951 in the three-prime certificates modulo 29. -/
noncomputable def o29x9951 : Panels.Entry :=
  ⟨((-385,190,-70),(-202,-350,161),(-14,-175,-398)),3,3,27⟩
/-- Rotation entry 9952 in the three-prime certificates modulo 29. -/
noncomputable def o29x9952 : Panels.Entry :=
  ⟨((-241,250,-262),(-10,310,305),(-362,-175,166)),3,3,28⟩
/-- Rotation entry 9953 in the three-prime certificates modulo 29. -/
noncomputable def o29x9953 : Panels.Entry := ⟨((-257,26,350),(130,410,65),(326,-143,250)),4,4,11⟩
/-- Rotation entry 9954 in the three-prime certificates modulo 29. -/
noncomputable def o29x9954 : Panels.Entry := ⟨((65,430,10),(-130,10,415),(-410,65,-130)),4,0,16⟩
/-- Rotation entry 9955 in the three-prime certificates modulo 29. -/
noncomputable def o29x9955 : Panels.Entry := ⟨((-353,46,-250),(-10,-430,-65),(254,47,-350)),2,1,10⟩
/-- Rotation entry 9956 in the three-prime certificates modulo 29. -/
noncomputable def o29x9956 : Panels.Entry := ⟨((305,310,10),(166,-175,362),(-262,250,241)),4,3,13⟩
/-- Rotation entry 9957 in the three-prime certificates modulo 29. -/
noncomputable def o29x9957 : Panels.Entry := ⟨((65,-10,430),(406,145,-58),(142,-410,-31)),2,3,13⟩
/-- Rotation entry 9958 in the three-prime certificates modulo 29. -/
noncomputable def o29x9958 : Panels.Entry := ⟨((-243,360,-24),(-360,-240,45),(-24,-45,-432)),0,2,16⟩
/-- Rotation entry 9959 in the three-prime certificates modulo 29. -/
noncomputable def o29x9959 : Panels.Entry := ⟨((145,290,-290),(290,145,290),(-290,290,145)),3,0,0⟩
/-- Rotation entry 9960 in the three-prime certificates modulo 29. -/
noncomputable def o29x9960 : Panels.Entry := ⟨((143,410,26),(250,-65,-350),(326,-130,257)),1,3,27⟩
/-- Rotation entry 9961 in the three-prime certificates modulo 29. -/
noncomputable def o29x9961 : Panels.Entry := ⟨((165,-180,360),(-72,-396,-165),(-396,-3,180)),0,1,16⟩
/-- Rotation entry 9962 in the three-prime certificates modulo 29. -/
noncomputable def o29x9962 : Panels.Entry := ⟨((45,-240,360),(144,-333,-240),(-408,-144,-45)),0,1,9⟩
/-- Rotation entry 9963 in the three-prime certificates modulo 29. -/
noncomputable def o29x9963 : Panels.Entry := ⟨((-47,-46,430),(350,250,65),(254,-353,-10)),3,1,18⟩
/-- Rotation entry 9964 in the three-prime certificates modulo 29. -/
noncomputable def o29x9964 : Panels.Entry :=
  ⟨((143,-250,326),(-26,-350,-257),(-410,-65,130)),1,3,17⟩
/-- Rotation entry 9965 in the three-prime certificates modulo 29. -/
noncomputable def o29x9965 : Panels.Entry :=
  ⟨((-315,180,240),(180,-165,360),(-240,-360,-45)),0,0,23⟩
/-- Rotation entry 9966 in the three-prime certificates modulo 29. -/
noncomputable def o29x9966 : Panels.Entry := ⟨((-385,110,170),(70,415,-110),(190,70,385)),1,0,5⟩
/-- Rotation entry 9967 in the three-prime certificates modulo 29. -/
noncomputable def o29x9967 : Panels.Entry := ⟨((-305,310,10),(110,95,410),(-290,-290,145)),1,0,20⟩
/-- Rotation entry 9968 in the three-prime certificates modulo 29. -/
noncomputable def o29x9968 : Panels.Entry :=
  ⟨((-145,-10,410),(290,-310,95),(-290,-305,-110)),1,0,30⟩
/-- Rotation entry 9969 in the three-prime certificates modulo 29. -/
noncomputable def o29x9969 : Panels.Entry := ⟨((-243,-360,-24),(-24,45,-432),(-360,240,45)),0,2,18⟩
/-- Rotation entry 9970 in the three-prime certificates modulo 29. -/
noncomputable def o29x9970 : Panels.Entry := ⟨((-145,290,-290),(322,271,110),(-254,178,305)),2,1,26⟩
/-- Rotation entry 9971 in the three-prime certificates modulo 29. -/
noncomputable def o29x9971 : Panels.Entry := ⟨((-305,10,-310),(-86,415,98),(-298,-130,289)),2,3,17⟩
/-- Rotation entry 9972 in the three-prime certificates modulo 29. -/
noncomputable def o29x9972 : Panels.Entry := ⟨((-305,-310,10),(-86,98,415),(-298,289,-130)),3,4,14⟩
/-- Rotation entry 9973 in the three-prime certificates modulo 29. -/
noncomputable def o29x9973 : Panels.Entry := ⟨((-175,166,362),(250,-262,241),(-310,-305,-10)),3,6,5⟩
/-- Rotation entry 9974 in the three-prime certificates modulo 29. -/
noncomputable def o29x9974 : Panels.Entry := ⟨((-385,190,70),(70,266,-337),(-190,-287,-266)),4,5,28⟩
/-- Rotation entry 9975 in the three-prime certificates modulo 29. -/
noncomputable def o29x9975 : Panels.Entry :=
  ⟨((-305,-178,254),(290,-290,145),(-110,-271,-322)),4,6,6⟩
/-- Rotation entry 9976 in the three-prime certificates modulo 29. -/
noncomputable def o29x9976 : Panels.Entry := ⟨((-385,70,190),(70,-337,266),(-190,-266,-287)),4,6,26⟩
/-- Rotation entry 9977 in the three-prime certificates modulo 29. -/
noncomputable def o29x9977 : Panels.Entry := ⟨((-189,300,252),(-180,-315,240),(-348,0,-261)),0,3,18⟩
/-- Rotation entry 9978 in the three-prime certificates modulo 29. -/
noncomputable def o29x9978 : Panels.Entry := ⟨((-315,300,0),(-180,-189,-348),(240,252,-261)),0,6,4⟩
/-- Rotation entry 9979 in the three-prime certificates modulo 29. -/
noncomputable def o29x9979 : Panels.Entry := ⟨((-241,-10,362),(250,310,175),(262,-305,166)),1,2,10⟩
/-- Rotation entry 9980 in the three-prime certificates modulo 29. -/
noncomputable def o29x9980 : Panels.Entry := ⟨((-161,202,350),(70,385,-190),(398,14,175)),2,1,16⟩
/-- Rotation entry 9981 in the three-prime certificates modulo 29. -/
noncomputable def o29x9981 : Panels.Entry := ⟨((-65,250,350),(410,143,-26),(130,-326,257)),2,5,9⟩
/-- Rotation entry 9982 in the three-prime certificates modulo 29. -/
noncomputable def o29x9982 : Panels.Entry := ⟨((95,290,310),(410,-145,10),(-110,-290,305)),2,0,3⟩
/-- Rotation entry 9983 in the three-prime certificates modulo 29. -/
noncomputable def o29x9983 : Panels.Entry := ⟨((165,396,-72),(180,-3,396),(-360,180,165)),0,5,9⟩
/-- Rotation entry 9984 in the three-prime certificates modulo 29. -/
noncomputable def o29x9984 : Panels.Entry := ⟨((-145,-290,-290),(58,290,-319),(-406,145,58)),4,3,0⟩
/-- Rotation entry 9985 in the three-prime certificates modulo 29. -/
noncomputable def o29x9985 : Panels.Entry :=
  ⟨((-175,-310,-250),(190,175,-350),(-350,250,-65)),1,0,16⟩
/-- Rotation entry 9986 in the three-prime certificates modulo 29. -/
noncomputable def o29x9986 : Panels.Entry := ⟨((-65,-430,10),(-130,10,-415),(-410,65,130)),3,0,15⟩
/-- Rotation entry 9987 in the three-prime certificates modulo 29. -/
noncomputable def o29x9987 : Panels.Entry :=
  ⟨((-315,-180,-240),(300,-189,-252),(0,348,-261)),0,5,26⟩
/-- Rotation entry 9988 in the three-prime certificates modulo 29. -/
noncomputable def o29x9988 : Panels.Entry := ⟨((-353,46,250),(10,430,-65),(254,47,350)),1,1,9⟩
/-- Rotation entry 9989 in the three-prime certificates modulo 29. -/
noncomputable def o29x9989 : Panels.Entry := ⟨((-3,180,396),(-396,-165,72),(-180,360,-165)),0,2,28⟩
/-- Rotation entry 9990 in the three-prime certificates modulo 29. -/
noncomputable def o29x9990 : Panels.Entry := ⟨((-145,-406,58),(290,-145,-290),(-290,58,-319)),2,6,0⟩
/-- Rotation entry 9991 in the three-prime certificates modulo 29. -/
noncomputable def o29x9991 : Panels.Entry :=
  ⟨((-305,-310,-10),(290,-290,145),(110,-95,-410)),4,0,13⟩
/-- Rotation entry 9992 in the three-prime certificates modulo 29. -/
noncomputable def o29x9992 : Panels.Entry :=
  ⟨((-219,-360,-108),(360,-165,-180),(-108,180,-381)),0,3,6⟩
/-- Rotation entry 9993 in the three-prime certificates modulo 29. -/
noncomputable def o29x9993 : Panels.Entry := ⟨((-261,0,348),(-252,-300,-189),(-240,315,-180)),0,3,7⟩
/-- Rotation entry 9994 in the three-prime certificates modulo 29. -/
noncomputable def o29x9994 : Panels.Entry :=
  ⟨((-165,-396,-72),(180,-3,-396),(-360,180,-165)),0,6,10⟩
/-- Rotation entry 9995 in the three-prime certificates modulo 29. -/
noncomputable def o29x9995 : Panels.Entry :=
  ⟨((-165,-360,180),(360,-219,-108),(-180,-108,-381)),0,6,19⟩
/-- Rotation entry 9996 in the three-prime certificates modulo 29. -/
noncomputable def o29x9996 : Panels.Entry := ⟨((-191,238,310),(-262,-334,95),(-290,145,-290)),1,4,8⟩
/-- Rotation entry 9997 in the three-prime certificates modulo 29. -/
noncomputable def o29x9997 : Panels.Entry := ⟨((-289,-298,-130),(310,-305,10),(98,86,-415)),1,4,11⟩
/-- Rotation entry 9998 in the three-prime certificates modulo 29. -/
noncomputable def o29x9998 : Panels.Entry := ⟨((-143,-326,-250),(26,257,-350),(-410,130,65)),2,4,13⟩
/-- Rotation entry 9999 in the three-prime certificates modulo 29. -/
noncomputable def o29x9999 : Panels.Entry := ⟨((-385,-70,190),(14,398,175),(202,-161,350)),2,4,24⟩
/-- Rotation entry 10000 in the three-prime certificates modulo 29. -/
noncomputable def o29x10000 : Panels.Entry :=
  ⟨((-319,250,158),(58,-175,394),(-290,-310,-95)),3,2,29⟩
/-- Rotation entry 10001 in the three-prime certificates modulo 29. -/
noncomputable def o29x10001 : Panels.Entry := ⟨((-95,74,-418),(110,418,49),(-410,95,110)),4,5,27⟩
/-- Rotation entry 10002 in the three-prime certificates modulo 29. -/
noncomputable def o29x10002 : Panels.Entry := ⟨((-175,362,-166),(310,10,-305),(250,241,262)),1,6,8⟩
/-- Rotation entry 10003 in the three-prime certificates modulo 29. -/
noncomputable def o29x10003 : Panels.Entry := ⟨((-435,0,0),(0,348,261),(0,-261,348)),0,6,0⟩
/-- Rotation entry 10004 in the three-prime certificates modulo 29. -/
noncomputable def o29x10004 : Panels.Entry := ⟨((-189,180,-348),(-252,240,261),(-300,-315,0)),0,3,4⟩
/-- Rotation entry 10005 in the three-prime certificates modulo 29. -/
noncomputable def o29x10005 : Panels.Entry := ⟨((45,-360,240),(-24,-243,-360),(-432,-24,45)),0,4,11⟩
/-- Rotation entry 10006 in the three-prime certificates modulo 29. -/
noncomputable def o29x10006 : Panels.Entry :=
  ⟨((-3,-396,180),(180,-165,-360),(-396,-72,-165)),0,4,24⟩
/-- Rotation entry 10007 in the three-prime certificates modulo 29. -/
noncomputable def o29x10007 : Panels.Entry :=
  ⟨((-175,-310,250),(394,-95,158),(58,-290,-319)),2,3,15⟩
/-- Rotation entry 10008 in the three-prime certificates modulo 29. -/
noncomputable def o29x10008 : Panels.Entry := ⟨((-47,46,-430),(254,353,10),(-350,250,65)),2,4,15⟩
/-- Rotation entry 10009 in the three-prime certificates modulo 29. -/
noncomputable def o29x10009 : Panels.Entry :=
  ⟨((-319,-58,290),(-250,-175,-310),(-158,394,-95)),1,4,12⟩
/-- Rotation entry 10010 in the three-prime certificates modulo 29. -/
noncomputable def o29x10010 : Panels.Entry := ⟨((-65,130,-410),(350,257,26),(-250,326,143)),1,5,28⟩
/-- Rotation entry 10011 in the three-prime certificates modulo 29. -/
noncomputable def o29x10011 : Panels.Entry := ⟨((-145,-290,290),(406,-58,145),(58,-319,-290)),3,4,0⟩
/-- Rotation entry 10012 in the three-prime certificates modulo 29. -/
noncomputable def o29x10012 : Panels.Entry := ⟨((-261,0,-348),(-240,315,180),(-252,-300,189)),0,2,8⟩
/-- Rotation entry 10013 in the three-prime certificates modulo 29. -/
noncomputable def o29x10013 : Panels.Entry := ⟨((-431,10,58),(-10,410,-145),(58,145,406)),1,3,4⟩
/-- Rotation entry 10014 in the three-prime certificates modulo 29. -/
noncomputable def o29x10014 : Panels.Entry :=
  ⟨((-65,-338,-266),(130,241,-338),(-410,130,-65)),1,6,14⟩
/-- Rotation entry 10015 in the three-prime certificates modulo 29. -/
noncomputable def o29x10015 : Panels.Entry := ⟨((-95,410,110),(-290,-145,290),(-310,10,-305)),4,0,9⟩
/-- Rotation entry 10016 in the three-prime certificates modulo 29. -/
noncomputable def o29x10016 : Panels.Entry := ⟨((65,406,-142),(-10,145,410),(-430,58,-31)),3,5,3⟩
/-- Rotation entry 10017 in the three-prime certificates modulo 29. -/
noncomputable def o29x10017 : Panels.Entry :=
  ⟨((-385,190,70),(-14,-175,398),(-202,-350,-161)),4,2,28⟩
/-- Rotation entry 10018 in the three-prime certificates modulo 29. -/
noncomputable def o29x10018 : Panels.Entry :=
  ⟨((-95,-110,-410),(290,290,-145),(-310,305,-10)),1,0,11⟩
/-- Rotation entry 10019 in the three-prime certificates modulo 29. -/
noncomputable def o29x10019 : Panels.Entry := ⟨((-65,250,-350),(430,46,-47),(-10,353,254)),1,5,10⟩
/-- Rotation entry 10020 in the three-prime certificates modulo 29. -/
noncomputable def o29x10020 : Panels.Entry :=
  ⟨((-165,180,-360),(180,-315,-240),(360,240,-45)),0,0,16⟩
/-- Rotation entry 10021 in the three-prime certificates modulo 29. -/
noncomputable def o29x10021 : Panels.Entry :=
  ⟨((-175,-250,-310),(350,65,-250),(-190,350,-175)),1,0,19⟩
/-- Rotation entry 10022 in the three-prime certificates modulo 29. -/
noncomputable def o29x10022 : Panels.Entry :=
  ⟨((95,310,-290),(-262,-191,-290),(-334,238,145)),4,1,4⟩
/-- Rotation entry 10023 in the three-prime certificates modulo 29. -/
noncomputable def o29x10023 : Panels.Entry := ⟨((-47,-46,-430),(350,250,-65),(-254,353,-10)),4,1,17⟩
/-- Rotation entry 10024 in the three-prime certificates modulo 29. -/
noncomputable def o29x10024 : Panels.Entry := ⟨((-243,-360,24),(360,-240,45),(24,-45,-432)),0,3,17⟩
/-- Rotation entry 10025 in the three-prime certificates modulo 29. -/
noncomputable def o29x10025 : Panels.Entry := ⟨((-435,0,0),(0,51,-432),(0,432,51)),0,5,29⟩
/-- Rotation entry 10026 in the three-prime certificates modulo 29. -/
noncomputable def o29x10026 : Panels.Entry := ⟨((65,-142,406),(-10,410,145),(-430,-31,58)),2,6,4⟩
/-- Rotation entry 10027 in the three-prime certificates modulo 29. -/
noncomputable def o29x10027 : Panels.Entry :=
  ⟨((-175,-386,98),(-350,98,-239),(-190,175,350)),3,6,18⟩
/-- Rotation entry 10028 in the three-prime certificates modulo 29. -/
noncomputable def o29x10028 : Panels.Entry :=
  ⟨((-385,110,-170),(-58,290,319),(-194,-305,242)),2,3,6⟩
/-- Rotation entry 10029 in the three-prime certificates modulo 29. -/
noncomputable def o29x10029 : Panels.Entry :=
  ⟨((95,-290,310),(-262,-290,-191),(-334,145,238)),4,2,3⟩
/-- Rotation entry 10030 in the three-prime certificates modulo 29. -/
noncomputable def o29x10030 : Panels.Entry := ⟨((-271,290,178),(110,290,-305),(322,145,254)),2,3,3⟩
/-- Rotation entry 10031 in the three-prime certificates modulo 29. -/
noncomputable def o29x10031 : Panels.Entry :=
  ⟨((-337,70,-266),(70,-385,-190),(266,190,-287)),4,2,18⟩
/-- Rotation entry 10032 in the three-prime certificates modulo 29. -/
noncomputable def o29x10032 : Panels.Entry := ⟨((-3,180,-396),(396,165,72),(-180,360,165)),0,3,27⟩
/-- Rotation entry 10033 in the three-prime certificates modulo 29. -/
noncomputable def o29x10033 : Panels.Entry := ⟨((45,432,-24),(240,-45,-360),(360,-24,243)),0,5,28⟩
/-- Rotation entry 10034 in the three-prime certificates modulo 29. -/
noncomputable def o29x10034 : Panels.Entry := ⟨((65,410,-130),(338,-130,-241),(266,65,338)),1,2,26⟩
/-- Rotation entry 10035 in the three-prime certificates modulo 29. -/
noncomputable def o29x10035 : Panels.Entry := ⟨((-45,240,-360),(360,-180,-165),(240,315,180)),0,0,9⟩
/-- Rotation entry 10036 in the three-prime certificates modulo 29. -/
noncomputable def o29x10036 : Panels.Entry :=
  ⟨((-305,-10,-310),(110,-410,-95),(290,145,-290)),4,0,15⟩
/-- Rotation entry 10037 in the three-prime certificates modulo 29. -/
noncomputable def o29x10037 : Panels.Entry := ⟨((31,142,-410),(-58,-406,-145),(-430,65,-10)),1,4,26⟩
/-- Rotation entry 10038 in the three-prime certificates modulo 29. -/
noncomputable def o29x10038 : Panels.Entry := ⟨((-145,406,58),(-10,58,-431),(410,145,10)),4,5,3⟩
/-- Rotation entry 10039 in the three-prime certificates modulo 29. -/
noncomputable def o29x10039 : Panels.Entry :=
  ⟨((-175,250,-310),(58,-319,-290),(394,158,-95)),3,4,13⟩
/-- Rotation entry 10040 in the three-prime certificates modulo 29. -/
noncomputable def o29x10040 : Panels.Entry :=
  ⟨((-381,108,180),(-180,-360,-165),(-108,219,-360)),0,4,22⟩
/-- Rotation entry 10041 in the three-prime certificates modulo 29. -/
noncomputable def o29x10041 : Panels.Entry := ⟨((-333,144,240),(-240,45,-360),(144,408,-45)),0,4,27⟩
/-- Rotation entry 10042 in the three-prime certificates modulo 29. -/
noncomputable def o29x10042 : Panels.Entry :=
  ⟨((-385,14,-202),(-70,398,161),(-190,-175,350)),1,6,16⟩
/-- Rotation entry 10043 in the three-prime certificates modulo 29. -/
noncomputable def o29x10043 : Panels.Entry := ⟨((145,334,238),(290,-262,191),(-290,-95,310)),1,6,29⟩
/-- Rotation entry 10044 in the three-prime certificates modulo 29. -/
noncomputable def o29x10044 : Panels.Entry := ⟨((-305,-110,290),(178,271,290),(254,-322,145)),2,4,4⟩
/-- Rotation entry 10045 in the three-prime certificates modulo 29. -/
noncomputable def o29x10045 : Panels.Entry := ⟨((-271,178,290),(110,-305,290),(322,254,145)),3,4,4⟩
/-- Rotation entry 10046 in the three-prime certificates modulo 29. -/
noncomputable def o29x10046 : Panels.Entry := ⟨((-415,70,110),(-46,-422,95),(-122,-79,-410)),3,4,19⟩
/-- Rotation entry 10047 in the three-prime certificates modulo 29. -/
noncomputable def o29x10047 : Panels.Entry := ⟨((79,-70,422),(410,-110,-95),(-122,-415,-46)),4,2,24⟩
/-- Rotation entry 10048 in the three-prime certificates modulo 29. -/
noncomputable def o29x10048 : Panels.Entry :=
  ⟨((-175,190,350),(-310,175,-250),(250,350,-65)),3,0,26⟩
/-- Rotation entry 10049 in the three-prime certificates modulo 29. -/
noncomputable def o29x10049 : Panels.Entry := ⟨((65,-130,410),(430,10,-65),(-10,-415,-130)),1,0,28⟩
/-- Rotation entry 10050 in the three-prime certificates modulo 29. -/
noncomputable def o29x10050 : Panels.Entry := ⟨((-305,298,-86),(10,130,415),(-310,-289,98)),1,5,26⟩
/-- Rotation entry 10051 in the three-prime certificates modulo 29. -/
noncomputable def o29x10051 : Panels.Entry := ⟨((31,-410,142),(-58,-145,-406),(-430,-10,65)),1,3,28⟩
/-- Rotation entry 10052 in the three-prime certificates modulo 29. -/
noncomputable def o29x10052 : Panels.Entry :=
  ⟨((65,-250,350),(350,-175,-190),(-250,-310,-175)),1,0,10⟩
/-- Rotation entry 10053 in the three-prime certificates modulo 29. -/
noncomputable def o29x10053 : Panels.Entry :=
  ⟨((-315,-180,240),(240,-360,45),(-180,-165,-360)),0,0,25⟩
/-- Rotation entry 10054 in the three-prime certificates modulo 29. -/
noncomputable def o29x10054 : Panels.Entry :=
  ⟨((-145,-290,-290),(410,-95,-110),(-10,310,-305)),4,0,27⟩
/-- Rotation entry 10055 in the three-prime certificates modulo 29. -/
noncomputable def o29x10055 : Panels.Entry :=
  ⟨((-261,-348,0),(240,-180,315),(252,-189,-300)),0,1,12⟩
/-- Rotation entry 10056 in the three-prime certificates modulo 29. -/
noncomputable def o29x10056 : Panels.Entry :=
  ⟨((-315,-240,-180),(288,-315,-84),(84,180,-387)),0,3,28⟩
/-- Rotation entry 10057 in the three-prime certificates modulo 29. -/
noncomputable def o29x10057 : Panels.Entry := ⟨((-429,72,0),(72,429,0),(0,0,435)),0,4,1⟩
/-- Rotation entry 10058 in the three-prime certificates modulo 29. -/
noncomputable def o29x10058 : Panels.Entry := ⟨((-367,206,110),(130,10,415),(-194,-383,70)),1,4,17⟩
/-- Rotation entry 10059 in the three-prime certificates modulo 29. -/
noncomputable def o29x10059 : Panels.Entry :=
  ⟨((-161,-398,-70),(350,-175,190),(202,-14,-385)),2,1,9⟩
/-- Rotation entry 10060 in the three-prime certificates modulo 29. -/
noncomputable def o29x10060 : Panels.Entry := ⟨((-383,-206,-10),(-70,110,415),(194,-367,130)),2,4,8⟩
/-- Rotation entry 10061 in the three-prime certificates modulo 29. -/
noncomputable def o29x10061 : Panels.Entry := ⟨((-161,-70,-398),(350,190,-175),(-202,385,14)),3,2,6⟩
/-- Rotation entry 10062 in the three-prime certificates modulo 29. -/
noncomputable def o29x10062 : Panels.Entry := ⟨((-431,-10,-58),(10,410,-145),(-58,145,406)),4,2,1⟩
/-- Rotation entry 10063 in the three-prime certificates modulo 29. -/
noncomputable def o29x10063 : Panels.Entry :=
  ⟨((-189,-180,348),(300,-315,0),(-252,-240,-261)),0,2,1⟩
/-- Rotation entry 10064 in the three-prime certificates modulo 29. -/
noncomputable def o29x10064 : Panels.Entry := ⟨((-51,-432,0),(0,0,-435),(-432,51,0)),0,4,4⟩
/-- Rotation entry 10065 in the three-prime certificates modulo 29. -/
noncomputable def o29x10065 : Panels.Entry := ⟨((-415,-70,110),(-46,422,95),(122,-79,410)),1,1,13⟩
/-- Rotation entry 10066 in the three-prime certificates modulo 29. -/
noncomputable def o29x10066 : Panels.Entry :=
  ⟨((-191,238,-310),(-290,145,290),(-262,-334,-95)),2,4,7⟩
/-- Rotation entry 10067 in the three-prime certificates modulo 29. -/
noncomputable def o29x10067 : Panels.Entry := ⟨((-95,290,-310),(158,319,250),(-394,58,175)),4,1,3⟩
/-- Rotation entry 10068 in the three-prime certificates modulo 29. -/
noncomputable def o29x10068 : Panels.Entry :=
  ⟨((45,-360,-240),(360,165,-180),(-240,180,-315)),0,0,12⟩
/-- Rotation entry 10069 in the three-prime certificates modulo 29. -/
noncomputable def o29x10069 : Panels.Entry :=
  ⟨((-95,-290,310),(410,-145,-10),(-110,-290,-305)),1,0,2⟩
/-- Rotation entry 10070 in the three-prime certificates modulo 29. -/
noncomputable def o29x10070 : Panels.Entry :=
  ⟨((-65,350,-250),(-250,175,310),(-350,-190,-175)),4,0,5⟩
/-- Rotation entry 10071 in the three-prime certificates modulo 29. -/
noncomputable def o29x10071 : Panels.Entry := ⟨((-45,-240,-360),(408,-144,45),(144,333,-240)),0,4,7⟩
/-- Rotation entry 10072 in the three-prime certificates modulo 29. -/
noncomputable def o29x10072 : Panels.Entry := ⟨((-47,-350,-254),(430,-65,10),(46,250,-353)),1,3,26⟩
/-- Rotation entry 10073 in the three-prime certificates modulo 29. -/
noncomputable def o29x10073 : Panels.Entry := ⟨((-95,110,-410),(422,70,-79),(-46,415,122)),3,2,5⟩
/-- Rotation entry 10074 in the three-prime certificates modulo 29. -/
noncomputable def o29x10074 : Panels.Entry := ⟨((-191,-290,262),(238,145,334),(310,-290,-95)),1,2,3⟩
/-- Rotation entry 10075 in the three-prime certificates modulo 29. -/
noncomputable def o29x10075 : Panels.Entry :=
  ⟨((95,-310,290),(158,-250,-319),(-394,-175,-58)),1,3,1⟩
/-- Rotation entry 10076 in the three-prime certificates modulo 29. -/
noncomputable def o29x10076 : Panels.Entry :=
  ⟨((-305,-290,-110),(-310,290,95),(-10,-145,410)),1,0,3⟩
/-- Rotation entry 10077 in the three-prime certificates modulo 29. -/
noncomputable def o29x10077 : Panels.Entry :=
  ⟨((65,-250,-350),(250,310,-175),(-350,175,-190)),2,0,9⟩
/-- Rotation entry 10078 in the three-prime certificates modulo 29. -/
noncomputable def o29x10078 : Panels.Entry := ⟨((-305,-310,10),(-290,290,145),(110,-95,410)),3,0,14⟩
/-- Rotation entry 10079 in the three-prime certificates modulo 29. -/
noncomputable def o29x10079 : Panels.Entry :=
  ⟨((261,-252,-240),(0,300,-315),(-348,-189,-180)),0,1,29⟩
/-- Rotation entry 10080 in the three-prime certificates modulo 29. -/
noncomputable def o29x10080 : Panels.Entry :=
  ⟨((-305,-290,110),(-178,290,271),(254,-145,322)),2,2,2⟩
/-- Rotation entry 10081 in the three-prime certificates modulo 29. -/
noncomputable def o29x10081 : Panels.Entry :=
  ⟨((-337,-70,-266),(-266,190,287),(-70,-385,190)),2,2,16⟩
/-- Rotation entry 10082 in the three-prime certificates modulo 29. -/
noncomputable def o29x10082 : Panels.Entry :=
  ⟨((-319,-250,-158),(-290,310,95),(-58,-175,394)),2,3,29⟩
/-- Rotation entry 10083 in the three-prime certificates modulo 29. -/
noncomputable def o29x10083 : Panels.Entry := ⟨((-79,-422,-70),(410,-95,110),(122,46,-415)),3,1,28⟩
/-- Rotation entry 10084 in the three-prime certificates modulo 29. -/
noncomputable def o29x10084 : Panels.Entry := ⟨((-415,10,-130),(-98,-310,289),(86,-305,-298)),3,3,7⟩
/-- Rotation entry 10085 in the three-prime certificates modulo 29. -/
noncomputable def o29x10085 : Panels.Entry :=
  ⟨((-367,-194,-130),(-206,383,10),(-110,-70,415)),3,4,27⟩
/-- Rotation entry 10086 in the three-prime certificates modulo 29. -/
noncomputable def o29x10086 : Panels.Entry := ⟨((-337,-266,70),(-70,190,385),(266,-287,190)),4,1,20⟩
/-- Rotation entry 10087 in the three-prime certificates modulo 29. -/
noncomputable def o29x10087 : Panels.Entry := ⟨((-319,-290,58),(-250,310,175),(158,-95,394)),4,2,7⟩
/-- Rotation entry 10088 in the three-prime certificates modulo 29. -/
noncomputable def o29x10088 : Panels.Entry := ⟨((-367,-206,110),(-194,383,70),(130,-10,415)),3,1,15⟩
/-- Rotation entry 10089 in the three-prime certificates modulo 29. -/
noncomputable def o29x10089 : Panels.Entry := ⟨((-47,350,-254),(-46,250,353),(-430,-65,-10)),3,3,24⟩
/-- Rotation entry 10090 in the three-prime certificates modulo 29. -/
noncomputable def o29x10090 : Panels.Entry :=
  ⟨((165,-360,180),(360,45,-240),(-180,-240,-315)),0,0,14⟩
/-- Rotation entry 10091 in the three-prime certificates modulo 29. -/
noncomputable def o29x10091 : Panels.Entry := ⟨((145,-410,10),(58,10,-431),(-406,-145,-58)),1,2,29⟩
/-- Rotation entry 10092 in the three-prime certificates modulo 29. -/
noncomputable def o29x10092 : Panels.Entry := ⟨((191,-262,-290),(310,-95,290),(238,334,-145)),2,1,4⟩
/-- Rotation entry 10093 in the three-prime certificates modulo 29. -/
noncomputable def o29x10093 : Panels.Entry :=
  ⟨((175,-350,190),(386,98,-175),(-98,-239,-350)),1,1,27⟩
/-- Rotation entry 10094 in the three-prime certificates modulo 29. -/
noncomputable def o29x10094 : Panels.Entry := ⟨((-31,142,-410),(-430,-65,10),(58,-406,-145)),4,1,23⟩
/-- Rotation entry 10095 in the three-prime certificates modulo 29. -/
noncomputable def o29x10095 : Panels.Entry := ⟨((-31,-410,142),(-430,10,-65),(58,-145,-406)),4,2,21⟩
/-- Rotation entry 10096 in the three-prime certificates modulo 29. -/
noncomputable def o29x10096 : Panels.Entry := ⟨((-333,240,-144),(240,360,45),(-144,45,408)),0,2,23⟩
/-- Rotation entry 10097 in the three-prime certificates modulo 29. -/
noncomputable def o29x10097 : Panels.Entry :=
  ⟨((-305,290,-110),(-310,-290,95),(10,-145,-410)),3,0,3⟩
/-- Rotation entry 10098 in the three-prime certificates modulo 29. -/
noncomputable def o29x10098 : Panels.Entry :=
  ⟨((-305,310,-10),(-298,-289,130),(-86,-98,-415)),2,1,19⟩
/-- Rotation entry 10099 in the three-prime certificates modulo 29. -/
noncomputable def o29x10099 : Panels.Entry := ⟨((-261,-240,252),(0,315,300),(348,-180,189)),0,2,29⟩
/-- Rotation entry 10100 in the three-prime certificates modulo 29. -/
noncomputable def o29x10100 : Panels.Entry :=
  ⟨((145,-290,290),(322,-110,-271),(-254,-305,-178)),2,3,21⟩
/-- Rotation entry 10101 in the three-prime certificates modulo 29. -/
noncomputable def o29x10101 : Panels.Entry := ⟨((289,-298,-130),(-98,86,-415),(-310,-305,10)),4,1,6⟩
/-- Rotation entry 10102 in the three-prime certificates modulo 29. -/
noncomputable def o29x10102 : Panels.Entry :=
  ⟨((-305,-110,-290),(254,-322,-145),(178,271,-290)),1,4,4⟩
/-- Rotation entry 10103 in the three-prime certificates modulo 29. -/
noncomputable def o29x10103 : Panels.Entry :=
  ⟨((-319,-158,-250),(58,-394,175),(290,-95,-310)),3,4,30⟩
/-- Rotation entry 10104 in the three-prime certificates modulo 29. -/
noncomputable def o29x10104 : Panels.Entry :=
  ⟨((-175,350,-190),(-398,-161,70),(14,-202,-385)),1,4,27⟩
/-- Rotation entry 10105 in the three-prime certificates modulo 29. -/
noncomputable def o29x10105 : Panels.Entry := ⟨((-385,170,-110),(194,242,-305),(58,319,290)),2,1,8⟩
/-- Rotation entry 10106 in the three-prime certificates modulo 29. -/
noncomputable def o29x10106 : Panels.Entry :=
  ⟨((-319,-250,158),(-58,-175,-394),(-290,310,-95)),1,2,30⟩
/-- Rotation entry 10107 in the three-prime certificates modulo 29. -/
noncomputable def o29x10107 : Panels.Entry := ⟨((305,110,-290),(-10,410,145),(-310,95,-290)),2,0,4⟩
/-- Rotation entry 10108 in the three-prime certificates modulo 29. -/
noncomputable def o29x10108 : Panels.Entry :=
  ⟨((-143,-170,-374),(-170,385,-110),(-374,-110,193)),1,2,21⟩
/-- Rotation entry 10109 in the three-prime certificates modulo 29. -/
noncomputable def o29x10109 : Panels.Entry :=
  ⟨((-241,130,-338),(-338,65,266),(-130,-410,-65)),4,2,11⟩
/-- Rotation entry 10110 in the three-prime certificates modulo 29. -/
noncomputable def o29x10110 : Panels.Entry :=
  ⟨((175,-310,250),(190,-175,-350),(-350,-250,-65)),3,0,18⟩
/-- Rotation entry 10111 in the three-prime certificates modulo 29. -/
noncomputable def o29x10111 : Panels.Entry := ⟨((-45,-360,240),(-24,243,360),(432,-24,45)),0,1,6⟩
/-- Rotation entry 10112 in the three-prime certificates modulo 29. -/
noncomputable def o29x10112 : Panels.Entry := ⟨((-31,-430,58),(-142,65,406),(410,-10,145)),2,3,1⟩
/-- Rotation entry 10113 in the three-prime certificates modulo 29. -/
noncomputable def o29x10113 : Panels.Entry :=
  ⟨((191,-262,290),(310,-95,-290),(-238,-334,-145)),1,1,4⟩
/-- Rotation entry 10114 in the three-prime certificates modulo 29. -/
noncomputable def o29x10114 : Panels.Entry :=
  ⟨((-385,-110,170),(-194,305,-242),(58,290,319)),3,2,11⟩
/-- Rotation entry 10115 in the three-prime certificates modulo 29. -/
noncomputable def o29x10115 : Panels.Entry :=
  ⟨((-333,-240,-144),(144,45,-408),(-240,360,-45)),0,2,25⟩
/-- Rotation entry 10116 in the three-prime certificates modulo 29. -/
noncomputable def o29x10116 : Panels.Entry :=
  ⟨((-381,180,108),(180,165,360),(-108,-360,219)),0,3,25⟩
/-- Rotation entry 10117 in the three-prime certificates modulo 29. -/
noncomputable def o29x10117 : Panels.Entry := ⟨((-315,0,-300),(180,-348,-189),(240,261,-252)),0,5,2⟩
/-- Rotation entry 10118 in the three-prime certificates modulo 29. -/
noncomputable def o29x10118 : Panels.Entry :=
  ⟨((-415,110,-70),(-10,206,383),(-130,-367,194)),1,5,15⟩
/-- Rotation entry 10119 in the three-prime certificates modulo 29. -/
noncomputable def o29x10119 : Panels.Entry :=
  ⟨((-415,-130,10),(110,-367,-206),(-70,194,-383)),2,5,5⟩
/-- Rotation entry 10120 in the three-prime certificates modulo 29. -/
noncomputable def o29x10120 : Panels.Entry := ⟨((-31,430,-58),(142,65,406),(-410,-10,145)),3,2,4⟩
/-- Rotation entry 10121 in the three-prime certificates modulo 29. -/
noncomputable def o29x10121 : Panels.Entry := ⟨((65,250,-350),(130,326,257),(-410,143,26)),4,6,7⟩
/-- Rotation entry 10122 in the three-prime certificates modulo 29. -/
noncomputable def o29x10122 : Panels.Entry := ⟨((45,240,-360),(432,-45,24),(24,360,243)),0,3,8⟩
/-- Rotation entry 10123 in the three-prime certificates modulo 29. -/
noncomputable def o29x10123 : Panels.Entry := ⟨((95,410,-110),(422,-79,70),(-46,122,415)),2,1,7⟩
/-- Rotation entry 10124 in the three-prime certificates modulo 29. -/
noncomputable def o29x10124 : Panels.Entry :=
  ⟨((-175,250,310),(166,-262,305),(-362,-241,-10)),4,1,14⟩
/-- Rotation entry 10125 in the three-prime certificates modulo 29. -/
noncomputable def o29x10125 : Panels.Entry :=
  ⟨((-175,-14,-398),(190,-385,-70),(350,202,-161)),4,6,10⟩
/-- Rotation entry 10126 in the three-prime certificates modulo 29. -/
noncomputable def o29x10126 : Panels.Entry :=
  ⟨((-385,-110,-170),(-190,70,385),(70,-415,110)),4,0,12⟩
/-- Rotation entry 10127 in the three-prime certificates modulo 29. -/
noncomputable def o29x10127 : Panels.Entry :=
  ⟨((-241,-262,-250),(362,-166,-175),(-10,305,-310)),1,4,25⟩
/-- Rotation entry 10128 in the three-prime certificates modulo 29. -/
noncomputable def o29x10128 : Panels.Entry :=
  ⟨((-95,-290,-310),(394,58,-175),(-158,319,-250)),2,4,3⟩
/-- Rotation entry 10129 in the three-prime certificates modulo 29. -/
noncomputable def o29x10129 : Panels.Entry := ⟨((-95,-410,-110),(418,-110,49),(74,95,-418)),1,2,8⟩
/-- Rotation entry 10130 in the three-prime certificates modulo 29. -/
noncomputable def o29x10130 : Panels.Entry := ⟨((145,10,-410),(406,-65,142),(58,430,31)),1,3,30⟩
/-- Rotation entry 10131 in the three-prime certificates modulo 29. -/
noncomputable def o29x10131 : Panels.Entry := ⟨((95,110,-410),(310,-305,-10),(290,290,145)),2,0,12⟩
/-- Rotation entry 10132 in the three-prime certificates modulo 29. -/
noncomputable def o29x10132 : Panels.Entry :=
  ⟨((-145,290,290),(254,-178,305),(-322,-271,110)),1,1,25⟩
/-- Rotation entry 10133 in the three-prime certificates modulo 29. -/
noncomputable def o29x10133 : Panels.Entry := ⟨((-319,242,170),(290,305,110),(58,-194,385)),1,4,30⟩
/-- Rotation entry 10134 in the three-prime certificates modulo 29. -/
noncomputable def o29x10134 : Panels.Entry :=
  ⟨((-175,-98,-386),(-190,-350,175),(350,-239,-98)),4,6,14⟩
/-- Rotation entry 10135 in the three-prime certificates modulo 29. -/
noncomputable def o29x10135 : Panels.Entry := ⟨((-305,110,290),(310,95,290),(-10,-410,145)),4,0,1⟩
/-- Rotation entry 10136 in the three-prime certificates modulo 29. -/
noncomputable def o29x10136 : Panels.Entry :=
  ⟨((-257,-326,130),(350,-250,65),(-26,-143,-410)),1,1,16⟩
/-- Rotation entry 10137 in the three-prime certificates modulo 29. -/
noncomputable def o29x10137 : Panels.Entry :=
  ⟨((-415,-130,-10),(98,-289,-310),(-86,298,-305)),1,4,6⟩
/-- Rotation entry 10138 in the three-prime certificates modulo 29. -/
noncomputable def o29x10138 : Panels.Entry :=
  ⟨((-385,-190,70),(14,-175,-398),(-202,350,-161)),2,2,22⟩
/-- Rotation entry 10139 in the three-prime certificates modulo 29. -/
noncomputable def o29x10139 : Panels.Entry :=
  ⟨((-271,-290,178),(322,-145,254),(110,-290,-305)),4,3,3⟩
/-- Rotation entry 10140 in the three-prime certificates modulo 29. -/
noncomputable def o29x10140 : Panels.Entry := ⟨((-189,-252,300),(180,240,315),(348,-261,0)),0,1,14⟩
/-- Rotation entry 10141 in the three-prime certificates modulo 29. -/
noncomputable def o29x10141 : Panels.Entry := ⟨((-45,240,360),(432,45,24),(24,-360,243)),0,3,10⟩
/-- Rotation entry 10142 in the three-prime certificates modulo 29. -/
noncomputable def o29x10142 : Panels.Entry :=
  ⟨((-45,-408,-144),(-240,144,-333),(-360,-45,240)),0,5,14⟩
/-- Rotation entry 10143 in the three-prime certificates modulo 29. -/
noncomputable def o29x10143 : Panels.Entry := ⟨((-305,-10,310),(-298,130,-289),(86,415,98)),3,2,16⟩
/-- Rotation entry 10144 in the three-prime certificates modulo 29. -/
noncomputable def o29x10144 : Panels.Entry := ⟨((145,-58,406),(410,10,-145),(-10,-431,-58)),3,5,4⟩
/-- Rotation entry 10145 in the three-prime certificates modulo 29. -/
noncomputable def o29x10145 : Panels.Entry := ⟨((-415,-110,-70),(122,-410,-79),(46,95,-422)),3,2,17⟩
/-- Rotation entry 10146 in the three-prime certificates modulo 29. -/
noncomputable def o29x10146 : Panels.Entry := ⟨((-65,-250,350),(350,175,190),(250,-310,-175)),4,0,7⟩
/-- Rotation entry 10147 in the three-prime certificates modulo 29. -/
noncomputable def o29x10147 : Panels.Entry := ⟨((145,-290,290),(410,110,-95),(10,-305,-310)),2,0,26⟩
/-- Rotation entry 10148 in the three-prime certificates modulo 29. -/
noncomputable def o29x10148 : Panels.Entry :=
  ⟨((-305,178,-254),(-110,271,322),(-290,-290,145)),1,6,11⟩
/-- Rotation entry 10149 in the three-prime certificates modulo 29. -/
noncomputable def o29x10149 : Panels.Entry := ⟨((-385,170,110),(-70,110,-415),(190,385,70)),1,0,7⟩
/-- Rotation entry 10150 in the three-prime certificates modulo 29. -/
noncomputable def o29x10150 : Panels.Entry :=
  ⟨((241,-338,130),(130,-65,-410),(-338,-266,-65)),1,4,9⟩
/-- Rotation entry 10151 in the three-prime certificates modulo 29. -/
noncomputable def o29x10151 : Panels.Entry :=
  ⟨((-383,-70,-194),(-206,110,367),(10,-415,130)),3,2,22⟩
/-- Rotation entry 10152 in the three-prime certificates modulo 29. -/
noncomputable def o29x10152 : Panels.Entry := ⟨((145,-406,-58),(10,65,-430),(-410,-142,-31)),4,5,11⟩
/-- Rotation entry 10153 in the three-prime certificates modulo 29. -/
noncomputable def o29x10153 : Panels.Entry := ⟨((95,110,410),(418,49,-110),(74,-418,95)),1,1,11⟩
/-- Rotation entry 10154 in the three-prime certificates modulo 29. -/
noncomputable def o29x10154 : Panels.Entry := ⟨((415,130,-10),(130,-410,65),(-10,65,430)),2,0,5⟩
/-- Rotation entry 10155 in the three-prime certificates modulo 29. -/
noncomputable def o29x10155 : Panels.Entry :=
  ⟨((-145,410,10),(-290,-95,-310),(290,110,-305)),2,0,30⟩
/-- Rotation entry 10156 in the three-prime certificates modulo 29. -/
noncomputable def o29x10156 : Panels.Entry := ⟨((415,110,70),(70,-385,190),(-110,170,385)),3,0,17⟩
/-- Rotation entry 10157 in the three-prime certificates modulo 29. -/
noncomputable def o29x10157 : Panels.Entry := ⟨((387,180,-84),(180,-240,315),(-84,315,288)),0,2,20⟩
/-- Rotation entry 10158 in the three-prime certificates modulo 29. -/
noncomputable def o29x10158 : Panels.Entry := ⟨((261,252,240),(348,-189,-180),(0,-300,315)),0,4,29⟩
/-- Rotation entry 10159 in the three-prime certificates modulo 29. -/
noncomputable def o29x10159 : Panels.Entry := ⟨((315,300,0),(180,-189,-348),(240,-252,261)),0,6,1⟩
/-- Rotation entry 10160 in the three-prime certificates modulo 29. -/
noncomputable def o29x10160 : Panels.Entry := ⟨((315,84,288),(-240,-180,315),(-180,387,84)),0,6,5⟩
/-- Rotation entry 10161 in the three-prime certificates modulo 29. -/
noncomputable def o29x10161 : Panels.Entry :=
  ⟨((-45,408,-144),(-240,-144,-333),(360,-45,-240)),0,6,20⟩
/-- Rotation entry 10162 in the three-prime certificates modulo 29. -/
noncomputable def o29x10162 : Panels.Entry := ⟨((305,290,-110),(242,-319,-170),(194,-58,385)),2,1,2⟩
/-- Rotation entry 10163 in the three-prime certificates modulo 29. -/
noncomputable def o29x10163 : Panels.Entry := ⟨((289,310,98),(298,-305,86),(130,10,-415)),2,3,18⟩
/-- Rotation entry 10164 in the three-prime certificates modulo 29. -/
noncomputable def o29x10164 : Panels.Entry := ⟨((271,290,178),(322,-145,-254),(110,-290,305)),3,2,2⟩
/-- Rotation entry 10165 in the three-prime certificates modulo 29. -/
noncomputable def o29x10165 : Panels.Entry := ⟨((-31,430,58),(-410,-10,-145),(142,65,-406)),4,3,4⟩
/-- Rotation entry 10166 in the three-prime certificates modulo 29. -/
noncomputable def o29x10166 : Panels.Entry :=
  ⟨((175,-190,350),(-250,-350,-65),(-310,175,250)),4,0,25⟩
/-- Rotation entry 10167 in the three-prime certificates modulo 29. -/
noncomputable def o29x10167 : Panels.Entry := ⟨((189,300,-252),(348,0,261),(-180,315,240)),0,3,16⟩
/-- Rotation entry 10168 in the three-prime certificates modulo 29. -/
noncomputable def o29x10168 : Panels.Entry := ⟨((45,144,-408),(360,-240,-45),(240,333,144)),0,5,18⟩
/-- Rotation entry 10169 in the three-prime certificates modulo 29. -/
noncomputable def o29x10169 : Panels.Entry := ⟨((175,394,58),(250,-158,319),(-310,95,290)),1,6,4⟩
/-- Rotation entry 10170 in the three-prime certificates modulo 29. -/
noncomputable def o29x10170 : Panels.Entry := ⟨((-145,58,-406),(290,-290,-145),(290,319,-58)),3,5,0⟩
/-- Rotation entry 10171 in the three-prime certificates modulo 29. -/
noncomputable def o29x10171 : Panels.Entry :=
  ⟨((-145,406,-58),(-290,-58,319),(-290,-145,-290)),3,6,0⟩
/-- Rotation entry 10172 in the three-prime certificates modulo 29. -/
noncomputable def o29x10172 : Panels.Entry := ⟨((-145,290,-290),(410,95,-110),(10,310,305)),2,0,21⟩
/-- Rotation entry 10173 in the three-prime certificates modulo 29. -/
noncomputable def o29x10173 : Panels.Entry := ⟨((175,250,-310),(190,-350,-175),(350,65,250)),2,0,20⟩
/-- Rotation entry 10174 in the three-prime certificates modulo 29. -/
noncomputable def o29x10174 : Panels.Entry := ⟨((189,348,180),(300,0,-315),(252,-261,240)),0,4,2⟩
/-- Rotation entry 10175 in the three-prime certificates modulo 29. -/
noncomputable def o29x10175 : Panels.Entry := ⟨((219,108,-360),(360,-180,165),(108,381,180)),0,4,10⟩
/-- Rotation entry 10176 in the three-prime certificates modulo 29. -/
noncomputable def o29x10176 : Panels.Entry :=
  ⟨((-319,170,242),(-290,-110,-305),(58,385,-194)),1,3,29⟩
/-- Rotation entry 10177 in the three-prime certificates modulo 29. -/
noncomputable def o29x10177 : Panels.Entry :=
  ⟨((271,322,-110),(290,-145,290),(-178,254,305)),1,4,18⟩
/-- Rotation entry 10178 in the three-prime certificates modulo 29. -/
noncomputable def o29x10178 : Panels.Entry := ⟨((-79,410,-122),(-422,-95,-46),(70,-110,-415)),2,2,8⟩
/-- Rotation entry 10179 in the three-prime certificates modulo 29. -/
noncomputable def o29x10179 : Panels.Entry :=
  ⟨((-65,430,-10),(-350,-47,254),(-250,-46,-353)),2,5,18⟩
/-- Rotation entry 10180 in the three-prime certificates modulo 29. -/
noncomputable def o29x10180 : Panels.Entry := ⟨((145,58,-406),(-410,31,-142),(10,430,65)),2,5,10⟩
/-- Rotation entry 10181 in the three-prime certificates modulo 29. -/
noncomputable def o29x10181 : Panels.Entry := ⟨((165,180,360),(396,-3,-180),(72,-396,165)),0,4,18⟩
/-- Rotation entry 10182 in the three-prime certificates modulo 29. -/
noncomputable def o29x10182 : Panels.Entry := ⟨((175,-14,398),(350,-202,-161),(-190,-385,70)),2,5,8⟩
/-- Rotation entry 10183 in the three-prime certificates modulo 29. -/
noncomputable def o29x10183 : Panels.Entry := ⟨((261,348,0),(252,-189,300),(-240,180,315)),0,1,11⟩
/-- Rotation entry 10184 in the three-prime certificates modulo 29. -/
noncomputable def o29x10184 : Panels.Entry := ⟨((353,254,10),(250,-350,65),(-46,47,430)),2,1,23⟩
/-- Rotation entry 10185 in the three-prime certificates modulo 29. -/
noncomputable def o29x10185 : Panels.Entry :=
  ⟨((-145,290,-290),(-254,178,305),(322,271,110)),2,1,26⟩
/-- Rotation entry 10186 in the three-prime certificates modulo 29. -/
noncomputable def o29x10186 : Panels.Entry := ⟨((175,350,190),(-14,-202,385),(-398,161,70)),3,1,21⟩
/-- Rotation entry 10187 in the three-prime certificates modulo 29. -/
noncomputable def o29x10187 : Panels.Entry := ⟨((145,410,10),(-58,10,431),(-406,145,-58)),3,2,30⟩
/-- Rotation entry 10188 in the three-prime certificates modulo 29. -/
noncomputable def o29x10188 : Panels.Entry := ⟨((305,110,290),(-194,385,58),(242,170,-319)),1,2,4⟩
/-- Rotation entry 10189 in the three-prime certificates modulo 29. -/
noncomputable def o29x10189 : Panels.Entry := ⟨((319,-58,-290),(242,-194,305),(170,385,110)),3,1,27⟩
/-- Rotation entry 10190 in the three-prime certificates modulo 29. -/
noncomputable def o29x10190 : Panels.Entry := ⟨((-95,290,310),(-110,290,-305),(410,145,-10)),3,0,2⟩
/-- Rotation entry 10191 in the three-prime certificates modulo 29. -/
noncomputable def o29x10191 : Panels.Entry := ⟨((315,-180,-240),(288,84,315),(84,387,-180)),0,1,23⟩
/-- Rotation entry 10192 in the three-prime certificates modulo 29. -/
noncomputable def o29x10192 : Panels.Entry := ⟨((65,-10,-430),(-350,-254,-47),(250,-353,46)),1,5,14⟩
/-- Rotation entry 10193 in the three-prime certificates modulo 29. -/
noncomputable def o29x10193 : Panels.Entry :=
  ⟨((-305,110,-290),(-10,-410,-145),(310,95,-290)),3,0,1⟩
/-- Rotation entry 10194 in the three-prime certificates modulo 29. -/
noncomputable def o29x10194 : Panels.Entry :=
  ⟨((165,360,-180),(-396,180,-3),(-72,-165,-396)),0,2,19⟩
/-- Rotation entry 10195 in the three-prime certificates modulo 29. -/
noncomputable def o29x10195 : Panels.Entry :=
  ⟨((-95,310,-290),(-262,191,290),(-334,-238,-145)),1,4,1⟩
/-- Rotation entry 10196 in the three-prime certificates modulo 29. -/
noncomputable def o29x10196 : Panels.Entry := ⟨((289,130,-298),(310,10,305),(98,-415,-86)),2,2,7⟩
/-- Rotation entry 10197 in the three-prime certificates modulo 29. -/
noncomputable def o29x10197 : Panels.Entry := ⟨((383,206,10),(-70,110,415),(194,-367,130)),2,4,8⟩
/-- Rotation entry 10198 in the three-prime certificates modulo 29. -/
noncomputable def o29x10198 : Panels.Entry := ⟨((143,26,-410),(-250,350,-65),(326,257,130)),2,4,23⟩
/-- Rotation entry 10199 in the three-prime certificates modulo 29. -/
noncomputable def o29x10199 : Panels.Entry :=
  ⟨((145,290,-290),(-238,310,191),(-334,-95,-262)),3,2,23⟩
/-- Rotation entry 10200 in the three-prime certificates modulo 29. -/
noncomputable def o29x10200 : Panels.Entry :=
  ⟨((145,-290,-290),(238,-191,310),(334,262,-95)),1,1,22⟩
/-- Rotation entry 10201 in the three-prime certificates modulo 29. -/
noncomputable def o29x10201 : Panels.Entry :=
  ⟨((-381,108,-180),(108,-219,-360),(180,360,-165)),0,4,21⟩
/-- Rotation entry 10202 in the three-prime certificates modulo 29. -/
noncomputable def o29x10202 : Panels.Entry := ⟨((65,-10,-430),(-142,410,-31),(406,145,58)),1,2,14⟩
/-- Rotation entry 10203 in the three-prime certificates modulo 29. -/
noncomputable def o29x10203 : Panels.Entry := ⟨((-65,10,-430),(-350,-254,47),(250,-353,-46)),2,6,13⟩
/-- Rotation entry 10204 in the three-prime certificates modulo 29. -/
noncomputable def o29x10204 : Panels.Entry := ⟨((241,338,130),(-338,266,-65),(130,65,-410)),3,1,7⟩
/-- Rotation entry 10205 in the three-prime certificates modulo 29. -/
noncomputable def o29x10205 : Panels.Entry := ⟨((241,362,10),(-262,166,305),(-250,175,-310)),3,4,6⟩
/-- Rotation entry 10206 in the three-prime certificates modulo 29. -/
noncomputable def o29x10206 : Panels.Entry := ⟨((-145,-10,-410),(406,58,-145),(-58,431,10)),2,1,29⟩
/-- Rotation entry 10207 in the three-prime certificates modulo 29. -/
noncomputable def o29x10207 : Panels.Entry := ⟨((95,422,46),(410,-79,-122),(110,-70,415)),2,5,22⟩
/-- Rotation entry 10208 in the three-prime certificates modulo 29. -/
noncomputable def o29x10208 : Panels.Entry := ⟨((-79,422,70),(122,-46,415),(-410,-95,110)),2,4,21⟩
/-- Rotation entry 10209 in the three-prime certificates modulo 29. -/
noncomputable def o29x10209 : Panels.Entry := ⟨((-415,122,-46),(-110,-410,-95),(70,79,-422)),1,6,18⟩
/-- Rotation entry 10210 in the three-prime certificates modulo 29. -/
noncomputable def o29x10210 : Panels.Entry := ⟨((145,334,-238),(290,-262,-191),(290,95,310)),2,5,30⟩
/-- Rotation entry 10211 in the three-prime certificates modulo 29. -/
noncomputable def o29x10211 : Panels.Entry :=
  ⟨((-271,322,-110),(-290,-145,290),(-178,-254,-305)),4,1,15⟩
/-- Rotation entry 10212 in the three-prime certificates modulo 29. -/
noncomputable def o29x10212 : Panels.Entry := ⟨((353,254,-10),(46,-47,430),(-250,350,65)),1,1,24⟩
/-- Rotation entry 10213 in the three-prime certificates modulo 29. -/
noncomputable def o29x10213 : Panels.Entry := ⟨((161,70,-398),(350,190,175),(-202,385,-14)),4,3,5⟩
/-- Rotation entry 10214 in the three-prime certificates modulo 29. -/
noncomputable def o29x10214 : Panels.Entry := ⟨((319,158,-250),(290,-95,310),(-58,394,175)),4,4,29⟩
/-- Rotation entry 10215 in the three-prime certificates modulo 29. -/
noncomputable def o29x10215 : Panels.Entry := ⟨((145,406,-58),(10,-65,-430),(410,-142,31)),2,6,5⟩
/-- Rotation entry 10216 in the three-prime certificates modulo 29. -/
noncomputable def o29x10216 : Panels.Entry :=
  ⟨((-367,110,206),(-130,-415,-10),(-194,70,-383)),1,3,14⟩
/-- Rotation entry 10217 in the three-prime certificates modulo 29. -/
noncomputable def o29x10217 : Panels.Entry := ⟨((145,410,-10),(-290,110,305),(-290,95,-310)),4,0,29⟩
/-- Rotation entry 10218 in the three-prime certificates modulo 29. -/
noncomputable def o29x10218 : Panels.Entry :=
  ⟨((145,238,-334),(-290,-191,-262),(290,-310,-95)),2,6,29⟩
/-- Rotation entry 10219 in the three-prime certificates modulo 29. -/
noncomputable def o29x10219 : Panels.Entry :=
  ⟨((175,-250,-310),(350,-65,250),(190,350,-175)),4,0,14⟩
/-- Rotation entry 10220 in the three-prime certificates modulo 29. -/
noncomputable def o29x10220 : Panels.Entry :=
  ⟨((-65,-10,-430),(-410,-130,65),(130,-415,-10)),4,0,19⟩
/-- Rotation entry 10221 in the three-prime certificates modulo 29. -/
noncomputable def o29x10221 : Panels.Entry := ⟨((385,-70,-190),(170,-110,385),(110,415,70)),4,0,26⟩
/-- Rotation entry 10222 in the three-prime certificates modulo 29. -/
noncomputable def o29x10222 : Panels.Entry :=
  ⟨((367,194,-130),(-206,383,-10),(-110,-70,-415)),4,4,28⟩
/-- Rotation entry 10223 in the three-prime certificates modulo 29. -/
noncomputable def o29x10223 : Panels.Entry :=
  ⟨((305,-110,-290),(254,322,145),(-178,271,-290)),4,1,1⟩
/-- Rotation entry 10224 in the three-prime certificates modulo 29. -/
noncomputable def o29x10224 : Panels.Entry := ⟨((239,350,-98),(350,-190,175),(-98,175,386)),2,2,11⟩
/-- Rotation entry 10225 in the three-prime certificates modulo 29. -/
noncomputable def o29x10225 : Panels.Entry := ⟨((257,350,-26),(130,-65,410),(-326,250,143)),2,3,10⟩
/-- Rotation entry 10226 in the three-prime certificates modulo 29. -/
noncomputable def o29x10226 : Panels.Entry := ⟨((-47,350,254),(46,-250,353),(430,65,-10)),4,2,23⟩
/-- Rotation entry 10227 in the three-prime certificates modulo 29. -/
noncomputable def o29x10227 : Panels.Entry :=
  ⟨((-257,350,26),(-326,-250,143),(-130,-65,-410)),4,3,8⟩
/-- Rotation entry 10228 in the three-prime certificates modulo 29. -/
noncomputable def o29x10228 : Panels.Entry := ⟨((-51,0,432),(-432,0,-51),(0,435,0)),0,2,2⟩
/-- Rotation entry 10229 in the three-prime certificates modulo 29. -/
noncomputable def o29x10229 : Panels.Entry :=
  ⟨((-175,-58,394),(-250,-319,-158),(-310,290,-95)),2,6,2⟩
/-- Rotation entry 10230 in the three-prime certificates modulo 29. -/
noncomputable def o29x10230 : Panels.Entry :=
  ⟨((-95,418,-74),(-410,-110,-95),(110,-49,-418)),1,6,25⟩
/-- Rotation entry 10231 in the three-prime certificates modulo 29. -/
noncomputable def o29x10231 : Panels.Entry := ⟨((95,290,-310),(394,58,175),(-158,319,250)),1,4,2⟩
/-- Rotation entry 10232 in the three-prime certificates modulo 29. -/
noncomputable def o29x10232 : Panels.Entry :=
  ⟨((-305,290,110),(-178,-290,271),(-254,-145,-322)),4,2,2⟩
/-- Rotation entry 10233 in the three-prime certificates modulo 29. -/
noncomputable def o29x10233 : Panels.Entry :=
  ⟨((193,-110,374),(-374,-170,143),(-110,385,170)),2,2,14⟩
/-- Rotation entry 10234 in the three-prime certificates modulo 29. -/
noncomputable def o29x10234 : Panels.Entry :=
  ⟨((-47,430,-46),(-350,-65,-250),(254,-10,-353)),2,2,20⟩
/-- Rotation entry 10235 in the three-prime certificates modulo 29. -/
noncomputable def o29x10235 : Panels.Entry :=
  ⟨((-191,310,-238),(-290,-290,-145),(262,-95,-334)),2,2,12⟩
/-- Rotation entry 10236 in the three-prime certificates modulo 29. -/
noncomputable def o29x10236 : Panels.Entry := ⟨((-145,-290,290),(10,305,310),(410,-110,95)),3,0,23⟩
/-- Rotation entry 10237 in the three-prime certificates modulo 29. -/
noncomputable def o29x10237 : Panels.Entry := ⟨((-45,-360,-240),(-432,24,45),(24,-243,360)),0,1,5⟩
/-- Rotation entry 10238 in the three-prime certificates modulo 29. -/
noncomputable def o29x10238 : Panels.Entry :=
  ⟨((145,-290,-290),(-334,95,-262),(-238,-310,191)),1,2,25⟩
/-- Rotation entry 10239 in the three-prime certificates modulo 29. -/
noncomputable def o29x10239 : Panels.Entry :=
  ⟨((385,-170,-110),(-170,-143,-374),(-110,-374,193)),1,5,7⟩
/-- Rotation entry 10240 in the three-prime certificates modulo 29. -/
noncomputable def o29x10240 : Panels.Entry := ⟨((65,-406,-142),(10,145,-410),(-430,-58,-31)),1,6,3⟩
/-- Rotation entry 10241 in the three-prime certificates modulo 29. -/
noncomputable def o29x10241 : Panels.Entry :=
  ⟨((-145,-290,290),(-254,305,178),(322,110,271)),3,2,28⟩
/-- Rotation entry 10242 in the three-prime certificates modulo 29. -/
noncomputable def o29x10242 : Panels.Entry :=
  ⟨((385,-190,70),(190,287,-266),(-70,-266,-337)),3,6,27⟩
/-- Rotation entry 10243 in the three-prime certificates modulo 29. -/
noncomputable def o29x10243 : Panels.Entry := ⟨((31,-430,-58),(-410,-10,-145),(142,65,-406)),4,3,4⟩
/-- Rotation entry 10244 in the three-prime certificates modulo 29. -/
noncomputable def o29x10244 : Panels.Entry :=
  ⟨((65,-410,130),(-338,-130,-241),(-266,65,338)),4,3,23⟩
/-- Rotation entry 10245 in the three-prime certificates modulo 29. -/
noncomputable def o29x10245 : Panels.Entry :=
  ⟨((143,-374,-170),(-170,110,-385),(374,193,-110)),4,4,26⟩
/-- Rotation entry 10246 in the three-prime certificates modulo 29. -/
noncomputable def o29x10246 : Panels.Entry :=
  ⟨((-385,-190,-70),(-110,70,415),(170,-385,110)),1,0,21⟩
/-- Rotation entry 10247 in the three-prime certificates modulo 29. -/
noncomputable def o29x10247 : Panels.Entry :=
  ⟨((45,-240,-360),(-408,-144,45),(144,-333,240)),0,1,10⟩
/-- Rotation entry 10248 in the three-prime certificates modulo 29. -/
noncomputable def o29x10248 : Panels.Entry := ⟨((-45,-240,360),(-408,144,45),(144,333,240)),0,4,8⟩
/-- Rotation entry 10249 in the three-prime certificates modulo 29. -/
noncomputable def o29x10249 : Panels.Entry := ⟨((-165,-180,360),(-72,396,165),(396,-3,180)),0,4,17⟩
/-- Rotation entry 10250 in the three-prime certificates modulo 29. -/
noncomputable def o29x10250 : Panels.Entry := ⟨((315,-300,0),(240,252,261),(180,189,-348)),0,5,4⟩
/-- Rotation entry 10251 in the three-prime certificates modulo 29. -/
noncomputable def o29x10251 : Panels.Entry := ⟨((165,-396,72),(360,180,165),(180,3,-396)),0,5,8⟩
/-- Rotation entry 10252 in the three-prime certificates modulo 29. -/
noncomputable def o29x10252 : Panels.Entry := ⟨((305,-310,-10),(262,250,241),(166,175,-362)),1,2,20⟩
/-- Rotation entry 10253 in the three-prime certificates modulo 29. -/
noncomputable def o29x10253 : Panels.Entry := ⟨((-145,-406,-58),(10,58,-431),(-410,145,10)),1,5,2⟩
/-- Rotation entry 10254 in the three-prime certificates modulo 29. -/
noncomputable def o29x10254 : Panels.Entry := ⟨((-65,-410,130),(-250,143,326),(350,26,257)),1,6,26⟩
/-- Rotation entry 10255 in the three-prime certificates modulo 29. -/
noncomputable def o29x10255 : Panels.Entry :=
  ⟨((-337,-266,-70),(-266,287,190),(70,-190,385)),3,1,19⟩
/-- Rotation entry 10256 in the three-prime certificates modulo 29. -/
noncomputable def o29x10256 : Panels.Entry := ⟨((-145,-410,-10),(-58,31,-430),(-406,142,65)),3,1,30⟩
/-- Rotation entry 10257 in the three-prime certificates modulo 29. -/
noncomputable def o29x10257 : Panels.Entry :=
  ⟨((95,-290,-310),(-334,145,-238),(-262,-290,191)),3,3,2⟩
/-- Rotation entry 10258 in the three-prime certificates modulo 29. -/
noncomputable def o29x10258 : Panels.Entry := ⟨((-31,-410,-142),(-430,10,65),(-58,145,-406)),3,3,22⟩
/-- Rotation entry 10259 in the three-prime certificates modulo 29. -/
noncomputable def o29x10259 : Panels.Entry :=
  ⟨((175,-190,-350),(-398,-70,-161),(-14,-385,202)),3,3,26⟩
/-- Rotation entry 10260 in the three-prime certificates modulo 29. -/
noncomputable def o29x10260 : Panels.Entry :=
  ⟨((-175,-350,-190),(-98,239,-350),(-386,98,175)),3,4,21⟩
/-- Rotation entry 10261 in the three-prime certificates modulo 29. -/
noncomputable def o29x10261 : Panels.Entry := ⟨((145,-238,334),(290,310,95),(290,-191,-262)),3,6,29⟩
/-- Rotation entry 10262 in the three-prime certificates modulo 29. -/
noncomputable def o29x10262 : Panels.Entry := ⟨((-241,-338,130),(130,65,410),(338,-266,-65)),4,1,8⟩
/-- Rotation entry 10263 in the three-prime certificates modulo 29. -/
noncomputable def o29x10263 : Panels.Entry :=
  ⟨((-175,-350,190),(-386,98,-175),(-98,239,350)),4,4,22⟩
/-- Rotation entry 10264 in the three-prime certificates modulo 29. -/
noncomputable def o29x10264 : Panels.Entry :=
  ⟨((-385,-170,-110),(-170,143,374),(110,-374,193)),4,5,10⟩
/-- Rotation entry 10265 in the three-prime certificates modulo 29. -/
noncomputable def o29x10265 : Panels.Entry := ⟨((65,-350,250),(10,254,353),(430,47,-46)),4,6,5⟩
/-- Rotation entry 10266 in the three-prime certificates modulo 29. -/
noncomputable def o29x10266 : Panels.Entry := ⟨((-385,-58,194),(110,290,305),(170,-319,242)),1,6,2⟩
/-- Rotation entry 10267 in the three-prime certificates modulo 29. -/
noncomputable def o29x10267 : Panels.Entry := ⟨((257,130,326),(350,-65,-250),(26,-410,143)),3,2,13⟩
/-- Rotation entry 10268 in the three-prime certificates modulo 29. -/
noncomputable def o29x10268 : Panels.Entry :=
  ⟨((239,-350,98),(-98,-175,-386),(-350,-190,175)),3,3,6⟩
/-- Rotation entry 10269 in the three-prime certificates modulo 29. -/
noncomputable def o29x10269 : Panels.Entry := ⟨((289,98,310),(298,86,-305),(130,-415,10)),3,4,20⟩
/-- Rotation entry 10270 in the three-prime certificates modulo 29. -/
noncomputable def o29x10270 : Panels.Entry :=
  ⟨((-305,-178,-254),(-290,290,145),(-110,-271,322)),3,5,5⟩
/-- Rotation entry 10271 in the three-prime certificates modulo 29. -/
noncomputable def o29x10271 : Panels.Entry :=
  ⟨((-145,-254,-322),(-290,305,-110),(-290,-178,271)),3,5,29⟩
/-- Rotation entry 10272 in the three-prime certificates modulo 29. -/
noncomputable def o29x10272 : Panels.Entry := ⟨((-415,-110,70),(46,95,422),(122,-410,79)),4,3,18⟩
/-- Rotation entry 10273 in the three-prime certificates modulo 29. -/
noncomputable def o29x10273 : Panels.Entry := ⟨((-79,122,410),(422,-46,95),(-70,-415,110)),1,4,5⟩
/-- Rotation entry 10274 in the three-prime certificates modulo 29. -/
noncomputable def o29x10274 : Panels.Entry := ⟨((415,-130,-10),(110,367,-206),(70,194,383)),4,6,11⟩
/-- Rotation entry 10275 in the three-prime certificates modulo 29. -/
noncomputable def o29x10275 : Panels.Entry := ⟨((-95,158,394),(290,319,-58),(310,-250,175)),3,5,21⟩
/-- Rotation entry 10276 in the three-prime certificates modulo 29. -/
noncomputable def o29x10276 : Panels.Entry :=
  ⟨((-95,-310,290),(-158,-250,-319),(-394,175,58)),4,2,4⟩
/-- Rotation entry 10277 in the three-prime certificates modulo 29. -/
noncomputable def o29x10277 : Panels.Entry :=
  ⟨((193,110,374),(374,-170,-143),(-110,-385,170)),4,2,20⟩
/-- Rotation entry 10278 in the three-prime certificates modulo 29. -/
noncomputable def o29x10278 : Panels.Entry := ⟨((-95,110,410),(74,418,-95),(418,-49,110)),4,4,6⟩
/-- Rotation entry 10279 in the three-prime certificates modulo 29. -/
noncomputable def o29x10279 : Panels.Entry := ⟨((383,10,206),(-70,415,110),(194,130,-367)),3,3,11⟩
/-- Rotation entry 10280 in the three-prime certificates modulo 29. -/
noncomputable def o29x10280 : Panels.Entry :=
  ⟨((-165,-360,-180),(-180,-108,381),(360,-219,108)),0,5,20⟩
/-- Rotation entry 10281 in the three-prime certificates modulo 29. -/
noncomputable def o29x10281 : Panels.Entry := ⟨((145,-334,238),(-290,95,310),(290,262,191)),3,5,30⟩
/-- Rotation entry 10282 in the three-prime certificates modulo 29. -/
noncomputable def o29x10282 : Panels.Entry := ⟨((-65,-130,-410),(-10,415,-130),(-430,10,65)),3,0,22⟩
/-- Rotation entry 10283 in the three-prime certificates modulo 29. -/
noncomputable def o29x10283 : Panels.Entry := ⟨((-45,-24,-432),(-360,243,24),(-240,-360,45)),0,5,24⟩
/-- Rotation entry 10284 in the three-prime certificates modulo 29. -/
noncomputable def o29x10284 : Panels.Entry := ⟨((-31,-430,-58),(142,-65,406),(410,-10,-145)),1,2,1⟩
/-- Rotation entry 10285 in the three-prime certificates modulo 29. -/
noncomputable def o29x10285 : Panels.Entry :=
  ⟨((95,-334,-262),(310,238,-191),(-290,145,-290)),1,5,18⟩
/-- Rotation entry 10286 in the three-prime certificates modulo 29. -/
noncomputable def o29x10286 : Panels.Entry := ⟨((-145,-58,-406),(-410,31,142),(-10,-430,65)),1,6,9⟩
/-- Rotation entry 10287 in the three-prime certificates modulo 29. -/
noncomputable def o29x10287 : Panels.Entry := ⟨((161,-398,70),(202,14,-385),(-350,-175,-190)),4,4,7⟩
/-- Rotation entry 10288 in the three-prime certificates modulo 29. -/
noncomputable def o29x10288 : Panels.Entry := ⟨((-65,-430,-10),(142,-31,410),(406,-58,-145)),4,4,16⟩
/-- Rotation entry 10289 in the three-prime certificates modulo 29. -/
noncomputable def o29x10289 : Panels.Entry := ⟨((-415,46,-122),(-110,95,410),(-70,-422,79)),4,5,13⟩
/-- Rotation entry 10290 in the three-prime certificates modulo 29. -/
noncomputable def o29x10290 : Panels.Entry :=
  ⟨((-95,-262,-334),(310,191,-238),(-290,290,-145)),4,6,13⟩
/-- Rotation entry 10291 in the three-prime certificates modulo 29. -/
noncomputable def o29x10291 : Panels.Entry := ⟨((65,-430,10),(-130,-10,415),(410,65,130)),2,0,18⟩
/-- Rotation entry 10292 in the three-prime certificates modulo 29. -/
noncomputable def o29x10292 : Panels.Entry :=
  ⟨((65,-130,-410),(-430,-10,-65),(-10,-415,130)),2,0,27⟩
/-- Rotation entry 10293 in the three-prime certificates modulo 29. -/
noncomputable def o29x10293 : Panels.Entry := ⟨((65,-430,-10),(-142,-31,410),(406,58,145)),1,1,17⟩
/-- Rotation entry 10294 in the three-prime certificates modulo 29. -/
noncomputable def o29x10294 : Panels.Entry := ⟨((65,-142,-406),(-430,-31,-58),(10,-410,145)),1,5,4⟩
/-- Rotation entry 10295 in the three-prime certificates modulo 29. -/
noncomputable def o29x10295 : Panels.Entry :=
  ⟨((367,-194,-130),(-110,70,-415),(-206,-383,-10)),2,1,22⟩
/-- Rotation entry 10296 in the three-prime certificates modulo 29. -/
noncomputable def o29x10296 : Panels.Entry := ⟨((-95,-410,110),(-418,110,49),(74,95,418)),2,3,7⟩
/-- Rotation entry 10297 in the three-prime certificates modulo 29. -/
noncomputable def o29x10297 : Panels.Entry :=
  ⟨((305,-310,10),(262,250,-241),(-166,-175,-362)),2,3,19⟩
/-- Rotation entry 10298 in the three-prime certificates modulo 29. -/
noncomputable def o29x10298 : Panels.Entry :=
  ⟨((-319,-58,-290),(-242,-194,305),(170,-385,-110)),2,4,22⟩
/-- Rotation entry 10299 in the three-prime certificates modulo 29. -/
noncomputable def o29x10299 : Panels.Entry := ⟨((175,-362,-166),(310,10,305),(250,241,-262)),2,5,7⟩
/-- Rotation entry 10300 in the three-prime certificates modulo 29. -/
noncomputable def o29x10300 : Panels.Entry := ⟨((305,-298,-86),(310,289,98),(10,130,-415)),2,6,25⟩
/-- Rotation entry 10301 in the three-prime certificates modulo 29. -/
noncomputable def o29x10301 : Panels.Entry := ⟨((289,-298,130),(310,305,10),(98,-86,-415)),3,1,5⟩
/-- Rotation entry 10302 in the three-prime certificates modulo 29. -/
noncomputable def o29x10302 : Panels.Entry := ⟨((65,-266,-338),(130,338,-241),(410,-65,130)),4,5,16⟩
/-- Rotation entry 10303 in the three-prime certificates modulo 29. -/
noncomputable def o29x10303 : Panels.Entry :=
  ⟨((145,-238,-334),(290,310,-95),(-290,191,-262)),4,5,30⟩
/-- Rotation entry 10304 in the three-prime certificates modulo 29. -/
noncomputable def o29x10304 : Panels.Entry :=
  ⟨((385,-110,-170),(-58,290,-319),(-194,-305,-242)),1,2,5⟩
/-- Rotation entry 10305 in the three-prime certificates modulo 29. -/
noncomputable def o29x10305 : Panels.Entry :=
  ⟨((-65,-266,-338),(410,65,-130),(-130,338,-241)),1,5,17⟩
/-- Rotation entry 10306 in the three-prime certificates modulo 29. -/
noncomputable def o29x10306 : Panels.Entry :=
  ⟨((-319,-242,-170),(-58,-194,385),(290,-305,-110)),4,1,30⟩
/-- Rotation entry 10307 in the three-prime certificates modulo 29. -/
noncomputable def o29x10307 : Panels.Entry := ⟨((-95,-310,-290),(394,-175,58),(158,250,-319)),3,3,4⟩
/-- Rotation entry 10308 in the three-prime certificates modulo 29. -/
noncomputable def o29x10308 : Panels.Entry :=
  ⟨((145,58,-406),(-290,319,-58),(-290,-290,-145)),2,5,0⟩
/-- Rotation entry 10309 in the three-prime certificates modulo 29. -/
noncomputable def o29x10309 : Panels.Entry :=
  ⟨((-145,10,-410),(-290,305,110),(-290,-310,95)),4,0,30⟩
/-- Rotation entry 10310 in the three-prime certificates modulo 29. -/
noncomputable def o29x10310 : Panels.Entry :=
  ⟨((387,-84,-180),(-84,288,-315),(-180,-315,-240)),0,1,17⟩
/-- Rotation entry 10311 in the three-prime certificates modulo 29. -/
noncomputable def o29x10311 : Panels.Entry := ⟨((-353,-254,-10),(46,-47,-430),(250,-350,65)),2,1,23⟩
/-- Rotation entry 10312 in the three-prime certificates modulo 29. -/
noncomputable def o29x10312 : Panels.Entry := ⟨((319,-290,-58),(242,305,-194),(170,110,385)),2,2,24⟩
/-- Rotation entry 10313 in the three-prime certificates modulo 29. -/
noncomputable def o29x10313 : Panels.Entry :=
  ⟨((385,-194,-58),(110,305,-290),(-170,-242,-319)),2,6,1⟩
/-- Rotation entry 10314 in the three-prime certificates modulo 29. -/
noncomputable def o29x10314 : Panels.Entry := ⟨((31,-142,-410),(-58,406,-145),(430,65,10)),3,1,24⟩
/-- Rotation entry 10315 in the three-prime certificates modulo 29. -/
noncomputable def o29x10315 : Panels.Entry := ⟨((287,-190,-266),(190,385,-70),(-266,70,-337)),2,3,8⟩
/-- Rotation entry 10316 in the three-prime certificates modulo 29. -/
noncomputable def o29x10316 : Panels.Entry :=
  ⟨((-191,-262,290),(238,-334,-145),(-310,-95,-290)),4,4,1⟩
/-- Rotation entry 10317 in the three-prime certificates modulo 29. -/
noncomputable def o29x10317 : Panels.Entry :=
  ⟨((383,-10,-206),(-194,130,-367),(-70,-415,-110)),2,2,6⟩
/-- Rotation entry 10318 in the three-prime certificates modulo 29. -/
noncomputable def o29x10318 : Panels.Entry :=
  ⟨((-65,-410,-130),(-10,-130,415),(430,-65,-10)),2,0,25⟩
/-- Rotation entry 10319 in the three-prime certificates modulo 29. -/
noncomputable def o29x10319 : Panels.Entry :=
  ⟨((241,-338,-130),(338,266,-65),(-130,65,-410)),2,4,10⟩
/-- Rotation entry 10320 in the three-prime certificates modulo 29. -/
noncomputable def o29x10320 : Panels.Entry := ⟨((-65,142,-406),(-430,-31,58),(10,-410,-145)),2,6,4⟩
/-- Rotation entry 10321 in the three-prime certificates modulo 29. -/
noncomputable def o29x10321 : Panels.Entry :=
  ⟨((241,-262,250),(362,166,-175),(-10,-305,-310)),3,1,23⟩
/-- Rotation entry 10322 in the three-prime certificates modulo 29. -/
noncomputable def o29x10322 : Panels.Entry :=
  ⟨((-95,-418,-74),(-410,110,-95),(-110,-49,418)),3,5,23⟩
/-- Rotation entry 10323 in the three-prime certificates modulo 29. -/
noncomputable def o29x10323 : Panels.Entry := ⟨((95,-410,-110),(-46,-122,415),(422,79,70)),4,4,9⟩
/-- Rotation entry 10324 in the three-prime certificates modulo 29. -/
noncomputable def o29x10324 : Panels.Entry := ⟨((305,-290,-110),(10,-145,410),(310,290,95)),4,0,2⟩
/-- Rotation entry 10325 in the three-prime certificates modulo 29. -/
noncomputable def o29x10325 : Panels.Entry := ⟨((385,-190,-70),(110,70,415),(170,385,-110)),4,0,28⟩
/-- Rotation entry 10326 in the three-prime certificates modulo 29. -/
noncomputable def o29x10326 : Panels.Entry :=
  ⟨((-191,-290,-262),(310,-290,95),(238,145,-334)),2,3,2⟩
/-- Rotation entry 10327 in the three-prime certificates modulo 29. -/
noncomputable def o29x10327 : Panels.Entry :=
  ⟨((-381,-180,108),(108,-360,-219),(180,-165,360)),0,3,23⟩
/-- Rotation entry 10328 in the three-prime certificates modulo 29. -/
noncomputable def o29x10328 : Panels.Entry :=
  ⟨((65,-266,338),(410,-65,-130),(-130,-338,-241)),3,6,15⟩
/-- Rotation entry 10329 in the three-prime certificates modulo 29. -/
noncomputable def o29x10329 : Panels.Entry := ⟨((65,-410,-130),(350,-26,257),(250,143,-326)),3,5,24⟩
/-- Rotation entry 10330 in the three-prime certificates modulo 29. -/
noncomputable def o29x10330 : Panels.Entry :=
  ⟨((-165,-180,-360),(-360,-108,219),(180,-381,108)),0,6,18⟩
/-- Rotation entry 10331 in the three-prime certificates modulo 29. -/
noncomputable def o29x10331 : Panels.Entry := ⟨((-415,86,98),(-130,-298,-289),(10,-305,310)),1,5,25⟩
/-- Rotation entry 10332 in the three-prime certificates modulo 29. -/
noncomputable def o29x10332 : Panels.Entry := ⟨((-95,310,290),(-262,191,-290),(334,238,-145)),2,4,1⟩
/-- Rotation entry 10333 in the three-prime certificates modulo 29. -/
noncomputable def o29x10333 : Panels.Entry := ⟨((49,418,110),(110,95,-410),(418,-74,95)),2,4,19⟩
/-- Rotation entry 10334 in the three-prime certificates modulo 29. -/
noncomputable def o29x10334 : Panels.Entry :=
  ⟨((-145,322,254),(290,271,-178),(290,-110,305)),3,6,30⟩
/-- Rotation entry 10335 in the three-prime certificates modulo 29. -/
noncomputable def o29x10335 : Panels.Entry := ⟨((-175,310,250),(166,305,-262),(362,10,241)),4,2,17⟩
/-- Rotation entry 10336 in the three-prime certificates modulo 29. -/
noncomputable def o29x10336 : Panels.Entry := ⟨((353,250,46),(254,-350,-47),(-10,-65,430)),4,3,11⟩
/-- Rotation entry 10337 in the three-prime certificates modulo 29. -/
noncomputable def o29x10337 : Panels.Entry := ⟨((49,-110,418),(-418,95,74),(110,410,95)),1,3,18⟩
/-- Rotation entry 10338 in the three-prime certificates modulo 29. -/
noncomputable def o29x10338 : Panels.Entry := ⟨((-95,394,158),(-290,58,-319),(310,175,-250)),2,6,23⟩
/-- Rotation entry 10339 in the three-prime certificates modulo 29. -/
noncomputable def o29x10339 : Panels.Entry := ⟨((287,190,266),(-190,385,-70),(266,70,-337)),3,2,9⟩
/-- Rotation entry 10340 in the three-prime certificates modulo 29. -/
noncomputable def o29x10340 : Panels.Entry := ⟨((385,202,14),(70,-161,398),(-190,350,175)),2,6,20⟩
/-- Rotation entry 10341 in the three-prime certificates modulo 29. -/
noncomputable def o29x10341 : Panels.Entry :=
  ⟨((65,-338,266),(-410,-130,-65),(-130,241,338)),3,5,20⟩
/-- Rotation entry 10342 in the three-prime certificates modulo 29. -/
noncomputable def o29x10342 : Panels.Entry :=
  ⟨((-143,-170,374),(-170,385,110),(374,110,193)),2,3,22⟩
/-- Rotation entry 10343 in the three-prime certificates modulo 29. -/
noncomputable def o29x10343 : Panels.Entry := ⟨((305,-10,310),(110,410,-95),(290,-145,-290)),2,0,17⟩
/-- Rotation entry 10344 in the three-prime certificates modulo 29. -/
noncomputable def o29x10344 : Panels.Entry := ⟨((145,-406,58),(-410,-142,31),(10,65,430)),3,6,12⟩
/-- Rotation entry 10345 in the three-prime certificates modulo 29. -/
noncomputable def o29x10345 : Panels.Entry := ⟨((-305,-86,298),(10,415,130),(310,-98,289)),1,6,28⟩
/-- Rotation entry 10346 in the three-prime certificates modulo 29. -/
noncomputable def o29x10346 : Panels.Entry := ⟨((193,-374,110),(374,143,-170),(110,170,385)),2,4,16⟩
/-- Rotation entry 10347 in the three-prime certificates modulo 29. -/
noncomputable def o29x10347 : Panels.Entry :=
  ⟨((145,-410,-10),(-406,-142,-65),(-58,-31,430)),2,4,30⟩
/-- Rotation entry 10348 in the three-prime certificates modulo 29. -/
noncomputable def o29x10348 : Panels.Entry := ⟨((-31,-58,430),(-142,-406,-65),(-410,145,-10)),2,1,3⟩
/-- Rotation entry 10349 in the three-prime certificates modulo 29. -/
noncomputable def o29x10349 : Panels.Entry := ⟨((319,290,58),(158,-95,-394),(250,-310,175)),3,3,8⟩
/-- Rotation entry 10350 in the three-prime certificates modulo 29. -/
noncomputable def o29x10350 : Panels.Entry := ⟨((143,-410,26),(-250,-65,350),(326,130,257)),3,3,21⟩
/-- Rotation entry 10351 in the three-prime certificates modulo 29. -/
noncomputable def o29x10351 : Panels.Entry := ⟨((241,-362,10),(-262,-166,305),(250,175,310)),1,1,12⟩
/-- Rotation entry 10352 in the three-prime certificates modulo 29. -/
noncomputable def o29x10352 : Panels.Entry := ⟨((-79,70,422),(122,415,-46),(-410,110,-95)),3,3,23⟩
/-- Rotation entry 10353 in the three-prime certificates modulo 29. -/
noncomputable def o29x10353 : Panels.Entry := ⟨((257,-26,350),(130,410,-65),(-326,143,250)),3,4,12⟩
/-- Rotation entry 10354 in the three-prime certificates modulo 29. -/
noncomputable def o29x10354 : Panels.Entry := ⟨((-47,254,350),(46,353,-250),(430,-10,65)),4,1,21⟩
/-- Rotation entry 10355 in the three-prime certificates modulo 29. -/
noncomputable def o29x10355 : Panels.Entry :=
  ⟨((-257,26,350),(-326,143,-250),(-130,-410,-65)),4,4,11⟩
/-- Rotation entry 10356 in the three-prime certificates modulo 29. -/
noncomputable def o29x10356 : Panels.Entry := ⟨((-385,194,-58),(170,242,-319),(110,305,290)),1,5,1⟩
/-- Rotation entry 10357 in the three-prime certificates modulo 29. -/
noncomputable def o29x10357 : Panels.Entry :=
  ⟨((-47,-46,430),(-350,-250,-65),(254,-353,-10)),3,1,18⟩
/-- Rotation entry 10358 in the three-prime certificates modulo 29. -/
noncomputable def o29x10358 : Panels.Entry := ⟨((145,-238,334),(290,-191,-262),(290,310,95)),3,6,29⟩
/-- Rotation entry 10359 in the three-prime certificates modulo 29. -/
noncomputable def o29x10359 : Panels.Entry :=
  ⟨((-95,394,-158),(-310,-175,-250),(290,-58,-319)),1,5,24⟩
/-- Rotation entry 10360 in the three-prime certificates modulo 29. -/
noncomputable def o29x10360 : Panels.Entry := ⟨((289,298,-130),(98,86,415),(-310,305,10)),2,4,12⟩
/-- Rotation entry 10361 in the three-prime certificates modulo 29. -/
noncomputable def o29x10361 : Panels.Entry := ⟨((415,-130,-10),(98,289,310),(86,298,-305)),4,1,11⟩
/-- Rotation entry 10362 in the three-prime certificates modulo 29. -/
noncomputable def o29x10362 : Panels.Entry := ⟨((95,-110,-410),(46,-415,122),(422,70,79)),4,3,6⟩
/-- Rotation entry 10363 in the three-prime certificates modulo 29. -/
noncomputable def o29x10363 : Panels.Entry :=
  ⟨((-161,350,-202),(-398,-175,14),(70,-190,-385)),4,3,20⟩
/-- Rotation entry 10364 in the three-prime certificates modulo 29. -/
noncomputable def o29x10364 : Panels.Entry :=
  ⟨((143,-170,-374),(-170,-385,110),(374,-110,193)),4,3,28⟩
/-- Rotation entry 10365 in the three-prime certificates modulo 29. -/
noncomputable def o29x10365 : Panels.Entry := ⟨((31,-58,-430),(-410,-145,-10),(142,-406,65)),4,4,3⟩
/-- Rotation entry 10366 in the three-prime certificates modulo 29. -/
noncomputable def o29x10366 : Panels.Entry :=
  ⟨((-145,-290,-290),(322,-271,110),(254,178,-305)),4,4,24⟩
/-- Rotation entry 10367 in the three-prime certificates modulo 29. -/
noncomputable def o29x10367 : Panels.Entry :=
  ⟨((-261,240,-252),(-348,-180,189),(0,-315,-300)),0,3,29⟩
/-- Rotation entry 10368 in the three-prime certificates modulo 29. -/
noncomputable def o29x10368 : Panels.Entry :=
  ⟨((271,178,-290),(-110,-305,-290),(322,-254,145)),1,1,1⟩
/-- Rotation entry 10369 in the three-prime certificates modulo 29. -/
noncomputable def o29x10369 : Panels.Entry :=
  ⟨((-95,290,-310),(-158,-319,-250),(-394,58,175)),4,1,3⟩
/-- Rotation entry 10370 in the three-prime certificates modulo 29. -/
noncomputable def o29x10370 : Panels.Entry :=
  ⟨((-175,190,-350),(-14,-385,-202),(398,70,-161)),4,2,25⟩
/-- Rotation entry 10371 in the three-prime certificates modulo 29. -/
noncomputable def o29x10371 : Panels.Entry := ⟨((385,194,-58),(170,-242,319),(-110,305,290)),4,5,4⟩
/-- Rotation entry 10372 in the three-prime certificates modulo 29. -/
noncomputable def o29x10372 : Panels.Entry := ⟨((415,-10,-130),(110,-206,367),(70,383,194)),4,5,8⟩
/-- Rotation entry 10373 in the three-prime certificates modulo 29. -/
noncomputable def o29x10373 : Panels.Entry :=
  ⟨((-175,-190,-350),(-98,-350,239),(386,-175,-98)),2,3,23⟩
/-- Rotation entry 10374 in the three-prime certificates modulo 29. -/
noncomputable def o29x10374 : Panels.Entry := ⟨((-31,-142,-410),(-430,65,10),(-58,-406,145)),2,4,25⟩
/-- Rotation entry 10375 in the three-prime certificates modulo 29. -/
noncomputable def o29x10375 : Panels.Entry := ⟨((143,250,-326),(410,-65,130),(-26,350,257)),4,2,16⟩
/-- Rotation entry 10376 in the three-prime certificates modulo 29. -/
noncomputable def o29x10376 : Panels.Entry :=
  ⟨((-305,254,-178),(-110,-322,-271),(290,145,-290)),4,5,9⟩
/-- Rotation entry 10377 in the three-prime certificates modulo 29. -/
noncomputable def o29x10377 : Panels.Entry :=
  ⟨((-241,-10,-362),(-262,305,166),(-250,-310,175)),2,3,9⟩
/-- Rotation entry 10378 in the three-prime certificates modulo 29. -/
noncomputable def o29x10378 : Panels.Entry := ⟨((-65,410,-130),(250,143,326),(-350,26,257)),4,6,23⟩
/-- Rotation entry 10379 in the three-prime certificates modulo 29. -/
noncomputable def o29x10379 : Panels.Entry := ⟨((-65,406,-142),(10,145,410),(-430,-58,31)),2,5,2⟩
/-- Rotation entry 10380 in the three-prime certificates modulo 29. -/
noncomputable def o29x10380 : Panels.Entry := ⟨((385,190,-70),(-70,266,337),(-190,287,-266)),2,6,22⟩
/-- Rotation entry 10381 in the three-prime certificates modulo 29. -/
noncomputable def o29x10381 : Panels.Entry :=
  ⟨((319,290,-58),(-242,305,194),(-170,110,-385)),4,2,26⟩
/-- Rotation entry 10382 in the three-prime certificates modulo 29. -/
noncomputable def o29x10382 : Panels.Entry := ⟨((-65,-350,-250),(10,-254,353),(430,-47,-46)),2,5,11⟩
/-- Rotation entry 10383 in the three-prime certificates modulo 29. -/
noncomputable def o29x10383 : Panels.Entry := ⟨((95,418,-74),(110,49,418),(-410,110,95)),4,6,24⟩
/-- Rotation entry 10384 in the three-prime certificates modulo 29. -/
noncomputable def o29x10384 : Panels.Entry := ⟨((-415,98,86),(-130,-289,-298),(10,310,-305)),1,6,22⟩
/-- Rotation entry 10385 in the three-prime certificates modulo 29. -/
noncomputable def o29x10385 : Panels.Entry :=
  ⟨((-31,-410,-142),(430,-10,-65),(-58,145,-406)),3,3,22⟩
/-- Rotation entry 10386 in the three-prime certificates modulo 29. -/
noncomputable def o29x10386 : Panels.Entry := ⟨((145,-58,-406),(-10,430,-65),(-410,-31,-142)),4,6,8⟩
/-- Rotation entry 10387 in the three-prime certificates modulo 29. -/
noncomputable def o29x10387 : Panels.Entry := ⟨((-95,-422,46),(410,-79,122),(110,-70,-415)),1,6,21⟩
/-- Rotation entry 10388 in the three-prime certificates modulo 29. -/
noncomputable def o29x10388 : Panels.Entry := ⟨((65,142,-406),(430,-31,58),(10,410,145)),3,6,1⟩
/-- Rotation entry 10389 in the three-prime certificates modulo 29. -/
noncomputable def o29x10389 : Panels.Entry := ⟨((49,110,-418),(418,95,74),(-110,410,95)),4,2,15⟩
/-- Rotation entry 10390 in the three-prime certificates modulo 29. -/
noncomputable def o29x10390 : Panels.Entry := ⟨((65,-338,-266),(130,-241,338),(410,130,-65)),4,6,19⟩
/-- Rotation entry 10391 in the three-prime certificates modulo 29. -/
noncomputable def o29x10391 : Panels.Entry :=
  ⟨((-289,310,-98),(-298,-305,-86),(130,-10,-415)),4,3,16⟩
/-- Rotation entry 10392 in the three-prime certificates modulo 29. -/
noncomputable def o29x10392 : Panels.Entry :=
  ⟨((-145,322,-254),(-290,-271,-178),(290,-110,-305)),4,5,29⟩
/-- Rotation entry 10393 in the three-prime certificates modulo 29. -/
noncomputable def o29x10393 : Panels.Entry := ⟨((-95,-290,-310),(394,58,-175),(158,-319,250)),2,4,3⟩
/-- Rotation entry 10394 in the three-prime certificates modulo 29. -/
noncomputable def o29x10394 : Panels.Entry :=
  ⟨((145,-290,-290),(-290,-290,145),(290,-145,290)),1,0,0⟩
/-- Rotation entry 10395 in the three-prime certificates modulo 29. -/
noncomputable def o29x10395 : Panels.Entry := ⟨((31,-410,-142),(-58,-145,406),(430,10,65)),2,2,27⟩
/-- Rotation entry 10396 in the three-prime certificates modulo 29. -/
noncomputable def o29x10396 : Panels.Entry := ⟨((-353,-10,-254),(46,-430,-47),(250,65,-350)),3,2,21⟩
/-- Rotation entry 10397 in the three-prime certificates modulo 29. -/
noncomputable def o29x10397 : Panels.Entry :=
  ⟨((-65,-250,-350),(-410,143,-26),(-130,-326,257)),3,5,8⟩
/-- Rotation entry 10398 in the three-prime certificates modulo 29. -/
noncomputable def o29x10398 : Panels.Entry :=
  ⟨((-165,-72,-396),(-180,396,3),(-360,-165,180)),0,5,12⟩
/-- Rotation entry 10399 in the three-prime certificates modulo 29. -/
noncomputable def o29x10399 : Panels.Entry := ⟨((-65,-350,250),(430,-47,46),(10,-254,-353)),1,6,12⟩

end Sun273568.Triples
