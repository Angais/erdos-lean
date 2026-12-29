import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v65464 : checked 15 65464 = true := by decide +kernel
theorem v130930 : checked 16 130930 = true := by decide +kernel
theorem v261862 : checked 17 261862 = true := by decide +kernel
theorem v261863 : checked 17 261863 = true := by decide +kernel
theorem v130931 : checked 16 130931 = true := join 16 130931 (by decide +kernel) v261862 v261863
theorem v65465 : checked 15 65465 = true := join 15 65465 (by decide +kernel) v130930 v130931
theorem v32732 : checked 14 32732 = true := join 14 32732 (by decide +kernel) v65464 v65465
theorem v65466 : checked 15 65466 = true := by decide +kernel
theorem v130934 : checked 16 130934 = true := by decide +kernel
theorem v261870 : checked 17 261870 = true := by decide +kernel
theorem v523742 : checked 18 523742 = true := by decide +kernel
theorem v1047486 : checked 19 1047486 = true := by decide +kernel
theorem v2094974 : checked 20 2094974 = true := by decide +kernel
theorem v4189950 : checked 21 4189950 = true := by decide +kernel
theorem v8379902 : checked 22 8379902 = true := by decide +kernel
theorem v16759806 : checked 23 16759806 = true := by decide +kernel
theorem v33519614 : checked 24 33519614 = true := by decide +kernel
theorem v67039230 : checked 25 67039230 = true := by decide +kernel
theorem v134078462 : checked 26 134078462 = true := by decide +kernel
theorem v268156926 : checked 27 268156926 = true := by decide +kernel
theorem v536313854 : checked 28 536313854 = true := by decide +kernel
theorem v1072627710 : checked 29 1072627710 = true := by decide +kernel
theorem v2145255422 : checked 30 2145255422 = true := by decide +kernel
theorem v4290510846 : checked 31 4290510846 = true := by decide +kernel
theorem v8581021694 : checked 32 8581021694 = true := by decide +kernel
theorem v17162043390 : checked 33 17162043390 = true := by decide +kernel
theorem v34324086782 : checked 34 34324086782 = true := by decide +kernel
theorem v68648173566 : checked 35 68648173566 = true := by decide +kernel
theorem v137296347134 : checked 36 137296347134 = true := by decide +kernel
theorem v274592694270 : checked 37 274592694270 = true := by decide +kernel
theorem v549185388542 : checked 38 549185388542 = true := by decide +kernel
theorem v1098370777086 : checked 39 1098370777086 = true := by decide +kernel
theorem v2196741554174 : checked 40 2196741554174 = true := by decide +kernel
theorem v4393483108350 : checked 41 4393483108350 = true := by decide +kernel
theorem v8786966216702 : checked 42 8786966216702 = true := by decide +kernel
theorem v17573932433406 : checked 43 17573932433406 = true := by decide +kernel
theorem v17573932433407 : checked 43 17573932433407 = true := by decide +kernel
theorem v8786966216703 : checked 42 8786966216703 = true := join 42 8786966216703 (by decide +kernel) v17573932433406 v17573932433407
theorem v4393483108351 : checked 41 4393483108351 = true := join 41 4393483108351 (by decide +kernel) v8786966216702 v8786966216703
theorem v2196741554175 : checked 40 2196741554175 = true := join 40 2196741554175 (by decide +kernel) v4393483108350 v4393483108351
theorem v1098370777087 : checked 39 1098370777087 = true := join 39 1098370777087 (by decide +kernel) v2196741554174 v2196741554175
theorem v549185388543 : checked 38 549185388543 = true := join 38 549185388543 (by decide +kernel) v1098370777086 v1098370777087
theorem v274592694271 : checked 37 274592694271 = true := join 37 274592694271 (by decide +kernel) v549185388542 v549185388543
theorem v137296347135 : checked 36 137296347135 = true := join 36 137296347135 (by decide +kernel) v274592694270 v274592694271
theorem v68648173567 : checked 35 68648173567 = true := join 35 68648173567 (by decide +kernel) v137296347134 v137296347135
theorem v34324086783 : checked 34 34324086783 = true := join 34 34324086783 (by decide +kernel) v68648173566 v68648173567
theorem v17162043391 : checked 33 17162043391 = true := join 33 17162043391 (by decide +kernel) v34324086782 v34324086783
theorem v8581021695 : checked 32 8581021695 = true := join 32 8581021695 (by decide +kernel) v17162043390 v17162043391
theorem v4290510847 : checked 31 4290510847 = true := join 31 4290510847 (by decide +kernel) v8581021694 v8581021695
theorem v2145255423 : checked 30 2145255423 = true := join 30 2145255423 (by decide +kernel) v4290510846 v4290510847
theorem v1072627711 : checked 29 1072627711 = true := join 29 1072627711 (by decide +kernel) v2145255422 v2145255423
theorem v536313855 : checked 28 536313855 = true := join 28 536313855 (by decide +kernel) v1072627710 v1072627711
theorem v268156927 : checked 27 268156927 = true := join 27 268156927 (by decide +kernel) v536313854 v536313855
theorem v134078463 : checked 26 134078463 = true := join 26 134078463 (by decide +kernel) v268156926 v268156927
theorem v67039231 : checked 25 67039231 = true := join 25 67039231 (by decide +kernel) v134078462 v134078463
theorem v33519615 : checked 24 33519615 = true := join 24 33519615 (by decide +kernel) v67039230 v67039231
theorem v16759807 : checked 23 16759807 = true := join 23 16759807 (by decide +kernel) v33519614 v33519615
theorem v8379903 : checked 22 8379903 = true := join 22 8379903 (by decide +kernel) v16759806 v16759807
theorem v4189951 : checked 21 4189951 = true := join 21 4189951 (by decide +kernel) v8379902 v8379903
theorem v2094975 : checked 20 2094975 = true := join 20 2094975 (by decide +kernel) v4189950 v4189951
theorem v1047487 : checked 19 1047487 = true := join 19 1047487 (by decide +kernel) v2094974 v2094975
theorem v523743 : checked 18 523743 = true := join 18 523743 (by decide +kernel) v1047486 v1047487
theorem v261871 : checked 17 261871 = true := join 17 261871 (by decide +kernel) v523742 v523743
theorem v130935 : checked 16 130935 = true := join 16 130935 (by decide +kernel) v261870 v261871
theorem v65467 : checked 15 65467 = true := join 15 65467 (by decide +kernel) v130934 v130935
theorem v32733 : checked 14 32733 = true := join 14 32733 (by decide +kernel) v65466 v65467
theorem v16366 : checked 13 16366 = true := join 13 16366 (by decide +kernel) v32732 v32733
theorem v65468 : checked 15 65468 = true := by decide +kernel
theorem v130938 : checked 16 130938 = true := by decide +kernel
theorem v261878 : checked 17 261878 = true := by decide +kernel
theorem v523758 : checked 18 523758 = true := by decide +kernel
theorem v2095036 : checked 20 2095036 = true := by decide +kernel
theorem v4190074 : checked 21 4190074 = true := by decide +kernel
theorem v4190075 : checked 21 4190075 = true := by decide +kernel
theorem v2095037 : checked 20 2095037 = true := join 20 2095037 (by decide +kernel) v4190074 v4190075
theorem v1047518 : checked 19 1047518 = true := join 19 1047518 (by decide +kernel) v2095036 v2095037
theorem v2095038 : checked 20 2095038 = true := by decide +kernel
theorem v4190078 : checked 21 4190078 = true := by decide +kernel
theorem v8380158 : checked 22 8380158 = true := by decide +kernel
theorem v16760318 : checked 23 16760318 = true := by decide +kernel
theorem v33520638 : checked 24 33520638 = true := by decide +kernel
theorem v67041278 : checked 25 67041278 = true := by decide +kernel
theorem v134082558 : checked 26 134082558 = true := by decide +kernel
theorem v268165118 : checked 27 268165118 = true := by decide +kernel
theorem v536330238 : checked 28 536330238 = true := by decide +kernel
theorem v1072660478 : checked 29 1072660478 = true := by decide +kernel
theorem v2145320958 : checked 30 2145320958 = true := by decide +kernel
theorem v4290641918 : checked 31 4290641918 = true := by decide +kernel
theorem v8581283838 : checked 32 8581283838 = true := by decide +kernel
theorem v17162567678 : checked 33 17162567678 = true := by decide +kernel
theorem v34325135358 : checked 34 34325135358 = true := by decide +kernel
theorem v68650270718 : checked 35 68650270718 = true := by decide +kernel
theorem v137300541438 : checked 36 137300541438 = true := by decide +kernel
theorem v274601082878 : checked 37 274601082878 = true := by decide +kernel
theorem v549202165758 : checked 38 549202165758 = true := by decide +kernel
theorem v1098404331518 : checked 39 1098404331518 = true := by decide +kernel
theorem v2196808663038 : checked 40 2196808663038 = true := by decide +kernel
theorem v4393617326078 : checked 41 4393617326078 = true := by decide +kernel
theorem v8787234652158 : checked 42 8787234652158 = true := by decide +kernel
theorem v17574469304318 : checked 43 17574469304318 = true := by decide +kernel
theorem v17574469304319 : checked 43 17574469304319 = true := by decide +kernel
theorem v8787234652159 : checked 42 8787234652159 = true := join 42 8787234652159 (by decide +kernel) v17574469304318 v17574469304319
theorem v4393617326079 : checked 41 4393617326079 = true := join 41 4393617326079 (by decide +kernel) v8787234652158 v8787234652159
theorem v2196808663039 : checked 40 2196808663039 = true := join 40 2196808663039 (by decide +kernel) v4393617326078 v4393617326079
theorem v1098404331519 : checked 39 1098404331519 = true := join 39 1098404331519 (by decide +kernel) v2196808663038 v2196808663039
theorem v549202165759 : checked 38 549202165759 = true := join 38 549202165759 (by decide +kernel) v1098404331518 v1098404331519
theorem v274601082879 : checked 37 274601082879 = true := join 37 274601082879 (by decide +kernel) v549202165758 v549202165759
theorem v137300541439 : checked 36 137300541439 = true := join 36 137300541439 (by decide +kernel) v274601082878 v274601082879
theorem v68650270719 : checked 35 68650270719 = true := join 35 68650270719 (by decide +kernel) v137300541438 v137300541439
theorem v34325135359 : checked 34 34325135359 = true := join 34 34325135359 (by decide +kernel) v68650270718 v68650270719
theorem v17162567679 : checked 33 17162567679 = true := join 33 17162567679 (by decide +kernel) v34325135358 v34325135359
theorem v8581283839 : checked 32 8581283839 = true := join 32 8581283839 (by decide +kernel) v17162567678 v17162567679
theorem v4290641919 : checked 31 4290641919 = true := join 31 4290641919 (by decide +kernel) v8581283838 v8581283839
theorem v2145320959 : checked 30 2145320959 = true := join 30 2145320959 (by decide +kernel) v4290641918 v4290641919
theorem v1072660479 : checked 29 1072660479 = true := join 29 1072660479 (by decide +kernel) v2145320958 v2145320959
theorem v536330239 : checked 28 536330239 = true := join 28 536330239 (by decide +kernel) v1072660478 v1072660479
theorem v268165119 : checked 27 268165119 = true := join 27 268165119 (by decide +kernel) v536330238 v536330239
theorem v134082559 : checked 26 134082559 = true := join 26 134082559 (by decide +kernel) v268165118 v268165119
theorem v67041279 : checked 25 67041279 = true := join 25 67041279 (by decide +kernel) v134082558 v134082559
theorem v33520639 : checked 24 33520639 = true := join 24 33520639 (by decide +kernel) v67041278 v67041279
theorem v16760319 : checked 23 16760319 = true := join 23 16760319 (by decide +kernel) v33520638 v33520639
theorem v8380159 : checked 22 8380159 = true := join 22 8380159 (by decide +kernel) v16760318 v16760319
theorem v4190079 : checked 21 4190079 = true := join 21 4190079 (by decide +kernel) v8380158 v8380159
theorem v2095039 : checked 20 2095039 = true := join 20 2095039 (by decide +kernel) v4190078 v4190079
theorem v1047519 : checked 19 1047519 = true := join 19 1047519 (by decide +kernel) v2095038 v2095039
theorem v523759 : checked 18 523759 = true := join 18 523759 (by decide +kernel) v1047518 v1047519
theorem v261879 : checked 17 261879 = true := join 17 261879 (by decide +kernel) v523758 v523759
theorem v130939 : checked 16 130939 = true := join 16 130939 (by decide +kernel) v261878 v261879
theorem v65469 : checked 15 65469 = true := join 15 65469 (by decide +kernel) v130938 v130939
theorem v32734 : checked 14 32734 = true := join 14 32734 (by decide +kernel) v65468 v65469
theorem v130940 : checked 16 130940 = true := by decide +kernel
theorem v261882 : checked 17 261882 = true := by decide +kernel
theorem v523766 : checked 18 523766 = true := by decide +kernel
theorem v1047534 : checked 19 1047534 = true := by decide +kernel
theorem v2095070 : checked 20 2095070 = true := by decide +kernel
theorem v4190142 : checked 21 4190142 = true := by decide +kernel
theorem v8380286 : checked 22 8380286 = true := by decide +kernel
theorem v16760574 : checked 23 16760574 = true := by decide +kernel
theorem v33521150 : checked 24 33521150 = true := by decide +kernel
theorem v67042302 : checked 25 67042302 = true := by decide +kernel
theorem v134084606 : checked 26 134084606 = true := by decide +kernel
theorem v268169214 : checked 27 268169214 = true := by decide +kernel
theorem v536338430 : checked 28 536338430 = true := by decide +kernel
theorem v1072676862 : checked 29 1072676862 = true := by decide +kernel
theorem v2145353726 : checked 30 2145353726 = true := by decide +kernel
theorem v4290707454 : checked 31 4290707454 = true := by decide +kernel
theorem v8581414910 : checked 32 8581414910 = true := by decide +kernel
theorem v17162829822 : checked 33 17162829822 = true := by decide +kernel
theorem v34325659646 : checked 34 34325659646 = true := by decide +kernel
theorem v68651319294 : checked 35 68651319294 = true := by decide +kernel
theorem v137302638590 : checked 36 137302638590 = true := by decide +kernel
theorem v274605277182 : checked 37 274605277182 = true := by decide +kernel
theorem v549210554366 : checked 38 549210554366 = true := by decide +kernel
theorem v1098421108734 : checked 39 1098421108734 = true := by decide +kernel
theorem v2196842217470 : checked 40 2196842217470 = true := by decide +kernel
theorem v2196842217471 : checked 40 2196842217471 = true := by decide +kernel
theorem v1098421108735 : checked 39 1098421108735 = true := join 39 1098421108735 (by decide +kernel) v2196842217470 v2196842217471
theorem v549210554367 : checked 38 549210554367 = true := join 38 549210554367 (by decide +kernel) v1098421108734 v1098421108735
theorem v274605277183 : checked 37 274605277183 = true := join 37 274605277183 (by decide +kernel) v549210554366 v549210554367
theorem v137302638591 : checked 36 137302638591 = true := join 36 137302638591 (by decide +kernel) v274605277182 v274605277183
theorem v68651319295 : checked 35 68651319295 = true := join 35 68651319295 (by decide +kernel) v137302638590 v137302638591
theorem v34325659647 : checked 34 34325659647 = true := join 34 34325659647 (by decide +kernel) v68651319294 v68651319295
theorem v17162829823 : checked 33 17162829823 = true := join 33 17162829823 (by decide +kernel) v34325659646 v34325659647
theorem v8581414911 : checked 32 8581414911 = true := join 32 8581414911 (by decide +kernel) v17162829822 v17162829823
theorem v4290707455 : checked 31 4290707455 = true := join 31 4290707455 (by decide +kernel) v8581414910 v8581414911
theorem v2145353727 : checked 30 2145353727 = true := join 30 2145353727 (by decide +kernel) v4290707454 v4290707455
theorem v1072676863 : checked 29 1072676863 = true := join 29 1072676863 (by decide +kernel) v2145353726 v2145353727
theorem v536338431 : checked 28 536338431 = true := join 28 536338431 (by decide +kernel) v1072676862 v1072676863
theorem v268169215 : checked 27 268169215 = true := join 27 268169215 (by decide +kernel) v536338430 v536338431
theorem v134084607 : checked 26 134084607 = true := join 26 134084607 (by decide +kernel) v268169214 v268169215
theorem v67042303 : checked 25 67042303 = true := join 25 67042303 (by decide +kernel) v134084606 v134084607
theorem v33521151 : checked 24 33521151 = true := join 24 33521151 (by decide +kernel) v67042302 v67042303
theorem v16760575 : checked 23 16760575 = true := join 23 16760575 (by decide +kernel) v33521150 v33521151
theorem v8380287 : checked 22 8380287 = true := join 22 8380287 (by decide +kernel) v16760574 v16760575
theorem v4190143 : checked 21 4190143 = true := join 21 4190143 (by decide +kernel) v8380286 v8380287
theorem v2095071 : checked 20 2095071 = true := join 20 2095071 (by decide +kernel) v4190142 v4190143
theorem v1047535 : checked 19 1047535 = true := join 19 1047535 (by decide +kernel) v2095070 v2095071
theorem v523767 : checked 18 523767 = true := join 18 523767 (by decide +kernel) v1047534 v1047535
theorem v261883 : checked 17 261883 = true := join 17 261883 (by decide +kernel) v523766 v523767
theorem v130941 : checked 16 130941 = true := join 16 130941 (by decide +kernel) v261882 v261883
theorem v65470 : checked 15 65470 = true := join 15 65470 (by decide +kernel) v130940 v130941
theorem v261884 : checked 17 261884 = true := by decide +kernel
theorem v523770 : checked 18 523770 = true := by decide +kernel
theorem v1047542 : checked 19 1047542 = true := by decide +kernel
theorem v2095086 : checked 20 2095086 = true := by decide +kernel
theorem v4190174 : checked 21 4190174 = true := by decide +kernel
theorem v8380350 : checked 22 8380350 = true := by decide +kernel
theorem v16760702 : checked 23 16760702 = true := by decide +kernel
theorem v33521406 : checked 24 33521406 = true := by decide +kernel
theorem v67042814 : checked 25 67042814 = true := by decide +kernel
theorem v134085630 : checked 26 134085630 = true := by decide +kernel
theorem v268171262 : checked 27 268171262 = true := by decide +kernel
theorem v536342526 : checked 28 536342526 = true := by decide +kernel
theorem v1072685054 : checked 29 1072685054 = true := by decide +kernel
theorem v2145370110 : checked 30 2145370110 = true := by decide +kernel
theorem v4290740222 : checked 31 4290740222 = true := by decide +kernel
theorem v8581480446 : checked 32 8581480446 = true := by decide +kernel
theorem v17162960894 : checked 33 17162960894 = true := by decide +kernel
theorem v34325921790 : checked 34 34325921790 = true := by decide +kernel
theorem v68651843582 : checked 35 68651843582 = true := by decide +kernel
theorem v137303687166 : checked 36 137303687166 = true := by decide +kernel
theorem v274607374334 : checked 37 274607374334 = true := by decide +kernel
theorem v549214748670 : checked 38 549214748670 = true := by decide +kernel
theorem v1098429497342 : checked 39 1098429497342 = true := by decide +kernel
theorem v2196858994686 : checked 40 2196858994686 = true := by decide +kernel
theorem v4393717989374 : checked 41 4393717989374 = true := by decide +kernel
theorem v4393717989375 : checked 41 4393717989375 = true := by decide +kernel
theorem v2196858994687 : checked 40 2196858994687 = true := join 40 2196858994687 (by decide +kernel) v4393717989374 v4393717989375
theorem v1098429497343 : checked 39 1098429497343 = true := join 39 1098429497343 (by decide +kernel) v2196858994686 v2196858994687
theorem v549214748671 : checked 38 549214748671 = true := join 38 549214748671 (by decide +kernel) v1098429497342 v1098429497343
theorem v274607374335 : checked 37 274607374335 = true := join 37 274607374335 (by decide +kernel) v549214748670 v549214748671
theorem v137303687167 : checked 36 137303687167 = true := join 36 137303687167 (by decide +kernel) v274607374334 v274607374335
theorem v68651843583 : checked 35 68651843583 = true := join 35 68651843583 (by decide +kernel) v137303687166 v137303687167
theorem v34325921791 : checked 34 34325921791 = true := join 34 34325921791 (by decide +kernel) v68651843582 v68651843583
theorem v17162960895 : checked 33 17162960895 = true := join 33 17162960895 (by decide +kernel) v34325921790 v34325921791
theorem v8581480447 : checked 32 8581480447 = true := join 32 8581480447 (by decide +kernel) v17162960894 v17162960895
theorem v4290740223 : checked 31 4290740223 = true := join 31 4290740223 (by decide +kernel) v8581480446 v8581480447
theorem v2145370111 : checked 30 2145370111 = true := join 30 2145370111 (by decide +kernel) v4290740222 v4290740223
theorem v1072685055 : checked 29 1072685055 = true := join 29 1072685055 (by decide +kernel) v2145370110 v2145370111
theorem v536342527 : checked 28 536342527 = true := join 28 536342527 (by decide +kernel) v1072685054 v1072685055
theorem v268171263 : checked 27 268171263 = true := join 27 268171263 (by decide +kernel) v536342526 v536342527
theorem v134085631 : checked 26 134085631 = true := join 26 134085631 (by decide +kernel) v268171262 v268171263
theorem v67042815 : checked 25 67042815 = true := join 25 67042815 (by decide +kernel) v134085630 v134085631
theorem v33521407 : checked 24 33521407 = true := join 24 33521407 (by decide +kernel) v67042814 v67042815
theorem v16760703 : checked 23 16760703 = true := join 23 16760703 (by decide +kernel) v33521406 v33521407
theorem v8380351 : checked 22 8380351 = true := join 22 8380351 (by decide +kernel) v16760702 v16760703
theorem v4190175 : checked 21 4190175 = true := join 21 4190175 (by decide +kernel) v8380350 v8380351
theorem v2095087 : checked 20 2095087 = true := join 20 2095087 (by decide +kernel) v4190174 v4190175
theorem v1047543 : checked 19 1047543 = true := join 19 1047543 (by decide +kernel) v2095086 v2095087
theorem v523771 : checked 18 523771 = true := join 18 523771 (by decide +kernel) v1047542 v1047543
theorem v261885 : checked 17 261885 = true := join 17 261885 (by decide +kernel) v523770 v523771
theorem v130942 : checked 16 130942 = true := join 16 130942 (by decide +kernel) v261884 v261885

end Erdos789
