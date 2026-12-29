import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v1016 : checked 9 1016 = true := by decide +kernel
theorem v2034 : checked 10 2034 = true := by decide +kernel
theorem v4070 : checked 11 4070 = true := by decide +kernel
theorem v8142 : checked 12 8142 = true := by decide +kernel
theorem v16286 : checked 13 16286 = true := by decide +kernel
theorem v32574 : checked 14 32574 = true := by decide +kernel
theorem v65150 : checked 15 65150 = true := by decide +kernel
theorem v130302 : checked 16 130302 = true := by decide +kernel
theorem v260606 : checked 17 260606 = true := by decide +kernel
theorem v521214 : checked 18 521214 = true := by decide +kernel
theorem v1042430 : checked 19 1042430 = true := by decide +kernel
theorem v2084862 : checked 20 2084862 = true := by decide +kernel
theorem v2084863 : checked 20 2084863 = true := by decide +kernel
theorem v1042431 : checked 19 1042431 = true := join 19 1042431 (by decide +kernel) v2084862 v2084863
theorem v521215 : checked 18 521215 = true := join 18 521215 (by decide +kernel) v1042430 v1042431
theorem v260607 : checked 17 260607 = true := join 17 260607 (by decide +kernel) v521214 v521215
theorem v130303 : checked 16 130303 = true := join 16 130303 (by decide +kernel) v260606 v260607
theorem v65151 : checked 15 65151 = true := join 15 65151 (by decide +kernel) v130302 v130303
theorem v32575 : checked 14 32575 = true := join 14 32575 (by decide +kernel) v65150 v65151
theorem v16287 : checked 13 16287 = true := join 13 16287 (by decide +kernel) v32574 v32575
theorem v8143 : checked 12 8143 = true := join 12 8143 (by decide +kernel) v16286 v16287
theorem v4071 : checked 11 4071 = true := join 11 4071 (by decide +kernel) v8142 v8143
theorem v2035 : checked 10 2035 = true := join 10 2035 (by decide +kernel) v4070 v4071
theorem v1017 : checked 9 1017 = true := join 9 1017 (by decide +kernel) v2034 v2035
theorem v508 : checked 8 508 = true := join 8 508 (by decide +kernel) v1016 v1017
theorem v2036 : checked 10 2036 = true := by decide +kernel
theorem v4074 : checked 11 4074 = true := by decide +kernel
theorem v8150 : checked 12 8150 = true := by decide +kernel
theorem v16302 : checked 13 16302 = true := by decide +kernel
theorem v32606 : checked 14 32606 = true := by decide +kernel
theorem v65214 : checked 15 65214 = true := by decide +kernel
theorem v130430 : checked 16 130430 = true := by decide +kernel
theorem v260862 : checked 17 260862 = true := by decide +kernel
theorem v521726 : checked 18 521726 = true := by decide +kernel
theorem v1043454 : checked 19 1043454 = true := by decide +kernel
theorem v2086910 : checked 20 2086910 = true := by decide +kernel
theorem v4173822 : checked 21 4173822 = true := by decide +kernel
theorem v4173823 : checked 21 4173823 = true := by decide +kernel
theorem v2086911 : checked 20 2086911 = true := join 20 2086911 (by decide +kernel) v4173822 v4173823
theorem v1043455 : checked 19 1043455 = true := join 19 1043455 (by decide +kernel) v2086910 v2086911
theorem v521727 : checked 18 521727 = true := join 18 521727 (by decide +kernel) v1043454 v1043455
theorem v260863 : checked 17 260863 = true := join 17 260863 (by decide +kernel) v521726 v521727
theorem v130431 : checked 16 130431 = true := join 16 130431 (by decide +kernel) v260862 v260863
theorem v65215 : checked 15 65215 = true := join 15 65215 (by decide +kernel) v130430 v130431
theorem v32607 : checked 14 32607 = true := join 14 32607 (by decide +kernel) v65214 v65215
theorem v16303 : checked 13 16303 = true := join 13 16303 (by decide +kernel) v32606 v32607
theorem v8151 : checked 12 8151 = true := join 12 8151 (by decide +kernel) v16302 v16303
theorem v4075 : checked 11 4075 = true := join 11 4075 (by decide +kernel) v8150 v8151
theorem v2037 : checked 10 2037 = true := join 10 2037 (by decide +kernel) v4074 v4075
theorem v1018 : checked 9 1018 = true := join 9 1018 (by decide +kernel) v2036 v2037
theorem v4076 : checked 11 4076 = true := by decide +kernel
theorem v8154 : checked 12 8154 = true := by decide +kernel
theorem v16310 : checked 13 16310 = true := by decide +kernel
theorem v32622 : checked 14 32622 = true := by decide +kernel
theorem v65246 : checked 15 65246 = true := by decide +kernel
theorem v130494 : checked 16 130494 = true := by decide +kernel
theorem v260990 : checked 17 260990 = true := by decide +kernel
theorem v521982 : checked 18 521982 = true := by decide +kernel
theorem v1043966 : checked 19 1043966 = true := by decide +kernel
theorem v2087934 : checked 20 2087934 = true := by decide +kernel
theorem v2087935 : checked 20 2087935 = true := by decide +kernel
theorem v1043967 : checked 19 1043967 = true := join 19 1043967 (by decide +kernel) v2087934 v2087935
theorem v521983 : checked 18 521983 = true := join 18 521983 (by decide +kernel) v1043966 v1043967
theorem v260991 : checked 17 260991 = true := join 17 260991 (by decide +kernel) v521982 v521983
theorem v130495 : checked 16 130495 = true := join 16 130495 (by decide +kernel) v260990 v260991
theorem v65247 : checked 15 65247 = true := join 15 65247 (by decide +kernel) v130494 v130495
theorem v32623 : checked 14 32623 = true := join 14 32623 (by decide +kernel) v65246 v65247
theorem v16311 : checked 13 16311 = true := join 13 16311 (by decide +kernel) v32622 v32623
theorem v8155 : checked 12 8155 = true := join 12 8155 (by decide +kernel) v16310 v16311
theorem v4077 : checked 11 4077 = true := join 11 4077 (by decide +kernel) v8154 v8155
theorem v2038 : checked 10 2038 = true := join 10 2038 (by decide +kernel) v4076 v4077
theorem v8156 : checked 12 8156 = true := by decide +kernel
theorem v16314 : checked 13 16314 = true := by decide +kernel
theorem v32630 : checked 14 32630 = true := by decide +kernel
theorem v65262 : checked 15 65262 = true := by decide +kernel
theorem v130526 : checked 16 130526 = true := by decide +kernel
theorem v261054 : checked 17 261054 = true := by decide +kernel
theorem v522110 : checked 18 522110 = true := by decide +kernel
theorem v1044222 : checked 19 1044222 = true := by decide +kernel
theorem v1044223 : checked 19 1044223 = true := by decide +kernel
theorem v522111 : checked 18 522111 = true := join 18 522111 (by decide +kernel) v1044222 v1044223
theorem v261055 : checked 17 261055 = true := join 17 261055 (by decide +kernel) v522110 v522111
theorem v130527 : checked 16 130527 = true := join 16 130527 (by decide +kernel) v261054 v261055
theorem v65263 : checked 15 65263 = true := join 15 65263 (by decide +kernel) v130526 v130527
theorem v32631 : checked 14 32631 = true := join 14 32631 (by decide +kernel) v65262 v65263
theorem v16315 : checked 13 16315 = true := join 13 16315 (by decide +kernel) v32630 v32631
theorem v8157 : checked 12 8157 = true := join 12 8157 (by decide +kernel) v16314 v16315
theorem v4078 : checked 11 4078 = true := join 11 4078 (by decide +kernel) v8156 v8157
theorem v16316 : checked 13 16316 = true := by decide +kernel
theorem v32634 : checked 14 32634 = true := by decide +kernel
theorem v65270 : checked 15 65270 = true := by decide +kernel
theorem v130542 : checked 16 130542 = true := by decide +kernel
theorem v261086 : checked 17 261086 = true := by decide +kernel
theorem v522174 : checked 18 522174 = true := by decide +kernel
theorem v1044350 : checked 19 1044350 = true := by decide +kernel
theorem v2088702 : checked 20 2088702 = true := by decide +kernel
theorem v4177406 : checked 21 4177406 = true := by decide +kernel
theorem v4177407 : checked 21 4177407 = true := by decide +kernel
theorem v2088703 : checked 20 2088703 = true := join 20 2088703 (by decide +kernel) v4177406 v4177407
theorem v1044351 : checked 19 1044351 = true := join 19 1044351 (by decide +kernel) v2088702 v2088703
theorem v522175 : checked 18 522175 = true := join 18 522175 (by decide +kernel) v1044350 v1044351
theorem v261087 : checked 17 261087 = true := join 17 261087 (by decide +kernel) v522174 v522175
theorem v130543 : checked 16 130543 = true := join 16 130543 (by decide +kernel) v261086 v261087
theorem v65271 : checked 15 65271 = true := join 15 65271 (by decide +kernel) v130542 v130543
theorem v32635 : checked 14 32635 = true := join 14 32635 (by decide +kernel) v65270 v65271
theorem v16317 : checked 13 16317 = true := join 13 16317 (by decide +kernel) v32634 v32635
theorem v8158 : checked 12 8158 = true := join 12 8158 (by decide +kernel) v16316 v16317
theorem v32636 : checked 14 32636 = true := by decide +kernel
theorem v65274 : checked 15 65274 = true := by decide +kernel
theorem v130550 : checked 16 130550 = true := by decide +kernel
theorem v261102 : checked 17 261102 = true := by decide +kernel
theorem v522206 : checked 18 522206 = true := by decide +kernel
theorem v1044414 : checked 19 1044414 = true := by decide +kernel
theorem v1044415 : checked 19 1044415 = true := by decide +kernel
theorem v522207 : checked 18 522207 = true := join 18 522207 (by decide +kernel) v1044414 v1044415
theorem v261103 : checked 17 261103 = true := join 17 261103 (by decide +kernel) v522206 v522207
theorem v130551 : checked 16 130551 = true := join 16 130551 (by decide +kernel) v261102 v261103
theorem v65275 : checked 15 65275 = true := join 15 65275 (by decide +kernel) v130550 v130551
theorem v32637 : checked 14 32637 = true := join 14 32637 (by decide +kernel) v65274 v65275
theorem v16318 : checked 13 16318 = true := join 13 16318 (by decide +kernel) v32636 v32637
theorem v65276 : checked 15 65276 = true := by decide +kernel
theorem v130554 : checked 16 130554 = true := by decide +kernel
theorem v261110 : checked 17 261110 = true := by decide +kernel
theorem v522222 : checked 18 522222 = true := by decide +kernel
theorem v522223 : checked 18 522223 = true := by decide +kernel
theorem v261111 : checked 17 261111 = true := join 17 261111 (by decide +kernel) v522222 v522223
theorem v130555 : checked 16 130555 = true := join 16 130555 (by decide +kernel) v261110 v261111
theorem v65277 : checked 15 65277 = true := join 15 65277 (by decide +kernel) v130554 v130555
theorem v32638 : checked 14 32638 = true := join 14 32638 (by decide +kernel) v65276 v65277
theorem v130556 : checked 16 130556 = true := by decide +kernel
theorem v261114 : checked 17 261114 = true := by decide +kernel
theorem v522230 : checked 18 522230 = true := by decide +kernel
theorem v1044462 : checked 19 1044462 = true := by decide +kernel
theorem v2088926 : checked 20 2088926 = true := by decide +kernel
theorem v2088927 : checked 20 2088927 = true := by decide +kernel
theorem v1044463 : checked 19 1044463 = true := join 19 1044463 (by decide +kernel) v2088926 v2088927
theorem v522231 : checked 18 522231 = true := join 18 522231 (by decide +kernel) v1044462 v1044463
theorem v261115 : checked 17 261115 = true := join 17 261115 (by decide +kernel) v522230 v522231
theorem v130557 : checked 16 130557 = true := join 16 130557 (by decide +kernel) v261114 v261115
theorem v65278 : checked 15 65278 = true := join 15 65278 (by decide +kernel) v130556 v130557
theorem v261116 : checked 17 261116 = true := by decide +kernel
theorem v522234 : checked 18 522234 = true := by decide +kernel
theorem v1044470 : checked 19 1044470 = true := by decide +kernel
theorem v2088942 : checked 20 2088942 = true := by decide +kernel
theorem v4177886 : checked 21 4177886 = true := by decide +kernel
theorem v4177887 : checked 21 4177887 = true := by decide +kernel
theorem v2088943 : checked 20 2088943 = true := join 20 2088943 (by decide +kernel) v4177886 v4177887
theorem v1044471 : checked 19 1044471 = true := join 19 1044471 (by decide +kernel) v2088942 v2088943
theorem v522235 : checked 18 522235 = true := join 18 522235 (by decide +kernel) v1044470 v1044471
theorem v261117 : checked 17 261117 = true := join 17 261117 (by decide +kernel) v522234 v522235
theorem v130558 : checked 16 130558 = true := join 16 130558 (by decide +kernel) v261116 v261117
theorem v261118 : checked 17 261118 = true := by decide +kernel
theorem v522238 : checked 18 522238 = true := by decide +kernel
theorem v1044478 : checked 19 1044478 = true := by decide +kernel
theorem v2088958 : checked 20 2088958 = true := by decide +kernel
theorem v4177918 : checked 21 4177918 = true := by decide +kernel
theorem v8355838 : checked 22 8355838 = true := by decide +kernel
theorem v16711678 : checked 23 16711678 = true := by decide +kernel
theorem v33423358 : checked 24 33423358 = true := by decide +kernel
theorem v66846718 : checked 25 66846718 = true := by decide +kernel
theorem v133693438 : checked 26 133693438 = true := by decide +kernel
theorem v267386878 : checked 27 267386878 = true := by decide +kernel
theorem v534773758 : checked 28 534773758 = true := by decide +kernel
theorem v1069547518 : checked 29 1069547518 = true := by decide +kernel
theorem v2139095038 : checked 30 2139095038 = true := by decide +kernel
theorem v4278190078 : checked 31 4278190078 = true := by decide +kernel
theorem v8556380158 : checked 32 8556380158 = true := by decide +kernel
theorem v17112760318 : checked 33 17112760318 = true := by decide +kernel
theorem v34225520638 : checked 34 34225520638 = true := by decide +kernel
theorem v34225520639 : checked 34 34225520639 = true := by decide +kernel
theorem v17112760319 : checked 33 17112760319 = true := join 33 17112760319 (by decide +kernel) v34225520638 v34225520639
theorem v8556380159 : checked 32 8556380159 = true := join 32 8556380159 (by decide +kernel) v17112760318 v17112760319
theorem v4278190079 : checked 31 4278190079 = true := join 31 4278190079 (by decide +kernel) v8556380158 v8556380159
theorem v2139095039 : checked 30 2139095039 = true := join 30 2139095039 (by decide +kernel) v4278190078 v4278190079
theorem v1069547519 : checked 29 1069547519 = true := join 29 1069547519 (by decide +kernel) v2139095038 v2139095039
theorem v534773759 : checked 28 534773759 = true := join 28 534773759 (by decide +kernel) v1069547518 v1069547519
theorem v267386879 : checked 27 267386879 = true := join 27 267386879 (by decide +kernel) v534773758 v534773759
theorem v133693439 : checked 26 133693439 = true := join 26 133693439 (by decide +kernel) v267386878 v267386879
theorem v66846719 : checked 25 66846719 = true := join 25 66846719 (by decide +kernel) v133693438 v133693439
theorem v33423359 : checked 24 33423359 = true := join 24 33423359 (by decide +kernel) v66846718 v66846719
theorem v16711679 : checked 23 16711679 = true := join 23 16711679 (by decide +kernel) v33423358 v33423359
theorem v8355839 : checked 22 8355839 = true := join 22 8355839 (by decide +kernel) v16711678 v16711679
theorem v4177919 : checked 21 4177919 = true := join 21 4177919 (by decide +kernel) v8355838 v8355839
theorem v2088959 : checked 20 2088959 = true := join 20 2088959 (by decide +kernel) v4177918 v4177919
theorem v1044479 : checked 19 1044479 = true := join 19 1044479 (by decide +kernel) v2088958 v2088959
theorem v522239 : checked 18 522239 = true := join 18 522239 (by decide +kernel) v1044478 v1044479
theorem v261119 : checked 17 261119 = true := join 17 261119 (by decide +kernel) v522238 v522239
theorem v130559 : checked 16 130559 = true := join 16 130559 (by decide +kernel) v261118 v261119
theorem v65279 : checked 15 65279 = true := join 15 65279 (by decide +kernel) v130558 v130559
theorem v32639 : checked 14 32639 = true := join 14 32639 (by decide +kernel) v65278 v65279
theorem v16319 : checked 13 16319 = true := join 13 16319 (by decide +kernel) v32638 v32639
theorem v8159 : checked 12 8159 = true := join 12 8159 (by decide +kernel) v16318 v16319
theorem v4079 : checked 11 4079 = true := join 11 4079 (by decide +kernel) v8158 v8159
theorem v2039 : checked 10 2039 = true := join 10 2039 (by decide +kernel) v4078 v4079
theorem v1019 : checked 9 1019 = true := join 9 1019 (by decide +kernel) v2038 v2039
theorem v509 : checked 8 509 = true := join 8 509 (by decide +kernel) v1018 v1019
theorem v254 : checked 7 254 = true := join 7 254 (by decide +kernel) v508 v509

end Erdos789.Middle
