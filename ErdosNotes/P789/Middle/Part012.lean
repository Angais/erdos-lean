import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v2040 : checked 10 2040 = true := by decide +kernel
theorem v4082 : checked 11 4082 = true := by decide +kernel
theorem v8166 : checked 12 8166 = true := by decide +kernel
theorem v16334 : checked 13 16334 = true := by decide +kernel
theorem v32670 : checked 14 32670 = true := by decide +kernel
theorem v65342 : checked 15 65342 = true := by decide +kernel
theorem v130686 : checked 16 130686 = true := by decide +kernel
theorem v261374 : checked 17 261374 = true := by decide +kernel
theorem v522750 : checked 18 522750 = true := by decide +kernel
theorem v1045502 : checked 19 1045502 = true := by decide +kernel
theorem v1045503 : checked 19 1045503 = true := by decide +kernel
theorem v522751 : checked 18 522751 = true := join 18 522751 (by decide +kernel) v1045502 v1045503
theorem v261375 : checked 17 261375 = true := join 17 261375 (by decide +kernel) v522750 v522751
theorem v130687 : checked 16 130687 = true := join 16 130687 (by decide +kernel) v261374 v261375
theorem v65343 : checked 15 65343 = true := join 15 65343 (by decide +kernel) v130686 v130687
theorem v32671 : checked 14 32671 = true := join 14 32671 (by decide +kernel) v65342 v65343
theorem v16335 : checked 13 16335 = true := join 13 16335 (by decide +kernel) v32670 v32671
theorem v8167 : checked 12 8167 = true := join 12 8167 (by decide +kernel) v16334 v16335
theorem v4083 : checked 11 4083 = true := join 11 4083 (by decide +kernel) v8166 v8167
theorem v2041 : checked 10 2041 = true := join 10 2041 (by decide +kernel) v4082 v4083
theorem v1020 : checked 9 1020 = true := join 9 1020 (by decide +kernel) v2040 v2041
theorem v4084 : checked 11 4084 = true := by decide +kernel
theorem v8170 : checked 12 8170 = true := by decide +kernel
theorem v16342 : checked 13 16342 = true := by decide +kernel
theorem v32686 : checked 14 32686 = true := by decide +kernel
theorem v65374 : checked 15 65374 = true := by decide +kernel
theorem v130750 : checked 16 130750 = true := by decide +kernel
theorem v261502 : checked 17 261502 = true := by decide +kernel
theorem v523006 : checked 18 523006 = true := by decide +kernel
theorem v1046014 : checked 19 1046014 = true := by decide +kernel
theorem v2092030 : checked 20 2092030 = true := by decide +kernel
theorem v2092031 : checked 20 2092031 = true := by decide +kernel
theorem v1046015 : checked 19 1046015 = true := join 19 1046015 (by decide +kernel) v2092030 v2092031
theorem v523007 : checked 18 523007 = true := join 18 523007 (by decide +kernel) v1046014 v1046015
theorem v261503 : checked 17 261503 = true := join 17 261503 (by decide +kernel) v523006 v523007
theorem v130751 : checked 16 130751 = true := join 16 130751 (by decide +kernel) v261502 v261503
theorem v65375 : checked 15 65375 = true := join 15 65375 (by decide +kernel) v130750 v130751
theorem v32687 : checked 14 32687 = true := join 14 32687 (by decide +kernel) v65374 v65375
theorem v16343 : checked 13 16343 = true := join 13 16343 (by decide +kernel) v32686 v32687
theorem v8171 : checked 12 8171 = true := join 12 8171 (by decide +kernel) v16342 v16343
theorem v4085 : checked 11 4085 = true := join 11 4085 (by decide +kernel) v8170 v8171
theorem v2042 : checked 10 2042 = true := join 10 2042 (by decide +kernel) v4084 v4085
theorem v8172 : checked 12 8172 = true := by decide +kernel
theorem v16346 : checked 13 16346 = true := by decide +kernel
theorem v32694 : checked 14 32694 = true := by decide +kernel
theorem v65390 : checked 15 65390 = true := by decide +kernel
theorem v130782 : checked 16 130782 = true := by decide +kernel
theorem v261566 : checked 17 261566 = true := by decide +kernel
theorem v523134 : checked 18 523134 = true := by decide +kernel
theorem v1046270 : checked 19 1046270 = true := by decide +kernel
theorem v1046271 : checked 19 1046271 = true := by decide +kernel
theorem v523135 : checked 18 523135 = true := join 18 523135 (by decide +kernel) v1046270 v1046271
theorem v261567 : checked 17 261567 = true := join 17 261567 (by decide +kernel) v523134 v523135
theorem v130783 : checked 16 130783 = true := join 16 130783 (by decide +kernel) v261566 v261567
theorem v65391 : checked 15 65391 = true := join 15 65391 (by decide +kernel) v130782 v130783
theorem v32695 : checked 14 32695 = true := join 14 32695 (by decide +kernel) v65390 v65391
theorem v16347 : checked 13 16347 = true := join 13 16347 (by decide +kernel) v32694 v32695
theorem v8173 : checked 12 8173 = true := join 12 8173 (by decide +kernel) v16346 v16347
theorem v4086 : checked 11 4086 = true := join 11 4086 (by decide +kernel) v8172 v8173
theorem v16348 : checked 13 16348 = true := by decide +kernel
theorem v32698 : checked 14 32698 = true := by decide +kernel
theorem v65398 : checked 15 65398 = true := by decide +kernel
theorem v130798 : checked 16 130798 = true := by decide +kernel
theorem v261598 : checked 17 261598 = true := by decide +kernel
theorem v523198 : checked 18 523198 = true := by decide +kernel
theorem v1046398 : checked 19 1046398 = true := by decide +kernel
theorem v2092798 : checked 20 2092798 = true := by decide +kernel
theorem v2092799 : checked 20 2092799 = true := by decide +kernel
theorem v1046399 : checked 19 1046399 = true := join 19 1046399 (by decide +kernel) v2092798 v2092799
theorem v523199 : checked 18 523199 = true := join 18 523199 (by decide +kernel) v1046398 v1046399
theorem v261599 : checked 17 261599 = true := join 17 261599 (by decide +kernel) v523198 v523199
theorem v130799 : checked 16 130799 = true := join 16 130799 (by decide +kernel) v261598 v261599
theorem v65399 : checked 15 65399 = true := join 15 65399 (by decide +kernel) v130798 v130799
theorem v32699 : checked 14 32699 = true := join 14 32699 (by decide +kernel) v65398 v65399
theorem v16349 : checked 13 16349 = true := join 13 16349 (by decide +kernel) v32698 v32699
theorem v8174 : checked 12 8174 = true := join 12 8174 (by decide +kernel) v16348 v16349
theorem v32700 : checked 14 32700 = true := by decide +kernel
theorem v65402 : checked 15 65402 = true := by decide +kernel
theorem v130806 : checked 16 130806 = true := by decide +kernel
theorem v261614 : checked 17 261614 = true := by decide +kernel
theorem v523230 : checked 18 523230 = true := by decide +kernel
theorem v523231 : checked 18 523231 = true := by decide +kernel
theorem v261615 : checked 17 261615 = true := join 17 261615 (by decide +kernel) v523230 v523231
theorem v130807 : checked 16 130807 = true := join 16 130807 (by decide +kernel) v261614 v261615
theorem v65403 : checked 15 65403 = true := join 15 65403 (by decide +kernel) v130806 v130807
theorem v32701 : checked 14 32701 = true := join 14 32701 (by decide +kernel) v65402 v65403
theorem v16350 : checked 13 16350 = true := join 13 16350 (by decide +kernel) v32700 v32701
theorem v65404 : checked 15 65404 = true := by decide +kernel
theorem v130810 : checked 16 130810 = true := by decide +kernel
theorem v130811 : checked 16 130811 = true := by decide +kernel
theorem v65405 : checked 15 65405 = true := join 15 65405 (by decide +kernel) v130810 v130811
theorem v32702 : checked 14 32702 = true := join 14 32702 (by decide +kernel) v65404 v65405
theorem v130812 : checked 16 130812 = true := by decide +kernel
theorem v261626 : checked 17 261626 = true := by decide +kernel
theorem v523254 : checked 18 523254 = true := by decide +kernel
theorem v1046510 : checked 19 1046510 = true := by decide +kernel
theorem v1046511 : checked 19 1046511 = true := by decide +kernel
theorem v523255 : checked 18 523255 = true := join 18 523255 (by decide +kernel) v1046510 v1046511
theorem v261627 : checked 17 261627 = true := join 17 261627 (by decide +kernel) v523254 v523255
theorem v130813 : checked 16 130813 = true := join 16 130813 (by decide +kernel) v261626 v261627
theorem v65406 : checked 15 65406 = true := join 15 65406 (by decide +kernel) v130812 v130813
theorem v261628 : checked 17 261628 = true := by decide +kernel
theorem v523258 : checked 18 523258 = true := by decide +kernel
theorem v523259 : checked 18 523259 = true := by decide +kernel
theorem v261629 : checked 17 261629 = true := join 17 261629 (by decide +kernel) v523258 v523259
theorem v130814 : checked 16 130814 = true := join 16 130814 (by decide +kernel) v261628 v261629
theorem v261630 : checked 17 261630 = true := by decide +kernel
theorem v523262 : checked 18 523262 = true := by decide +kernel
theorem v1046526 : checked 19 1046526 = true := by decide +kernel
theorem v2093054 : checked 20 2093054 = true := by decide +kernel
theorem v4186110 : checked 21 4186110 = true := by decide +kernel
theorem v8372222 : checked 22 8372222 = true := by decide +kernel
theorem v16744446 : checked 23 16744446 = true := by decide +kernel
theorem v33488894 : checked 24 33488894 = true := by decide +kernel
theorem v66977790 : checked 25 66977790 = true := by decide +kernel
theorem v133955582 : checked 26 133955582 = true := by decide +kernel
theorem v267911166 : checked 27 267911166 = true := by decide +kernel
theorem v535822334 : checked 28 535822334 = true := by decide +kernel
theorem v1071644670 : checked 29 1071644670 = true := by decide +kernel
theorem v2143289342 : checked 30 2143289342 = true := by decide +kernel
theorem v4286578686 : checked 31 4286578686 = true := by decide +kernel
theorem v8573157374 : checked 32 8573157374 = true := by decide +kernel
theorem v17146314750 : checked 33 17146314750 = true := by decide +kernel
theorem v34292629502 : checked 34 34292629502 = true := by decide +kernel
theorem v68585259006 : checked 35 68585259006 = true := by decide +kernel
theorem v68585259007 : checked 35 68585259007 = true := by decide +kernel
theorem v34292629503 : checked 34 34292629503 = true := join 34 34292629503 (by decide +kernel) v68585259006 v68585259007
theorem v17146314751 : checked 33 17146314751 = true := join 33 17146314751 (by decide +kernel) v34292629502 v34292629503
theorem v8573157375 : checked 32 8573157375 = true := join 32 8573157375 (by decide +kernel) v17146314750 v17146314751
theorem v4286578687 : checked 31 4286578687 = true := join 31 4286578687 (by decide +kernel) v8573157374 v8573157375
theorem v2143289343 : checked 30 2143289343 = true := join 30 2143289343 (by decide +kernel) v4286578686 v4286578687
theorem v1071644671 : checked 29 1071644671 = true := join 29 1071644671 (by decide +kernel) v2143289342 v2143289343
theorem v535822335 : checked 28 535822335 = true := join 28 535822335 (by decide +kernel) v1071644670 v1071644671
theorem v267911167 : checked 27 267911167 = true := join 27 267911167 (by decide +kernel) v535822334 v535822335
theorem v133955583 : checked 26 133955583 = true := join 26 133955583 (by decide +kernel) v267911166 v267911167
theorem v66977791 : checked 25 66977791 = true := join 25 66977791 (by decide +kernel) v133955582 v133955583
theorem v33488895 : checked 24 33488895 = true := join 24 33488895 (by decide +kernel) v66977790 v66977791
theorem v16744447 : checked 23 16744447 = true := join 23 16744447 (by decide +kernel) v33488894 v33488895
theorem v8372223 : checked 22 8372223 = true := join 22 8372223 (by decide +kernel) v16744446 v16744447
theorem v4186111 : checked 21 4186111 = true := join 21 4186111 (by decide +kernel) v8372222 v8372223
theorem v2093055 : checked 20 2093055 = true := join 20 2093055 (by decide +kernel) v4186110 v4186111
theorem v1046527 : checked 19 1046527 = true := join 19 1046527 (by decide +kernel) v2093054 v2093055
theorem v523263 : checked 18 523263 = true := join 18 523263 (by decide +kernel) v1046526 v1046527
theorem v261631 : checked 17 261631 = true := join 17 261631 (by decide +kernel) v523262 v523263
theorem v130815 : checked 16 130815 = true := join 16 130815 (by decide +kernel) v261630 v261631
theorem v65407 : checked 15 65407 = true := join 15 65407 (by decide +kernel) v130814 v130815
theorem v32703 : checked 14 32703 = true := join 14 32703 (by decide +kernel) v65406 v65407
theorem v16351 : checked 13 16351 = true := join 13 16351 (by decide +kernel) v32702 v32703
theorem v8175 : checked 12 8175 = true := join 12 8175 (by decide +kernel) v16350 v16351
theorem v4087 : checked 11 4087 = true := join 11 4087 (by decide +kernel) v8174 v8175
theorem v2043 : checked 10 2043 = true := join 10 2043 (by decide +kernel) v4086 v4087
theorem v1021 : checked 9 1021 = true := join 9 1021 (by decide +kernel) v2042 v2043
theorem v510 : checked 8 510 = true := join 8 510 (by decide +kernel) v1020 v1021
theorem v4088 : checked 11 4088 = true := by decide +kernel
theorem v8178 : checked 12 8178 = true := by decide +kernel
theorem v16358 : checked 13 16358 = true := by decide +kernel
theorem v32718 : checked 14 32718 = true := by decide +kernel
theorem v65438 : checked 15 65438 = true := by decide +kernel
theorem v130878 : checked 16 130878 = true := by decide +kernel
theorem v261758 : checked 17 261758 = true := by decide +kernel
theorem v523518 : checked 18 523518 = true := by decide +kernel
theorem v1047038 : checked 19 1047038 = true := by decide +kernel
theorem v1047039 : checked 19 1047039 = true := by decide +kernel
theorem v523519 : checked 18 523519 = true := join 18 523519 (by decide +kernel) v1047038 v1047039
theorem v261759 : checked 17 261759 = true := join 17 261759 (by decide +kernel) v523518 v523519
theorem v130879 : checked 16 130879 = true := join 16 130879 (by decide +kernel) v261758 v261759
theorem v65439 : checked 15 65439 = true := join 15 65439 (by decide +kernel) v130878 v130879
theorem v32719 : checked 14 32719 = true := join 14 32719 (by decide +kernel) v65438 v65439
theorem v16359 : checked 13 16359 = true := join 13 16359 (by decide +kernel) v32718 v32719
theorem v8179 : checked 12 8179 = true := join 12 8179 (by decide +kernel) v16358 v16359
theorem v4089 : checked 11 4089 = true := join 11 4089 (by decide +kernel) v8178 v8179
theorem v2044 : checked 10 2044 = true := join 10 2044 (by decide +kernel) v4088 v4089
theorem v8180 : checked 12 8180 = true := by decide +kernel
theorem v16362 : checked 13 16362 = true := by decide +kernel
theorem v32726 : checked 14 32726 = true := by decide +kernel
theorem v65454 : checked 15 65454 = true := by decide +kernel
theorem v130910 : checked 16 130910 = true := by decide +kernel
theorem v261822 : checked 17 261822 = true := by decide +kernel
theorem v261823 : checked 17 261823 = true := by decide +kernel
theorem v130911 : checked 16 130911 = true := join 16 130911 (by decide +kernel) v261822 v261823
theorem v65455 : checked 15 65455 = true := join 15 65455 (by decide +kernel) v130910 v130911
theorem v32727 : checked 14 32727 = true := join 14 32727 (by decide +kernel) v65454 v65455
theorem v16363 : checked 13 16363 = true := join 13 16363 (by decide +kernel) v32726 v32727
theorem v8181 : checked 12 8181 = true := join 12 8181 (by decide +kernel) v16362 v16363
theorem v4090 : checked 11 4090 = true := join 11 4090 (by decide +kernel) v8180 v8181
theorem v16364 : checked 13 16364 = true := by decide +kernel
theorem v32730 : checked 14 32730 = true := by decide +kernel
theorem v65462 : checked 15 65462 = true := by decide +kernel
theorem v130926 : checked 16 130926 = true := by decide +kernel
theorem v261854 : checked 17 261854 = true := by decide +kernel
theorem v523710 : checked 18 523710 = true := by decide +kernel
theorem v1047422 : checked 19 1047422 = true := by decide +kernel
theorem v2094846 : checked 20 2094846 = true := by decide +kernel
theorem v2094847 : checked 20 2094847 = true := by decide +kernel
theorem v1047423 : checked 19 1047423 = true := join 19 1047423 (by decide +kernel) v2094846 v2094847
theorem v523711 : checked 18 523711 = true := join 18 523711 (by decide +kernel) v1047422 v1047423
theorem v261855 : checked 17 261855 = true := join 17 261855 (by decide +kernel) v523710 v523711
theorem v130927 : checked 16 130927 = true := join 16 130927 (by decide +kernel) v261854 v261855
theorem v65463 : checked 15 65463 = true := join 15 65463 (by decide +kernel) v130926 v130927
theorem v32731 : checked 14 32731 = true := join 14 32731 (by decide +kernel) v65462 v65463
theorem v16365 : checked 13 16365 = true := join 13 16365 (by decide +kernel) v32730 v32731
theorem v8182 : checked 12 8182 = true := join 12 8182 (by decide +kernel) v16364 v16365
theorem v32732 : checked 14 32732 = true := by decide +kernel
theorem v65466 : checked 15 65466 = true := by decide +kernel
theorem v130934 : checked 16 130934 = true := by decide +kernel
theorem v130935 : checked 16 130935 = true := by decide +kernel
theorem v65467 : checked 15 65467 = true := join 15 65467 (by decide +kernel) v130934 v130935
theorem v32733 : checked 14 32733 = true := join 14 32733 (by decide +kernel) v65466 v65467
theorem v16366 : checked 13 16366 = true := join 13 16366 (by decide +kernel) v32732 v32733
theorem v65468 : checked 15 65468 = true := by decide +kernel
theorem v130938 : checked 16 130938 = true := by decide +kernel
theorem v261878 : checked 17 261878 = true := by decide +kernel
theorem v261879 : checked 17 261879 = true := by decide +kernel
theorem v130939 : checked 16 130939 = true := join 16 130939 (by decide +kernel) v261878 v261879
theorem v65469 : checked 15 65469 = true := join 15 65469 (by decide +kernel) v130938 v130939
theorem v32734 : checked 14 32734 = true := join 14 32734 (by decide +kernel) v65468 v65469
theorem v130940 : checked 16 130940 = true := by decide +kernel
theorem v261882 : checked 17 261882 = true := by decide +kernel
theorem v261883 : checked 17 261883 = true := by decide +kernel
theorem v130941 : checked 16 130941 = true := join 16 130941 (by decide +kernel) v261882 v261883
theorem v65470 : checked 15 65470 = true := join 15 65470 (by decide +kernel) v130940 v130941
theorem v261884 : checked 17 261884 = true := by decide +kernel
theorem v523770 : checked 18 523770 = true := by decide +kernel
theorem v523771 : checked 18 523771 = true := by decide +kernel
theorem v261885 : checked 17 261885 = true := join 17 261885 (by decide +kernel) v523770 v523771
theorem v130942 : checked 16 130942 = true := join 16 130942 (by decide +kernel) v261884 v261885
theorem v261886 : checked 17 261886 = true := by decide +kernel
theorem v1047548 : checked 19 1047548 = true := by decide +kernel
theorem v2095098 : checked 20 2095098 = true := by decide +kernel
theorem v4190198 : checked 21 4190198 = true := by decide +kernel
theorem v4190199 : checked 21 4190199 = true := by decide +kernel
theorem v2095099 : checked 20 2095099 = true := join 20 2095099 (by decide +kernel) v4190198 v4190199
theorem v1047549 : checked 19 1047549 = true := join 19 1047549 (by decide +kernel) v2095098 v2095099
theorem v523774 : checked 18 523774 = true := join 18 523774 (by decide +kernel) v1047548 v1047549
theorem v1047550 : checked 19 1047550 = true := by decide +kernel
theorem v2095102 : checked 20 2095102 = true := by decide +kernel
theorem v4190206 : checked 21 4190206 = true := by decide +kernel
theorem v8380414 : checked 22 8380414 = true := by decide +kernel
theorem v16760830 : checked 23 16760830 = true := by decide +kernel
theorem v33521662 : checked 24 33521662 = true := by decide +kernel
theorem v67043326 : checked 25 67043326 = true := by decide +kernel
theorem v134086654 : checked 26 134086654 = true := by decide +kernel
theorem v268173310 : checked 27 268173310 = true := by decide +kernel
theorem v536346622 : checked 28 536346622 = true := by decide +kernel
theorem v1072693246 : checked 29 1072693246 = true := by decide +kernel
theorem v2145386494 : checked 30 2145386494 = true := by decide +kernel
theorem v4290772990 : checked 31 4290772990 = true := by decide +kernel
theorem v8581545982 : checked 32 8581545982 = true := by decide +kernel
theorem v17163091966 : checked 33 17163091966 = true := by decide +kernel
theorem v34326183934 : checked 34 34326183934 = true := by decide +kernel
theorem v34326183935 : checked 34 34326183935 = true := by decide +kernel
theorem v17163091967 : checked 33 17163091967 = true := join 33 17163091967 (by decide +kernel) v34326183934 v34326183935
theorem v8581545983 : checked 32 8581545983 = true := join 32 8581545983 (by decide +kernel) v17163091966 v17163091967
theorem v4290772991 : checked 31 4290772991 = true := join 31 4290772991 (by decide +kernel) v8581545982 v8581545983
theorem v2145386495 : checked 30 2145386495 = true := join 30 2145386495 (by decide +kernel) v4290772990 v4290772991
theorem v1072693247 : checked 29 1072693247 = true := join 29 1072693247 (by decide +kernel) v2145386494 v2145386495
theorem v536346623 : checked 28 536346623 = true := join 28 536346623 (by decide +kernel) v1072693246 v1072693247
theorem v268173311 : checked 27 268173311 = true := join 27 268173311 (by decide +kernel) v536346622 v536346623
theorem v134086655 : checked 26 134086655 = true := join 26 134086655 (by decide +kernel) v268173310 v268173311
theorem v67043327 : checked 25 67043327 = true := join 25 67043327 (by decide +kernel) v134086654 v134086655
theorem v33521663 : checked 24 33521663 = true := join 24 33521663 (by decide +kernel) v67043326 v67043327
theorem v16760831 : checked 23 16760831 = true := join 23 16760831 (by decide +kernel) v33521662 v33521663
theorem v8380415 : checked 22 8380415 = true := join 22 8380415 (by decide +kernel) v16760830 v16760831
theorem v4190207 : checked 21 4190207 = true := join 21 4190207 (by decide +kernel) v8380414 v8380415
theorem v2095103 : checked 20 2095103 = true := join 20 2095103 (by decide +kernel) v4190206 v4190207
theorem v1047551 : checked 19 1047551 = true := join 19 1047551 (by decide +kernel) v2095102 v2095103
theorem v523775 : checked 18 523775 = true := join 18 523775 (by decide +kernel) v1047550 v1047551
theorem v261887 : checked 17 261887 = true := join 17 261887 (by decide +kernel) v523774 v523775
theorem v130943 : checked 16 130943 = true := join 16 130943 (by decide +kernel) v261886 v261887
theorem v65471 : checked 15 65471 = true := join 15 65471 (by decide +kernel) v130942 v130943
theorem v32735 : checked 14 32735 = true := join 14 32735 (by decide +kernel) v65470 v65471
theorem v16367 : checked 13 16367 = true := join 13 16367 (by decide +kernel) v32734 v32735
theorem v8183 : checked 12 8183 = true := join 12 8183 (by decide +kernel) v16366 v16367
theorem v4091 : checked 11 4091 = true := join 11 4091 (by decide +kernel) v8182 v8183
theorem v2045 : checked 10 2045 = true := join 10 2045 (by decide +kernel) v4090 v4091
theorem v1022 : checked 9 1022 = true := join 9 1022 (by decide +kernel) v2044 v2045

end Erdos789.Middle
