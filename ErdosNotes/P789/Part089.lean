import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v64508 : checked 15 64508 = true := by decide +kernel
theorem v258036 : checked 17 258036 = true := by decide +kernel
theorem v516074 : checked 18 516074 = true := by decide +kernel
theorem v1032150 : checked 19 1032150 = true := by decide +kernel
theorem v2064302 : checked 20 2064302 = true := by decide +kernel
theorem v4128606 : checked 21 4128606 = true := by decide +kernel
theorem v8257214 : checked 22 8257214 = true := by decide +kernel
theorem v8257215 : checked 22 8257215 = true := by decide +kernel
theorem v4128607 : checked 21 4128607 = true := join 21 4128607 (by decide +kernel) v8257214 v8257215
theorem v2064303 : checked 20 2064303 = true := join 20 2064303 (by decide +kernel) v4128606 v4128607
theorem v1032151 : checked 19 1032151 = true := join 19 1032151 (by decide +kernel) v2064302 v2064303
theorem v516075 : checked 18 516075 = true := join 18 516075 (by decide +kernel) v1032150 v1032151
theorem v258037 : checked 17 258037 = true := join 17 258037 (by decide +kernel) v516074 v516075
theorem v129018 : checked 16 129018 = true := join 16 129018 (by decide +kernel) v258036 v258037
theorem v258038 : checked 17 258038 = true := by decide +kernel
theorem v516078 : checked 18 516078 = true := by decide +kernel
theorem v2064316 : checked 20 2064316 = true := by decide +kernel
theorem v4128634 : checked 21 4128634 = true := by decide +kernel
theorem v8257270 : checked 22 8257270 = true := by decide +kernel
theorem v8257271 : checked 22 8257271 = true := by decide +kernel
theorem v4128635 : checked 21 4128635 = true := join 21 4128635 (by decide +kernel) v8257270 v8257271
theorem v2064317 : checked 20 2064317 = true := join 20 2064317 (by decide +kernel) v4128634 v4128635
theorem v1032158 : checked 19 1032158 = true := join 19 1032158 (by decide +kernel) v2064316 v2064317
theorem v2064318 : checked 20 2064318 = true := by decide +kernel
theorem v4128638 : checked 21 4128638 = true := by decide +kernel
theorem v8257278 : checked 22 8257278 = true := by decide +kernel
theorem v16514558 : checked 23 16514558 = true := by decide +kernel
theorem v33029118 : checked 24 33029118 = true := by decide +kernel
theorem v66058238 : checked 25 66058238 = true := by decide +kernel
theorem v132116478 : checked 26 132116478 = true := by decide +kernel
theorem v264232958 : checked 27 264232958 = true := by decide +kernel
theorem v528465918 : checked 28 528465918 = true := by decide +kernel
theorem v1056931838 : checked 29 1056931838 = true := by decide +kernel
theorem v2113863678 : checked 30 2113863678 = true := by decide +kernel
theorem v4227727358 : checked 31 4227727358 = true := by decide +kernel
theorem v8455454718 : checked 32 8455454718 = true := by decide +kernel
theorem v16910909438 : checked 33 16910909438 = true := by decide +kernel
theorem v33821818878 : checked 34 33821818878 = true := by decide +kernel
theorem v67643637758 : checked 35 67643637758 = true := by decide +kernel
theorem v135287275518 : checked 36 135287275518 = true := by decide +kernel
theorem v270574551038 : checked 37 270574551038 = true := by decide +kernel
theorem v541149102078 : checked 38 541149102078 = true := by decide +kernel
theorem v1082298204158 : checked 39 1082298204158 = true := by decide +kernel
theorem v2164596408318 : checked 40 2164596408318 = true := by decide +kernel
theorem v4329192816638 : checked 41 4329192816638 = true := by decide +kernel
theorem v8658385633278 : checked 42 8658385633278 = true := by decide +kernel
theorem v17316771266558 : checked 43 17316771266558 = true := by decide +kernel
theorem v34633542533118 : checked 44 34633542533118 = true := by decide +kernel
theorem v69267085066238 : checked 45 69267085066238 = true := by decide +kernel
theorem v69267085066239 : checked 45 69267085066239 = true := by decide +kernel
theorem v34633542533119 : checked 44 34633542533119 = true := join 44 34633542533119 (by decide +kernel) v69267085066238 v69267085066239
theorem v17316771266559 : checked 43 17316771266559 = true := join 43 17316771266559 (by decide +kernel) v34633542533118 v34633542533119
theorem v8658385633279 : checked 42 8658385633279 = true := join 42 8658385633279 (by decide +kernel) v17316771266558 v17316771266559
theorem v4329192816639 : checked 41 4329192816639 = true := join 41 4329192816639 (by decide +kernel) v8658385633278 v8658385633279
theorem v2164596408319 : checked 40 2164596408319 = true := join 40 2164596408319 (by decide +kernel) v4329192816638 v4329192816639
theorem v1082298204159 : checked 39 1082298204159 = true := join 39 1082298204159 (by decide +kernel) v2164596408318 v2164596408319
theorem v541149102079 : checked 38 541149102079 = true := join 38 541149102079 (by decide +kernel) v1082298204158 v1082298204159
theorem v270574551039 : checked 37 270574551039 = true := join 37 270574551039 (by decide +kernel) v541149102078 v541149102079
theorem v135287275519 : checked 36 135287275519 = true := join 36 135287275519 (by decide +kernel) v270574551038 v270574551039
theorem v67643637759 : checked 35 67643637759 = true := join 35 67643637759 (by decide +kernel) v135287275518 v135287275519
theorem v33821818879 : checked 34 33821818879 = true := join 34 33821818879 (by decide +kernel) v67643637758 v67643637759
theorem v16910909439 : checked 33 16910909439 = true := join 33 16910909439 (by decide +kernel) v33821818878 v33821818879
theorem v8455454719 : checked 32 8455454719 = true := join 32 8455454719 (by decide +kernel) v16910909438 v16910909439
theorem v4227727359 : checked 31 4227727359 = true := join 31 4227727359 (by decide +kernel) v8455454718 v8455454719
theorem v2113863679 : checked 30 2113863679 = true := join 30 2113863679 (by decide +kernel) v4227727358 v4227727359
theorem v1056931839 : checked 29 1056931839 = true := join 29 1056931839 (by decide +kernel) v2113863678 v2113863679
theorem v528465919 : checked 28 528465919 = true := join 28 528465919 (by decide +kernel) v1056931838 v1056931839
theorem v264232959 : checked 27 264232959 = true := join 27 264232959 (by decide +kernel) v528465918 v528465919
theorem v132116479 : checked 26 132116479 = true := join 26 132116479 (by decide +kernel) v264232958 v264232959
theorem v66058239 : checked 25 66058239 = true := join 25 66058239 (by decide +kernel) v132116478 v132116479
theorem v33029119 : checked 24 33029119 = true := join 24 33029119 (by decide +kernel) v66058238 v66058239
theorem v16514559 : checked 23 16514559 = true := join 23 16514559 (by decide +kernel) v33029118 v33029119
theorem v8257279 : checked 22 8257279 = true := join 22 8257279 (by decide +kernel) v16514558 v16514559
theorem v4128639 : checked 21 4128639 = true := join 21 4128639 (by decide +kernel) v8257278 v8257279
theorem v2064319 : checked 20 2064319 = true := join 20 2064319 (by decide +kernel) v4128638 v4128639
theorem v1032159 : checked 19 1032159 = true := join 19 1032159 (by decide +kernel) v2064318 v2064319
theorem v516079 : checked 18 516079 = true := join 18 516079 (by decide +kernel) v1032158 v1032159
theorem v258039 : checked 17 258039 = true := join 17 258039 (by decide +kernel) v516078 v516079
theorem v129019 : checked 16 129019 = true := join 16 129019 (by decide +kernel) v258038 v258039
theorem v64509 : checked 15 64509 = true := join 15 64509 (by decide +kernel) v129018 v129019
theorem v32254 : checked 14 32254 = true := join 14 32254 (by decide +kernel) v64508 v64509
theorem v258040 : checked 17 258040 = true := by decide +kernel
theorem v258041 : checked 17 258041 = true := by decide +kernel
theorem v129020 : checked 16 129020 = true := join 16 129020 (by decide +kernel) v258040 v258041
theorem v258042 : checked 17 258042 = true := by decide +kernel
theorem v516086 : checked 18 516086 = true := by decide +kernel
theorem v1032174 : checked 19 1032174 = true := by decide +kernel
theorem v2064350 : checked 20 2064350 = true := by decide +kernel
theorem v4128702 : checked 21 4128702 = true := by decide +kernel
theorem v8257406 : checked 22 8257406 = true := by decide +kernel
theorem v16514814 : checked 23 16514814 = true := by decide +kernel
theorem v33029630 : checked 24 33029630 = true := by decide +kernel
theorem v66059262 : checked 25 66059262 = true := by decide +kernel
theorem v132118526 : checked 26 132118526 = true := by decide +kernel
theorem v264237054 : checked 27 264237054 = true := by decide +kernel
theorem v528474110 : checked 28 528474110 = true := by decide +kernel
theorem v1056948222 : checked 29 1056948222 = true := by decide +kernel
theorem v2113896446 : checked 30 2113896446 = true := by decide +kernel
theorem v4227792894 : checked 31 4227792894 = true := by decide +kernel
theorem v8455585790 : checked 32 8455585790 = true := by decide +kernel
theorem v16911171582 : checked 33 16911171582 = true := by decide +kernel
theorem v33822343166 : checked 34 33822343166 = true := by decide +kernel
theorem v67644686334 : checked 35 67644686334 = true := by decide +kernel
theorem v135289372670 : checked 36 135289372670 = true := by decide +kernel
theorem v270578745342 : checked 37 270578745342 = true := by decide +kernel
theorem v541157490686 : checked 38 541157490686 = true := by decide +kernel
theorem v1082314981374 : checked 39 1082314981374 = true := by decide +kernel
theorem v2164629962750 : checked 40 2164629962750 = true := by decide +kernel
theorem v4329259925502 : checked 41 4329259925502 = true := by decide +kernel
theorem v8658519851006 : checked 42 8658519851006 = true := by decide +kernel
theorem v17317039702014 : checked 43 17317039702014 = true := by decide +kernel
theorem v17317039702015 : checked 43 17317039702015 = true := by decide +kernel
theorem v8658519851007 : checked 42 8658519851007 = true := join 42 8658519851007 (by decide +kernel) v17317039702014 v17317039702015
theorem v4329259925503 : checked 41 4329259925503 = true := join 41 4329259925503 (by decide +kernel) v8658519851006 v8658519851007
theorem v2164629962751 : checked 40 2164629962751 = true := join 40 2164629962751 (by decide +kernel) v4329259925502 v4329259925503
theorem v1082314981375 : checked 39 1082314981375 = true := join 39 1082314981375 (by decide +kernel) v2164629962750 v2164629962751
theorem v541157490687 : checked 38 541157490687 = true := join 38 541157490687 (by decide +kernel) v1082314981374 v1082314981375
theorem v270578745343 : checked 37 270578745343 = true := join 37 270578745343 (by decide +kernel) v541157490686 v541157490687
theorem v135289372671 : checked 36 135289372671 = true := join 36 135289372671 (by decide +kernel) v270578745342 v270578745343
theorem v67644686335 : checked 35 67644686335 = true := join 35 67644686335 (by decide +kernel) v135289372670 v135289372671
theorem v33822343167 : checked 34 33822343167 = true := join 34 33822343167 (by decide +kernel) v67644686334 v67644686335
theorem v16911171583 : checked 33 16911171583 = true := join 33 16911171583 (by decide +kernel) v33822343166 v33822343167
theorem v8455585791 : checked 32 8455585791 = true := join 32 8455585791 (by decide +kernel) v16911171582 v16911171583
theorem v4227792895 : checked 31 4227792895 = true := join 31 4227792895 (by decide +kernel) v8455585790 v8455585791
theorem v2113896447 : checked 30 2113896447 = true := join 30 2113896447 (by decide +kernel) v4227792894 v4227792895
theorem v1056948223 : checked 29 1056948223 = true := join 29 1056948223 (by decide +kernel) v2113896446 v2113896447
theorem v528474111 : checked 28 528474111 = true := join 28 528474111 (by decide +kernel) v1056948222 v1056948223
theorem v264237055 : checked 27 264237055 = true := join 27 264237055 (by decide +kernel) v528474110 v528474111
theorem v132118527 : checked 26 132118527 = true := join 26 132118527 (by decide +kernel) v264237054 v264237055
theorem v66059263 : checked 25 66059263 = true := join 25 66059263 (by decide +kernel) v132118526 v132118527
theorem v33029631 : checked 24 33029631 = true := join 24 33029631 (by decide +kernel) v66059262 v66059263
theorem v16514815 : checked 23 16514815 = true := join 23 16514815 (by decide +kernel) v33029630 v33029631
theorem v8257407 : checked 22 8257407 = true := join 22 8257407 (by decide +kernel) v16514814 v16514815
theorem v4128703 : checked 21 4128703 = true := join 21 4128703 (by decide +kernel) v8257406 v8257407
theorem v2064351 : checked 20 2064351 = true := join 20 2064351 (by decide +kernel) v4128702 v4128703
theorem v1032175 : checked 19 1032175 = true := join 19 1032175 (by decide +kernel) v2064350 v2064351
theorem v516087 : checked 18 516087 = true := join 18 516087 (by decide +kernel) v1032174 v1032175
theorem v258043 : checked 17 258043 = true := join 17 258043 (by decide +kernel) v516086 v516087
theorem v129021 : checked 16 129021 = true := join 16 129021 (by decide +kernel) v258042 v258043
theorem v64510 : checked 15 64510 = true := join 15 64510 (by decide +kernel) v129020 v129021

end Erdos789
