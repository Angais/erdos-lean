import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v65272 : checked 15 65272 = true := by decide +kernel
theorem v130546 : checked 16 130546 = true := by decide +kernel
theorem v261094 : checked 17 261094 = true := by decide +kernel
theorem v522190 : checked 18 522190 = true := by decide +kernel
theorem v522191 : checked 18 522191 = true := by decide +kernel
theorem v261095 : checked 17 261095 = true := join 17 261095 (by decide +kernel) v522190 v522191
theorem v130547 : checked 16 130547 = true := join 16 130547 (by decide +kernel) v261094 v261095
theorem v65273 : checked 15 65273 = true := join 15 65273 (by decide +kernel) v130546 v130547
theorem v32636 : checked 14 32636 = true := join 14 32636 (by decide +kernel) v65272 v65273
theorem v65274 : checked 15 65274 = true := by decide +kernel
theorem v130550 : checked 16 130550 = true := by decide +kernel
theorem v522204 : checked 18 522204 = true := by decide +kernel
theorem v1044410 : checked 19 1044410 = true := by decide +kernel
theorem v2088822 : checked 20 2088822 = true := by decide +kernel
theorem v4177646 : checked 21 4177646 = true := by decide +kernel
theorem v8355294 : checked 22 8355294 = true := by decide +kernel
theorem v16710590 : checked 23 16710590 = true := by decide +kernel
theorem v16710591 : checked 23 16710591 = true := by decide +kernel
theorem v8355295 : checked 22 8355295 = true := join 22 8355295 (by decide +kernel) v16710590 v16710591
theorem v4177647 : checked 21 4177647 = true := join 21 4177647 (by decide +kernel) v8355294 v8355295
theorem v2088823 : checked 20 2088823 = true := join 20 2088823 (by decide +kernel) v4177646 v4177647
theorem v1044411 : checked 19 1044411 = true := join 19 1044411 (by decide +kernel) v2088822 v2088823
theorem v522205 : checked 18 522205 = true := join 18 522205 (by decide +kernel) v1044410 v1044411
theorem v261102 : checked 17 261102 = true := join 17 261102 (by decide +kernel) v522204 v522205
theorem v522206 : checked 18 522206 = true := by decide +kernel
theorem v1044414 : checked 19 1044414 = true := by decide +kernel
theorem v2088830 : checked 20 2088830 = true := by decide +kernel
theorem v4177662 : checked 21 4177662 = true := by decide +kernel
theorem v8355326 : checked 22 8355326 = true := by decide +kernel
theorem v16710654 : checked 23 16710654 = true := by decide +kernel
theorem v33421310 : checked 24 33421310 = true := by decide +kernel
theorem v66842622 : checked 25 66842622 = true := by decide +kernel
theorem v133685246 : checked 26 133685246 = true := by decide +kernel
theorem v267370494 : checked 27 267370494 = true := by decide +kernel
theorem v534740990 : checked 28 534740990 = true := by decide +kernel
theorem v1069481982 : checked 29 1069481982 = true := by decide +kernel
theorem v2138963966 : checked 30 2138963966 = true := by decide +kernel
theorem v4277927934 : checked 31 4277927934 = true := by decide +kernel
theorem v8555855870 : checked 32 8555855870 = true := by decide +kernel
theorem v17111711742 : checked 33 17111711742 = true := by decide +kernel
theorem v34223423486 : checked 34 34223423486 = true := by decide +kernel
theorem v68446846974 : checked 35 68446846974 = true := by decide +kernel
theorem v136893693950 : checked 36 136893693950 = true := by decide +kernel
theorem v273787387902 : checked 37 273787387902 = true := by decide +kernel
theorem v547574775806 : checked 38 547574775806 = true := by decide +kernel
theorem v1095149551614 : checked 39 1095149551614 = true := by decide +kernel
theorem v2190299103230 : checked 40 2190299103230 = true := by decide +kernel
theorem v4380598206462 : checked 41 4380598206462 = true := by decide +kernel
theorem v8761196412926 : checked 42 8761196412926 = true := by decide +kernel
theorem v17522392825854 : checked 43 17522392825854 = true := by decide +kernel
theorem v35044785651710 : checked 44 35044785651710 = true := by decide +kernel
theorem v35044785651711 : checked 44 35044785651711 = true := by decide +kernel
theorem v17522392825855 : checked 43 17522392825855 = true := join 43 17522392825855 (by decide +kernel) v35044785651710 v35044785651711
theorem v8761196412927 : checked 42 8761196412927 = true := join 42 8761196412927 (by decide +kernel) v17522392825854 v17522392825855
theorem v4380598206463 : checked 41 4380598206463 = true := join 41 4380598206463 (by decide +kernel) v8761196412926 v8761196412927
theorem v2190299103231 : checked 40 2190299103231 = true := join 40 2190299103231 (by decide +kernel) v4380598206462 v4380598206463
theorem v1095149551615 : checked 39 1095149551615 = true := join 39 1095149551615 (by decide +kernel) v2190299103230 v2190299103231
theorem v547574775807 : checked 38 547574775807 = true := join 38 547574775807 (by decide +kernel) v1095149551614 v1095149551615
theorem v273787387903 : checked 37 273787387903 = true := join 37 273787387903 (by decide +kernel) v547574775806 v547574775807
theorem v136893693951 : checked 36 136893693951 = true := join 36 136893693951 (by decide +kernel) v273787387902 v273787387903
theorem v68446846975 : checked 35 68446846975 = true := join 35 68446846975 (by decide +kernel) v136893693950 v136893693951
theorem v34223423487 : checked 34 34223423487 = true := join 34 34223423487 (by decide +kernel) v68446846974 v68446846975
theorem v17111711743 : checked 33 17111711743 = true := join 33 17111711743 (by decide +kernel) v34223423486 v34223423487
theorem v8555855871 : checked 32 8555855871 = true := join 32 8555855871 (by decide +kernel) v17111711742 v17111711743
theorem v4277927935 : checked 31 4277927935 = true := join 31 4277927935 (by decide +kernel) v8555855870 v8555855871
theorem v2138963967 : checked 30 2138963967 = true := join 30 2138963967 (by decide +kernel) v4277927934 v4277927935
theorem v1069481983 : checked 29 1069481983 = true := join 29 1069481983 (by decide +kernel) v2138963966 v2138963967
theorem v534740991 : checked 28 534740991 = true := join 28 534740991 (by decide +kernel) v1069481982 v1069481983
theorem v267370495 : checked 27 267370495 = true := join 27 267370495 (by decide +kernel) v534740990 v534740991
theorem v133685247 : checked 26 133685247 = true := join 26 133685247 (by decide +kernel) v267370494 v267370495
theorem v66842623 : checked 25 66842623 = true := join 25 66842623 (by decide +kernel) v133685246 v133685247
theorem v33421311 : checked 24 33421311 = true := join 24 33421311 (by decide +kernel) v66842622 v66842623
theorem v16710655 : checked 23 16710655 = true := join 23 16710655 (by decide +kernel) v33421310 v33421311
theorem v8355327 : checked 22 8355327 = true := join 22 8355327 (by decide +kernel) v16710654 v16710655
theorem v4177663 : checked 21 4177663 = true := join 21 4177663 (by decide +kernel) v8355326 v8355327
theorem v2088831 : checked 20 2088831 = true := join 20 2088831 (by decide +kernel) v4177662 v4177663
theorem v1044415 : checked 19 1044415 = true := join 19 1044415 (by decide +kernel) v2088830 v2088831
theorem v522207 : checked 18 522207 = true := join 18 522207 (by decide +kernel) v1044414 v1044415
theorem v261103 : checked 17 261103 = true := join 17 261103 (by decide +kernel) v522206 v522207
theorem v130551 : checked 16 130551 = true := join 16 130551 (by decide +kernel) v261102 v261103
theorem v65275 : checked 15 65275 = true := join 15 65275 (by decide +kernel) v130550 v130551
theorem v32637 : checked 14 32637 = true := join 14 32637 (by decide +kernel) v65274 v65275
theorem v16318 : checked 13 16318 = true := join 13 16318 (by decide +kernel) v32636 v32637
theorem v65276 : checked 15 65276 = true := by decide +kernel
theorem v130554 : checked 16 130554 = true := by decide +kernel
theorem v522220 : checked 18 522220 = true := by decide +kernel
theorem v1044442 : checked 19 1044442 = true := by decide +kernel
theorem v2088886 : checked 20 2088886 = true := by decide +kernel
theorem v4177774 : checked 21 4177774 = true := by decide +kernel
theorem v8355550 : checked 22 8355550 = true := by decide +kernel
theorem v16711102 : checked 23 16711102 = true := by decide +kernel
theorem v33422206 : checked 24 33422206 = true := by decide +kernel
theorem v66844414 : checked 25 66844414 = true := by decide +kernel
theorem v133688830 : checked 26 133688830 = true := by decide +kernel
theorem v133688831 : checked 26 133688831 = true := by decide +kernel
theorem v66844415 : checked 25 66844415 = true := join 25 66844415 (by decide +kernel) v133688830 v133688831
theorem v33422207 : checked 24 33422207 = true := join 24 33422207 (by decide +kernel) v66844414 v66844415
theorem v16711103 : checked 23 16711103 = true := join 23 16711103 (by decide +kernel) v33422206 v33422207
theorem v8355551 : checked 22 8355551 = true := join 22 8355551 (by decide +kernel) v16711102 v16711103
theorem v4177775 : checked 21 4177775 = true := join 21 4177775 (by decide +kernel) v8355550 v8355551
theorem v2088887 : checked 20 2088887 = true := join 20 2088887 (by decide +kernel) v4177774 v4177775
theorem v1044443 : checked 19 1044443 = true := join 19 1044443 (by decide +kernel) v2088886 v2088887
theorem v522221 : checked 18 522221 = true := join 18 522221 (by decide +kernel) v1044442 v1044443
theorem v261110 : checked 17 261110 = true := join 17 261110 (by decide +kernel) v522220 v522221
theorem v522222 : checked 18 522222 = true := by decide +kernel
theorem v1044446 : checked 19 1044446 = true := by decide +kernel
theorem v2088894 : checked 20 2088894 = true := by decide +kernel
theorem v4177790 : checked 21 4177790 = true := by decide +kernel
theorem v8355582 : checked 22 8355582 = true := by decide +kernel
theorem v16711166 : checked 23 16711166 = true := by decide +kernel
theorem v33422334 : checked 24 33422334 = true := by decide +kernel
theorem v66844670 : checked 25 66844670 = true := by decide +kernel
theorem v133689342 : checked 26 133689342 = true := by decide +kernel
theorem v267378686 : checked 27 267378686 = true := by decide +kernel
theorem v534757374 : checked 28 534757374 = true := by decide +kernel
theorem v1069514750 : checked 29 1069514750 = true := by decide +kernel
theorem v2139029502 : checked 30 2139029502 = true := by decide +kernel
theorem v4278059006 : checked 31 4278059006 = true := by decide +kernel
theorem v8556118014 : checked 32 8556118014 = true := by decide +kernel
theorem v17112236030 : checked 33 17112236030 = true := by decide +kernel
theorem v34224472062 : checked 34 34224472062 = true := by decide +kernel
theorem v68448944126 : checked 35 68448944126 = true := by decide +kernel
theorem v136897888254 : checked 36 136897888254 = true := by decide +kernel
theorem v273795776510 : checked 37 273795776510 = true := by decide +kernel
theorem v547591553022 : checked 38 547591553022 = true := by decide +kernel
theorem v1095183106046 : checked 39 1095183106046 = true := by decide +kernel
theorem v2190366212094 : checked 40 2190366212094 = true := by decide +kernel
theorem v4380732424190 : checked 41 4380732424190 = true := by decide +kernel
theorem v8761464848382 : checked 42 8761464848382 = true := by decide +kernel
theorem v17522929696766 : checked 43 17522929696766 = true := by decide +kernel
theorem v35045859393534 : checked 44 35045859393534 = true := by decide +kernel
theorem v70091718787070 : checked 45 70091718787070 = true := by decide +kernel
theorem v70091718787071 : checked 45 70091718787071 = true := by decide +kernel
theorem v35045859393535 : checked 44 35045859393535 = true := join 44 35045859393535 (by decide +kernel) v70091718787070 v70091718787071
theorem v17522929696767 : checked 43 17522929696767 = true := join 43 17522929696767 (by decide +kernel) v35045859393534 v35045859393535
theorem v8761464848383 : checked 42 8761464848383 = true := join 42 8761464848383 (by decide +kernel) v17522929696766 v17522929696767
theorem v4380732424191 : checked 41 4380732424191 = true := join 41 4380732424191 (by decide +kernel) v8761464848382 v8761464848383
theorem v2190366212095 : checked 40 2190366212095 = true := join 40 2190366212095 (by decide +kernel) v4380732424190 v4380732424191
theorem v1095183106047 : checked 39 1095183106047 = true := join 39 1095183106047 (by decide +kernel) v2190366212094 v2190366212095
theorem v547591553023 : checked 38 547591553023 = true := join 38 547591553023 (by decide +kernel) v1095183106046 v1095183106047
theorem v273795776511 : checked 37 273795776511 = true := join 37 273795776511 (by decide +kernel) v547591553022 v547591553023
theorem v136897888255 : checked 36 136897888255 = true := join 36 136897888255 (by decide +kernel) v273795776510 v273795776511
theorem v68448944127 : checked 35 68448944127 = true := join 35 68448944127 (by decide +kernel) v136897888254 v136897888255
theorem v34224472063 : checked 34 34224472063 = true := join 34 34224472063 (by decide +kernel) v68448944126 v68448944127
theorem v17112236031 : checked 33 17112236031 = true := join 33 17112236031 (by decide +kernel) v34224472062 v34224472063
theorem v8556118015 : checked 32 8556118015 = true := join 32 8556118015 (by decide +kernel) v17112236030 v17112236031
theorem v4278059007 : checked 31 4278059007 = true := join 31 4278059007 (by decide +kernel) v8556118014 v8556118015
theorem v2139029503 : checked 30 2139029503 = true := join 30 2139029503 (by decide +kernel) v4278059006 v4278059007
theorem v1069514751 : checked 29 1069514751 = true := join 29 1069514751 (by decide +kernel) v2139029502 v2139029503
theorem v534757375 : checked 28 534757375 = true := join 28 534757375 (by decide +kernel) v1069514750 v1069514751
theorem v267378687 : checked 27 267378687 = true := join 27 267378687 (by decide +kernel) v534757374 v534757375
theorem v133689343 : checked 26 133689343 = true := join 26 133689343 (by decide +kernel) v267378686 v267378687
theorem v66844671 : checked 25 66844671 = true := join 25 66844671 (by decide +kernel) v133689342 v133689343
theorem v33422335 : checked 24 33422335 = true := join 24 33422335 (by decide +kernel) v66844670 v66844671
theorem v16711167 : checked 23 16711167 = true := join 23 16711167 (by decide +kernel) v33422334 v33422335
theorem v8355583 : checked 22 8355583 = true := join 22 8355583 (by decide +kernel) v16711166 v16711167
theorem v4177791 : checked 21 4177791 = true := join 21 4177791 (by decide +kernel) v8355582 v8355583
theorem v2088895 : checked 20 2088895 = true := join 20 2088895 (by decide +kernel) v4177790 v4177791
theorem v1044447 : checked 19 1044447 = true := join 19 1044447 (by decide +kernel) v2088894 v2088895
theorem v522223 : checked 18 522223 = true := join 18 522223 (by decide +kernel) v1044446 v1044447
theorem v261111 : checked 17 261111 = true := join 17 261111 (by decide +kernel) v522222 v522223
theorem v130555 : checked 16 130555 = true := join 16 130555 (by decide +kernel) v261110 v261111
theorem v65277 : checked 15 65277 = true := join 15 65277 (by decide +kernel) v130554 v130555
theorem v32638 : checked 14 32638 = true := join 14 32638 (by decide +kernel) v65276 v65277

end Erdos789
