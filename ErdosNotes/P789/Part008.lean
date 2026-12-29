import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v385020 : checked 18 385020 = true := by decide +kernel
theorem v770042 : checked 19 770042 = true := by decide +kernel
theorem v1540086 : checked 20 1540086 = true := by decide +kernel
theorem v3080174 : checked 21 3080174 = true := by decide +kernel
theorem v6160350 : checked 22 6160350 = true := by decide +kernel
theorem v12320702 : checked 23 12320702 = true := by decide +kernel
theorem v24641406 : checked 24 24641406 = true := by decide +kernel
theorem v49282814 : checked 25 49282814 = true := by decide +kernel
theorem v98565630 : checked 26 98565630 = true := by decide +kernel
theorem v197131262 : checked 27 197131262 = true := by decide +kernel
theorem v394262526 : checked 28 394262526 = true := by decide +kernel
theorem v788525054 : checked 29 788525054 = true := by decide +kernel
theorem v1577050110 : checked 30 1577050110 = true := by decide +kernel
theorem v3154100222 : checked 31 3154100222 = true := by decide +kernel
theorem v6308200446 : checked 32 6308200446 = true := by decide +kernel
theorem v12616400894 : checked 33 12616400894 = true := by decide +kernel
theorem v25232801790 : checked 34 25232801790 = true := by decide +kernel
theorem v50465603582 : checked 35 50465603582 = true := by decide +kernel
theorem v100931207166 : checked 36 100931207166 = true := by decide +kernel
theorem v201862414334 : checked 37 201862414334 = true := by decide +kernel
theorem v201862414335 : checked 37 201862414335 = true := by decide +kernel
theorem v100931207167 : checked 36 100931207167 = true := join 36 100931207167 (by decide +kernel) v201862414334 v201862414335
theorem v50465603583 : checked 35 50465603583 = true := join 35 50465603583 (by decide +kernel) v100931207166 v100931207167
theorem v25232801791 : checked 34 25232801791 = true := join 34 25232801791 (by decide +kernel) v50465603582 v50465603583
theorem v12616400895 : checked 33 12616400895 = true := join 33 12616400895 (by decide +kernel) v25232801790 v25232801791
theorem v6308200447 : checked 32 6308200447 = true := join 32 6308200447 (by decide +kernel) v12616400894 v12616400895
theorem v3154100223 : checked 31 3154100223 = true := join 31 3154100223 (by decide +kernel) v6308200446 v6308200447
theorem v1577050111 : checked 30 1577050111 = true := join 30 1577050111 (by decide +kernel) v3154100222 v3154100223
theorem v788525055 : checked 29 788525055 = true := join 29 788525055 (by decide +kernel) v1577050110 v1577050111
theorem v394262527 : checked 28 394262527 = true := join 28 394262527 (by decide +kernel) v788525054 v788525055
theorem v197131263 : checked 27 197131263 = true := join 27 197131263 (by decide +kernel) v394262526 v394262527
theorem v98565631 : checked 26 98565631 = true := join 26 98565631 (by decide +kernel) v197131262 v197131263
theorem v49282815 : checked 25 49282815 = true := join 25 49282815 (by decide +kernel) v98565630 v98565631
theorem v24641407 : checked 24 24641407 = true := join 24 24641407 (by decide +kernel) v49282814 v49282815
theorem v12320703 : checked 23 12320703 = true := join 23 12320703 (by decide +kernel) v24641406 v24641407
theorem v6160351 : checked 22 6160351 = true := join 22 6160351 (by decide +kernel) v12320702 v12320703
theorem v3080175 : checked 21 3080175 = true := join 21 3080175 (by decide +kernel) v6160350 v6160351
theorem v1540087 : checked 20 1540087 = true := join 20 1540087 (by decide +kernel) v3080174 v3080175
theorem v770043 : checked 19 770043 = true := join 19 770043 (by decide +kernel) v1540086 v1540087
theorem v385021 : checked 18 385021 = true := join 18 385021 (by decide +kernel) v770042 v770043
theorem v192510 : checked 17 192510 = true := join 17 192510 (by decide +kernel) v385020 v385021
theorem v770044 : checked 19 770044 = true := by decide +kernel
theorem v1540090 : checked 20 1540090 = true := by decide +kernel
theorem v3080182 : checked 21 3080182 = true := by decide +kernel
theorem v6160366 : checked 22 6160366 = true := by decide +kernel
theorem v12320734 : checked 23 12320734 = true := by decide +kernel
theorem v24641470 : checked 24 24641470 = true := by decide +kernel
theorem v49282942 : checked 25 49282942 = true := by decide +kernel
theorem v98565886 : checked 26 98565886 = true := by decide +kernel
theorem v98565887 : checked 26 98565887 = true := by decide +kernel
theorem v49282943 : checked 25 49282943 = true := join 25 49282943 (by decide +kernel) v98565886 v98565887
theorem v24641471 : checked 24 24641471 = true := join 24 24641471 (by decide +kernel) v49282942 v49282943
theorem v12320735 : checked 23 12320735 = true := join 23 12320735 (by decide +kernel) v24641470 v24641471
theorem v6160367 : checked 22 6160367 = true := join 22 6160367 (by decide +kernel) v12320734 v12320735
theorem v3080183 : checked 21 3080183 = true := join 21 3080183 (by decide +kernel) v6160366 v6160367
theorem v1540091 : checked 20 1540091 = true := join 20 1540091 (by decide +kernel) v3080182 v3080183
theorem v770045 : checked 19 770045 = true := join 19 770045 (by decide +kernel) v1540090 v1540091
theorem v385022 : checked 18 385022 = true := join 18 385022 (by decide +kernel) v770044 v770045
theorem v1540092 : checked 20 1540092 = true := by decide +kernel
theorem v3080186 : checked 21 3080186 = true := by decide +kernel
theorem v6160374 : checked 22 6160374 = true := by decide +kernel
theorem v12320750 : checked 23 12320750 = true := by decide +kernel
theorem v24641502 : checked 24 24641502 = true := by decide +kernel
theorem v49283006 : checked 25 49283006 = true := by decide +kernel
theorem v98566014 : checked 26 98566014 = true := by decide +kernel
theorem v197132030 : checked 27 197132030 = true := by decide +kernel
theorem v394264062 : checked 28 394264062 = true := by decide +kernel
theorem v788528126 : checked 29 788528126 = true := by decide +kernel
theorem v1577056254 : checked 30 1577056254 = true := by decide +kernel
theorem v3154112510 : checked 31 3154112510 = true := by decide +kernel
theorem v3154112511 : checked 31 3154112511 = true := by decide +kernel
theorem v1577056255 : checked 30 1577056255 = true := join 30 1577056255 (by decide +kernel) v3154112510 v3154112511
theorem v788528127 : checked 29 788528127 = true := join 29 788528127 (by decide +kernel) v1577056254 v1577056255
theorem v394264063 : checked 28 394264063 = true := join 28 394264063 (by decide +kernel) v788528126 v788528127
theorem v197132031 : checked 27 197132031 = true := join 27 197132031 (by decide +kernel) v394264062 v394264063
theorem v98566015 : checked 26 98566015 = true := join 26 98566015 (by decide +kernel) v197132030 v197132031
theorem v49283007 : checked 25 49283007 = true := join 25 49283007 (by decide +kernel) v98566014 v98566015
theorem v24641503 : checked 24 24641503 = true := join 24 24641503 (by decide +kernel) v49283006 v49283007
theorem v12320751 : checked 23 12320751 = true := join 23 12320751 (by decide +kernel) v24641502 v24641503
theorem v6160375 : checked 22 6160375 = true := join 22 6160375 (by decide +kernel) v12320750 v12320751
theorem v3080187 : checked 21 3080187 = true := join 21 3080187 (by decide +kernel) v6160374 v6160375
theorem v1540093 : checked 20 1540093 = true := join 20 1540093 (by decide +kernel) v3080186 v3080187
theorem v770046 : checked 19 770046 = true := join 19 770046 (by decide +kernel) v1540092 v1540093
theorem v3080188 : checked 21 3080188 = true := by decide +kernel
theorem v6160378 : checked 22 6160378 = true := by decide +kernel
theorem v12320758 : checked 23 12320758 = true := by decide +kernel
theorem v24641518 : checked 24 24641518 = true := by decide +kernel
theorem v49283038 : checked 25 49283038 = true := by decide +kernel
theorem v98566078 : checked 26 98566078 = true := by decide +kernel
theorem v197132158 : checked 27 197132158 = true := by decide +kernel
theorem v197132159 : checked 27 197132159 = true := by decide +kernel
theorem v98566079 : checked 26 98566079 = true := join 26 98566079 (by decide +kernel) v197132158 v197132159
theorem v49283039 : checked 25 49283039 = true := join 25 49283039 (by decide +kernel) v98566078 v98566079
theorem v24641519 : checked 24 24641519 = true := join 24 24641519 (by decide +kernel) v49283038 v49283039
theorem v12320759 : checked 23 12320759 = true := join 23 12320759 (by decide +kernel) v24641518 v24641519
theorem v6160379 : checked 22 6160379 = true := join 22 6160379 (by decide +kernel) v12320758 v12320759
theorem v3080189 : checked 21 3080189 = true := join 21 3080189 (by decide +kernel) v6160378 v6160379
theorem v1540094 : checked 20 1540094 = true := join 20 1540094 (by decide +kernel) v3080188 v3080189
theorem v6160380 : checked 22 6160380 = true := by decide +kernel
theorem v12320762 : checked 23 12320762 = true := by decide +kernel
theorem v24641526 : checked 24 24641526 = true := by decide +kernel
theorem v49283054 : checked 25 49283054 = true := by decide +kernel
theorem v98566110 : checked 26 98566110 = true := by decide +kernel
theorem v197132222 : checked 27 197132222 = true := by decide +kernel
theorem v394264446 : checked 28 394264446 = true := by decide +kernel
theorem v394264447 : checked 28 394264447 = true := by decide +kernel
theorem v197132223 : checked 27 197132223 = true := join 27 197132223 (by decide +kernel) v394264446 v394264447
theorem v98566111 : checked 26 98566111 = true := join 26 98566111 (by decide +kernel) v197132222 v197132223
theorem v49283055 : checked 25 49283055 = true := join 25 49283055 (by decide +kernel) v98566110 v98566111
theorem v24641527 : checked 24 24641527 = true := join 24 24641527 (by decide +kernel) v49283054 v49283055
theorem v12320763 : checked 23 12320763 = true := join 23 12320763 (by decide +kernel) v24641526 v24641527
theorem v6160381 : checked 22 6160381 = true := join 22 6160381 (by decide +kernel) v12320762 v12320763
theorem v3080190 : checked 21 3080190 = true := join 21 3080190 (by decide +kernel) v6160380 v6160381
theorem v12320764 : checked 23 12320764 = true := by decide +kernel
theorem v24641530 : checked 24 24641530 = true := by decide +kernel
theorem v49283062 : checked 25 49283062 = true := by decide +kernel
theorem v98566126 : checked 26 98566126 = true := by decide +kernel
theorem v197132254 : checked 27 197132254 = true := by decide +kernel
theorem v394264510 : checked 28 394264510 = true := by decide +kernel
theorem v788529022 : checked 29 788529022 = true := by decide +kernel
theorem v788529023 : checked 29 788529023 = true := by decide +kernel
theorem v394264511 : checked 28 394264511 = true := join 28 394264511 (by decide +kernel) v788529022 v788529023
theorem v197132255 : checked 27 197132255 = true := join 27 197132255 (by decide +kernel) v394264510 v394264511
theorem v98566127 : checked 26 98566127 = true := join 26 98566127 (by decide +kernel) v197132254 v197132255
theorem v49283063 : checked 25 49283063 = true := join 25 49283063 (by decide +kernel) v98566126 v98566127
theorem v24641531 : checked 24 24641531 = true := join 24 24641531 (by decide +kernel) v49283062 v49283063
theorem v12320765 : checked 23 12320765 = true := join 23 12320765 (by decide +kernel) v24641530 v24641531
theorem v6160382 : checked 22 6160382 = true := join 22 6160382 (by decide +kernel) v12320764 v12320765
theorem v24641532 : checked 24 24641532 = true := by decide +kernel
theorem v49283066 : checked 25 49283066 = true := by decide +kernel
theorem v98566134 : checked 26 98566134 = true := by decide +kernel
theorem v197132270 : checked 27 197132270 = true := by decide +kernel
theorem v394264542 : checked 28 394264542 = true := by decide +kernel
theorem v788529086 : checked 29 788529086 = true := by decide +kernel
theorem v1577058174 : checked 30 1577058174 = true := by decide +kernel
theorem v1577058175 : checked 30 1577058175 = true := by decide +kernel
theorem v788529087 : checked 29 788529087 = true := join 29 788529087 (by decide +kernel) v1577058174 v1577058175
theorem v394264543 : checked 28 394264543 = true := join 28 394264543 (by decide +kernel) v788529086 v788529087
theorem v197132271 : checked 27 197132271 = true := join 27 197132271 (by decide +kernel) v394264542 v394264543
theorem v98566135 : checked 26 98566135 = true := join 26 98566135 (by decide +kernel) v197132270 v197132271
theorem v49283067 : checked 25 49283067 = true := join 25 49283067 (by decide +kernel) v98566134 v98566135
theorem v24641533 : checked 24 24641533 = true := join 24 24641533 (by decide +kernel) v49283066 v49283067
theorem v12320766 : checked 23 12320766 = true := join 23 12320766 (by decide +kernel) v24641532 v24641533
theorem v49283068 : checked 25 49283068 = true := by decide +kernel
theorem v98566138 : checked 26 98566138 = true := by decide +kernel
theorem v197132278 : checked 27 197132278 = true := by decide +kernel
theorem v394264558 : checked 28 394264558 = true := by decide +kernel
theorem v394264559 : checked 28 394264559 = true := by decide +kernel
theorem v197132279 : checked 27 197132279 = true := join 27 197132279 (by decide +kernel) v394264558 v394264559
theorem v98566139 : checked 26 98566139 = true := join 26 98566139 (by decide +kernel) v197132278 v197132279
theorem v49283069 : checked 25 49283069 = true := join 25 49283069 (by decide +kernel) v98566138 v98566139
theorem v24641534 : checked 24 24641534 = true := join 24 24641534 (by decide +kernel) v49283068 v49283069
theorem v98566140 : checked 26 98566140 = true := by decide +kernel
theorem v197132282 : checked 27 197132282 = true := by decide +kernel
theorem v394264566 : checked 28 394264566 = true := by decide +kernel
theorem v394264567 : checked 28 394264567 = true := by decide +kernel
theorem v197132283 : checked 27 197132283 = true := join 27 197132283 (by decide +kernel) v394264566 v394264567
theorem v98566141 : checked 26 98566141 = true := join 26 98566141 (by decide +kernel) v197132282 v197132283
theorem v49283070 : checked 25 49283070 = true := join 25 49283070 (by decide +kernel) v98566140 v98566141
theorem v197132284 : checked 27 197132284 = true := by decide +kernel
theorem v197132285 : checked 27 197132285 = true := by decide +kernel
theorem v98566142 : checked 26 98566142 = true := join 26 98566142 (by decide +kernel) v197132284 v197132285
theorem v394264572 : checked 28 394264572 = true := by decide +kernel
theorem v788529146 : checked 29 788529146 = true := by decide +kernel
theorem v1577058294 : checked 30 1577058294 = true := by decide +kernel
theorem v3154116590 : checked 31 3154116590 = true := by decide +kernel
theorem v6308233182 : checked 32 6308233182 = true := by decide +kernel
theorem v6308233183 : checked 32 6308233183 = true := by decide +kernel
theorem v3154116591 : checked 31 3154116591 = true := join 31 3154116591 (by decide +kernel) v6308233182 v6308233183
theorem v1577058295 : checked 30 1577058295 = true := join 30 1577058295 (by decide +kernel) v3154116590 v3154116591
theorem v788529147 : checked 29 788529147 = true := join 29 788529147 (by decide +kernel) v1577058294 v1577058295
theorem v394264573 : checked 28 394264573 = true := join 28 394264573 (by decide +kernel) v788529146 v788529147
theorem v197132286 : checked 27 197132286 = true := join 27 197132286 (by decide +kernel) v394264572 v394264573
theorem v394264574 : checked 28 394264574 = true := by decide +kernel
theorem v788529150 : checked 29 788529150 = true := by decide +kernel
theorem v1577058302 : checked 30 1577058302 = true := by decide +kernel
theorem v3154116606 : checked 31 3154116606 = true := by decide +kernel
theorem v6308233214 : checked 32 6308233214 = true := by decide +kernel
theorem v12616466430 : checked 33 12616466430 = true := by decide +kernel
theorem v25232932862 : checked 34 25232932862 = true := by decide +kernel
theorem v50465865726 : checked 35 50465865726 = true := by decide +kernel
theorem v100931731454 : checked 36 100931731454 = true := by decide +kernel
theorem v201863462910 : checked 37 201863462910 = true := by decide +kernel
theorem v403726925822 : checked 38 403726925822 = true := by decide +kernel
theorem v807453851646 : checked 39 807453851646 = true := by decide +kernel
theorem v1614907703294 : checked 40 1614907703294 = true := by decide +kernel
theorem v3229815406590 : checked 41 3229815406590 = true := by decide +kernel
theorem v6459630813182 : checked 42 6459630813182 = true := by decide +kernel
theorem v12919261626366 : checked 43 12919261626366 = true := by decide +kernel
theorem v25838523252734 : checked 44 25838523252734 = true := by decide +kernel
theorem v51677046505470 : checked 45 51677046505470 = true := by decide +kernel
theorem v103354093010942 : checked 46 103354093010942 = true := by decide +kernel
theorem v206708186021886 : checked 47 206708186021886 = true := by decide +kernel
theorem v413416372043774 : checked 48 413416372043774 = true := by decide +kernel
theorem v826832744087550 : checked 49 826832744087550 = true := by decide +kernel
theorem v826832744087551 : checked 49 826832744087551 = true := by decide +kernel
theorem v413416372043775 : checked 48 413416372043775 = true := join 48 413416372043775 (by decide +kernel) v826832744087550 v826832744087551
theorem v206708186021887 : checked 47 206708186021887 = true := join 47 206708186021887 (by decide +kernel) v413416372043774 v413416372043775
theorem v103354093010943 : checked 46 103354093010943 = true := join 46 103354093010943 (by decide +kernel) v206708186021886 v206708186021887
theorem v51677046505471 : checked 45 51677046505471 = true := join 45 51677046505471 (by decide +kernel) v103354093010942 v103354093010943
theorem v25838523252735 : checked 44 25838523252735 = true := join 44 25838523252735 (by decide +kernel) v51677046505470 v51677046505471
theorem v12919261626367 : checked 43 12919261626367 = true := join 43 12919261626367 (by decide +kernel) v25838523252734 v25838523252735
theorem v6459630813183 : checked 42 6459630813183 = true := join 42 6459630813183 (by decide +kernel) v12919261626366 v12919261626367
theorem v3229815406591 : checked 41 3229815406591 = true := join 41 3229815406591 (by decide +kernel) v6459630813182 v6459630813183
theorem v1614907703295 : checked 40 1614907703295 = true := join 40 1614907703295 (by decide +kernel) v3229815406590 v3229815406591
theorem v807453851647 : checked 39 807453851647 = true := join 39 807453851647 (by decide +kernel) v1614907703294 v1614907703295
theorem v403726925823 : checked 38 403726925823 = true := join 38 403726925823 (by decide +kernel) v807453851646 v807453851647
theorem v201863462911 : checked 37 201863462911 = true := join 37 201863462911 (by decide +kernel) v403726925822 v403726925823
theorem v100931731455 : checked 36 100931731455 = true := join 36 100931731455 (by decide +kernel) v201863462910 v201863462911
theorem v50465865727 : checked 35 50465865727 = true := join 35 50465865727 (by decide +kernel) v100931731454 v100931731455
theorem v25232932863 : checked 34 25232932863 = true := join 34 25232932863 (by decide +kernel) v50465865726 v50465865727
theorem v12616466431 : checked 33 12616466431 = true := join 33 12616466431 (by decide +kernel) v25232932862 v25232932863
theorem v6308233215 : checked 32 6308233215 = true := join 32 6308233215 (by decide +kernel) v12616466430 v12616466431
theorem v3154116607 : checked 31 3154116607 = true := join 31 3154116607 (by decide +kernel) v6308233214 v6308233215
theorem v1577058303 : checked 30 1577058303 = true := join 30 1577058303 (by decide +kernel) v3154116606 v3154116607
theorem v788529151 : checked 29 788529151 = true := join 29 788529151 (by decide +kernel) v1577058302 v1577058303
theorem v394264575 : checked 28 394264575 = true := join 28 394264575 (by decide +kernel) v788529150 v788529151
theorem v197132287 : checked 27 197132287 = true := join 27 197132287 (by decide +kernel) v394264574 v394264575
theorem v98566143 : checked 26 98566143 = true := join 26 98566143 (by decide +kernel) v197132286 v197132287
theorem v49283071 : checked 25 49283071 = true := join 25 49283071 (by decide +kernel) v98566142 v98566143
theorem v24641535 : checked 24 24641535 = true := join 24 24641535 (by decide +kernel) v49283070 v49283071
theorem v12320767 : checked 23 12320767 = true := join 23 12320767 (by decide +kernel) v24641534 v24641535
theorem v6160383 : checked 22 6160383 = true := join 22 6160383 (by decide +kernel) v12320766 v12320767
theorem v3080191 : checked 21 3080191 = true := join 21 3080191 (by decide +kernel) v6160382 v6160383
theorem v1540095 : checked 20 1540095 = true := join 20 1540095 (by decide +kernel) v3080190 v3080191
theorem v770047 : checked 19 770047 = true := join 19 770047 (by decide +kernel) v1540094 v1540095
theorem v385023 : checked 18 385023 = true := join 18 385023 (by decide +kernel) v770046 v770047
theorem v192511 : checked 17 192511 = true := join 17 192511 (by decide +kernel) v385022 v385023
theorem v96255 : checked 16 96255 = true := join 16 96255 (by decide +kernel) v192510 v192511
theorem v376 : checked 8 376 = true := by decide +kernel
theorem v754 : checked 9 754 = true := by decide +kernel
theorem v1510 : checked 10 1510 = true := by decide +kernel
theorem v3022 : checked 11 3022 = true := by decide +kernel
theorem v6046 : checked 12 6046 = true := by decide +kernel
theorem v12094 : checked 13 12094 = true := by decide +kernel
theorem v24190 : checked 14 24190 = true := by decide +kernel
theorem v48382 : checked 15 48382 = true := by decide +kernel
theorem v96766 : checked 16 96766 = true := by decide +kernel
theorem v193534 : checked 17 193534 = true := by decide +kernel
theorem v387070 : checked 18 387070 = true := by decide +kernel
theorem v774142 : checked 19 774142 = true := by decide +kernel
theorem v1548286 : checked 20 1548286 = true := by decide +kernel
theorem v3096574 : checked 21 3096574 = true := by decide +kernel
theorem v6193150 : checked 22 6193150 = true := by decide +kernel
theorem v12386302 : checked 23 12386302 = true := by decide +kernel
theorem v24772606 : checked 24 24772606 = true := by decide +kernel
theorem v49545214 : checked 25 49545214 = true := by decide +kernel
theorem v99090430 : checked 26 99090430 = true := by decide +kernel
theorem v198180862 : checked 27 198180862 = true := by decide +kernel
theorem v396361726 : checked 28 396361726 = true := by decide +kernel
theorem v396361727 : checked 28 396361727 = true := by decide +kernel
theorem v198180863 : checked 27 198180863 = true := join 27 198180863 (by decide +kernel) v396361726 v396361727
theorem v99090431 : checked 26 99090431 = true := join 26 99090431 (by decide +kernel) v198180862 v198180863
theorem v49545215 : checked 25 49545215 = true := join 25 49545215 (by decide +kernel) v99090430 v99090431
theorem v24772607 : checked 24 24772607 = true := join 24 24772607 (by decide +kernel) v49545214 v49545215
theorem v12386303 : checked 23 12386303 = true := join 23 12386303 (by decide +kernel) v24772606 v24772607
theorem v6193151 : checked 22 6193151 = true := join 22 6193151 (by decide +kernel) v12386302 v12386303
theorem v3096575 : checked 21 3096575 = true := join 21 3096575 (by decide +kernel) v6193150 v6193151
theorem v1548287 : checked 20 1548287 = true := join 20 1548287 (by decide +kernel) v3096574 v3096575
theorem v774143 : checked 19 774143 = true := join 19 774143 (by decide +kernel) v1548286 v1548287
theorem v387071 : checked 18 387071 = true := join 18 387071 (by decide +kernel) v774142 v774143
theorem v193535 : checked 17 193535 = true := join 17 193535 (by decide +kernel) v387070 v387071
theorem v96767 : checked 16 96767 = true := join 16 96767 (by decide +kernel) v193534 v193535
theorem v48383 : checked 15 48383 = true := join 15 48383 (by decide +kernel) v96766 v96767
theorem v24191 : checked 14 24191 = true := join 14 24191 (by decide +kernel) v48382 v48383
theorem v12095 : checked 13 12095 = true := join 13 12095 (by decide +kernel) v24190 v24191
theorem v6047 : checked 12 6047 = true := join 12 6047 (by decide +kernel) v12094 v12095
theorem v3023 : checked 11 3023 = true := join 11 3023 (by decide +kernel) v6046 v6047
theorem v1511 : checked 10 1511 = true := join 10 1511 (by decide +kernel) v3022 v3023
theorem v755 : checked 9 755 = true := join 9 755 (by decide +kernel) v1510 v1511
theorem v377 : checked 8 377 = true := join 8 377 (by decide +kernel) v754 v755
theorem v188 : checked 7 188 = true := join 7 188 (by decide +kernel) v376 v377
theorem v756 : checked 9 756 = true := by decide +kernel
theorem v1514 : checked 10 1514 = true := by decide +kernel
theorem v3030 : checked 11 3030 = true := by decide +kernel
theorem v6062 : checked 12 6062 = true := by decide +kernel
theorem v12126 : checked 13 12126 = true := by decide +kernel
theorem v24254 : checked 14 24254 = true := by decide +kernel
theorem v48510 : checked 15 48510 = true := by decide +kernel
theorem v97022 : checked 16 97022 = true := by decide +kernel
theorem v194046 : checked 17 194046 = true := by decide +kernel
theorem v388094 : checked 18 388094 = true := by decide +kernel
theorem v776190 : checked 19 776190 = true := by decide +kernel
theorem v1552382 : checked 20 1552382 = true := by decide +kernel
theorem v3104766 : checked 21 3104766 = true := by decide +kernel
theorem v6209534 : checked 22 6209534 = true := by decide +kernel
theorem v12419070 : checked 23 12419070 = true := by decide +kernel
theorem v24838142 : checked 24 24838142 = true := by decide +kernel
theorem v49676286 : checked 25 49676286 = true := by decide +kernel
theorem v99352574 : checked 26 99352574 = true := by decide +kernel
theorem v99352575 : checked 26 99352575 = true := by decide +kernel
theorem v49676287 : checked 25 49676287 = true := join 25 49676287 (by decide +kernel) v99352574 v99352575
theorem v24838143 : checked 24 24838143 = true := join 24 24838143 (by decide +kernel) v49676286 v49676287
theorem v12419071 : checked 23 12419071 = true := join 23 12419071 (by decide +kernel) v24838142 v24838143
theorem v6209535 : checked 22 6209535 = true := join 22 6209535 (by decide +kernel) v12419070 v12419071
theorem v3104767 : checked 21 3104767 = true := join 21 3104767 (by decide +kernel) v6209534 v6209535
theorem v1552383 : checked 20 1552383 = true := join 20 1552383 (by decide +kernel) v3104766 v3104767
theorem v776191 : checked 19 776191 = true := join 19 776191 (by decide +kernel) v1552382 v1552383
theorem v388095 : checked 18 388095 = true := join 18 388095 (by decide +kernel) v776190 v776191
theorem v194047 : checked 17 194047 = true := join 17 194047 (by decide +kernel) v388094 v388095
theorem v97023 : checked 16 97023 = true := join 16 97023 (by decide +kernel) v194046 v194047
theorem v48511 : checked 15 48511 = true := join 15 48511 (by decide +kernel) v97022 v97023
theorem v24255 : checked 14 24255 = true := join 14 24255 (by decide +kernel) v48510 v48511
theorem v12127 : checked 13 12127 = true := join 13 12127 (by decide +kernel) v24254 v24255
theorem v6063 : checked 12 6063 = true := join 12 6063 (by decide +kernel) v12126 v12127
theorem v3031 : checked 11 3031 = true := join 11 3031 (by decide +kernel) v6062 v6063
theorem v1515 : checked 10 1515 = true := join 10 1515 (by decide +kernel) v3030 v3031
theorem v757 : checked 9 757 = true := join 9 757 (by decide +kernel) v1514 v1515
theorem v378 : checked 8 378 = true := join 8 378 (by decide +kernel) v756 v757

end Erdos789
