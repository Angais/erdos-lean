import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v504 : checked 8 504 = true := by decide +kernel
theorem v1010 : checked 9 1010 = true := by decide +kernel
theorem v2022 : checked 10 2022 = true := by decide +kernel
theorem v4046 : checked 11 4046 = true := by decide +kernel
theorem v8094 : checked 12 8094 = true := by decide +kernel
theorem v16190 : checked 13 16190 = true := by decide +kernel
theorem v32382 : checked 14 32382 = true := by decide +kernel
theorem v64766 : checked 15 64766 = true := by decide +kernel
theorem v129534 : checked 16 129534 = true := by decide +kernel
theorem v259070 : checked 17 259070 = true := by decide +kernel
theorem v518142 : checked 18 518142 = true := by decide +kernel
theorem v1036286 : checked 19 1036286 = true := by decide +kernel
theorem v2072574 : checked 20 2072574 = true := by decide +kernel
theorem v4145150 : checked 21 4145150 = true := by decide +kernel
theorem v8290302 : checked 22 8290302 = true := by decide +kernel
theorem v8290303 : checked 22 8290303 = true := by decide +kernel
theorem v4145151 : checked 21 4145151 = true := join 21 4145151 (by decide +kernel) v8290302 v8290303
theorem v2072575 : checked 20 2072575 = true := join 20 2072575 (by decide +kernel) v4145150 v4145151
theorem v1036287 : checked 19 1036287 = true := join 19 1036287 (by decide +kernel) v2072574 v2072575
theorem v518143 : checked 18 518143 = true := join 18 518143 (by decide +kernel) v1036286 v1036287
theorem v259071 : checked 17 259071 = true := join 17 259071 (by decide +kernel) v518142 v518143
theorem v129535 : checked 16 129535 = true := join 16 129535 (by decide +kernel) v259070 v259071
theorem v64767 : checked 15 64767 = true := join 15 64767 (by decide +kernel) v129534 v129535
theorem v32383 : checked 14 32383 = true := join 14 32383 (by decide +kernel) v64766 v64767
theorem v16191 : checked 13 16191 = true := join 13 16191 (by decide +kernel) v32382 v32383
theorem v8095 : checked 12 8095 = true := join 12 8095 (by decide +kernel) v16190 v16191
theorem v4047 : checked 11 4047 = true := join 11 4047 (by decide +kernel) v8094 v8095
theorem v2023 : checked 10 2023 = true := join 10 2023 (by decide +kernel) v4046 v4047
theorem v1011 : checked 9 1011 = true := join 9 1011 (by decide +kernel) v2022 v2023
theorem v505 : checked 8 505 = true := join 8 505 (by decide +kernel) v1010 v1011
theorem v252 : checked 7 252 = true := join 7 252 (by decide +kernel) v504 v505
theorem v1012 : checked 9 1012 = true := by decide +kernel
theorem v2026 : checked 10 2026 = true := by decide +kernel
theorem v4054 : checked 11 4054 = true := by decide +kernel
theorem v8110 : checked 12 8110 = true := by decide +kernel
theorem v16222 : checked 13 16222 = true := by decide +kernel
theorem v32446 : checked 14 32446 = true := by decide +kernel
theorem v64894 : checked 15 64894 = true := by decide +kernel
theorem v129790 : checked 16 129790 = true := by decide +kernel
theorem v259582 : checked 17 259582 = true := by decide +kernel
theorem v519166 : checked 18 519166 = true := by decide +kernel
theorem v1038334 : checked 19 1038334 = true := by decide +kernel
theorem v2076670 : checked 20 2076670 = true := by decide +kernel
theorem v4153342 : checked 21 4153342 = true := by decide +kernel
theorem v4153343 : checked 21 4153343 = true := by decide +kernel
theorem v2076671 : checked 20 2076671 = true := join 20 2076671 (by decide +kernel) v4153342 v4153343
theorem v1038335 : checked 19 1038335 = true := join 19 1038335 (by decide +kernel) v2076670 v2076671
theorem v519167 : checked 18 519167 = true := join 18 519167 (by decide +kernel) v1038334 v1038335
theorem v259583 : checked 17 259583 = true := join 17 259583 (by decide +kernel) v519166 v519167
theorem v129791 : checked 16 129791 = true := join 16 129791 (by decide +kernel) v259582 v259583
theorem v64895 : checked 15 64895 = true := join 15 64895 (by decide +kernel) v129790 v129791
theorem v32447 : checked 14 32447 = true := join 14 32447 (by decide +kernel) v64894 v64895
theorem v16223 : checked 13 16223 = true := join 13 16223 (by decide +kernel) v32446 v32447
theorem v8111 : checked 12 8111 = true := join 12 8111 (by decide +kernel) v16222 v16223
theorem v4055 : checked 11 4055 = true := join 11 4055 (by decide +kernel) v8110 v8111
theorem v2027 : checked 10 2027 = true := join 10 2027 (by decide +kernel) v4054 v4055
theorem v1013 : checked 9 1013 = true := join 9 1013 (by decide +kernel) v2026 v2027
theorem v506 : checked 8 506 = true := join 8 506 (by decide +kernel) v1012 v1013
theorem v2028 : checked 10 2028 = true := by decide +kernel
theorem v4058 : checked 11 4058 = true := by decide +kernel
theorem v8118 : checked 12 8118 = true := by decide +kernel
theorem v16238 : checked 13 16238 = true := by decide +kernel
theorem v32478 : checked 14 32478 = true := by decide +kernel
theorem v64958 : checked 15 64958 = true := by decide +kernel
theorem v129918 : checked 16 129918 = true := by decide +kernel
theorem v259838 : checked 17 259838 = true := by decide +kernel
theorem v519678 : checked 18 519678 = true := by decide +kernel
theorem v1039358 : checked 19 1039358 = true := by decide +kernel
theorem v2078718 : checked 20 2078718 = true := by decide +kernel
theorem v4157438 : checked 21 4157438 = true := by decide +kernel
theorem v4157439 : checked 21 4157439 = true := by decide +kernel
theorem v2078719 : checked 20 2078719 = true := join 20 2078719 (by decide +kernel) v4157438 v4157439
theorem v1039359 : checked 19 1039359 = true := join 19 1039359 (by decide +kernel) v2078718 v2078719
theorem v519679 : checked 18 519679 = true := join 18 519679 (by decide +kernel) v1039358 v1039359
theorem v259839 : checked 17 259839 = true := join 17 259839 (by decide +kernel) v519678 v519679
theorem v129919 : checked 16 129919 = true := join 16 129919 (by decide +kernel) v259838 v259839
theorem v64959 : checked 15 64959 = true := join 15 64959 (by decide +kernel) v129918 v129919
theorem v32479 : checked 14 32479 = true := join 14 32479 (by decide +kernel) v64958 v64959
theorem v16239 : checked 13 16239 = true := join 13 16239 (by decide +kernel) v32478 v32479
theorem v8119 : checked 12 8119 = true := join 12 8119 (by decide +kernel) v16238 v16239
theorem v4059 : checked 11 4059 = true := join 11 4059 (by decide +kernel) v8118 v8119
theorem v2029 : checked 10 2029 = true := join 10 2029 (by decide +kernel) v4058 v4059
theorem v1014 : checked 9 1014 = true := join 9 1014 (by decide +kernel) v2028 v2029
theorem v4060 : checked 11 4060 = true := by decide +kernel
theorem v8122 : checked 12 8122 = true := by decide +kernel
theorem v16246 : checked 13 16246 = true := by decide +kernel
theorem v32494 : checked 14 32494 = true := by decide +kernel
theorem v64990 : checked 15 64990 = true := by decide +kernel
theorem v129982 : checked 16 129982 = true := by decide +kernel
theorem v259966 : checked 17 259966 = true := by decide +kernel
theorem v519934 : checked 18 519934 = true := by decide +kernel
theorem v1039870 : checked 19 1039870 = true := by decide +kernel
theorem v2079742 : checked 20 2079742 = true := by decide +kernel
theorem v4159486 : checked 21 4159486 = true := by decide +kernel
theorem v4159487 : checked 21 4159487 = true := by decide +kernel
theorem v2079743 : checked 20 2079743 = true := join 20 2079743 (by decide +kernel) v4159486 v4159487
theorem v1039871 : checked 19 1039871 = true := join 19 1039871 (by decide +kernel) v2079742 v2079743
theorem v519935 : checked 18 519935 = true := join 18 519935 (by decide +kernel) v1039870 v1039871
theorem v259967 : checked 17 259967 = true := join 17 259967 (by decide +kernel) v519934 v519935
theorem v129983 : checked 16 129983 = true := join 16 129983 (by decide +kernel) v259966 v259967
theorem v64991 : checked 15 64991 = true := join 15 64991 (by decide +kernel) v129982 v129983
theorem v32495 : checked 14 32495 = true := join 14 32495 (by decide +kernel) v64990 v64991
theorem v16247 : checked 13 16247 = true := join 13 16247 (by decide +kernel) v32494 v32495
theorem v8123 : checked 12 8123 = true := join 12 8123 (by decide +kernel) v16246 v16247
theorem v4061 : checked 11 4061 = true := join 11 4061 (by decide +kernel) v8122 v8123
theorem v2030 : checked 10 2030 = true := join 10 2030 (by decide +kernel) v4060 v4061
theorem v8124 : checked 12 8124 = true := by decide +kernel
theorem v16250 : checked 13 16250 = true := by decide +kernel
theorem v32502 : checked 14 32502 = true := by decide +kernel
theorem v65006 : checked 15 65006 = true := by decide +kernel
theorem v130014 : checked 16 130014 = true := by decide +kernel
theorem v260030 : checked 17 260030 = true := by decide +kernel
theorem v520062 : checked 18 520062 = true := by decide +kernel
theorem v520063 : checked 18 520063 = true := by decide +kernel
theorem v260031 : checked 17 260031 = true := join 17 260031 (by decide +kernel) v520062 v520063
theorem v130015 : checked 16 130015 = true := join 16 130015 (by decide +kernel) v260030 v260031
theorem v65007 : checked 15 65007 = true := join 15 65007 (by decide +kernel) v130014 v130015
theorem v32503 : checked 14 32503 = true := join 14 32503 (by decide +kernel) v65006 v65007
theorem v16251 : checked 13 16251 = true := join 13 16251 (by decide +kernel) v32502 v32503
theorem v8125 : checked 12 8125 = true := join 12 8125 (by decide +kernel) v16250 v16251
theorem v4062 : checked 11 4062 = true := join 11 4062 (by decide +kernel) v8124 v8125
theorem v16252 : checked 13 16252 = true := by decide +kernel
theorem v32506 : checked 14 32506 = true := by decide +kernel
theorem v65014 : checked 15 65014 = true := by decide +kernel
theorem v130030 : checked 16 130030 = true := by decide +kernel
theorem v260062 : checked 17 260062 = true := by decide +kernel
theorem v520126 : checked 18 520126 = true := by decide +kernel
theorem v1040254 : checked 19 1040254 = true := by decide +kernel
theorem v2080510 : checked 20 2080510 = true := by decide +kernel
theorem v2080511 : checked 20 2080511 = true := by decide +kernel
theorem v1040255 : checked 19 1040255 = true := join 19 1040255 (by decide +kernel) v2080510 v2080511
theorem v520127 : checked 18 520127 = true := join 18 520127 (by decide +kernel) v1040254 v1040255
theorem v260063 : checked 17 260063 = true := join 17 260063 (by decide +kernel) v520126 v520127
theorem v130031 : checked 16 130031 = true := join 16 130031 (by decide +kernel) v260062 v260063
theorem v65015 : checked 15 65015 = true := join 15 65015 (by decide +kernel) v130030 v130031
theorem v32507 : checked 14 32507 = true := join 14 32507 (by decide +kernel) v65014 v65015
theorem v16253 : checked 13 16253 = true := join 13 16253 (by decide +kernel) v32506 v32507
theorem v8126 : checked 12 8126 = true := join 12 8126 (by decide +kernel) v16252 v16253
theorem v32508 : checked 14 32508 = true := by decide +kernel
theorem v65018 : checked 15 65018 = true := by decide +kernel
theorem v130038 : checked 16 130038 = true := by decide +kernel
theorem v260078 : checked 17 260078 = true := by decide +kernel
theorem v520158 : checked 18 520158 = true := by decide +kernel
theorem v1040318 : checked 19 1040318 = true := by decide +kernel
theorem v2080638 : checked 20 2080638 = true := by decide +kernel
theorem v2080639 : checked 20 2080639 = true := by decide +kernel
theorem v1040319 : checked 19 1040319 = true := join 19 1040319 (by decide +kernel) v2080638 v2080639
theorem v520159 : checked 18 520159 = true := join 18 520159 (by decide +kernel) v1040318 v1040319
theorem v260079 : checked 17 260079 = true := join 17 260079 (by decide +kernel) v520158 v520159
theorem v130039 : checked 16 130039 = true := join 16 130039 (by decide +kernel) v260078 v260079
theorem v65019 : checked 15 65019 = true := join 15 65019 (by decide +kernel) v130038 v130039
theorem v32509 : checked 14 32509 = true := join 14 32509 (by decide +kernel) v65018 v65019
theorem v16254 : checked 13 16254 = true := join 13 16254 (by decide +kernel) v32508 v32509
theorem v65020 : checked 15 65020 = true := by decide +kernel
theorem v130042 : checked 16 130042 = true := by decide +kernel
theorem v260086 : checked 17 260086 = true := by decide +kernel
theorem v520174 : checked 18 520174 = true := by decide +kernel
theorem v1040350 : checked 19 1040350 = true := by decide +kernel
theorem v1040351 : checked 19 1040351 = true := by decide +kernel
theorem v520175 : checked 18 520175 = true := join 18 520175 (by decide +kernel) v1040350 v1040351
theorem v260087 : checked 17 260087 = true := join 17 260087 (by decide +kernel) v520174 v520175
theorem v130043 : checked 16 130043 = true := join 16 130043 (by decide +kernel) v260086 v260087
theorem v65021 : checked 15 65021 = true := join 15 65021 (by decide +kernel) v130042 v130043
theorem v32510 : checked 14 32510 = true := join 14 32510 (by decide +kernel) v65020 v65021
theorem v130044 : checked 16 130044 = true := by decide +kernel
theorem v260090 : checked 17 260090 = true := by decide +kernel
theorem v520182 : checked 18 520182 = true := by decide +kernel
theorem v1040366 : checked 19 1040366 = true := by decide +kernel
theorem v2080734 : checked 20 2080734 = true := by decide +kernel
theorem v2080735 : checked 20 2080735 = true := by decide +kernel
theorem v1040367 : checked 19 1040367 = true := join 19 1040367 (by decide +kernel) v2080734 v2080735
theorem v520183 : checked 18 520183 = true := join 18 520183 (by decide +kernel) v1040366 v1040367
theorem v260091 : checked 17 260091 = true := join 17 260091 (by decide +kernel) v520182 v520183
theorem v130045 : checked 16 130045 = true := join 16 130045 (by decide +kernel) v260090 v260091
theorem v65022 : checked 15 65022 = true := join 15 65022 (by decide +kernel) v130044 v130045
theorem v260092 : checked 17 260092 = true := by decide +kernel
theorem v520186 : checked 18 520186 = true := by decide +kernel
theorem v1040374 : checked 19 1040374 = true := by decide +kernel
theorem v2080750 : checked 20 2080750 = true := by decide +kernel
theorem v2080751 : checked 20 2080751 = true := by decide +kernel
theorem v1040375 : checked 19 1040375 = true := join 19 1040375 (by decide +kernel) v2080750 v2080751
theorem v520187 : checked 18 520187 = true := join 18 520187 (by decide +kernel) v1040374 v1040375
theorem v260093 : checked 17 260093 = true := join 17 260093 (by decide +kernel) v520186 v520187
theorem v130046 : checked 16 130046 = true := join 16 130046 (by decide +kernel) v260092 v260093
theorem v260094 : checked 17 260094 = true := by decide +kernel
theorem v520190 : checked 18 520190 = true := by decide +kernel
theorem v1040382 : checked 19 1040382 = true := by decide +kernel
theorem v2080766 : checked 20 2080766 = true := by decide +kernel
theorem v4161534 : checked 21 4161534 = true := by decide +kernel
theorem v8323070 : checked 22 8323070 = true := by decide +kernel
theorem v16646142 : checked 23 16646142 = true := by decide +kernel
theorem v33292286 : checked 24 33292286 = true := by decide +kernel
theorem v66584574 : checked 25 66584574 = true := by decide +kernel
theorem v133169150 : checked 26 133169150 = true := by decide +kernel
theorem v266338302 : checked 27 266338302 = true := by decide +kernel
theorem v532676606 : checked 28 532676606 = true := by decide +kernel
theorem v1065353214 : checked 29 1065353214 = true := by decide +kernel
theorem v2130706430 : checked 30 2130706430 = true := by decide +kernel
theorem v4261412862 : checked 31 4261412862 = true := by decide +kernel
theorem v8522825726 : checked 32 8522825726 = true := by decide +kernel
theorem v17045651454 : checked 33 17045651454 = true := by decide +kernel
theorem v34091302910 : checked 34 34091302910 = true := by decide +kernel
theorem v34091302911 : checked 34 34091302911 = true := by decide +kernel
theorem v17045651455 : checked 33 17045651455 = true := join 33 17045651455 (by decide +kernel) v34091302910 v34091302911
theorem v8522825727 : checked 32 8522825727 = true := join 32 8522825727 (by decide +kernel) v17045651454 v17045651455
theorem v4261412863 : checked 31 4261412863 = true := join 31 4261412863 (by decide +kernel) v8522825726 v8522825727
theorem v2130706431 : checked 30 2130706431 = true := join 30 2130706431 (by decide +kernel) v4261412862 v4261412863
theorem v1065353215 : checked 29 1065353215 = true := join 29 1065353215 (by decide +kernel) v2130706430 v2130706431
theorem v532676607 : checked 28 532676607 = true := join 28 532676607 (by decide +kernel) v1065353214 v1065353215
theorem v266338303 : checked 27 266338303 = true := join 27 266338303 (by decide +kernel) v532676606 v532676607
theorem v133169151 : checked 26 133169151 = true := join 26 133169151 (by decide +kernel) v266338302 v266338303
theorem v66584575 : checked 25 66584575 = true := join 25 66584575 (by decide +kernel) v133169150 v133169151
theorem v33292287 : checked 24 33292287 = true := join 24 33292287 (by decide +kernel) v66584574 v66584575
theorem v16646143 : checked 23 16646143 = true := join 23 16646143 (by decide +kernel) v33292286 v33292287
theorem v8323071 : checked 22 8323071 = true := join 22 8323071 (by decide +kernel) v16646142 v16646143
theorem v4161535 : checked 21 4161535 = true := join 21 4161535 (by decide +kernel) v8323070 v8323071
theorem v2080767 : checked 20 2080767 = true := join 20 2080767 (by decide +kernel) v4161534 v4161535
theorem v1040383 : checked 19 1040383 = true := join 19 1040383 (by decide +kernel) v2080766 v2080767
theorem v520191 : checked 18 520191 = true := join 18 520191 (by decide +kernel) v1040382 v1040383
theorem v260095 : checked 17 260095 = true := join 17 260095 (by decide +kernel) v520190 v520191
theorem v130047 : checked 16 130047 = true := join 16 130047 (by decide +kernel) v260094 v260095
theorem v65023 : checked 15 65023 = true := join 15 65023 (by decide +kernel) v130046 v130047
theorem v32511 : checked 14 32511 = true := join 14 32511 (by decide +kernel) v65022 v65023
theorem v16255 : checked 13 16255 = true := join 13 16255 (by decide +kernel) v32510 v32511
theorem v8127 : checked 12 8127 = true := join 12 8127 (by decide +kernel) v16254 v16255
theorem v4063 : checked 11 4063 = true := join 11 4063 (by decide +kernel) v8126 v8127
theorem v2031 : checked 10 2031 = true := join 10 2031 (by decide +kernel) v4062 v4063
theorem v1015 : checked 9 1015 = true := join 9 1015 (by decide +kernel) v2030 v2031
theorem v507 : checked 8 507 = true := join 8 507 (by decide +kernel) v1014 v1015
theorem v253 : checked 7 253 = true := join 7 253 (by decide +kernel) v506 v507
theorem v126 : checked 6 126 = true := join 6 126 (by decide +kernel) v252 v253

end Erdos789.Middle
