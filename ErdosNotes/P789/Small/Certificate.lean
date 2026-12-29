import ErdosNotes.P789.Small.Core

/-! The kernel checks each subtree and both children of every split. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Erdos789.Small

private theorem v8 : checked 3 8 = true := by decide +kernel
private theorem v18 : checked 4 18 = true := by decide +kernel
private theorem v19 : checked 4 19 = true := by decide +kernel
private theorem v9 : checked 3 9 = true := join 3 9 (by decide +kernel) v18 v19
private theorem v4 : checked 2 4 = true := join 2 4 (by decide +kernel) v8 v9
private theorem v10 : checked 3 10 = true := by decide +kernel
private theorem v22 : checked 4 22 = true := by decide +kernel
private theorem v46 : checked 5 46 = true := by decide +kernel
private theorem v94 : checked 6 94 = true := by decide +kernel
private theorem v190 : checked 7 190 = true := by decide +kernel
private theorem v382 : checked 8 382 = true := by decide +kernel
private theorem v766 : checked 9 766 = true := by decide +kernel
private theorem v1534 : checked 10 1534 = true := by decide +kernel
private theorem v3070 : checked 11 3070 = true := by decide +kernel
private theorem v6142 : checked 12 6142 = true := by decide +kernel
private theorem v12286 : checked 13 12286 = true := by decide +kernel
private theorem v24574 : checked 14 24574 = true := by decide +kernel
private theorem v49150 : checked 15 49150 = true := by decide +kernel
private theorem v98302 : checked 16 98302 = true := by decide +kernel
private theorem v196606 : checked 17 196606 = true := by decide +kernel
private theorem v196607 : checked 17 196607 = true := by decide +kernel
private theorem v98303 : checked 16 98303 = true := join 16 98303 (by decide +kernel) v196606 v196607
private theorem v49151 : checked 15 49151 = true := join 15 49151 (by decide +kernel) v98302 v98303
private theorem v24575 : checked 14 24575 = true := join 14 24575 (by decide +kernel) v49150 v49151
private theorem v12287 : checked 13 12287 = true := join 13 12287 (by decide +kernel) v24574 v24575
private theorem v6143 : checked 12 6143 = true := join 12 6143 (by decide +kernel) v12286 v12287
private theorem v3071 : checked 11 3071 = true := join 11 3071 (by decide +kernel) v6142 v6143
private theorem v1535 : checked 10 1535 = true := join 10 1535 (by decide +kernel) v3070 v3071
private theorem v767 : checked 9 767 = true := join 9 767 (by decide +kernel) v1534 v1535
private theorem v383 : checked 8 383 = true := join 8 383 (by decide +kernel) v766 v767
private theorem v191 : checked 7 191 = true := join 7 191 (by decide +kernel) v382 v383
private theorem v95 : checked 6 95 = true := join 6 95 (by decide +kernel) v190 v191
private theorem v47 : checked 5 47 = true := join 5 47 (by decide +kernel) v94 v95
private theorem v23 : checked 4 23 = true := join 4 23 (by decide +kernel) v46 v47
private theorem v11 : checked 3 11 = true := join 3 11 (by decide +kernel) v22 v23
private theorem v5 : checked 2 5 = true := join 2 5 (by decide +kernel) v10 v11
private theorem v2 : checked 1 2 = true := join 1 2 (by decide +kernel) v4 v5
private theorem v12 : checked 3 12 = true := by decide +kernel
private theorem v26 : checked 4 26 = true := by decide +kernel
private theorem v54 : checked 5 54 = true := by decide +kernel
private theorem v110 : checked 6 110 = true := by decide +kernel
private theorem v222 : checked 7 222 = true := by decide +kernel
private theorem v446 : checked 8 446 = true := by decide +kernel
private theorem v894 : checked 9 894 = true := by decide +kernel
private theorem v1790 : checked 10 1790 = true := by decide +kernel
private theorem v3582 : checked 11 3582 = true := by decide +kernel
private theorem v7166 : checked 12 7166 = true := by decide +kernel
private theorem v14334 : checked 13 14334 = true := by decide +kernel
private theorem v28670 : checked 14 28670 = true := by decide +kernel
private theorem v57342 : checked 15 57342 = true := by decide +kernel
private theorem v114686 : checked 16 114686 = true := by decide +kernel
private theorem v114687 : checked 16 114687 = true := by decide +kernel
private theorem v57343 : checked 15 57343 = true := join 15 57343 (by decide +kernel) v114686 v114687
private theorem v28671 : checked 14 28671 = true := join 14 28671 (by decide +kernel) v57342 v57343
private theorem v14335 : checked 13 14335 = true := join 13 14335 (by decide +kernel) v28670 v28671
private theorem v7167 : checked 12 7167 = true := join 12 7167 (by decide +kernel) v14334 v14335
private theorem v3583 : checked 11 3583 = true := join 11 3583 (by decide +kernel) v7166 v7167
private theorem v1791 : checked 10 1791 = true := join 10 1791 (by decide +kernel) v3582 v3583
private theorem v895 : checked 9 895 = true := join 9 895 (by decide +kernel) v1790 v1791
private theorem v447 : checked 8 447 = true := join 8 447 (by decide +kernel) v894 v895
private theorem v223 : checked 7 223 = true := join 7 223 (by decide +kernel) v446 v447
private theorem v111 : checked 6 111 = true := join 6 111 (by decide +kernel) v222 v223
private theorem v55 : checked 5 55 = true := join 5 55 (by decide +kernel) v110 v111
private theorem v27 : checked 4 27 = true := join 4 27 (by decide +kernel) v54 v55
private theorem v13 : checked 3 13 = true := join 3 13 (by decide +kernel) v26 v27
private theorem v6 : checked 2 6 = true := join 2 6 (by decide +kernel) v12 v13
private theorem v28 : checked 4 28 = true := by decide +kernel
private theorem v58 : checked 5 58 = true := by decide +kernel
private theorem v118 : checked 6 118 = true := by decide +kernel
private theorem v238 : checked 7 238 = true := by decide +kernel
private theorem v478 : checked 8 478 = true := by decide +kernel
private theorem v958 : checked 9 958 = true := by decide +kernel
private theorem v1918 : checked 10 1918 = true := by decide +kernel
private theorem v3838 : checked 11 3838 = true := by decide +kernel
private theorem v7678 : checked 12 7678 = true := by decide +kernel
private theorem v15358 : checked 13 15358 = true := by decide +kernel
private theorem v30718 : checked 14 30718 = true := by decide +kernel
private theorem v61438 : checked 15 61438 = true := by decide +kernel
private theorem v61439 : checked 15 61439 = true := by decide +kernel
private theorem v30719 : checked 14 30719 = true := join 14 30719 (by decide +kernel) v61438 v61439
private theorem v15359 : checked 13 15359 = true := join 13 15359 (by decide +kernel) v30718 v30719
private theorem v7679 : checked 12 7679 = true := join 12 7679 (by decide +kernel) v15358 v15359
private theorem v3839 : checked 11 3839 = true := join 11 3839 (by decide +kernel) v7678 v7679
private theorem v1919 : checked 10 1919 = true := join 10 1919 (by decide +kernel) v3838 v3839
private theorem v959 : checked 9 959 = true := join 9 959 (by decide +kernel) v1918 v1919
private theorem v479 : checked 8 479 = true := join 8 479 (by decide +kernel) v958 v959
private theorem v239 : checked 7 239 = true := join 7 239 (by decide +kernel) v478 v479
private theorem v119 : checked 6 119 = true := join 6 119 (by decide +kernel) v238 v239
private theorem v59 : checked 5 59 = true := join 5 59 (by decide +kernel) v118 v119
private theorem v29 : checked 4 29 = true := join 4 29 (by decide +kernel) v58 v59
private theorem v14 : checked 3 14 = true := join 3 14 (by decide +kernel) v28 v29
private theorem v60 : checked 5 60 = true := by decide +kernel
private theorem v122 : checked 6 122 = true := by decide +kernel
private theorem v246 : checked 7 246 = true := by decide +kernel
private theorem v494 : checked 8 494 = true := by decide +kernel
private theorem v990 : checked 9 990 = true := by decide +kernel
private theorem v1982 : checked 10 1982 = true := by decide +kernel
private theorem v3966 : checked 11 3966 = true := by decide +kernel
private theorem v7934 : checked 12 7934 = true := by decide +kernel
private theorem v15870 : checked 13 15870 = true := by decide +kernel
private theorem v15871 : checked 13 15871 = true := by decide +kernel
private theorem v7935 : checked 12 7935 = true := join 12 7935 (by decide +kernel) v15870 v15871
private theorem v3967 : checked 11 3967 = true := join 11 3967 (by decide +kernel) v7934 v7935
private theorem v1983 : checked 10 1983 = true := join 10 1983 (by decide +kernel) v3966 v3967
private theorem v991 : checked 9 991 = true := join 9 991 (by decide +kernel) v1982 v1983
private theorem v495 : checked 8 495 = true := join 8 495 (by decide +kernel) v990 v991
private theorem v247 : checked 7 247 = true := join 7 247 (by decide +kernel) v494 v495
private theorem v123 : checked 6 123 = true := join 6 123 (by decide +kernel) v246 v247
private theorem v61 : checked 5 61 = true := join 5 61 (by decide +kernel) v122 v123
private theorem v30 : checked 4 30 = true := join 4 30 (by decide +kernel) v60 v61
private theorem v124 : checked 6 124 = true := by decide +kernel
private theorem v250 : checked 7 250 = true := by decide +kernel
private theorem v502 : checked 8 502 = true := by decide +kernel
private theorem v1006 : checked 9 1006 = true := by decide +kernel
private theorem v2014 : checked 10 2014 = true := by decide +kernel
private theorem v4030 : checked 11 4030 = true := by decide +kernel
private theorem v8062 : checked 12 8062 = true := by decide +kernel
private theorem v16126 : checked 13 16126 = true := by decide +kernel
private theorem v32254 : checked 14 32254 = true := by decide +kernel
private theorem v32255 : checked 14 32255 = true := by decide +kernel
private theorem v16127 : checked 13 16127 = true := join 13 16127 (by decide +kernel) v32254 v32255
private theorem v8063 : checked 12 8063 = true := join 12 8063 (by decide +kernel) v16126 v16127
private theorem v4031 : checked 11 4031 = true := join 11 4031 (by decide +kernel) v8062 v8063
private theorem v2015 : checked 10 2015 = true := join 10 2015 (by decide +kernel) v4030 v4031
private theorem v1007 : checked 9 1007 = true := join 9 1007 (by decide +kernel) v2014 v2015
private theorem v503 : checked 8 503 = true := join 8 503 (by decide +kernel) v1006 v1007
private theorem v251 : checked 7 251 = true := join 7 251 (by decide +kernel) v502 v503
private theorem v125 : checked 6 125 = true := join 6 125 (by decide +kernel) v250 v251
private theorem v62 : checked 5 62 = true := join 5 62 (by decide +kernel) v124 v125
private theorem v252 : checked 7 252 = true := by decide +kernel
private theorem v506 : checked 8 506 = true := by decide +kernel
private theorem v1014 : checked 9 1014 = true := by decide +kernel
private theorem v2030 : checked 10 2030 = true := by decide +kernel
private theorem v4062 : checked 11 4062 = true := by decide +kernel
private theorem v8126 : checked 12 8126 = true := by decide +kernel
private theorem v16254 : checked 13 16254 = true := by decide +kernel
private theorem v32510 : checked 14 32510 = true := by decide +kernel
private theorem v32511 : checked 14 32511 = true := by decide +kernel
private theorem v16255 : checked 13 16255 = true := join 13 16255 (by decide +kernel) v32510 v32511
private theorem v8127 : checked 12 8127 = true := join 12 8127 (by decide +kernel) v16254 v16255
private theorem v4063 : checked 11 4063 = true := join 11 4063 (by decide +kernel) v8126 v8127
private theorem v2031 : checked 10 2031 = true := join 10 2031 (by decide +kernel) v4062 v4063
private theorem v1015 : checked 9 1015 = true := join 9 1015 (by decide +kernel) v2030 v2031
private theorem v507 : checked 8 507 = true := join 8 507 (by decide +kernel) v1014 v1015
private theorem v253 : checked 7 253 = true := join 7 253 (by decide +kernel) v506 v507
private theorem v126 : checked 6 126 = true := join 6 126 (by decide +kernel) v252 v253
private theorem v508 : checked 8 508 = true := by decide +kernel
private theorem v1018 : checked 9 1018 = true := by decide +kernel
private theorem v2038 : checked 10 2038 = true := by decide +kernel
private theorem v4078 : checked 11 4078 = true := by decide +kernel
private theorem v8158 : checked 12 8158 = true := by decide +kernel
private theorem v16318 : checked 13 16318 = true := by decide +kernel
private theorem v32638 : checked 14 32638 = true := by decide +kernel
private theorem v32639 : checked 14 32639 = true := by decide +kernel
private theorem v16319 : checked 13 16319 = true := join 13 16319 (by decide +kernel) v32638 v32639
private theorem v8159 : checked 12 8159 = true := join 12 8159 (by decide +kernel) v16318 v16319
private theorem v4079 : checked 11 4079 = true := join 11 4079 (by decide +kernel) v8158 v8159
private theorem v2039 : checked 10 2039 = true := join 10 2039 (by decide +kernel) v4078 v4079
private theorem v1019 : checked 9 1019 = true := join 9 1019 (by decide +kernel) v2038 v2039
private theorem v509 : checked 8 509 = true := join 8 509 (by decide +kernel) v1018 v1019
private theorem v254 : checked 7 254 = true := join 7 254 (by decide +kernel) v508 v509
private theorem v1020 : checked 9 1020 = true := by decide +kernel
private theorem v2042 : checked 10 2042 = true := by decide +kernel
private theorem v4086 : checked 11 4086 = true := by decide +kernel
private theorem v8174 : checked 12 8174 = true := by decide +kernel
private theorem v16350 : checked 13 16350 = true := by decide +kernel
private theorem v16351 : checked 13 16351 = true := by decide +kernel
private theorem v8175 : checked 12 8175 = true := join 12 8175 (by decide +kernel) v16350 v16351
private theorem v4087 : checked 11 4087 = true := join 11 4087 (by decide +kernel) v8174 v8175
private theorem v2043 : checked 10 2043 = true := join 10 2043 (by decide +kernel) v4086 v4087
private theorem v1021 : checked 9 1021 = true := join 9 1021 (by decide +kernel) v2042 v2043
private theorem v510 : checked 8 510 = true := join 8 510 (by decide +kernel) v1020 v1021
private theorem v2044 : checked 10 2044 = true := by decide +kernel
private theorem v4090 : checked 11 4090 = true := by decide +kernel
private theorem v8182 : checked 12 8182 = true := by decide +kernel
private theorem v16366 : checked 13 16366 = true := by decide +kernel
private theorem v32734 : checked 14 32734 = true := by decide +kernel
private theorem v32735 : checked 14 32735 = true := by decide +kernel
private theorem v16367 : checked 13 16367 = true := join 13 16367 (by decide +kernel) v32734 v32735
private theorem v8183 : checked 12 8183 = true := join 12 8183 (by decide +kernel) v16366 v16367
private theorem v4091 : checked 11 4091 = true := join 11 4091 (by decide +kernel) v8182 v8183
private theorem v2045 : checked 10 2045 = true := join 10 2045 (by decide +kernel) v4090 v4091
private theorem v1022 : checked 9 1022 = true := join 9 1022 (by decide +kernel) v2044 v2045
private theorem v4092 : checked 11 4092 = true := by decide +kernel
private theorem v8186 : checked 12 8186 = true := by decide +kernel
private theorem v16374 : checked 13 16374 = true := by decide +kernel
private theorem v16375 : checked 13 16375 = true := by decide +kernel
private theorem v8187 : checked 12 8187 = true := join 12 8187 (by decide +kernel) v16374 v16375
private theorem v4093 : checked 11 4093 = true := join 11 4093 (by decide +kernel) v8186 v8187
private theorem v2046 : checked 10 2046 = true := join 10 2046 (by decide +kernel) v4092 v4093
private theorem v8188 : checked 12 8188 = true := by decide +kernel
private theorem v16378 : checked 13 16378 = true := by decide +kernel
private theorem v16379 : checked 13 16379 = true := by decide +kernel
private theorem v8189 : checked 12 8189 = true := join 12 8189 (by decide +kernel) v16378 v16379
private theorem v4094 : checked 11 4094 = true := join 11 4094 (by decide +kernel) v8188 v8189
private theorem v16380 : checked 13 16380 = true := by decide +kernel
private theorem v32762 : checked 14 32762 = true := by decide +kernel
private theorem v65526 : checked 15 65526 = true := by decide +kernel
private theorem v65527 : checked 15 65527 = true := by decide +kernel
private theorem v32763 : checked 14 32763 = true := join 14 32763 (by decide +kernel) v65526 v65527
private theorem v16381 : checked 13 16381 = true := join 13 16381 (by decide +kernel) v32762 v32763
private theorem v8190 : checked 12 8190 = true := join 12 8190 (by decide +kernel) v16380 v16381
private theorem v16382 : checked 13 16382 = true := by decide +kernel
private theorem v65532 : checked 15 65532 = true := by decide +kernel
private theorem v65533 : checked 15 65533 = true := by decide +kernel
private theorem v32766 : checked 14 32766 = true := join 14 32766 (by decide +kernel) v65532 v65533
private theorem v65534 : checked 15 65534 = true := by decide +kernel
private theorem v131070 : checked 16 131070 = true := by decide +kernel
private theorem v262142 : checked 17 262142 = true := by decide +kernel
private theorem v524286 : checked 18 524286 = true := by decide +kernel
private theorem v1048574 : checked 19 1048574 = true := by decide +kernel
private theorem v2097150 : checked 20 2097150 = true := by decide +kernel
private theorem v4194302 : checked 21 4194302 = true := by decide +kernel
private theorem v8388606 : checked 22 8388606 = true := by decide +kernel
private theorem v16777214 : checked 23 16777214 = true := by decide +kernel
private theorem v33554430 : checked 24 33554430 = true := by decide +kernel
private theorem v33554431 : checked 24 33554431 = true := by decide +kernel
private theorem v16777215 : checked 23 16777215 = true := join 23 16777215 (by decide +kernel) v33554430 v33554431
private theorem v8388607 : checked 22 8388607 = true := join 22 8388607 (by decide +kernel) v16777214 v16777215
private theorem v4194303 : checked 21 4194303 = true := join 21 4194303 (by decide +kernel) v8388606 v8388607
private theorem v2097151 : checked 20 2097151 = true := join 20 2097151 (by decide +kernel) v4194302 v4194303
private theorem v1048575 : checked 19 1048575 = true := join 19 1048575 (by decide +kernel) v2097150 v2097151
private theorem v524287 : checked 18 524287 = true := join 18 524287 (by decide +kernel) v1048574 v1048575
private theorem v262143 : checked 17 262143 = true := join 17 262143 (by decide +kernel) v524286 v524287
private theorem v131071 : checked 16 131071 = true := join 16 131071 (by decide +kernel) v262142 v262143
private theorem v65535 : checked 15 65535 = true := join 15 65535 (by decide +kernel) v131070 v131071
private theorem v32767 : checked 14 32767 = true := join 14 32767 (by decide +kernel) v65534 v65535
private theorem v16383 : checked 13 16383 = true := join 13 16383 (by decide +kernel) v32766 v32767
private theorem v8191 : checked 12 8191 = true := join 12 8191 (by decide +kernel) v16382 v16383
private theorem v4095 : checked 11 4095 = true := join 11 4095 (by decide +kernel) v8190 v8191
private theorem v2047 : checked 10 2047 = true := join 10 2047 (by decide +kernel) v4094 v4095
private theorem v1023 : checked 9 1023 = true := join 9 1023 (by decide +kernel) v2046 v2047
private theorem v511 : checked 8 511 = true := join 8 511 (by decide +kernel) v1022 v1023
private theorem v255 : checked 7 255 = true := join 7 255 (by decide +kernel) v510 v511
private theorem v127 : checked 6 127 = true := join 6 127 (by decide +kernel) v254 v255
private theorem v63 : checked 5 63 = true := join 5 63 (by decide +kernel) v126 v127
private theorem v31 : checked 4 31 = true := join 4 31 (by decide +kernel) v62 v63
private theorem v15 : checked 3 15 = true := join 3 15 (by decide +kernel) v30 v31
private theorem v7 : checked 2 7 = true := join 2 7 (by decide +kernel) v14 v15
private theorem v3 : checked 1 3 = true := join 1 3 (by decide +kernel) v6 v7
private theorem v1 : checked 0 1 = true := join 0 1 (by decide +kernel) v2 v3

theorem verified : finishJob root 197 28 = true := v1

end Erdos789.Small
