import ErdosNotes.P789.Middle.Part000
import ErdosNotes.P789.Middle.Part001
import ErdosNotes.P789.Middle.Part002
import ErdosNotes.P789.Middle.Part003
import ErdosNotes.P789.Middle.Part004
import ErdosNotes.P789.Middle.Part005
import ErdosNotes.P789.Middle.Part006
import ErdosNotes.P789.Middle.Part007
import ErdosNotes.P789.Middle.Part008
import ErdosNotes.P789.Middle.Part009
import ErdosNotes.P789.Middle.Part010
import ErdosNotes.P789.Middle.Part011
import ErdosNotes.P789.Middle.Part012
import ErdosNotes.P789.Middle.Part013
import ErdosNotes.P789.Middle.Part014
import ErdosNotes.P789.Middle.Part015
import ErdosNotes.P789.Middle.Part016
import ErdosNotes.P789.Middle.Part017

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v383 : checked 8 383 = true := join 8 383 (by decide +kernel) v766 v767
theorem v191 : checked 7 191 = true := join 7 191 (by decide +kernel) v382 v383
theorem v95 : checked 6 95 = true := join 6 95 (by decide +kernel) v190 v191
theorem v47 : checked 5 47 = true := join 5 47 (by decide +kernel) v94 v95
theorem v23 : checked 4 23 = true := join 4 23 (by decide +kernel) v46 v47
theorem v11 : checked 3 11 = true := join 3 11 (by decide +kernel) v22 v23
theorem v5 : checked 2 5 = true := join 2 5 (by decide +kernel) v10 v11
theorem v2 : checked 1 2 = true := join 1 2 (by decide +kernel) v4 v5
theorem v895 : checked 9 895 = true := join 9 895 (by decide +kernel) v1790 v1791
theorem v447 : checked 8 447 = true := join 8 447 (by decide +kernel) v894 v895
theorem v223 : checked 7 223 = true := join 7 223 (by decide +kernel) v446 v447
theorem v111 : checked 6 111 = true := join 6 111 (by decide +kernel) v222 v223
theorem v55 : checked 5 55 = true := join 5 55 (by decide +kernel) v110 v111
theorem v27 : checked 4 27 = true := join 4 27 (by decide +kernel) v54 v55
theorem v13 : checked 3 13 = true := join 3 13 (by decide +kernel) v26 v27
theorem v6 : checked 2 6 = true := join 2 6 (by decide +kernel) v12 v13
theorem v239 : checked 7 239 = true := join 7 239 (by decide +kernel) v478 v479
theorem v119 : checked 6 119 = true := join 6 119 (by decide +kernel) v238 v239
theorem v59 : checked 5 59 = true := join 5 59 (by decide +kernel) v118 v119
theorem v29 : checked 4 29 = true := join 4 29 (by decide +kernel) v58 v59
theorem v14 : checked 3 14 = true := join 3 14 (by decide +kernel) v28 v29
theorem v247 : checked 7 247 = true := join 7 247 (by decide +kernel) v494 v495
theorem v123 : checked 6 123 = true := join 6 123 (by decide +kernel) v246 v247
theorem v61 : checked 5 61 = true := join 5 61 (by decide +kernel) v122 v123
theorem v30 : checked 4 30 = true := join 4 30 (by decide +kernel) v60 v61
theorem v62 : checked 5 62 = true := join 5 62 (by decide +kernel) v124 v125
theorem v8388607 : checked 22 8388607 = true := join 22 8388607 (by decide +kernel) v16777214 v16777215
theorem v4194303 : checked 21 4194303 = true := join 21 4194303 (by decide +kernel) v8388606 v8388607
theorem v2097151 : checked 20 2097151 = true := join 20 2097151 (by decide +kernel) v4194302 v4194303
theorem v1048575 : checked 19 1048575 = true := join 19 1048575 (by decide +kernel) v2097150 v2097151
theorem v524287 : checked 18 524287 = true := join 18 524287 (by decide +kernel) v1048574 v1048575
theorem v262143 : checked 17 262143 = true := join 17 262143 (by decide +kernel) v524286 v524287
theorem v131071 : checked 16 131071 = true := join 16 131071 (by decide +kernel) v262142 v262143
theorem v65535 : checked 15 65535 = true := join 15 65535 (by decide +kernel) v131070 v131071
theorem v32767 : checked 14 32767 = true := join 14 32767 (by decide +kernel) v65534 v65535
theorem v16383 : checked 13 16383 = true := join 13 16383 (by decide +kernel) v32766 v32767
theorem v8191 : checked 12 8191 = true := join 12 8191 (by decide +kernel) v16382 v16383
theorem v4095 : checked 11 4095 = true := join 11 4095 (by decide +kernel) v8190 v8191
theorem v2047 : checked 10 2047 = true := join 10 2047 (by decide +kernel) v4094 v4095
theorem v1023 : checked 9 1023 = true := join 9 1023 (by decide +kernel) v2046 v2047
theorem v511 : checked 8 511 = true := join 8 511 (by decide +kernel) v1022 v1023
theorem v255 : checked 7 255 = true := join 7 255 (by decide +kernel) v510 v511
theorem v127 : checked 6 127 = true := join 6 127 (by decide +kernel) v254 v255
theorem v63 : checked 5 63 = true := join 5 63 (by decide +kernel) v126 v127
theorem v31 : checked 4 31 = true := join 4 31 (by decide +kernel) v62 v63
theorem v15 : checked 3 15 = true := join 3 15 (by decide +kernel) v30 v31
theorem v7 : checked 2 7 = true := join 2 7 (by decide +kernel) v14 v15
theorem v3 : checked 1 3 = true := join 1 3 (by decide +kernel) v6 v7
theorem v1 : checked 0 1 = true := join 0 1 (by decide +kernel) v2 v3
theorem verified : finishJob root 345 43 = true := v1

end Erdos789.Middle
