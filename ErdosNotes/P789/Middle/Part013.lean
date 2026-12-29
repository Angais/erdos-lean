import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v8184 : checked 12 8184 = true := by decide +kernel
theorem v16370 : checked 13 16370 = true := by decide +kernel
theorem v32742 : checked 14 32742 = true := by decide +kernel
theorem v65486 : checked 15 65486 = true := by decide +kernel
theorem v130974 : checked 16 130974 = true := by decide +kernel
theorem v261950 : checked 17 261950 = true := by decide +kernel
theorem v523902 : checked 18 523902 = true := by decide +kernel
theorem v523903 : checked 18 523903 = true := by decide +kernel
theorem v261951 : checked 17 261951 = true := join 17 261951 (by decide +kernel) v523902 v523903
theorem v130975 : checked 16 130975 = true := join 16 130975 (by decide +kernel) v261950 v261951
theorem v65487 : checked 15 65487 = true := join 15 65487 (by decide +kernel) v130974 v130975
theorem v32743 : checked 14 32743 = true := join 14 32743 (by decide +kernel) v65486 v65487
theorem v16371 : checked 13 16371 = true := join 13 16371 (by decide +kernel) v32742 v32743
theorem v8185 : checked 12 8185 = true := join 12 8185 (by decide +kernel) v16370 v16371
theorem v4092 : checked 11 4092 = true := join 11 4092 (by decide +kernel) v8184 v8185
theorem v16372 : checked 13 16372 = true := by decide +kernel
theorem v32746 : checked 14 32746 = true := by decide +kernel
theorem v65494 : checked 15 65494 = true := by decide +kernel
theorem v130990 : checked 16 130990 = true := by decide +kernel
theorem v130991 : checked 16 130991 = true := by decide +kernel
theorem v65495 : checked 15 65495 = true := join 15 65495 (by decide +kernel) v130990 v130991
theorem v32747 : checked 14 32747 = true := join 14 32747 (by decide +kernel) v65494 v65495
theorem v16373 : checked 13 16373 = true := join 13 16373 (by decide +kernel) v32746 v32747
theorem v8186 : checked 12 8186 = true := join 12 8186 (by decide +kernel) v16372 v16373
theorem v32748 : checked 14 32748 = true := by decide +kernel
theorem v65498 : checked 15 65498 = true := by decide +kernel
theorem v130998 : checked 16 130998 = true := by decide +kernel
theorem v130999 : checked 16 130999 = true := by decide +kernel
theorem v65499 : checked 15 65499 = true := join 15 65499 (by decide +kernel) v130998 v130999
theorem v32749 : checked 14 32749 = true := join 14 32749 (by decide +kernel) v65498 v65499
theorem v16374 : checked 13 16374 = true := join 13 16374 (by decide +kernel) v32748 v32749
theorem v65500 : checked 15 65500 = true := by decide +kernel
theorem v131002 : checked 16 131002 = true := by decide +kernel
theorem v131003 : checked 16 131003 = true := by decide +kernel
theorem v65501 : checked 15 65501 = true := join 15 65501 (by decide +kernel) v131002 v131003
theorem v32750 : checked 14 32750 = true := join 14 32750 (by decide +kernel) v65500 v65501
theorem v131004 : checked 16 131004 = true := by decide +kernel
theorem v262010 : checked 17 262010 = true := by decide +kernel
theorem v524022 : checked 18 524022 = true := by decide +kernel
theorem v1048046 : checked 19 1048046 = true := by decide +kernel
theorem v1048047 : checked 19 1048047 = true := by decide +kernel
theorem v524023 : checked 18 524023 = true := join 18 524023 (by decide +kernel) v1048046 v1048047
theorem v262011 : checked 17 262011 = true := join 17 262011 (by decide +kernel) v524022 v524023
theorem v131005 : checked 16 131005 = true := join 16 131005 (by decide +kernel) v262010 v262011
theorem v65502 : checked 15 65502 = true := join 15 65502 (by decide +kernel) v131004 v131005
theorem v262012 : checked 17 262012 = true := by decide +kernel
theorem v524026 : checked 18 524026 = true := by decide +kernel
theorem v524027 : checked 18 524027 = true := by decide +kernel
theorem v262013 : checked 17 262013 = true := join 17 262013 (by decide +kernel) v524026 v524027
theorem v131006 : checked 16 131006 = true := join 16 131006 (by decide +kernel) v262012 v262013
theorem v262014 : checked 17 262014 = true := by decide +kernel
theorem v524030 : checked 18 524030 = true := by decide +kernel
theorem v1048062 : checked 19 1048062 = true := by decide +kernel
theorem v2096126 : checked 20 2096126 = true := by decide +kernel
theorem v4192254 : checked 21 4192254 = true := by decide +kernel
theorem v8384510 : checked 22 8384510 = true := by decide +kernel
theorem v16769022 : checked 23 16769022 = true := by decide +kernel
theorem v33538046 : checked 24 33538046 = true := by decide +kernel
theorem v67076094 : checked 25 67076094 = true := by decide +kernel
theorem v134152190 : checked 26 134152190 = true := by decide +kernel
theorem v268304382 : checked 27 268304382 = true := by decide +kernel
theorem v536608766 : checked 28 536608766 = true := by decide +kernel
theorem v1073217534 : checked 29 1073217534 = true := by decide +kernel
theorem v2146435070 : checked 30 2146435070 = true := by decide +kernel
theorem v4292870142 : checked 31 4292870142 = true := by decide +kernel
theorem v8585740286 : checked 32 8585740286 = true := by decide +kernel
theorem v17171480574 : checked 33 17171480574 = true := by decide +kernel
theorem v34342961150 : checked 34 34342961150 = true := by decide +kernel
theorem v68685922302 : checked 35 68685922302 = true := by decide +kernel
theorem v68685922303 : checked 35 68685922303 = true := by decide +kernel
theorem v34342961151 : checked 34 34342961151 = true := join 34 34342961151 (by decide +kernel) v68685922302 v68685922303
theorem v17171480575 : checked 33 17171480575 = true := join 33 17171480575 (by decide +kernel) v34342961150 v34342961151
theorem v8585740287 : checked 32 8585740287 = true := join 32 8585740287 (by decide +kernel) v17171480574 v17171480575
theorem v4292870143 : checked 31 4292870143 = true := join 31 4292870143 (by decide +kernel) v8585740286 v8585740287
theorem v2146435071 : checked 30 2146435071 = true := join 30 2146435071 (by decide +kernel) v4292870142 v4292870143
theorem v1073217535 : checked 29 1073217535 = true := join 29 1073217535 (by decide +kernel) v2146435070 v2146435071
theorem v536608767 : checked 28 536608767 = true := join 28 536608767 (by decide +kernel) v1073217534 v1073217535
theorem v268304383 : checked 27 268304383 = true := join 27 268304383 (by decide +kernel) v536608766 v536608767
theorem v134152191 : checked 26 134152191 = true := join 26 134152191 (by decide +kernel) v268304382 v268304383
theorem v67076095 : checked 25 67076095 = true := join 25 67076095 (by decide +kernel) v134152190 v134152191
theorem v33538047 : checked 24 33538047 = true := join 24 33538047 (by decide +kernel) v67076094 v67076095
theorem v16769023 : checked 23 16769023 = true := join 23 16769023 (by decide +kernel) v33538046 v33538047
theorem v8384511 : checked 22 8384511 = true := join 22 8384511 (by decide +kernel) v16769022 v16769023
theorem v4192255 : checked 21 4192255 = true := join 21 4192255 (by decide +kernel) v8384510 v8384511
theorem v2096127 : checked 20 2096127 = true := join 20 2096127 (by decide +kernel) v4192254 v4192255
theorem v1048063 : checked 19 1048063 = true := join 19 1048063 (by decide +kernel) v2096126 v2096127
theorem v524031 : checked 18 524031 = true := join 18 524031 (by decide +kernel) v1048062 v1048063
theorem v262015 : checked 17 262015 = true := join 17 262015 (by decide +kernel) v524030 v524031
theorem v131007 : checked 16 131007 = true := join 16 131007 (by decide +kernel) v262014 v262015
theorem v65503 : checked 15 65503 = true := join 15 65503 (by decide +kernel) v131006 v131007
theorem v32751 : checked 14 32751 = true := join 14 32751 (by decide +kernel) v65502 v65503
theorem v16375 : checked 13 16375 = true := join 13 16375 (by decide +kernel) v32750 v32751
theorem v8187 : checked 12 8187 = true := join 12 8187 (by decide +kernel) v16374 v16375
theorem v4093 : checked 11 4093 = true := join 11 4093 (by decide +kernel) v8186 v8187
theorem v2046 : checked 10 2046 = true := join 10 2046 (by decide +kernel) v4092 v4093
theorem v16376 : checked 13 16376 = true := by decide +kernel
theorem v32754 : checked 14 32754 = true := by decide +kernel
theorem v65510 : checked 15 65510 = true := by decide +kernel
theorem v131022 : checked 16 131022 = true := by decide +kernel
theorem v262046 : checked 17 262046 = true := by decide +kernel
theorem v262047 : checked 17 262047 = true := by decide +kernel
theorem v131023 : checked 16 131023 = true := join 16 131023 (by decide +kernel) v262046 v262047
theorem v65511 : checked 15 65511 = true := join 15 65511 (by decide +kernel) v131022 v131023
theorem v32755 : checked 14 32755 = true := join 14 32755 (by decide +kernel) v65510 v65511
theorem v16377 : checked 13 16377 = true := join 13 16377 (by decide +kernel) v32754 v32755
theorem v8188 : checked 12 8188 = true := join 12 8188 (by decide +kernel) v16376 v16377
theorem v32756 : checked 14 32756 = true := by decide +kernel
theorem v65514 : checked 15 65514 = true := by decide +kernel
theorem v131030 : checked 16 131030 = true := by decide +kernel
theorem v131031 : checked 16 131031 = true := by decide +kernel
theorem v65515 : checked 15 65515 = true := join 15 65515 (by decide +kernel) v131030 v131031
theorem v32757 : checked 14 32757 = true := join 14 32757 (by decide +kernel) v65514 v65515
theorem v16378 : checked 13 16378 = true := join 13 16378 (by decide +kernel) v32756 v32757
theorem v65516 : checked 15 65516 = true := by decide +kernel
theorem v131034 : checked 16 131034 = true := by decide +kernel
theorem v131035 : checked 16 131035 = true := by decide +kernel
theorem v65517 : checked 15 65517 = true := join 15 65517 (by decide +kernel) v131034 v131035
theorem v32758 : checked 14 32758 = true := join 14 32758 (by decide +kernel) v65516 v65517
theorem v131036 : checked 16 131036 = true := by decide +kernel
theorem v262074 : checked 17 262074 = true := by decide +kernel
theorem v262075 : checked 17 262075 = true := by decide +kernel
theorem v131037 : checked 16 131037 = true := join 16 131037 (by decide +kernel) v262074 v262075
theorem v65518 : checked 15 65518 = true := join 15 65518 (by decide +kernel) v131036 v131037
theorem v131038 : checked 16 131038 = true := by decide +kernel
theorem v262078 : checked 17 262078 = true := by decide +kernel
theorem v524158 : checked 18 524158 = true := by decide +kernel
theorem v1048318 : checked 19 1048318 = true := by decide +kernel
theorem v2096638 : checked 20 2096638 = true := by decide +kernel
theorem v4193278 : checked 21 4193278 = true := by decide +kernel
theorem v8386558 : checked 22 8386558 = true := by decide +kernel
theorem v16773118 : checked 23 16773118 = true := by decide +kernel
theorem v33546238 : checked 24 33546238 = true := by decide +kernel
theorem v67092478 : checked 25 67092478 = true := by decide +kernel
theorem v134184958 : checked 26 134184958 = true := by decide +kernel
theorem v268369918 : checked 27 268369918 = true := by decide +kernel
theorem v536739838 : checked 28 536739838 = true := by decide +kernel
theorem v1073479678 : checked 29 1073479678 = true := by decide +kernel
theorem v2146959358 : checked 30 2146959358 = true := by decide +kernel
theorem v4293918718 : checked 31 4293918718 = true := by decide +kernel
theorem v8587837438 : checked 32 8587837438 = true := by decide +kernel
theorem v17175674878 : checked 33 17175674878 = true := by decide +kernel
theorem v34351349758 : checked 34 34351349758 = true := by decide +kernel
theorem v34351349759 : checked 34 34351349759 = true := by decide +kernel
theorem v17175674879 : checked 33 17175674879 = true := join 33 17175674879 (by decide +kernel) v34351349758 v34351349759
theorem v8587837439 : checked 32 8587837439 = true := join 32 8587837439 (by decide +kernel) v17175674878 v17175674879
theorem v4293918719 : checked 31 4293918719 = true := join 31 4293918719 (by decide +kernel) v8587837438 v8587837439
theorem v2146959359 : checked 30 2146959359 = true := join 30 2146959359 (by decide +kernel) v4293918718 v4293918719
theorem v1073479679 : checked 29 1073479679 = true := join 29 1073479679 (by decide +kernel) v2146959358 v2146959359
theorem v536739839 : checked 28 536739839 = true := join 28 536739839 (by decide +kernel) v1073479678 v1073479679
theorem v268369919 : checked 27 268369919 = true := join 27 268369919 (by decide +kernel) v536739838 v536739839
theorem v134184959 : checked 26 134184959 = true := join 26 134184959 (by decide +kernel) v268369918 v268369919
theorem v67092479 : checked 25 67092479 = true := join 25 67092479 (by decide +kernel) v134184958 v134184959
theorem v33546239 : checked 24 33546239 = true := join 24 33546239 (by decide +kernel) v67092478 v67092479
theorem v16773119 : checked 23 16773119 = true := join 23 16773119 (by decide +kernel) v33546238 v33546239
theorem v8386559 : checked 22 8386559 = true := join 22 8386559 (by decide +kernel) v16773118 v16773119
theorem v4193279 : checked 21 4193279 = true := join 21 4193279 (by decide +kernel) v8386558 v8386559
theorem v2096639 : checked 20 2096639 = true := join 20 2096639 (by decide +kernel) v4193278 v4193279
theorem v1048319 : checked 19 1048319 = true := join 19 1048319 (by decide +kernel) v2096638 v2096639
theorem v524159 : checked 18 524159 = true := join 18 524159 (by decide +kernel) v1048318 v1048319
theorem v262079 : checked 17 262079 = true := join 17 262079 (by decide +kernel) v524158 v524159
theorem v131039 : checked 16 131039 = true := join 16 131039 (by decide +kernel) v262078 v262079
theorem v65519 : checked 15 65519 = true := join 15 65519 (by decide +kernel) v131038 v131039
theorem v32759 : checked 14 32759 = true := join 14 32759 (by decide +kernel) v65518 v65519
theorem v16379 : checked 13 16379 = true := join 13 16379 (by decide +kernel) v32758 v32759
theorem v8189 : checked 12 8189 = true := join 12 8189 (by decide +kernel) v16378 v16379
theorem v4094 : checked 11 4094 = true := join 11 4094 (by decide +kernel) v8188 v8189

end Erdos789.Middle
