import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v4080 : checked 11 4080 = true := by decide +kernel
theorem v8162 : checked 12 8162 = true := by decide +kernel
theorem v16326 : checked 13 16326 = true := by decide +kernel
theorem v32654 : checked 14 32654 = true := by decide +kernel
theorem v32655 : checked 14 32655 = true := by decide +kernel
theorem v16327 : checked 13 16327 = true := join 13 16327 (by decide +kernel) v32654 v32655
theorem v8163 : checked 12 8163 = true := join 12 8163 (by decide +kernel) v16326 v16327
theorem v4081 : checked 11 4081 = true := join 11 4081 (by decide +kernel) v8162 v8163
theorem v2040 : checked 10 2040 = true := join 10 2040 (by decide +kernel) v4080 v4081
theorem v8164 : checked 12 8164 = true := by decide +kernel
theorem v16330 : checked 13 16330 = true := by decide +kernel
theorem v32662 : checked 14 32662 = true := by decide +kernel
theorem v65326 : checked 15 65326 = true := by decide +kernel
theorem v130654 : checked 16 130654 = true := by decide +kernel
theorem v261310 : checked 17 261310 = true := by decide +kernel
theorem v261311 : checked 17 261311 = true := by decide +kernel
theorem v130655 : checked 16 130655 = true := join 16 130655 (by decide +kernel) v261310 v261311
theorem v65327 : checked 15 65327 = true := join 15 65327 (by decide +kernel) v130654 v130655
theorem v32663 : checked 14 32663 = true := join 14 32663 (by decide +kernel) v65326 v65327
theorem v16331 : checked 13 16331 = true := join 13 16331 (by decide +kernel) v32662 v32663
theorem v8165 : checked 12 8165 = true := join 12 8165 (by decide +kernel) v16330 v16331
theorem v4082 : checked 11 4082 = true := join 11 4082 (by decide +kernel) v8164 v8165
theorem v8166 : checked 12 8166 = true := by decide +kernel
theorem v32668 : checked 14 32668 = true := by decide +kernel
theorem v65338 : checked 15 65338 = true := by decide +kernel
theorem v130678 : checked 16 130678 = true := by decide +kernel
theorem v261358 : checked 17 261358 = true := by decide +kernel
theorem v522718 : checked 18 522718 = true := by decide +kernel
theorem v1045438 : checked 19 1045438 = true := by decide +kernel
theorem v2090878 : checked 20 2090878 = true := by decide +kernel
theorem v4181758 : checked 21 4181758 = true := by decide +kernel
theorem v8363518 : checked 22 8363518 = true := by decide +kernel
theorem v8363519 : checked 22 8363519 = true := by decide +kernel
theorem v4181759 : checked 21 4181759 = true := join 21 4181759 (by decide +kernel) v8363518 v8363519
theorem v2090879 : checked 20 2090879 = true := join 20 2090879 (by decide +kernel) v4181758 v4181759
theorem v1045439 : checked 19 1045439 = true := join 19 1045439 (by decide +kernel) v2090878 v2090879
theorem v522719 : checked 18 522719 = true := join 18 522719 (by decide +kernel) v1045438 v1045439
theorem v261359 : checked 17 261359 = true := join 17 261359 (by decide +kernel) v522718 v522719
theorem v130679 : checked 16 130679 = true := join 16 130679 (by decide +kernel) v261358 v261359
theorem v65339 : checked 15 65339 = true := join 15 65339 (by decide +kernel) v130678 v130679
theorem v32669 : checked 14 32669 = true := join 14 32669 (by decide +kernel) v65338 v65339
theorem v16334 : checked 13 16334 = true := join 13 16334 (by decide +kernel) v32668 v32669
theorem v32670 : checked 14 32670 = true := by decide +kernel
theorem v65342 : checked 15 65342 = true := by decide +kernel
theorem v130686 : checked 16 130686 = true := by decide +kernel
theorem v261374 : checked 17 261374 = true := by decide +kernel
theorem v522750 : checked 18 522750 = true := by decide +kernel
theorem v1045502 : checked 19 1045502 = true := by decide +kernel
theorem v2091006 : checked 20 2091006 = true := by decide +kernel
theorem v4182014 : checked 21 4182014 = true := by decide +kernel
theorem v8364030 : checked 22 8364030 = true := by decide +kernel
theorem v16728062 : checked 23 16728062 = true := by decide +kernel
theorem v33456126 : checked 24 33456126 = true := by decide +kernel
theorem v66912254 : checked 25 66912254 = true := by decide +kernel
theorem v133824510 : checked 26 133824510 = true := by decide +kernel
theorem v267649022 : checked 27 267649022 = true := by decide +kernel
theorem v535298046 : checked 28 535298046 = true := by decide +kernel
theorem v1070596094 : checked 29 1070596094 = true := by decide +kernel
theorem v2141192190 : checked 30 2141192190 = true := by decide +kernel
theorem v4282384382 : checked 31 4282384382 = true := by decide +kernel
theorem v8564768766 : checked 32 8564768766 = true := by decide +kernel
theorem v17129537534 : checked 33 17129537534 = true := by decide +kernel
theorem v34259075070 : checked 34 34259075070 = true := by decide +kernel
theorem v68518150142 : checked 35 68518150142 = true := by decide +kernel
theorem v137036300286 : checked 36 137036300286 = true := by decide +kernel
theorem v274072600574 : checked 37 274072600574 = true := by decide +kernel
theorem v548145201150 : checked 38 548145201150 = true := by decide +kernel
theorem v1096290402302 : checked 39 1096290402302 = true := by decide +kernel
theorem v2192580804606 : checked 40 2192580804606 = true := by decide +kernel
theorem v4385161609214 : checked 41 4385161609214 = true := by decide +kernel
theorem v8770323218430 : checked 42 8770323218430 = true := by decide +kernel
theorem v17540646436862 : checked 43 17540646436862 = true := by decide +kernel
theorem v17540646436863 : checked 43 17540646436863 = true := by decide +kernel
theorem v8770323218431 : checked 42 8770323218431 = true := join 42 8770323218431 (by decide +kernel) v17540646436862 v17540646436863
theorem v4385161609215 : checked 41 4385161609215 = true := join 41 4385161609215 (by decide +kernel) v8770323218430 v8770323218431
theorem v2192580804607 : checked 40 2192580804607 = true := join 40 2192580804607 (by decide +kernel) v4385161609214 v4385161609215
theorem v1096290402303 : checked 39 1096290402303 = true := join 39 1096290402303 (by decide +kernel) v2192580804606 v2192580804607
theorem v548145201151 : checked 38 548145201151 = true := join 38 548145201151 (by decide +kernel) v1096290402302 v1096290402303
theorem v274072600575 : checked 37 274072600575 = true := join 37 274072600575 (by decide +kernel) v548145201150 v548145201151
theorem v137036300287 : checked 36 137036300287 = true := join 36 137036300287 (by decide +kernel) v274072600574 v274072600575
theorem v68518150143 : checked 35 68518150143 = true := join 35 68518150143 (by decide +kernel) v137036300286 v137036300287
theorem v34259075071 : checked 34 34259075071 = true := join 34 34259075071 (by decide +kernel) v68518150142 v68518150143
theorem v17129537535 : checked 33 17129537535 = true := join 33 17129537535 (by decide +kernel) v34259075070 v34259075071
theorem v8564768767 : checked 32 8564768767 = true := join 32 8564768767 (by decide +kernel) v17129537534 v17129537535
theorem v4282384383 : checked 31 4282384383 = true := join 31 4282384383 (by decide +kernel) v8564768766 v8564768767
theorem v2141192191 : checked 30 2141192191 = true := join 30 2141192191 (by decide +kernel) v4282384382 v4282384383
theorem v1070596095 : checked 29 1070596095 = true := join 29 1070596095 (by decide +kernel) v2141192190 v2141192191
theorem v535298047 : checked 28 535298047 = true := join 28 535298047 (by decide +kernel) v1070596094 v1070596095
theorem v267649023 : checked 27 267649023 = true := join 27 267649023 (by decide +kernel) v535298046 v535298047
theorem v133824511 : checked 26 133824511 = true := join 26 133824511 (by decide +kernel) v267649022 v267649023
theorem v66912255 : checked 25 66912255 = true := join 25 66912255 (by decide +kernel) v133824510 v133824511
theorem v33456127 : checked 24 33456127 = true := join 24 33456127 (by decide +kernel) v66912254 v66912255
theorem v16728063 : checked 23 16728063 = true := join 23 16728063 (by decide +kernel) v33456126 v33456127
theorem v8364031 : checked 22 8364031 = true := join 22 8364031 (by decide +kernel) v16728062 v16728063
theorem v4182015 : checked 21 4182015 = true := join 21 4182015 (by decide +kernel) v8364030 v8364031
theorem v2091007 : checked 20 2091007 = true := join 20 2091007 (by decide +kernel) v4182014 v4182015
theorem v1045503 : checked 19 1045503 = true := join 19 1045503 (by decide +kernel) v2091006 v2091007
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
theorem v8168 : checked 12 8168 = true := by decide +kernel
theorem v16338 : checked 13 16338 = true := by decide +kernel
theorem v32678 : checked 14 32678 = true := by decide +kernel
theorem v65358 : checked 15 65358 = true := by decide +kernel
theorem v65359 : checked 15 65359 = true := by decide +kernel
theorem v32679 : checked 14 32679 = true := join 14 32679 (by decide +kernel) v65358 v65359
theorem v16339 : checked 13 16339 = true := join 13 16339 (by decide +kernel) v32678 v32679
theorem v8169 : checked 12 8169 = true := join 12 8169 (by decide +kernel) v16338 v16339
theorem v4084 : checked 11 4084 = true := join 11 4084 (by decide +kernel) v8168 v8169
theorem v8170 : checked 12 8170 = true := by decide +kernel
theorem v32684 : checked 14 32684 = true := by decide +kernel
theorem v32685 : checked 14 32685 = true := by decide +kernel
theorem v16342 : checked 13 16342 = true := join 13 16342 (by decide +kernel) v32684 v32685
theorem v65372 : checked 15 65372 = true := by decide +kernel
theorem v130746 : checked 16 130746 = true := by decide +kernel
theorem v130747 : checked 16 130747 = true := by decide +kernel
theorem v65373 : checked 15 65373 = true := join 15 65373 (by decide +kernel) v130746 v130747
theorem v32686 : checked 14 32686 = true := join 14 32686 (by decide +kernel) v65372 v65373
theorem v65374 : checked 15 65374 = true := by decide +kernel
theorem v130750 : checked 16 130750 = true := by decide +kernel
theorem v261502 : checked 17 261502 = true := by decide +kernel
theorem v523006 : checked 18 523006 = true := by decide +kernel
theorem v1046014 : checked 19 1046014 = true := by decide +kernel
theorem v2092030 : checked 20 2092030 = true := by decide +kernel
theorem v4184062 : checked 21 4184062 = true := by decide +kernel
theorem v8368126 : checked 22 8368126 = true := by decide +kernel
theorem v16736254 : checked 23 16736254 = true := by decide +kernel
theorem v33472510 : checked 24 33472510 = true := by decide +kernel
theorem v66945022 : checked 25 66945022 = true := by decide +kernel
theorem v133890046 : checked 26 133890046 = true := by decide +kernel
theorem v267780094 : checked 27 267780094 = true := by decide +kernel
theorem v535560190 : checked 28 535560190 = true := by decide +kernel
theorem v1071120382 : checked 29 1071120382 = true := by decide +kernel
theorem v2142240766 : checked 30 2142240766 = true := by decide +kernel
theorem v4284481534 : checked 31 4284481534 = true := by decide +kernel
theorem v8568963070 : checked 32 8568963070 = true := by decide +kernel
theorem v17137926142 : checked 33 17137926142 = true := by decide +kernel
theorem v34275852286 : checked 34 34275852286 = true := by decide +kernel
theorem v68551704574 : checked 35 68551704574 = true := by decide +kernel
theorem v137103409150 : checked 36 137103409150 = true := by decide +kernel
theorem v274206818302 : checked 37 274206818302 = true := by decide +kernel
theorem v548413636606 : checked 38 548413636606 = true := by decide +kernel
theorem v1096827273214 : checked 39 1096827273214 = true := by decide +kernel
theorem v2193654546430 : checked 40 2193654546430 = true := by decide +kernel
theorem v4387309092862 : checked 41 4387309092862 = true := by decide +kernel
theorem v8774618185726 : checked 42 8774618185726 = true := by decide +kernel
theorem v8774618185727 : checked 42 8774618185727 = true := by decide +kernel
theorem v4387309092863 : checked 41 4387309092863 = true := join 41 4387309092863 (by decide +kernel) v8774618185726 v8774618185727
theorem v2193654546431 : checked 40 2193654546431 = true := join 40 2193654546431 (by decide +kernel) v4387309092862 v4387309092863
theorem v1096827273215 : checked 39 1096827273215 = true := join 39 1096827273215 (by decide +kernel) v2193654546430 v2193654546431
theorem v548413636607 : checked 38 548413636607 = true := join 38 548413636607 (by decide +kernel) v1096827273214 v1096827273215
theorem v274206818303 : checked 37 274206818303 = true := join 37 274206818303 (by decide +kernel) v548413636606 v548413636607
theorem v137103409151 : checked 36 137103409151 = true := join 36 137103409151 (by decide +kernel) v274206818302 v274206818303
theorem v68551704575 : checked 35 68551704575 = true := join 35 68551704575 (by decide +kernel) v137103409150 v137103409151
theorem v34275852287 : checked 34 34275852287 = true := join 34 34275852287 (by decide +kernel) v68551704574 v68551704575
theorem v17137926143 : checked 33 17137926143 = true := join 33 17137926143 (by decide +kernel) v34275852286 v34275852287
theorem v8568963071 : checked 32 8568963071 = true := join 32 8568963071 (by decide +kernel) v17137926142 v17137926143
theorem v4284481535 : checked 31 4284481535 = true := join 31 4284481535 (by decide +kernel) v8568963070 v8568963071
theorem v2142240767 : checked 30 2142240767 = true := join 30 2142240767 (by decide +kernel) v4284481534 v4284481535
theorem v1071120383 : checked 29 1071120383 = true := join 29 1071120383 (by decide +kernel) v2142240766 v2142240767
theorem v535560191 : checked 28 535560191 = true := join 28 535560191 (by decide +kernel) v1071120382 v1071120383
theorem v267780095 : checked 27 267780095 = true := join 27 267780095 (by decide +kernel) v535560190 v535560191
theorem v133890047 : checked 26 133890047 = true := join 26 133890047 (by decide +kernel) v267780094 v267780095
theorem v66945023 : checked 25 66945023 = true := join 25 66945023 (by decide +kernel) v133890046 v133890047
theorem v33472511 : checked 24 33472511 = true := join 24 33472511 (by decide +kernel) v66945022 v66945023
theorem v16736255 : checked 23 16736255 = true := join 23 16736255 (by decide +kernel) v33472510 v33472511
theorem v8368127 : checked 22 8368127 = true := join 22 8368127 (by decide +kernel) v16736254 v16736255
theorem v4184063 : checked 21 4184063 = true := join 21 4184063 (by decide +kernel) v8368126 v8368127
theorem v2092031 : checked 20 2092031 = true := join 20 2092031 (by decide +kernel) v4184062 v4184063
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

end Erdos789
