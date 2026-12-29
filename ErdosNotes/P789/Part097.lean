import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16252 : checked 13 16252 = true := by decide +kernel
theorem v32506 : checked 14 32506 = true := by decide +kernel
theorem v65014 : checked 15 65014 = true := by decide +kernel
theorem v130030 : checked 16 130030 = true := by decide +kernel
theorem v260062 : checked 17 260062 = true := by decide +kernel
theorem v520126 : checked 18 520126 = true := by decide +kernel
theorem v1040254 : checked 19 1040254 = true := by decide +kernel
theorem v2080510 : checked 20 2080510 = true := by decide +kernel
theorem v4161022 : checked 21 4161022 = true := by decide +kernel
theorem v8322046 : checked 22 8322046 = true := by decide +kernel
theorem v16644094 : checked 23 16644094 = true := by decide +kernel
theorem v33288190 : checked 24 33288190 = true := by decide +kernel
theorem v66576382 : checked 25 66576382 = true := by decide +kernel
theorem v133152766 : checked 26 133152766 = true := by decide +kernel
theorem v266305534 : checked 27 266305534 = true := by decide +kernel
theorem v532611070 : checked 28 532611070 = true := by decide +kernel
theorem v1065222142 : checked 29 1065222142 = true := by decide +kernel
theorem v2130444286 : checked 30 2130444286 = true := by decide +kernel
theorem v4260888574 : checked 31 4260888574 = true := by decide +kernel
theorem v8521777150 : checked 32 8521777150 = true := by decide +kernel
theorem v17043554302 : checked 33 17043554302 = true := by decide +kernel
theorem v34087108606 : checked 34 34087108606 = true := by decide +kernel
theorem v68174217214 : checked 35 68174217214 = true := by decide +kernel
theorem v136348434430 : checked 36 136348434430 = true := by decide +kernel
theorem v272696868862 : checked 37 272696868862 = true := by decide +kernel
theorem v545393737726 : checked 38 545393737726 = true := by decide +kernel
theorem v1090787475454 : checked 39 1090787475454 = true := by decide +kernel
theorem v2181574950910 : checked 40 2181574950910 = true := by decide +kernel
theorem v4363149901822 : checked 41 4363149901822 = true := by decide +kernel
theorem v4363149901823 : checked 41 4363149901823 = true := by decide +kernel
theorem v2181574950911 : checked 40 2181574950911 = true := join 40 2181574950911 (by decide +kernel) v4363149901822 v4363149901823
theorem v1090787475455 : checked 39 1090787475455 = true := join 39 1090787475455 (by decide +kernel) v2181574950910 v2181574950911
theorem v545393737727 : checked 38 545393737727 = true := join 38 545393737727 (by decide +kernel) v1090787475454 v1090787475455
theorem v272696868863 : checked 37 272696868863 = true := join 37 272696868863 (by decide +kernel) v545393737726 v545393737727
theorem v136348434431 : checked 36 136348434431 = true := join 36 136348434431 (by decide +kernel) v272696868862 v272696868863
theorem v68174217215 : checked 35 68174217215 = true := join 35 68174217215 (by decide +kernel) v136348434430 v136348434431
theorem v34087108607 : checked 34 34087108607 = true := join 34 34087108607 (by decide +kernel) v68174217214 v68174217215
theorem v17043554303 : checked 33 17043554303 = true := join 33 17043554303 (by decide +kernel) v34087108606 v34087108607
theorem v8521777151 : checked 32 8521777151 = true := join 32 8521777151 (by decide +kernel) v17043554302 v17043554303
theorem v4260888575 : checked 31 4260888575 = true := join 31 4260888575 (by decide +kernel) v8521777150 v8521777151
theorem v2130444287 : checked 30 2130444287 = true := join 30 2130444287 (by decide +kernel) v4260888574 v4260888575
theorem v1065222143 : checked 29 1065222143 = true := join 29 1065222143 (by decide +kernel) v2130444286 v2130444287
theorem v532611071 : checked 28 532611071 = true := join 28 532611071 (by decide +kernel) v1065222142 v1065222143
theorem v266305535 : checked 27 266305535 = true := join 27 266305535 (by decide +kernel) v532611070 v532611071
theorem v133152767 : checked 26 133152767 = true := join 26 133152767 (by decide +kernel) v266305534 v266305535
theorem v66576383 : checked 25 66576383 = true := join 25 66576383 (by decide +kernel) v133152766 v133152767
theorem v33288191 : checked 24 33288191 = true := join 24 33288191 (by decide +kernel) v66576382 v66576383
theorem v16644095 : checked 23 16644095 = true := join 23 16644095 (by decide +kernel) v33288190 v33288191
theorem v8322047 : checked 22 8322047 = true := join 22 8322047 (by decide +kernel) v16644094 v16644095
theorem v4161023 : checked 21 4161023 = true := join 21 4161023 (by decide +kernel) v8322046 v8322047
theorem v2080511 : checked 20 2080511 = true := join 20 2080511 (by decide +kernel) v4161022 v4161023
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
theorem v4161278 : checked 21 4161278 = true := by decide +kernel
theorem v8322558 : checked 22 8322558 = true := by decide +kernel
theorem v16645118 : checked 23 16645118 = true := by decide +kernel
theorem v33290238 : checked 24 33290238 = true := by decide +kernel
theorem v66580478 : checked 25 66580478 = true := by decide +kernel
theorem v133160958 : checked 26 133160958 = true := by decide +kernel
theorem v266321918 : checked 27 266321918 = true := by decide +kernel
theorem v532643838 : checked 28 532643838 = true := by decide +kernel
theorem v1065287678 : checked 29 1065287678 = true := by decide +kernel
theorem v2130575358 : checked 30 2130575358 = true := by decide +kernel
theorem v4261150718 : checked 31 4261150718 = true := by decide +kernel
theorem v8522301438 : checked 32 8522301438 = true := by decide +kernel
theorem v17044602878 : checked 33 17044602878 = true := by decide +kernel
theorem v34089205758 : checked 34 34089205758 = true := by decide +kernel
theorem v68178411518 : checked 35 68178411518 = true := by decide +kernel
theorem v136356823038 : checked 36 136356823038 = true := by decide +kernel
theorem v272713646078 : checked 37 272713646078 = true := by decide +kernel
theorem v545427292158 : checked 38 545427292158 = true := by decide +kernel
theorem v1090854584318 : checked 39 1090854584318 = true := by decide +kernel
theorem v2181709168638 : checked 40 2181709168638 = true := by decide +kernel
theorem v4363418337278 : checked 41 4363418337278 = true := by decide +kernel
theorem v4363418337279 : checked 41 4363418337279 = true := by decide +kernel
theorem v2181709168639 : checked 40 2181709168639 = true := join 40 2181709168639 (by decide +kernel) v4363418337278 v4363418337279
theorem v1090854584319 : checked 39 1090854584319 = true := join 39 1090854584319 (by decide +kernel) v2181709168638 v2181709168639
theorem v545427292159 : checked 38 545427292159 = true := join 38 545427292159 (by decide +kernel) v1090854584318 v1090854584319
theorem v272713646079 : checked 37 272713646079 = true := join 37 272713646079 (by decide +kernel) v545427292158 v545427292159
theorem v136356823039 : checked 36 136356823039 = true := join 36 136356823039 (by decide +kernel) v272713646078 v272713646079
theorem v68178411519 : checked 35 68178411519 = true := join 35 68178411519 (by decide +kernel) v136356823038 v136356823039
theorem v34089205759 : checked 34 34089205759 = true := join 34 34089205759 (by decide +kernel) v68178411518 v68178411519
theorem v17044602879 : checked 33 17044602879 = true := join 33 17044602879 (by decide +kernel) v34089205758 v34089205759
theorem v8522301439 : checked 32 8522301439 = true := join 32 8522301439 (by decide +kernel) v17044602878 v17044602879
theorem v4261150719 : checked 31 4261150719 = true := join 31 4261150719 (by decide +kernel) v8522301438 v8522301439
theorem v2130575359 : checked 30 2130575359 = true := join 30 2130575359 (by decide +kernel) v4261150718 v4261150719
theorem v1065287679 : checked 29 1065287679 = true := join 29 1065287679 (by decide +kernel) v2130575358 v2130575359
theorem v532643839 : checked 28 532643839 = true := join 28 532643839 (by decide +kernel) v1065287678 v1065287679
theorem v266321919 : checked 27 266321919 = true := join 27 266321919 (by decide +kernel) v532643838 v532643839
theorem v133160959 : checked 26 133160959 = true := join 26 133160959 (by decide +kernel) v266321918 v266321919
theorem v66580479 : checked 25 66580479 = true := join 25 66580479 (by decide +kernel) v133160958 v133160959
theorem v33290239 : checked 24 33290239 = true := join 24 33290239 (by decide +kernel) v66580478 v66580479
theorem v16645119 : checked 23 16645119 = true := join 23 16645119 (by decide +kernel) v33290238 v33290239
theorem v8322559 : checked 22 8322559 = true := join 22 8322559 (by decide +kernel) v16645118 v16645119
theorem v4161279 : checked 21 4161279 = true := join 21 4161279 (by decide +kernel) v8322558 v8322559
theorem v2080639 : checked 20 2080639 = true := join 20 2080639 (by decide +kernel) v4161278 v4161279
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
theorem v2080702 : checked 20 2080702 = true := by decide +kernel
theorem v4161406 : checked 21 4161406 = true := by decide +kernel
theorem v8322814 : checked 22 8322814 = true := by decide +kernel
theorem v16645630 : checked 23 16645630 = true := by decide +kernel
theorem v33291262 : checked 24 33291262 = true := by decide +kernel
theorem v66582526 : checked 25 66582526 = true := by decide +kernel
theorem v133165054 : checked 26 133165054 = true := by decide +kernel
theorem v266330110 : checked 27 266330110 = true := by decide +kernel
theorem v532660222 : checked 28 532660222 = true := by decide +kernel
theorem v1065320446 : checked 29 1065320446 = true := by decide +kernel
theorem v2130640894 : checked 30 2130640894 = true := by decide +kernel
theorem v4261281790 : checked 31 4261281790 = true := by decide +kernel
theorem v8522563582 : checked 32 8522563582 = true := by decide +kernel
theorem v17045127166 : checked 33 17045127166 = true := by decide +kernel
theorem v34090254334 : checked 34 34090254334 = true := by decide +kernel
theorem v68180508670 : checked 35 68180508670 = true := by decide +kernel
theorem v136361017342 : checked 36 136361017342 = true := by decide +kernel
theorem v272722034686 : checked 37 272722034686 = true := by decide +kernel
theorem v545444069374 : checked 38 545444069374 = true := by decide +kernel
theorem v1090888138750 : checked 39 1090888138750 = true := by decide +kernel
theorem v2181776277502 : checked 40 2181776277502 = true := by decide +kernel
theorem v4363552555006 : checked 41 4363552555006 = true := by decide +kernel
theorem v8727105110014 : checked 42 8727105110014 = true := by decide +kernel
theorem v17454210220030 : checked 43 17454210220030 = true := by decide +kernel
theorem v17454210220031 : checked 43 17454210220031 = true := by decide +kernel
theorem v8727105110015 : checked 42 8727105110015 = true := join 42 8727105110015 (by decide +kernel) v17454210220030 v17454210220031
theorem v4363552555007 : checked 41 4363552555007 = true := join 41 4363552555007 (by decide +kernel) v8727105110014 v8727105110015
theorem v2181776277503 : checked 40 2181776277503 = true := join 40 2181776277503 (by decide +kernel) v4363552555006 v4363552555007
theorem v1090888138751 : checked 39 1090888138751 = true := join 39 1090888138751 (by decide +kernel) v2181776277502 v2181776277503
theorem v545444069375 : checked 38 545444069375 = true := join 38 545444069375 (by decide +kernel) v1090888138750 v1090888138751
theorem v272722034687 : checked 37 272722034687 = true := join 37 272722034687 (by decide +kernel) v545444069374 v545444069375
theorem v136361017343 : checked 36 136361017343 = true := join 36 136361017343 (by decide +kernel) v272722034686 v272722034687
theorem v68180508671 : checked 35 68180508671 = true := join 35 68180508671 (by decide +kernel) v136361017342 v136361017343
theorem v34090254335 : checked 34 34090254335 = true := join 34 34090254335 (by decide +kernel) v68180508670 v68180508671
theorem v17045127167 : checked 33 17045127167 = true := join 33 17045127167 (by decide +kernel) v34090254334 v34090254335
theorem v8522563583 : checked 32 8522563583 = true := join 32 8522563583 (by decide +kernel) v17045127166 v17045127167
theorem v4261281791 : checked 31 4261281791 = true := join 31 4261281791 (by decide +kernel) v8522563582 v8522563583
theorem v2130640895 : checked 30 2130640895 = true := join 30 2130640895 (by decide +kernel) v4261281790 v4261281791
theorem v1065320447 : checked 29 1065320447 = true := join 29 1065320447 (by decide +kernel) v2130640894 v2130640895
theorem v532660223 : checked 28 532660223 = true := join 28 532660223 (by decide +kernel) v1065320446 v1065320447
theorem v266330111 : checked 27 266330111 = true := join 27 266330111 (by decide +kernel) v532660222 v532660223
theorem v133165055 : checked 26 133165055 = true := join 26 133165055 (by decide +kernel) v266330110 v266330111
theorem v66582527 : checked 25 66582527 = true := join 25 66582527 (by decide +kernel) v133165054 v133165055
theorem v33291263 : checked 24 33291263 = true := join 24 33291263 (by decide +kernel) v66582526 v66582527
theorem v16645631 : checked 23 16645631 = true := join 23 16645631 (by decide +kernel) v33291262 v33291263
theorem v8322815 : checked 22 8322815 = true := join 22 8322815 (by decide +kernel) v16645630 v16645631
theorem v4161407 : checked 21 4161407 = true := join 21 4161407 (by decide +kernel) v8322814 v8322815
theorem v2080703 : checked 20 2080703 = true := join 20 2080703 (by decide +kernel) v4161406 v4161407
theorem v1040351 : checked 19 1040351 = true := join 19 1040351 (by decide +kernel) v2080702 v2080703
theorem v520175 : checked 18 520175 = true := join 18 520175 (by decide +kernel) v1040350 v1040351
theorem v260087 : checked 17 260087 = true := join 17 260087 (by decide +kernel) v520174 v520175
theorem v130043 : checked 16 130043 = true := join 16 130043 (by decide +kernel) v260086 v260087
theorem v65021 : checked 15 65021 = true := join 15 65021 (by decide +kernel) v130042 v130043
theorem v32510 : checked 14 32510 = true := join 14 32510 (by decide +kernel) v65020 v65021

end Erdos789
