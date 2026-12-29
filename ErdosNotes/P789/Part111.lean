import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v65404 : checked 15 65404 = true := by decide +kernel
theorem v130810 : checked 16 130810 = true := by decide +kernel
theorem v261622 : checked 17 261622 = true := by decide +kernel
theorem v523246 : checked 18 523246 = true := by decide +kernel
theorem v1046494 : checked 19 1046494 = true := by decide +kernel
theorem v2092990 : checked 20 2092990 = true := by decide +kernel
theorem v4185982 : checked 21 4185982 = true := by decide +kernel
theorem v8371966 : checked 22 8371966 = true := by decide +kernel
theorem v16743934 : checked 23 16743934 = true := by decide +kernel
theorem v33487870 : checked 24 33487870 = true := by decide +kernel
theorem v66975742 : checked 25 66975742 = true := by decide +kernel
theorem v133951486 : checked 26 133951486 = true := by decide +kernel
theorem v267902974 : checked 27 267902974 = true := by decide +kernel
theorem v535805950 : checked 28 535805950 = true := by decide +kernel
theorem v1071611902 : checked 29 1071611902 = true := by decide +kernel
theorem v2143223806 : checked 30 2143223806 = true := by decide +kernel
theorem v4286447614 : checked 31 4286447614 = true := by decide +kernel
theorem v8572895230 : checked 32 8572895230 = true := by decide +kernel
theorem v17145790462 : checked 33 17145790462 = true := by decide +kernel
theorem v34291580926 : checked 34 34291580926 = true := by decide +kernel
theorem v68583161854 : checked 35 68583161854 = true := by decide +kernel
theorem v137166323710 : checked 36 137166323710 = true := by decide +kernel
theorem v274332647422 : checked 37 274332647422 = true := by decide +kernel
theorem v548665294846 : checked 38 548665294846 = true := by decide +kernel
theorem v1097330589694 : checked 39 1097330589694 = true := by decide +kernel
theorem v2194661179390 : checked 40 2194661179390 = true := by decide +kernel
theorem v4389322358782 : checked 41 4389322358782 = true := by decide +kernel
theorem v4389322358783 : checked 41 4389322358783 = true := by decide +kernel
theorem v2194661179391 : checked 40 2194661179391 = true := join 40 2194661179391 (by decide +kernel) v4389322358782 v4389322358783
theorem v1097330589695 : checked 39 1097330589695 = true := join 39 1097330589695 (by decide +kernel) v2194661179390 v2194661179391
theorem v548665294847 : checked 38 548665294847 = true := join 38 548665294847 (by decide +kernel) v1097330589694 v1097330589695
theorem v274332647423 : checked 37 274332647423 = true := join 37 274332647423 (by decide +kernel) v548665294846 v548665294847
theorem v137166323711 : checked 36 137166323711 = true := join 36 137166323711 (by decide +kernel) v274332647422 v274332647423
theorem v68583161855 : checked 35 68583161855 = true := join 35 68583161855 (by decide +kernel) v137166323710 v137166323711
theorem v34291580927 : checked 34 34291580927 = true := join 34 34291580927 (by decide +kernel) v68583161854 v68583161855
theorem v17145790463 : checked 33 17145790463 = true := join 33 17145790463 (by decide +kernel) v34291580926 v34291580927
theorem v8572895231 : checked 32 8572895231 = true := join 32 8572895231 (by decide +kernel) v17145790462 v17145790463
theorem v4286447615 : checked 31 4286447615 = true := join 31 4286447615 (by decide +kernel) v8572895230 v8572895231
theorem v2143223807 : checked 30 2143223807 = true := join 30 2143223807 (by decide +kernel) v4286447614 v4286447615
theorem v1071611903 : checked 29 1071611903 = true := join 29 1071611903 (by decide +kernel) v2143223806 v2143223807
theorem v535805951 : checked 28 535805951 = true := join 28 535805951 (by decide +kernel) v1071611902 v1071611903
theorem v267902975 : checked 27 267902975 = true := join 27 267902975 (by decide +kernel) v535805950 v535805951
theorem v133951487 : checked 26 133951487 = true := join 26 133951487 (by decide +kernel) v267902974 v267902975
theorem v66975743 : checked 25 66975743 = true := join 25 66975743 (by decide +kernel) v133951486 v133951487
theorem v33487871 : checked 24 33487871 = true := join 24 33487871 (by decide +kernel) v66975742 v66975743
theorem v16743935 : checked 23 16743935 = true := join 23 16743935 (by decide +kernel) v33487870 v33487871
theorem v8371967 : checked 22 8371967 = true := join 22 8371967 (by decide +kernel) v16743934 v16743935
theorem v4185983 : checked 21 4185983 = true := join 21 4185983 (by decide +kernel) v8371966 v8371967
theorem v2092991 : checked 20 2092991 = true := join 20 2092991 (by decide +kernel) v4185982 v4185983
theorem v1046495 : checked 19 1046495 = true := join 19 1046495 (by decide +kernel) v2092990 v2092991
theorem v523247 : checked 18 523247 = true := join 18 523247 (by decide +kernel) v1046494 v1046495
theorem v261623 : checked 17 261623 = true := join 17 261623 (by decide +kernel) v523246 v523247
theorem v130811 : checked 16 130811 = true := join 16 130811 (by decide +kernel) v261622 v261623
theorem v65405 : checked 15 65405 = true := join 15 65405 (by decide +kernel) v130810 v130811
theorem v32702 : checked 14 32702 = true := join 14 32702 (by decide +kernel) v65404 v65405
theorem v130812 : checked 16 130812 = true := by decide +kernel
theorem v261626 : checked 17 261626 = true := by decide +kernel
theorem v523254 : checked 18 523254 = true := by decide +kernel
theorem v1046510 : checked 19 1046510 = true := by decide +kernel
theorem v2093022 : checked 20 2093022 = true := by decide +kernel
theorem v4186046 : checked 21 4186046 = true := by decide +kernel
theorem v8372094 : checked 22 8372094 = true := by decide +kernel
theorem v16744190 : checked 23 16744190 = true := by decide +kernel
theorem v33488382 : checked 24 33488382 = true := by decide +kernel
theorem v66976766 : checked 25 66976766 = true := by decide +kernel
theorem v133953534 : checked 26 133953534 = true := by decide +kernel
theorem v267907070 : checked 27 267907070 = true := by decide +kernel
theorem v535814142 : checked 28 535814142 = true := by decide +kernel
theorem v1071628286 : checked 29 1071628286 = true := by decide +kernel
theorem v2143256574 : checked 30 2143256574 = true := by decide +kernel
theorem v4286513150 : checked 31 4286513150 = true := by decide +kernel
theorem v8573026302 : checked 32 8573026302 = true := by decide +kernel
theorem v17146052606 : checked 33 17146052606 = true := by decide +kernel
theorem v34292105214 : checked 34 34292105214 = true := by decide +kernel
theorem v68584210430 : checked 35 68584210430 = true := by decide +kernel
theorem v137168420862 : checked 36 137168420862 = true := by decide +kernel
theorem v274336841726 : checked 37 274336841726 = true := by decide +kernel
theorem v548673683454 : checked 38 548673683454 = true := by decide +kernel
theorem v1097347366910 : checked 39 1097347366910 = true := by decide +kernel
theorem v2194694733822 : checked 40 2194694733822 = true := by decide +kernel
theorem v2194694733823 : checked 40 2194694733823 = true := by decide +kernel
theorem v1097347366911 : checked 39 1097347366911 = true := join 39 1097347366911 (by decide +kernel) v2194694733822 v2194694733823
theorem v548673683455 : checked 38 548673683455 = true := join 38 548673683455 (by decide +kernel) v1097347366910 v1097347366911
theorem v274336841727 : checked 37 274336841727 = true := join 37 274336841727 (by decide +kernel) v548673683454 v548673683455
theorem v137168420863 : checked 36 137168420863 = true := join 36 137168420863 (by decide +kernel) v274336841726 v274336841727
theorem v68584210431 : checked 35 68584210431 = true := join 35 68584210431 (by decide +kernel) v137168420862 v137168420863
theorem v34292105215 : checked 34 34292105215 = true := join 34 34292105215 (by decide +kernel) v68584210430 v68584210431
theorem v17146052607 : checked 33 17146052607 = true := join 33 17146052607 (by decide +kernel) v34292105214 v34292105215
theorem v8573026303 : checked 32 8573026303 = true := join 32 8573026303 (by decide +kernel) v17146052606 v17146052607
theorem v4286513151 : checked 31 4286513151 = true := join 31 4286513151 (by decide +kernel) v8573026302 v8573026303
theorem v2143256575 : checked 30 2143256575 = true := join 30 2143256575 (by decide +kernel) v4286513150 v4286513151
theorem v1071628287 : checked 29 1071628287 = true := join 29 1071628287 (by decide +kernel) v2143256574 v2143256575
theorem v535814143 : checked 28 535814143 = true := join 28 535814143 (by decide +kernel) v1071628286 v1071628287
theorem v267907071 : checked 27 267907071 = true := join 27 267907071 (by decide +kernel) v535814142 v535814143
theorem v133953535 : checked 26 133953535 = true := join 26 133953535 (by decide +kernel) v267907070 v267907071
theorem v66976767 : checked 25 66976767 = true := join 25 66976767 (by decide +kernel) v133953534 v133953535
theorem v33488383 : checked 24 33488383 = true := join 24 33488383 (by decide +kernel) v66976766 v66976767
theorem v16744191 : checked 23 16744191 = true := join 23 16744191 (by decide +kernel) v33488382 v33488383
theorem v8372095 : checked 22 8372095 = true := join 22 8372095 (by decide +kernel) v16744190 v16744191
theorem v4186047 : checked 21 4186047 = true := join 21 4186047 (by decide +kernel) v8372094 v8372095
theorem v2093023 : checked 20 2093023 = true := join 20 2093023 (by decide +kernel) v4186046 v4186047
theorem v1046511 : checked 19 1046511 = true := join 19 1046511 (by decide +kernel) v2093022 v2093023
theorem v523255 : checked 18 523255 = true := join 18 523255 (by decide +kernel) v1046510 v1046511
theorem v261627 : checked 17 261627 = true := join 17 261627 (by decide +kernel) v523254 v523255
theorem v130813 : checked 16 130813 = true := join 16 130813 (by decide +kernel) v261626 v261627
theorem v65406 : checked 15 65406 = true := join 15 65406 (by decide +kernel) v130812 v130813
theorem v261628 : checked 17 261628 = true := by decide +kernel
theorem v523258 : checked 18 523258 = true := by decide +kernel
theorem v1046518 : checked 19 1046518 = true := by decide +kernel
theorem v2093038 : checked 20 2093038 = true := by decide +kernel
theorem v4186078 : checked 21 4186078 = true := by decide +kernel
theorem v8372158 : checked 22 8372158 = true := by decide +kernel
theorem v16744318 : checked 23 16744318 = true := by decide +kernel
theorem v33488638 : checked 24 33488638 = true := by decide +kernel
theorem v66977278 : checked 25 66977278 = true := by decide +kernel
theorem v133954558 : checked 26 133954558 = true := by decide +kernel
theorem v267909118 : checked 27 267909118 = true := by decide +kernel
theorem v535818238 : checked 28 535818238 = true := by decide +kernel
theorem v1071636478 : checked 29 1071636478 = true := by decide +kernel
theorem v2143272958 : checked 30 2143272958 = true := by decide +kernel
theorem v4286545918 : checked 31 4286545918 = true := by decide +kernel
theorem v8573091838 : checked 32 8573091838 = true := by decide +kernel
theorem v17146183678 : checked 33 17146183678 = true := by decide +kernel
theorem v34292367358 : checked 34 34292367358 = true := by decide +kernel
theorem v68584734718 : checked 35 68584734718 = true := by decide +kernel
theorem v137169469438 : checked 36 137169469438 = true := by decide +kernel
theorem v274338938878 : checked 37 274338938878 = true := by decide +kernel
theorem v548677877758 : checked 38 548677877758 = true := by decide +kernel
theorem v1097355755518 : checked 39 1097355755518 = true := by decide +kernel
theorem v2194711511038 : checked 40 2194711511038 = true := by decide +kernel
theorem v2194711511039 : checked 40 2194711511039 = true := by decide +kernel
theorem v1097355755519 : checked 39 1097355755519 = true := join 39 1097355755519 (by decide +kernel) v2194711511038 v2194711511039
theorem v548677877759 : checked 38 548677877759 = true := join 38 548677877759 (by decide +kernel) v1097355755518 v1097355755519
theorem v274338938879 : checked 37 274338938879 = true := join 37 274338938879 (by decide +kernel) v548677877758 v548677877759
theorem v137169469439 : checked 36 137169469439 = true := join 36 137169469439 (by decide +kernel) v274338938878 v274338938879
theorem v68584734719 : checked 35 68584734719 = true := join 35 68584734719 (by decide +kernel) v137169469438 v137169469439
theorem v34292367359 : checked 34 34292367359 = true := join 34 34292367359 (by decide +kernel) v68584734718 v68584734719
theorem v17146183679 : checked 33 17146183679 = true := join 33 17146183679 (by decide +kernel) v34292367358 v34292367359
theorem v8573091839 : checked 32 8573091839 = true := join 32 8573091839 (by decide +kernel) v17146183678 v17146183679
theorem v4286545919 : checked 31 4286545919 = true := join 31 4286545919 (by decide +kernel) v8573091838 v8573091839
theorem v2143272959 : checked 30 2143272959 = true := join 30 2143272959 (by decide +kernel) v4286545918 v4286545919
theorem v1071636479 : checked 29 1071636479 = true := join 29 1071636479 (by decide +kernel) v2143272958 v2143272959
theorem v535818239 : checked 28 535818239 = true := join 28 535818239 (by decide +kernel) v1071636478 v1071636479
theorem v267909119 : checked 27 267909119 = true := join 27 267909119 (by decide +kernel) v535818238 v535818239
theorem v133954559 : checked 26 133954559 = true := join 26 133954559 (by decide +kernel) v267909118 v267909119
theorem v66977279 : checked 25 66977279 = true := join 25 66977279 (by decide +kernel) v133954558 v133954559
theorem v33488639 : checked 24 33488639 = true := join 24 33488639 (by decide +kernel) v66977278 v66977279
theorem v16744319 : checked 23 16744319 = true := join 23 16744319 (by decide +kernel) v33488638 v33488639
theorem v8372159 : checked 22 8372159 = true := join 22 8372159 (by decide +kernel) v16744318 v16744319
theorem v4186079 : checked 21 4186079 = true := join 21 4186079 (by decide +kernel) v8372158 v8372159
theorem v2093039 : checked 20 2093039 = true := join 20 2093039 (by decide +kernel) v4186078 v4186079
theorem v1046519 : checked 19 1046519 = true := join 19 1046519 (by decide +kernel) v2093038 v2093039
theorem v523259 : checked 18 523259 = true := join 18 523259 (by decide +kernel) v1046518 v1046519
theorem v261629 : checked 17 261629 = true := join 17 261629 (by decide +kernel) v523258 v523259
theorem v130814 : checked 16 130814 = true := join 16 130814 (by decide +kernel) v261628 v261629
theorem v523260 : checked 18 523260 = true := by decide +kernel
theorem v1046522 : checked 19 1046522 = true := by decide +kernel
theorem v2093046 : checked 20 2093046 = true := by decide +kernel
theorem v4186094 : checked 21 4186094 = true := by decide +kernel
theorem v8372190 : checked 22 8372190 = true := by decide +kernel
theorem v16744382 : checked 23 16744382 = true := by decide +kernel
theorem v33488766 : checked 24 33488766 = true := by decide +kernel
theorem v66977534 : checked 25 66977534 = true := by decide +kernel
theorem v133955070 : checked 26 133955070 = true := by decide +kernel
theorem v267910142 : checked 27 267910142 = true := by decide +kernel
theorem v535820286 : checked 28 535820286 = true := by decide +kernel
theorem v1071640574 : checked 29 1071640574 = true := by decide +kernel
theorem v2143281150 : checked 30 2143281150 = true := by decide +kernel
theorem v4286562302 : checked 31 4286562302 = true := by decide +kernel
theorem v8573124606 : checked 32 8573124606 = true := by decide +kernel
theorem v17146249214 : checked 33 17146249214 = true := by decide +kernel
theorem v34292498430 : checked 34 34292498430 = true := by decide +kernel
theorem v68584996862 : checked 35 68584996862 = true := by decide +kernel
theorem v137169993726 : checked 36 137169993726 = true := by decide +kernel
theorem v274339987454 : checked 37 274339987454 = true := by decide +kernel
theorem v548679974910 : checked 38 548679974910 = true := by decide +kernel
theorem v1097359949822 : checked 39 1097359949822 = true := by decide +kernel
theorem v2194719899646 : checked 40 2194719899646 = true := by decide +kernel
theorem v4389439799294 : checked 41 4389439799294 = true := by decide +kernel
theorem v8778879598590 : checked 42 8778879598590 = true := by decide +kernel
theorem v8778879598591 : checked 42 8778879598591 = true := by decide +kernel
theorem v4389439799295 : checked 41 4389439799295 = true := join 41 4389439799295 (by decide +kernel) v8778879598590 v8778879598591
theorem v2194719899647 : checked 40 2194719899647 = true := join 40 2194719899647 (by decide +kernel) v4389439799294 v4389439799295
theorem v1097359949823 : checked 39 1097359949823 = true := join 39 1097359949823 (by decide +kernel) v2194719899646 v2194719899647
theorem v548679974911 : checked 38 548679974911 = true := join 38 548679974911 (by decide +kernel) v1097359949822 v1097359949823
theorem v274339987455 : checked 37 274339987455 = true := join 37 274339987455 (by decide +kernel) v548679974910 v548679974911
theorem v137169993727 : checked 36 137169993727 = true := join 36 137169993727 (by decide +kernel) v274339987454 v274339987455
theorem v68584996863 : checked 35 68584996863 = true := join 35 68584996863 (by decide +kernel) v137169993726 v137169993727
theorem v34292498431 : checked 34 34292498431 = true := join 34 34292498431 (by decide +kernel) v68584996862 v68584996863
theorem v17146249215 : checked 33 17146249215 = true := join 33 17146249215 (by decide +kernel) v34292498430 v34292498431
theorem v8573124607 : checked 32 8573124607 = true := join 32 8573124607 (by decide +kernel) v17146249214 v17146249215
theorem v4286562303 : checked 31 4286562303 = true := join 31 4286562303 (by decide +kernel) v8573124606 v8573124607
theorem v2143281151 : checked 30 2143281151 = true := join 30 2143281151 (by decide +kernel) v4286562302 v4286562303
theorem v1071640575 : checked 29 1071640575 = true := join 29 1071640575 (by decide +kernel) v2143281150 v2143281151
theorem v535820287 : checked 28 535820287 = true := join 28 535820287 (by decide +kernel) v1071640574 v1071640575
theorem v267910143 : checked 27 267910143 = true := join 27 267910143 (by decide +kernel) v535820286 v535820287
theorem v133955071 : checked 26 133955071 = true := join 26 133955071 (by decide +kernel) v267910142 v267910143
theorem v66977535 : checked 25 66977535 = true := join 25 66977535 (by decide +kernel) v133955070 v133955071
theorem v33488767 : checked 24 33488767 = true := join 24 33488767 (by decide +kernel) v66977534 v66977535
theorem v16744383 : checked 23 16744383 = true := join 23 16744383 (by decide +kernel) v33488766 v33488767
theorem v8372191 : checked 22 8372191 = true := join 22 8372191 (by decide +kernel) v16744382 v16744383
theorem v4186095 : checked 21 4186095 = true := join 21 4186095 (by decide +kernel) v8372190 v8372191
theorem v2093047 : checked 20 2093047 = true := join 20 2093047 (by decide +kernel) v4186094 v4186095
theorem v1046523 : checked 19 1046523 = true := join 19 1046523 (by decide +kernel) v2093046 v2093047
theorem v523261 : checked 18 523261 = true := join 18 523261 (by decide +kernel) v1046522 v1046523
theorem v261630 : checked 17 261630 = true := join 17 261630 (by decide +kernel) v523260 v523261
theorem v1046524 : checked 19 1046524 = true := by decide +kernel
theorem v2093050 : checked 20 2093050 = true := by decide +kernel
theorem v4186102 : checked 21 4186102 = true := by decide +kernel
theorem v8372206 : checked 22 8372206 = true := by decide +kernel
theorem v16744414 : checked 23 16744414 = true := by decide +kernel
theorem v33488830 : checked 24 33488830 = true := by decide +kernel
theorem v66977662 : checked 25 66977662 = true := by decide +kernel
theorem v133955326 : checked 26 133955326 = true := by decide +kernel
theorem v267910654 : checked 27 267910654 = true := by decide +kernel
theorem v535821310 : checked 28 535821310 = true := by decide +kernel
theorem v1071642622 : checked 29 1071642622 = true := by decide +kernel
theorem v2143285246 : checked 30 2143285246 = true := by decide +kernel
theorem v4286570494 : checked 31 4286570494 = true := by decide +kernel
theorem v8573140990 : checked 32 8573140990 = true := by decide +kernel
theorem v17146281982 : checked 33 17146281982 = true := by decide +kernel
theorem v34292563966 : checked 34 34292563966 = true := by decide +kernel
theorem v68585127934 : checked 35 68585127934 = true := by decide +kernel
theorem v137170255870 : checked 36 137170255870 = true := by decide +kernel
theorem v274340511742 : checked 37 274340511742 = true := by decide +kernel
theorem v548681023486 : checked 38 548681023486 = true := by decide +kernel
theorem v1097362046974 : checked 39 1097362046974 = true := by decide +kernel
theorem v2194724093950 : checked 40 2194724093950 = true := by decide +kernel
theorem v4389448187902 : checked 41 4389448187902 = true := by decide +kernel
theorem v8778896375806 : checked 42 8778896375806 = true := by decide +kernel
theorem v8778896375807 : checked 42 8778896375807 = true := by decide +kernel
theorem v4389448187903 : checked 41 4389448187903 = true := join 41 4389448187903 (by decide +kernel) v8778896375806 v8778896375807
theorem v2194724093951 : checked 40 2194724093951 = true := join 40 2194724093951 (by decide +kernel) v4389448187902 v4389448187903
theorem v1097362046975 : checked 39 1097362046975 = true := join 39 1097362046975 (by decide +kernel) v2194724093950 v2194724093951
theorem v548681023487 : checked 38 548681023487 = true := join 38 548681023487 (by decide +kernel) v1097362046974 v1097362046975
theorem v274340511743 : checked 37 274340511743 = true := join 37 274340511743 (by decide +kernel) v548681023486 v548681023487
theorem v137170255871 : checked 36 137170255871 = true := join 36 137170255871 (by decide +kernel) v274340511742 v274340511743
theorem v68585127935 : checked 35 68585127935 = true := join 35 68585127935 (by decide +kernel) v137170255870 v137170255871
theorem v34292563967 : checked 34 34292563967 = true := join 34 34292563967 (by decide +kernel) v68585127934 v68585127935
theorem v17146281983 : checked 33 17146281983 = true := join 33 17146281983 (by decide +kernel) v34292563966 v34292563967
theorem v8573140991 : checked 32 8573140991 = true := join 32 8573140991 (by decide +kernel) v17146281982 v17146281983
theorem v4286570495 : checked 31 4286570495 = true := join 31 4286570495 (by decide +kernel) v8573140990 v8573140991
theorem v2143285247 : checked 30 2143285247 = true := join 30 2143285247 (by decide +kernel) v4286570494 v4286570495
theorem v1071642623 : checked 29 1071642623 = true := join 29 1071642623 (by decide +kernel) v2143285246 v2143285247
theorem v535821311 : checked 28 535821311 = true := join 28 535821311 (by decide +kernel) v1071642622 v1071642623
theorem v267910655 : checked 27 267910655 = true := join 27 267910655 (by decide +kernel) v535821310 v535821311
theorem v133955327 : checked 26 133955327 = true := join 26 133955327 (by decide +kernel) v267910654 v267910655
theorem v66977663 : checked 25 66977663 = true := join 25 66977663 (by decide +kernel) v133955326 v133955327
theorem v33488831 : checked 24 33488831 = true := join 24 33488831 (by decide +kernel) v66977662 v66977663
theorem v16744415 : checked 23 16744415 = true := join 23 16744415 (by decide +kernel) v33488830 v33488831
theorem v8372207 : checked 22 8372207 = true := join 22 8372207 (by decide +kernel) v16744414 v16744415
theorem v4186103 : checked 21 4186103 = true := join 21 4186103 (by decide +kernel) v8372206 v8372207
theorem v2093051 : checked 20 2093051 = true := join 20 2093051 (by decide +kernel) v4186102 v4186103
theorem v1046525 : checked 19 1046525 = true := join 19 1046525 (by decide +kernel) v2093050 v2093051
theorem v523262 : checked 18 523262 = true := join 18 523262 (by decide +kernel) v1046524 v1046525

end Erdos789
