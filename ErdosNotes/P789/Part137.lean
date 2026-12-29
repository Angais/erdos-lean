import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v536862716 : checked 28 536862716 = true := by decide +kernel
theorem v1073725434 : checked 29 1073725434 = true := by decide +kernel
theorem v2147450870 : checked 30 2147450870 = true := by decide +kernel
theorem v4294901742 : checked 31 4294901742 = true := by decide +kernel
theorem v8589803486 : checked 32 8589803486 = true := by decide +kernel
theorem v17179606974 : checked 33 17179606974 = true := by decide +kernel
theorem v34359213950 : checked 34 34359213950 = true := by decide +kernel
theorem v68718427902 : checked 35 68718427902 = true := by decide +kernel
theorem v137436855806 : checked 36 137436855806 = true := by decide +kernel
theorem v274873711614 : checked 37 274873711614 = true := by decide +kernel
theorem v549747423230 : checked 38 549747423230 = true := by decide +kernel
theorem v1099494846462 : checked 39 1099494846462 = true := by decide +kernel
theorem v2198989692926 : checked 40 2198989692926 = true := by decide +kernel
theorem v2198989692927 : checked 40 2198989692927 = true := by decide +kernel
theorem v1099494846463 : checked 39 1099494846463 = true := join 39 1099494846463 (by decide +kernel) v2198989692926 v2198989692927
theorem v549747423231 : checked 38 549747423231 = true := join 38 549747423231 (by decide +kernel) v1099494846462 v1099494846463
theorem v274873711615 : checked 37 274873711615 = true := join 37 274873711615 (by decide +kernel) v549747423230 v549747423231
theorem v137436855807 : checked 36 137436855807 = true := join 36 137436855807 (by decide +kernel) v274873711614 v274873711615
theorem v68718427903 : checked 35 68718427903 = true := join 35 68718427903 (by decide +kernel) v137436855806 v137436855807
theorem v34359213951 : checked 34 34359213951 = true := join 34 34359213951 (by decide +kernel) v68718427902 v68718427903
theorem v17179606975 : checked 33 17179606975 = true := join 33 17179606975 (by decide +kernel) v34359213950 v34359213951
theorem v8589803487 : checked 32 8589803487 = true := join 32 8589803487 (by decide +kernel) v17179606974 v17179606975
theorem v4294901743 : checked 31 4294901743 = true := join 31 4294901743 (by decide +kernel) v8589803486 v8589803487
theorem v2147450871 : checked 30 2147450871 = true := join 30 2147450871 (by decide +kernel) v4294901742 v4294901743
theorem v1073725435 : checked 29 1073725435 = true := join 29 1073725435 (by decide +kernel) v2147450870 v2147450871
theorem v536862717 : checked 28 536862717 = true := join 28 536862717 (by decide +kernel) v1073725434 v1073725435
theorem v268431358 : checked 27 268431358 = true := join 27 268431358 (by decide +kernel) v536862716 v536862717
theorem v1073725436 : checked 29 1073725436 = true := by decide +kernel
theorem v2147450874 : checked 30 2147450874 = true := by decide +kernel
theorem v4294901750 : checked 31 4294901750 = true := by decide +kernel
theorem v8589803502 : checked 32 8589803502 = true := by decide +kernel
theorem v17179607006 : checked 33 17179607006 = true := by decide +kernel
theorem v34359214014 : checked 34 34359214014 = true := by decide +kernel
theorem v68718428030 : checked 35 68718428030 = true := by decide +kernel
theorem v137436856062 : checked 36 137436856062 = true := by decide +kernel
theorem v274873712126 : checked 37 274873712126 = true := by decide +kernel
theorem v549747424254 : checked 38 549747424254 = true := by decide +kernel
theorem v1099494848510 : checked 39 1099494848510 = true := by decide +kernel
theorem v2198989697022 : checked 40 2198989697022 = true := by decide +kernel
theorem v4397979394046 : checked 41 4397979394046 = true := by decide +kernel
theorem v4397979394047 : checked 41 4397979394047 = true := by decide +kernel
theorem v2198989697023 : checked 40 2198989697023 = true := join 40 2198989697023 (by decide +kernel) v4397979394046 v4397979394047
theorem v1099494848511 : checked 39 1099494848511 = true := join 39 1099494848511 (by decide +kernel) v2198989697022 v2198989697023
theorem v549747424255 : checked 38 549747424255 = true := join 38 549747424255 (by decide +kernel) v1099494848510 v1099494848511
theorem v274873712127 : checked 37 274873712127 = true := join 37 274873712127 (by decide +kernel) v549747424254 v549747424255
theorem v137436856063 : checked 36 137436856063 = true := join 36 137436856063 (by decide +kernel) v274873712126 v274873712127
theorem v68718428031 : checked 35 68718428031 = true := join 35 68718428031 (by decide +kernel) v137436856062 v137436856063
theorem v34359214015 : checked 34 34359214015 = true := join 34 34359214015 (by decide +kernel) v68718428030 v68718428031
theorem v17179607007 : checked 33 17179607007 = true := join 33 17179607007 (by decide +kernel) v34359214014 v34359214015
theorem v8589803503 : checked 32 8589803503 = true := join 32 8589803503 (by decide +kernel) v17179607006 v17179607007
theorem v4294901751 : checked 31 4294901751 = true := join 31 4294901751 (by decide +kernel) v8589803502 v8589803503
theorem v2147450875 : checked 30 2147450875 = true := join 30 2147450875 (by decide +kernel) v4294901750 v4294901751
theorem v1073725437 : checked 29 1073725437 = true := join 29 1073725437 (by decide +kernel) v2147450874 v2147450875
theorem v536862718 : checked 28 536862718 = true := join 28 536862718 (by decide +kernel) v1073725436 v1073725437
theorem v2147450876 : checked 30 2147450876 = true := by decide +kernel
theorem v4294901754 : checked 31 4294901754 = true := by decide +kernel
theorem v8589803510 : checked 32 8589803510 = true := by decide +kernel
theorem v17179607022 : checked 33 17179607022 = true := by decide +kernel
theorem v34359214046 : checked 34 34359214046 = true := by decide +kernel
theorem v68718428094 : checked 35 68718428094 = true := by decide +kernel
theorem v137436856190 : checked 36 137436856190 = true := by decide +kernel
theorem v274873712382 : checked 37 274873712382 = true := by decide +kernel
theorem v549747424766 : checked 38 549747424766 = true := by decide +kernel
theorem v1099494849534 : checked 39 1099494849534 = true := by decide +kernel
theorem v2198989699070 : checked 40 2198989699070 = true := by decide +kernel
theorem v4397979398142 : checked 41 4397979398142 = true := by decide +kernel
theorem v8795958796286 : checked 42 8795958796286 = true := by decide +kernel
theorem v8795958796287 : checked 42 8795958796287 = true := by decide +kernel
theorem v4397979398143 : checked 41 4397979398143 = true := join 41 4397979398143 (by decide +kernel) v8795958796286 v8795958796287
theorem v2198989699071 : checked 40 2198989699071 = true := join 40 2198989699071 (by decide +kernel) v4397979398142 v4397979398143
theorem v1099494849535 : checked 39 1099494849535 = true := join 39 1099494849535 (by decide +kernel) v2198989699070 v2198989699071
theorem v549747424767 : checked 38 549747424767 = true := join 38 549747424767 (by decide +kernel) v1099494849534 v1099494849535
theorem v274873712383 : checked 37 274873712383 = true := join 37 274873712383 (by decide +kernel) v549747424766 v549747424767
theorem v137436856191 : checked 36 137436856191 = true := join 36 137436856191 (by decide +kernel) v274873712382 v274873712383
theorem v68718428095 : checked 35 68718428095 = true := join 35 68718428095 (by decide +kernel) v137436856190 v137436856191
theorem v34359214047 : checked 34 34359214047 = true := join 34 34359214047 (by decide +kernel) v68718428094 v68718428095
theorem v17179607023 : checked 33 17179607023 = true := join 33 17179607023 (by decide +kernel) v34359214046 v34359214047
theorem v8589803511 : checked 32 8589803511 = true := join 32 8589803511 (by decide +kernel) v17179607022 v17179607023
theorem v4294901755 : checked 31 4294901755 = true := join 31 4294901755 (by decide +kernel) v8589803510 v8589803511
theorem v2147450877 : checked 30 2147450877 = true := join 30 2147450877 (by decide +kernel) v4294901754 v4294901755
theorem v1073725438 : checked 29 1073725438 = true := join 29 1073725438 (by decide +kernel) v2147450876 v2147450877
theorem v4294901756 : checked 31 4294901756 = true := by decide +kernel
theorem v8589803514 : checked 32 8589803514 = true := by decide +kernel
theorem v17179607030 : checked 33 17179607030 = true := by decide +kernel
theorem v34359214062 : checked 34 34359214062 = true := by decide +kernel
theorem v68718428126 : checked 35 68718428126 = true := by decide +kernel
theorem v137436856254 : checked 36 137436856254 = true := by decide +kernel
theorem v274873712510 : checked 37 274873712510 = true := by decide +kernel
theorem v274873712511 : checked 37 274873712511 = true := by decide +kernel
theorem v137436856255 : checked 36 137436856255 = true := join 36 137436856255 (by decide +kernel) v274873712510 v274873712511
theorem v68718428127 : checked 35 68718428127 = true := join 35 68718428127 (by decide +kernel) v137436856254 v137436856255
theorem v34359214063 : checked 34 34359214063 = true := join 34 34359214063 (by decide +kernel) v68718428126 v68718428127
theorem v17179607031 : checked 33 17179607031 = true := join 33 17179607031 (by decide +kernel) v34359214062 v34359214063
theorem v8589803515 : checked 32 8589803515 = true := join 32 8589803515 (by decide +kernel) v17179607030 v17179607031
theorem v4294901757 : checked 31 4294901757 = true := join 31 4294901757 (by decide +kernel) v8589803514 v8589803515
theorem v2147450878 : checked 30 2147450878 = true := join 30 2147450878 (by decide +kernel) v4294901756 v4294901757
theorem v8589803516 : checked 32 8589803516 = true := by decide +kernel
theorem v17179607034 : checked 33 17179607034 = true := by decide +kernel
theorem v34359214070 : checked 34 34359214070 = true := by decide +kernel
theorem v68718428142 : checked 35 68718428142 = true := by decide +kernel
theorem v137436856286 : checked 36 137436856286 = true := by decide +kernel
theorem v274873712574 : checked 37 274873712574 = true := by decide +kernel
theorem v549747425150 : checked 38 549747425150 = true := by decide +kernel
theorem v1099494850302 : checked 39 1099494850302 = true := by decide +kernel
theorem v2198989700606 : checked 40 2198989700606 = true := by decide +kernel
theorem v2198989700607 : checked 40 2198989700607 = true := by decide +kernel
theorem v1099494850303 : checked 39 1099494850303 = true := join 39 1099494850303 (by decide +kernel) v2198989700606 v2198989700607
theorem v549747425151 : checked 38 549747425151 = true := join 38 549747425151 (by decide +kernel) v1099494850302 v1099494850303
theorem v274873712575 : checked 37 274873712575 = true := join 37 274873712575 (by decide +kernel) v549747425150 v549747425151
theorem v137436856287 : checked 36 137436856287 = true := join 36 137436856287 (by decide +kernel) v274873712574 v274873712575
theorem v68718428143 : checked 35 68718428143 = true := join 35 68718428143 (by decide +kernel) v137436856286 v137436856287
theorem v34359214071 : checked 34 34359214071 = true := join 34 34359214071 (by decide +kernel) v68718428142 v68718428143
theorem v17179607035 : checked 33 17179607035 = true := join 33 17179607035 (by decide +kernel) v34359214070 v34359214071
theorem v8589803517 : checked 32 8589803517 = true := join 32 8589803517 (by decide +kernel) v17179607034 v17179607035
theorem v4294901758 : checked 31 4294901758 = true := join 31 4294901758 (by decide +kernel) v8589803516 v8589803517
theorem v17179607036 : checked 33 17179607036 = true := by decide +kernel
theorem v34359214074 : checked 34 34359214074 = true := by decide +kernel
theorem v68718428150 : checked 35 68718428150 = true := by decide +kernel
theorem v137436856302 : checked 36 137436856302 = true := by decide +kernel
theorem v274873712606 : checked 37 274873712606 = true := by decide +kernel
theorem v549747425214 : checked 38 549747425214 = true := by decide +kernel
theorem v1099494850430 : checked 39 1099494850430 = true := by decide +kernel
theorem v2198989700862 : checked 40 2198989700862 = true := by decide +kernel
theorem v2198989700863 : checked 40 2198989700863 = true := by decide +kernel
theorem v1099494850431 : checked 39 1099494850431 = true := join 39 1099494850431 (by decide +kernel) v2198989700862 v2198989700863
theorem v549747425215 : checked 38 549747425215 = true := join 38 549747425215 (by decide +kernel) v1099494850430 v1099494850431
theorem v274873712607 : checked 37 274873712607 = true := join 37 274873712607 (by decide +kernel) v549747425214 v549747425215
theorem v137436856303 : checked 36 137436856303 = true := join 36 137436856303 (by decide +kernel) v274873712606 v274873712607
theorem v68718428151 : checked 35 68718428151 = true := join 35 68718428151 (by decide +kernel) v137436856302 v137436856303
theorem v34359214075 : checked 34 34359214075 = true := join 34 34359214075 (by decide +kernel) v68718428150 v68718428151
theorem v17179607037 : checked 33 17179607037 = true := join 33 17179607037 (by decide +kernel) v34359214074 v34359214075
theorem v8589803518 : checked 32 8589803518 = true := join 32 8589803518 (by decide +kernel) v17179607036 v17179607037
theorem v34359214076 : checked 34 34359214076 = true := by decide +kernel
theorem v68718428154 : checked 35 68718428154 = true := by decide +kernel
theorem v137436856310 : checked 36 137436856310 = true := by decide +kernel
theorem v274873712622 : checked 37 274873712622 = true := by decide +kernel
theorem v549747425246 : checked 38 549747425246 = true := by decide +kernel
theorem v1099494850494 : checked 39 1099494850494 = true := by decide +kernel
theorem v2198989700990 : checked 40 2198989700990 = true := by decide +kernel
theorem v2198989700991 : checked 40 2198989700991 = true := by decide +kernel
theorem v1099494850495 : checked 39 1099494850495 = true := join 39 1099494850495 (by decide +kernel) v2198989700990 v2198989700991
theorem v549747425247 : checked 38 549747425247 = true := join 38 549747425247 (by decide +kernel) v1099494850494 v1099494850495
theorem v274873712623 : checked 37 274873712623 = true := join 37 274873712623 (by decide +kernel) v549747425246 v549747425247
theorem v137436856311 : checked 36 137436856311 = true := join 36 137436856311 (by decide +kernel) v274873712622 v274873712623
theorem v68718428155 : checked 35 68718428155 = true := join 35 68718428155 (by decide +kernel) v137436856310 v137436856311
theorem v34359214077 : checked 34 34359214077 = true := join 34 34359214077 (by decide +kernel) v68718428154 v68718428155
theorem v17179607038 : checked 33 17179607038 = true := join 33 17179607038 (by decide +kernel) v34359214076 v34359214077
theorem v68718428156 : checked 35 68718428156 = true := by decide +kernel
theorem v137436856314 : checked 36 137436856314 = true := by decide +kernel
theorem v274873712630 : checked 37 274873712630 = true := by decide +kernel
theorem v549747425262 : checked 38 549747425262 = true := by decide +kernel
theorem v1099494850526 : checked 39 1099494850526 = true := by decide +kernel
theorem v2198989701054 : checked 40 2198989701054 = true := by decide +kernel
theorem v2198989701055 : checked 40 2198989701055 = true := by decide +kernel
theorem v1099494850527 : checked 39 1099494850527 = true := join 39 1099494850527 (by decide +kernel) v2198989701054 v2198989701055
theorem v549747425263 : checked 38 549747425263 = true := join 38 549747425263 (by decide +kernel) v1099494850526 v1099494850527
theorem v274873712631 : checked 37 274873712631 = true := join 37 274873712631 (by decide +kernel) v549747425262 v549747425263
theorem v137436856315 : checked 36 137436856315 = true := join 36 137436856315 (by decide +kernel) v274873712630 v274873712631
theorem v68718428157 : checked 35 68718428157 = true := join 35 68718428157 (by decide +kernel) v137436856314 v137436856315
theorem v34359214078 : checked 34 34359214078 = true := join 34 34359214078 (by decide +kernel) v68718428156 v68718428157
theorem v137436856316 : checked 36 137436856316 = true := by decide +kernel
theorem v274873712634 : checked 37 274873712634 = true := by decide +kernel
theorem v549747425270 : checked 38 549747425270 = true := by decide +kernel
theorem v1099494850542 : checked 39 1099494850542 = true := by decide +kernel
theorem v2198989701086 : checked 40 2198989701086 = true := by decide +kernel
theorem v4397979402174 : checked 41 4397979402174 = true := by decide +kernel
theorem v4397979402175 : checked 41 4397979402175 = true := by decide +kernel
theorem v2198989701087 : checked 40 2198989701087 = true := join 40 2198989701087 (by decide +kernel) v4397979402174 v4397979402175
theorem v1099494850543 : checked 39 1099494850543 = true := join 39 1099494850543 (by decide +kernel) v2198989701086 v2198989701087
theorem v549747425271 : checked 38 549747425271 = true := join 38 549747425271 (by decide +kernel) v1099494850542 v1099494850543
theorem v274873712635 : checked 37 274873712635 = true := join 37 274873712635 (by decide +kernel) v549747425270 v549747425271
theorem v137436856317 : checked 36 137436856317 = true := join 36 137436856317 (by decide +kernel) v274873712634 v274873712635
theorem v68718428158 : checked 35 68718428158 = true := join 35 68718428158 (by decide +kernel) v137436856316 v137436856317
theorem v274873712636 : checked 37 274873712636 = true := by decide +kernel
theorem v549747425274 : checked 38 549747425274 = true := by decide +kernel
theorem v1099494850550 : checked 39 1099494850550 = true := by decide +kernel
theorem v1099494850551 : checked 39 1099494850551 = true := by decide +kernel
theorem v549747425275 : checked 38 549747425275 = true := join 38 549747425275 (by decide +kernel) v1099494850550 v1099494850551
theorem v274873712637 : checked 37 274873712637 = true := join 37 274873712637 (by decide +kernel) v549747425274 v549747425275
theorem v137436856318 : checked 36 137436856318 = true := join 36 137436856318 (by decide +kernel) v274873712636 v274873712637
theorem v549747425276 : checked 38 549747425276 = true := by decide +kernel
theorem v1099494850554 : checked 39 1099494850554 = true := by decide +kernel
theorem v2198989701110 : checked 40 2198989701110 = true := by decide +kernel
theorem v4397979402222 : checked 41 4397979402222 = true := by decide +kernel
theorem v4397979402223 : checked 41 4397979402223 = true := by decide +kernel
theorem v2198989701111 : checked 40 2198989701111 = true := join 40 2198989701111 (by decide +kernel) v4397979402222 v4397979402223
theorem v1099494850555 : checked 39 1099494850555 = true := join 39 1099494850555 (by decide +kernel) v2198989701110 v2198989701111
theorem v549747425277 : checked 38 549747425277 = true := join 38 549747425277 (by decide +kernel) v1099494850554 v1099494850555
theorem v274873712638 : checked 37 274873712638 = true := join 37 274873712638 (by decide +kernel) v549747425276 v549747425277
theorem v1099494850556 : checked 39 1099494850556 = true := by decide +kernel
theorem v2198989701114 : checked 40 2198989701114 = true := by decide +kernel
theorem v2198989701115 : checked 40 2198989701115 = true := by decide +kernel
theorem v1099494850557 : checked 39 1099494850557 = true := join 39 1099494850557 (by decide +kernel) v2198989701114 v2198989701115
theorem v549747425278 : checked 38 549747425278 = true := join 38 549747425278 (by decide +kernel) v1099494850556 v1099494850557
theorem v2198989701116 : checked 40 2198989701116 = true := by decide +kernel
theorem v4397979402234 : checked 41 4397979402234 = true := by decide +kernel
theorem v4397979402235 : checked 41 4397979402235 = true := by decide +kernel
theorem v2198989701117 : checked 40 2198989701117 = true := join 40 2198989701117 (by decide +kernel) v4397979402234 v4397979402235
theorem v1099494850558 : checked 39 1099494850558 = true := join 39 1099494850558 (by decide +kernel) v2198989701116 v2198989701117
theorem v4397979402236 : checked 41 4397979402236 = true := by decide +kernel
theorem v8795958804474 : checked 42 8795958804474 = true := by decide +kernel
theorem v8795958804475 : checked 42 8795958804475 = true := by decide +kernel
theorem v4397979402237 : checked 41 4397979402237 = true := join 41 4397979402237 (by decide +kernel) v8795958804474 v8795958804475
theorem v2198989701118 : checked 40 2198989701118 = true := join 40 2198989701118 (by decide +kernel) v4397979402236 v4397979402237
theorem v4397979402238 : checked 41 4397979402238 = true := by decide +kernel
theorem v17591917608956 : checked 43 17591917608956 = true := by decide +kernel
theorem v17591917608957 : checked 43 17591917608957 = true := by decide +kernel
theorem v8795958804478 : checked 42 8795958804478 = true := join 42 8795958804478 (by decide +kernel) v17591917608956 v17591917608957
theorem v17591917608958 : checked 43 17591917608958 = true := by decide +kernel
theorem v35183835217918 : checked 44 35183835217918 = true := by decide +kernel
theorem v70367670435838 : checked 45 70367670435838 = true := by decide +kernel
theorem v140735340871678 : checked 46 140735340871678 = true := by decide +kernel
theorem v281470681743358 : checked 47 281470681743358 = true := by decide +kernel
theorem v562941363486718 : checked 48 562941363486718 = true := by decide +kernel
theorem v1125882726973438 : checked 49 1125882726973438 = true := by decide +kernel
theorem v2251765453946878 : checked 50 2251765453946878 = true := by decide +kernel
theorem v4503530907893758 : checked 51 4503530907893758 = true := by decide +kernel
theorem v9007061815787518 : checked 52 9007061815787518 = true := by decide +kernel
theorem v18014123631575038 : checked 53 18014123631575038 = true := by decide +kernel
theorem v18014123631575039 : checked 53 18014123631575039 = true := by decide +kernel
theorem v9007061815787519 : checked 52 9007061815787519 = true := join 52 9007061815787519 (by decide +kernel) v18014123631575038 v18014123631575039
theorem v4503530907893759 : checked 51 4503530907893759 = true := join 51 4503530907893759 (by decide +kernel) v9007061815787518 v9007061815787519
theorem v2251765453946879 : checked 50 2251765453946879 = true := join 50 2251765453946879 (by decide +kernel) v4503530907893758 v4503530907893759
theorem v1125882726973439 : checked 49 1125882726973439 = true := join 49 1125882726973439 (by decide +kernel) v2251765453946878 v2251765453946879
theorem v562941363486719 : checked 48 562941363486719 = true := join 48 562941363486719 (by decide +kernel) v1125882726973438 v1125882726973439
theorem v281470681743359 : checked 47 281470681743359 = true := join 47 281470681743359 (by decide +kernel) v562941363486718 v562941363486719
theorem v140735340871679 : checked 46 140735340871679 = true := join 46 140735340871679 (by decide +kernel) v281470681743358 v281470681743359
theorem v70367670435839 : checked 45 70367670435839 = true := join 45 70367670435839 (by decide +kernel) v140735340871678 v140735340871679
theorem v35183835217919 : checked 44 35183835217919 = true := join 44 35183835217919 (by decide +kernel) v70367670435838 v70367670435839
theorem v17591917608959 : checked 43 17591917608959 = true := join 43 17591917608959 (by decide +kernel) v35183835217918 v35183835217919
theorem v8795958804479 : checked 42 8795958804479 = true := join 42 8795958804479 (by decide +kernel) v17591917608958 v17591917608959
theorem v4397979402239 : checked 41 4397979402239 = true := join 41 4397979402239 (by decide +kernel) v8795958804478 v8795958804479
theorem v2198989701119 : checked 40 2198989701119 = true := join 40 2198989701119 (by decide +kernel) v4397979402238 v4397979402239
theorem v1099494850559 : checked 39 1099494850559 = true := join 39 1099494850559 (by decide +kernel) v2198989701118 v2198989701119
theorem v549747425279 : checked 38 549747425279 = true := join 38 549747425279 (by decide +kernel) v1099494850558 v1099494850559
theorem v274873712639 : checked 37 274873712639 = true := join 37 274873712639 (by decide +kernel) v549747425278 v549747425279
theorem v137436856319 : checked 36 137436856319 = true := join 36 137436856319 (by decide +kernel) v274873712638 v274873712639
theorem v68718428159 : checked 35 68718428159 = true := join 35 68718428159 (by decide +kernel) v137436856318 v137436856319
theorem v34359214079 : checked 34 34359214079 = true := join 34 34359214079 (by decide +kernel) v68718428158 v68718428159
theorem v17179607039 : checked 33 17179607039 = true := join 33 17179607039 (by decide +kernel) v34359214078 v34359214079
theorem v8589803519 : checked 32 8589803519 = true := join 32 8589803519 (by decide +kernel) v17179607038 v17179607039
theorem v4294901759 : checked 31 4294901759 = true := join 31 4294901759 (by decide +kernel) v8589803518 v8589803519
theorem v2147450879 : checked 30 2147450879 = true := join 30 2147450879 (by decide +kernel) v4294901758 v4294901759
theorem v1073725439 : checked 29 1073725439 = true := join 29 1073725439 (by decide +kernel) v2147450878 v2147450879
theorem v536862719 : checked 28 536862719 = true := join 28 536862719 (by decide +kernel) v1073725438 v1073725439
theorem v268431359 : checked 27 268431359 = true := join 27 268431359 (by decide +kernel) v536862718 v536862719
theorem v134215679 : checked 26 134215679 = true := join 26 134215679 (by decide +kernel) v268431358 v268431359
theorem v524280 : checked 18 524280 = true := by decide +kernel
theorem v1048562 : checked 19 1048562 = true := by decide +kernel
theorem v2097126 : checked 20 2097126 = true := by decide +kernel
theorem v4194254 : checked 21 4194254 = true := by decide +kernel
theorem v8388510 : checked 22 8388510 = true := by decide +kernel
theorem v16777022 : checked 23 16777022 = true := by decide +kernel
theorem v33554046 : checked 24 33554046 = true := by decide +kernel
theorem v67108094 : checked 25 67108094 = true := by decide +kernel
theorem v134216190 : checked 26 134216190 = true := by decide +kernel
theorem v268432382 : checked 27 268432382 = true := by decide +kernel
theorem v536864766 : checked 28 536864766 = true := by decide +kernel
theorem v1073729534 : checked 29 1073729534 = true := by decide +kernel
theorem v2147459070 : checked 30 2147459070 = true := by decide +kernel
theorem v4294918142 : checked 31 4294918142 = true := by decide +kernel
theorem v8589836286 : checked 32 8589836286 = true := by decide +kernel
theorem v17179672574 : checked 33 17179672574 = true := by decide +kernel
theorem v34359345150 : checked 34 34359345150 = true := by decide +kernel
theorem v68718690302 : checked 35 68718690302 = true := by decide +kernel
theorem v137437380606 : checked 36 137437380606 = true := by decide +kernel
theorem v274874761214 : checked 37 274874761214 = true := by decide +kernel
theorem v549749522430 : checked 38 549749522430 = true := by decide +kernel
theorem v1099499044862 : checked 39 1099499044862 = true := by decide +kernel
theorem v1099499044863 : checked 39 1099499044863 = true := by decide +kernel
theorem v549749522431 : checked 38 549749522431 = true := join 38 549749522431 (by decide +kernel) v1099499044862 v1099499044863
theorem v274874761215 : checked 37 274874761215 = true := join 37 274874761215 (by decide +kernel) v549749522430 v549749522431
theorem v137437380607 : checked 36 137437380607 = true := join 36 137437380607 (by decide +kernel) v274874761214 v274874761215
theorem v68718690303 : checked 35 68718690303 = true := join 35 68718690303 (by decide +kernel) v137437380606 v137437380607
theorem v34359345151 : checked 34 34359345151 = true := join 34 34359345151 (by decide +kernel) v68718690302 v68718690303
theorem v17179672575 : checked 33 17179672575 = true := join 33 17179672575 (by decide +kernel) v34359345150 v34359345151
theorem v8589836287 : checked 32 8589836287 = true := join 32 8589836287 (by decide +kernel) v17179672574 v17179672575
theorem v4294918143 : checked 31 4294918143 = true := join 31 4294918143 (by decide +kernel) v8589836286 v8589836287
theorem v2147459071 : checked 30 2147459071 = true := join 30 2147459071 (by decide +kernel) v4294918142 v4294918143
theorem v1073729535 : checked 29 1073729535 = true := join 29 1073729535 (by decide +kernel) v2147459070 v2147459071
theorem v536864767 : checked 28 536864767 = true := join 28 536864767 (by decide +kernel) v1073729534 v1073729535
theorem v268432383 : checked 27 268432383 = true := join 27 268432383 (by decide +kernel) v536864766 v536864767
theorem v134216191 : checked 26 134216191 = true := join 26 134216191 (by decide +kernel) v268432382 v268432383
theorem v67108095 : checked 25 67108095 = true := join 25 67108095 (by decide +kernel) v134216190 v134216191
theorem v33554047 : checked 24 33554047 = true := join 24 33554047 (by decide +kernel) v67108094 v67108095
theorem v16777023 : checked 23 16777023 = true := join 23 16777023 (by decide +kernel) v33554046 v33554047
theorem v8388511 : checked 22 8388511 = true := join 22 8388511 (by decide +kernel) v16777022 v16777023
theorem v4194255 : checked 21 4194255 = true := join 21 4194255 (by decide +kernel) v8388510 v8388511
theorem v2097127 : checked 20 2097127 = true := join 20 2097127 (by decide +kernel) v4194254 v4194255
theorem v1048563 : checked 19 1048563 = true := join 19 1048563 (by decide +kernel) v2097126 v2097127
theorem v524281 : checked 18 524281 = true := join 18 524281 (by decide +kernel) v1048562 v1048563
theorem v262140 : checked 17 262140 = true := join 17 262140 (by decide +kernel) v524280 v524281

end Erdos789
