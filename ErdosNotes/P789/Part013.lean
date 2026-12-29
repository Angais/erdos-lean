import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v6124 : checked 12 6124 = true := by decide +kernel
theorem v12250 : checked 13 12250 = true := by decide +kernel
theorem v24502 : checked 14 24502 = true := by decide +kernel
theorem v49006 : checked 15 49006 = true := by decide +kernel
theorem v98014 : checked 16 98014 = true := by decide +kernel
theorem v196030 : checked 17 196030 = true := by decide +kernel
theorem v392062 : checked 18 392062 = true := by decide +kernel
theorem v784126 : checked 19 784126 = true := by decide +kernel
theorem v1568254 : checked 20 1568254 = true := by decide +kernel
theorem v3136510 : checked 21 3136510 = true := by decide +kernel
theorem v6273022 : checked 22 6273022 = true := by decide +kernel
theorem v12546046 : checked 23 12546046 = true := by decide +kernel
theorem v25092094 : checked 24 25092094 = true := by decide +kernel
theorem v50184190 : checked 25 50184190 = true := by decide +kernel
theorem v100368382 : checked 26 100368382 = true := by decide +kernel
theorem v200736766 : checked 27 200736766 = true := by decide +kernel
theorem v401473534 : checked 28 401473534 = true := by decide +kernel
theorem v401473535 : checked 28 401473535 = true := by decide +kernel
theorem v200736767 : checked 27 200736767 = true := join 27 200736767 (by decide +kernel) v401473534 v401473535
theorem v100368383 : checked 26 100368383 = true := join 26 100368383 (by decide +kernel) v200736766 v200736767
theorem v50184191 : checked 25 50184191 = true := join 25 50184191 (by decide +kernel) v100368382 v100368383
theorem v25092095 : checked 24 25092095 = true := join 24 25092095 (by decide +kernel) v50184190 v50184191
theorem v12546047 : checked 23 12546047 = true := join 23 12546047 (by decide +kernel) v25092094 v25092095
theorem v6273023 : checked 22 6273023 = true := join 22 6273023 (by decide +kernel) v12546046 v12546047
theorem v3136511 : checked 21 3136511 = true := join 21 3136511 (by decide +kernel) v6273022 v6273023
theorem v1568255 : checked 20 1568255 = true := join 20 1568255 (by decide +kernel) v3136510 v3136511
theorem v784127 : checked 19 784127 = true := join 19 784127 (by decide +kernel) v1568254 v1568255
theorem v392063 : checked 18 392063 = true := join 18 392063 (by decide +kernel) v784126 v784127
theorem v196031 : checked 17 196031 = true := join 17 196031 (by decide +kernel) v392062 v392063
theorem v98015 : checked 16 98015 = true := join 16 98015 (by decide +kernel) v196030 v196031
theorem v49007 : checked 15 49007 = true := join 15 49007 (by decide +kernel) v98014 v98015
theorem v24503 : checked 14 24503 = true := join 14 24503 (by decide +kernel) v49006 v49007
theorem v12251 : checked 13 12251 = true := join 13 12251 (by decide +kernel) v24502 v24503
theorem v6125 : checked 12 6125 = true := join 12 6125 (by decide +kernel) v12250 v12251
theorem v3062 : checked 11 3062 = true := join 11 3062 (by decide +kernel) v6124 v6125
theorem v12252 : checked 13 12252 = true := by decide +kernel
theorem v24506 : checked 14 24506 = true := by decide +kernel
theorem v49014 : checked 15 49014 = true := by decide +kernel
theorem v98030 : checked 16 98030 = true := by decide +kernel
theorem v196062 : checked 17 196062 = true := by decide +kernel
theorem v392126 : checked 18 392126 = true := by decide +kernel
theorem v784254 : checked 19 784254 = true := by decide +kernel
theorem v1568510 : checked 20 1568510 = true := by decide +kernel
theorem v3137022 : checked 21 3137022 = true := by decide +kernel
theorem v6274046 : checked 22 6274046 = true := by decide +kernel
theorem v12548094 : checked 23 12548094 = true := by decide +kernel
theorem v25096190 : checked 24 25096190 = true := by decide +kernel
theorem v50192382 : checked 25 50192382 = true := by decide +kernel
theorem v100384766 : checked 26 100384766 = true := by decide +kernel
theorem v100384767 : checked 26 100384767 = true := by decide +kernel
theorem v50192383 : checked 25 50192383 = true := join 25 50192383 (by decide +kernel) v100384766 v100384767
theorem v25096191 : checked 24 25096191 = true := join 24 25096191 (by decide +kernel) v50192382 v50192383
theorem v12548095 : checked 23 12548095 = true := join 23 12548095 (by decide +kernel) v25096190 v25096191
theorem v6274047 : checked 22 6274047 = true := join 22 6274047 (by decide +kernel) v12548094 v12548095
theorem v3137023 : checked 21 3137023 = true := join 21 3137023 (by decide +kernel) v6274046 v6274047
theorem v1568511 : checked 20 1568511 = true := join 20 1568511 (by decide +kernel) v3137022 v3137023
theorem v784255 : checked 19 784255 = true := join 19 784255 (by decide +kernel) v1568510 v1568511
theorem v392127 : checked 18 392127 = true := join 18 392127 (by decide +kernel) v784254 v784255
theorem v196063 : checked 17 196063 = true := join 17 196063 (by decide +kernel) v392126 v392127
theorem v98031 : checked 16 98031 = true := join 16 98031 (by decide +kernel) v196062 v196063
theorem v49015 : checked 15 49015 = true := join 15 49015 (by decide +kernel) v98030 v98031
theorem v24507 : checked 14 24507 = true := join 14 24507 (by decide +kernel) v49014 v49015
theorem v12253 : checked 13 12253 = true := join 13 12253 (by decide +kernel) v24506 v24507
theorem v6126 : checked 12 6126 = true := join 12 6126 (by decide +kernel) v12252 v12253
theorem v24508 : checked 14 24508 = true := by decide +kernel
theorem v49018 : checked 15 49018 = true := by decide +kernel
theorem v98038 : checked 16 98038 = true := by decide +kernel
theorem v196078 : checked 17 196078 = true := by decide +kernel
theorem v392158 : checked 18 392158 = true := by decide +kernel
theorem v784318 : checked 19 784318 = true := by decide +kernel
theorem v1568638 : checked 20 1568638 = true := by decide +kernel
theorem v3137278 : checked 21 3137278 = true := by decide +kernel
theorem v6274558 : checked 22 6274558 = true := by decide +kernel
theorem v12549118 : checked 23 12549118 = true := by decide +kernel
theorem v25098238 : checked 24 25098238 = true := by decide +kernel
theorem v50196478 : checked 25 50196478 = true := by decide +kernel
theorem v100392958 : checked 26 100392958 = true := by decide +kernel
theorem v200785918 : checked 27 200785918 = true := by decide +kernel
theorem v200785919 : checked 27 200785919 = true := by decide +kernel
theorem v100392959 : checked 26 100392959 = true := join 26 100392959 (by decide +kernel) v200785918 v200785919
theorem v50196479 : checked 25 50196479 = true := join 25 50196479 (by decide +kernel) v100392958 v100392959
theorem v25098239 : checked 24 25098239 = true := join 24 25098239 (by decide +kernel) v50196478 v50196479
theorem v12549119 : checked 23 12549119 = true := join 23 12549119 (by decide +kernel) v25098238 v25098239
theorem v6274559 : checked 22 6274559 = true := join 22 6274559 (by decide +kernel) v12549118 v12549119
theorem v3137279 : checked 21 3137279 = true := join 21 3137279 (by decide +kernel) v6274558 v6274559
theorem v1568639 : checked 20 1568639 = true := join 20 1568639 (by decide +kernel) v3137278 v3137279
theorem v784319 : checked 19 784319 = true := join 19 784319 (by decide +kernel) v1568638 v1568639
theorem v392159 : checked 18 392159 = true := join 18 392159 (by decide +kernel) v784318 v784319
theorem v196079 : checked 17 196079 = true := join 17 196079 (by decide +kernel) v392158 v392159
theorem v98039 : checked 16 98039 = true := join 16 98039 (by decide +kernel) v196078 v196079
theorem v49019 : checked 15 49019 = true := join 15 49019 (by decide +kernel) v98038 v98039
theorem v24509 : checked 14 24509 = true := join 14 24509 (by decide +kernel) v49018 v49019
theorem v12254 : checked 13 12254 = true := join 13 12254 (by decide +kernel) v24508 v24509
theorem v49020 : checked 15 49020 = true := by decide +kernel
theorem v98042 : checked 16 98042 = true := by decide +kernel
theorem v196086 : checked 17 196086 = true := by decide +kernel
theorem v392174 : checked 18 392174 = true := by decide +kernel
theorem v784350 : checked 19 784350 = true := by decide +kernel
theorem v1568702 : checked 20 1568702 = true := by decide +kernel
theorem v3137406 : checked 21 3137406 = true := by decide +kernel
theorem v6274814 : checked 22 6274814 = true := by decide +kernel
theorem v12549630 : checked 23 12549630 = true := by decide +kernel
theorem v25099262 : checked 24 25099262 = true := by decide +kernel
theorem v50198526 : checked 25 50198526 = true := by decide +kernel
theorem v50198527 : checked 25 50198527 = true := by decide +kernel
theorem v25099263 : checked 24 25099263 = true := join 24 25099263 (by decide +kernel) v50198526 v50198527
theorem v12549631 : checked 23 12549631 = true := join 23 12549631 (by decide +kernel) v25099262 v25099263
theorem v6274815 : checked 22 6274815 = true := join 22 6274815 (by decide +kernel) v12549630 v12549631
theorem v3137407 : checked 21 3137407 = true := join 21 3137407 (by decide +kernel) v6274814 v6274815
theorem v1568703 : checked 20 1568703 = true := join 20 1568703 (by decide +kernel) v3137406 v3137407
theorem v784351 : checked 19 784351 = true := join 19 784351 (by decide +kernel) v1568702 v1568703
theorem v392175 : checked 18 392175 = true := join 18 392175 (by decide +kernel) v784350 v784351
theorem v196087 : checked 17 196087 = true := join 17 196087 (by decide +kernel) v392174 v392175
theorem v98043 : checked 16 98043 = true := join 16 98043 (by decide +kernel) v196086 v196087
theorem v49021 : checked 15 49021 = true := join 15 49021 (by decide +kernel) v98042 v98043
theorem v24510 : checked 14 24510 = true := join 14 24510 (by decide +kernel) v49020 v49021

end Erdos789
