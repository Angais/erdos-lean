import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v516088 : checked 18 516088 = true := by decide +kernel
theorem v1032178 : checked 19 1032178 = true := by decide +kernel
theorem v2064358 : checked 20 2064358 = true := by decide +kernel
theorem v2064359 : checked 20 2064359 = true := by decide +kernel
theorem v1032179 : checked 19 1032179 = true := join 19 1032179 (by decide +kernel) v2064358 v2064359
theorem v516089 : checked 18 516089 = true := join 18 516089 (by decide +kernel) v1032178 v1032179
theorem v258044 : checked 17 258044 = true := join 17 258044 (by decide +kernel) v516088 v516089
theorem v1032180 : checked 19 1032180 = true := by decide +kernel
theorem v2064362 : checked 20 2064362 = true := by decide +kernel
theorem v2064363 : checked 20 2064363 = true := by decide +kernel
theorem v1032181 : checked 19 1032181 = true := join 19 1032181 (by decide +kernel) v2064362 v2064363
theorem v516090 : checked 18 516090 = true := join 18 516090 (by decide +kernel) v1032180 v1032181
theorem v2064364 : checked 20 2064364 = true := by decide +kernel
theorem v4128730 : checked 21 4128730 = true := by decide +kernel
theorem v4128731 : checked 21 4128731 = true := by decide +kernel
theorem v2064365 : checked 20 2064365 = true := join 20 2064365 (by decide +kernel) v4128730 v4128731
theorem v1032182 : checked 19 1032182 = true := join 19 1032182 (by decide +kernel) v2064364 v2064365
theorem v2064366 : checked 20 2064366 = true := by decide +kernel
theorem v4128734 : checked 21 4128734 = true := by decide +kernel
theorem v8257470 : checked 22 8257470 = true := by decide +kernel
theorem v16514942 : checked 23 16514942 = true := by decide +kernel
theorem v33029886 : checked 24 33029886 = true := by decide +kernel
theorem v66059774 : checked 25 66059774 = true := by decide +kernel
theorem v132119550 : checked 26 132119550 = true := by decide +kernel
theorem v264239102 : checked 27 264239102 = true := by decide +kernel
theorem v528478206 : checked 28 528478206 = true := by decide +kernel
theorem v1056956414 : checked 29 1056956414 = true := by decide +kernel
theorem v2113912830 : checked 30 2113912830 = true := by decide +kernel
theorem v4227825662 : checked 31 4227825662 = true := by decide +kernel
theorem v8455651326 : checked 32 8455651326 = true := by decide +kernel
theorem v16911302654 : checked 33 16911302654 = true := by decide +kernel
theorem v33822605310 : checked 34 33822605310 = true := by decide +kernel
theorem v67645210622 : checked 35 67645210622 = true := by decide +kernel
theorem v135290421246 : checked 36 135290421246 = true := by decide +kernel
theorem v270580842494 : checked 37 270580842494 = true := by decide +kernel
theorem v541161684990 : checked 38 541161684990 = true := by decide +kernel
theorem v1082323369982 : checked 39 1082323369982 = true := by decide +kernel
theorem v2164646739966 : checked 40 2164646739966 = true := by decide +kernel
theorem v4329293479934 : checked 41 4329293479934 = true := by decide +kernel
theorem v8658586959870 : checked 42 8658586959870 = true := by decide +kernel
theorem v17317173919742 : checked 43 17317173919742 = true := by decide +kernel
theorem v34634347839486 : checked 44 34634347839486 = true := by decide +kernel
theorem v69268695678974 : checked 45 69268695678974 = true := by decide +kernel
theorem v138537391357950 : checked 46 138537391357950 = true := by decide +kernel
theorem v138537391357951 : checked 46 138537391357951 = true := by decide +kernel
theorem v69268695678975 : checked 45 69268695678975 = true := join 45 69268695678975 (by decide +kernel) v138537391357950 v138537391357951
theorem v34634347839487 : checked 44 34634347839487 = true := join 44 34634347839487 (by decide +kernel) v69268695678974 v69268695678975
theorem v17317173919743 : checked 43 17317173919743 = true := join 43 17317173919743 (by decide +kernel) v34634347839486 v34634347839487
theorem v8658586959871 : checked 42 8658586959871 = true := join 42 8658586959871 (by decide +kernel) v17317173919742 v17317173919743
theorem v4329293479935 : checked 41 4329293479935 = true := join 41 4329293479935 (by decide +kernel) v8658586959870 v8658586959871
theorem v2164646739967 : checked 40 2164646739967 = true := join 40 2164646739967 (by decide +kernel) v4329293479934 v4329293479935
theorem v1082323369983 : checked 39 1082323369983 = true := join 39 1082323369983 (by decide +kernel) v2164646739966 v2164646739967
theorem v541161684991 : checked 38 541161684991 = true := join 38 541161684991 (by decide +kernel) v1082323369982 v1082323369983
theorem v270580842495 : checked 37 270580842495 = true := join 37 270580842495 (by decide +kernel) v541161684990 v541161684991
theorem v135290421247 : checked 36 135290421247 = true := join 36 135290421247 (by decide +kernel) v270580842494 v270580842495
theorem v67645210623 : checked 35 67645210623 = true := join 35 67645210623 (by decide +kernel) v135290421246 v135290421247
theorem v33822605311 : checked 34 33822605311 = true := join 34 33822605311 (by decide +kernel) v67645210622 v67645210623
theorem v16911302655 : checked 33 16911302655 = true := join 33 16911302655 (by decide +kernel) v33822605310 v33822605311
theorem v8455651327 : checked 32 8455651327 = true := join 32 8455651327 (by decide +kernel) v16911302654 v16911302655
theorem v4227825663 : checked 31 4227825663 = true := join 31 4227825663 (by decide +kernel) v8455651326 v8455651327
theorem v2113912831 : checked 30 2113912831 = true := join 30 2113912831 (by decide +kernel) v4227825662 v4227825663
theorem v1056956415 : checked 29 1056956415 = true := join 29 1056956415 (by decide +kernel) v2113912830 v2113912831
theorem v528478207 : checked 28 528478207 = true := join 28 528478207 (by decide +kernel) v1056956414 v1056956415
theorem v264239103 : checked 27 264239103 = true := join 27 264239103 (by decide +kernel) v528478206 v528478207
theorem v132119551 : checked 26 132119551 = true := join 26 132119551 (by decide +kernel) v264239102 v264239103
theorem v66059775 : checked 25 66059775 = true := join 25 66059775 (by decide +kernel) v132119550 v132119551
theorem v33029887 : checked 24 33029887 = true := join 24 33029887 (by decide +kernel) v66059774 v66059775
theorem v16514943 : checked 23 16514943 = true := join 23 16514943 (by decide +kernel) v33029886 v33029887
theorem v8257471 : checked 22 8257471 = true := join 22 8257471 (by decide +kernel) v16514942 v16514943
theorem v4128735 : checked 21 4128735 = true := join 21 4128735 (by decide +kernel) v8257470 v8257471
theorem v2064367 : checked 20 2064367 = true := join 20 2064367 (by decide +kernel) v4128734 v4128735
theorem v1032183 : checked 19 1032183 = true := join 19 1032183 (by decide +kernel) v2064366 v2064367
theorem v516091 : checked 18 516091 = true := join 18 516091 (by decide +kernel) v1032182 v1032183
theorem v258045 : checked 17 258045 = true := join 17 258045 (by decide +kernel) v516090 v516091
theorem v129022 : checked 16 129022 = true := join 16 129022 (by decide +kernel) v258044 v258045
theorem v516092 : checked 18 516092 = true := by decide +kernel
theorem v1032186 : checked 19 1032186 = true := by decide +kernel
theorem v2064374 : checked 20 2064374 = true := by decide +kernel
theorem v4128750 : checked 21 4128750 = true := by decide +kernel
theorem v8257502 : checked 22 8257502 = true := by decide +kernel
theorem v16515006 : checked 23 16515006 = true := by decide +kernel
theorem v33030014 : checked 24 33030014 = true := by decide +kernel
theorem v66060030 : checked 25 66060030 = true := by decide +kernel
theorem v132120062 : checked 26 132120062 = true := by decide +kernel
theorem v264240126 : checked 27 264240126 = true := by decide +kernel
theorem v528480254 : checked 28 528480254 = true := by decide +kernel
theorem v1056960510 : checked 29 1056960510 = true := by decide +kernel
theorem v2113921022 : checked 30 2113921022 = true := by decide +kernel
theorem v4227842046 : checked 31 4227842046 = true := by decide +kernel
theorem v8455684094 : checked 32 8455684094 = true := by decide +kernel
theorem v16911368190 : checked 33 16911368190 = true := by decide +kernel
theorem v33822736382 : checked 34 33822736382 = true := by decide +kernel
theorem v67645472766 : checked 35 67645472766 = true := by decide +kernel
theorem v135290945534 : checked 36 135290945534 = true := by decide +kernel
theorem v270581891070 : checked 37 270581891070 = true := by decide +kernel
theorem v541163782142 : checked 38 541163782142 = true := by decide +kernel
theorem v1082327564286 : checked 39 1082327564286 = true := by decide +kernel
theorem v2164655128574 : checked 40 2164655128574 = true := by decide +kernel
theorem v4329310257150 : checked 41 4329310257150 = true := by decide +kernel
theorem v8658620514302 : checked 42 8658620514302 = true := by decide +kernel
theorem v17317241028606 : checked 43 17317241028606 = true := by decide +kernel
theorem v34634482057214 : checked 44 34634482057214 = true := by decide +kernel
theorem v69268964114430 : checked 45 69268964114430 = true := by decide +kernel
theorem v69268964114431 : checked 45 69268964114431 = true := by decide +kernel
theorem v34634482057215 : checked 44 34634482057215 = true := join 44 34634482057215 (by decide +kernel) v69268964114430 v69268964114431
theorem v17317241028607 : checked 43 17317241028607 = true := join 43 17317241028607 (by decide +kernel) v34634482057214 v34634482057215
theorem v8658620514303 : checked 42 8658620514303 = true := join 42 8658620514303 (by decide +kernel) v17317241028606 v17317241028607
theorem v4329310257151 : checked 41 4329310257151 = true := join 41 4329310257151 (by decide +kernel) v8658620514302 v8658620514303
theorem v2164655128575 : checked 40 2164655128575 = true := join 40 2164655128575 (by decide +kernel) v4329310257150 v4329310257151
theorem v1082327564287 : checked 39 1082327564287 = true := join 39 1082327564287 (by decide +kernel) v2164655128574 v2164655128575
theorem v541163782143 : checked 38 541163782143 = true := join 38 541163782143 (by decide +kernel) v1082327564286 v1082327564287
theorem v270581891071 : checked 37 270581891071 = true := join 37 270581891071 (by decide +kernel) v541163782142 v541163782143
theorem v135290945535 : checked 36 135290945535 = true := join 36 135290945535 (by decide +kernel) v270581891070 v270581891071
theorem v67645472767 : checked 35 67645472767 = true := join 35 67645472767 (by decide +kernel) v135290945534 v135290945535
theorem v33822736383 : checked 34 33822736383 = true := join 34 33822736383 (by decide +kernel) v67645472766 v67645472767
theorem v16911368191 : checked 33 16911368191 = true := join 33 16911368191 (by decide +kernel) v33822736382 v33822736383
theorem v8455684095 : checked 32 8455684095 = true := join 32 8455684095 (by decide +kernel) v16911368190 v16911368191
theorem v4227842047 : checked 31 4227842047 = true := join 31 4227842047 (by decide +kernel) v8455684094 v8455684095
theorem v2113921023 : checked 30 2113921023 = true := join 30 2113921023 (by decide +kernel) v4227842046 v4227842047
theorem v1056960511 : checked 29 1056960511 = true := join 29 1056960511 (by decide +kernel) v2113921022 v2113921023
theorem v528480255 : checked 28 528480255 = true := join 28 528480255 (by decide +kernel) v1056960510 v1056960511
theorem v264240127 : checked 27 264240127 = true := join 27 264240127 (by decide +kernel) v528480254 v528480255
theorem v132120063 : checked 26 132120063 = true := join 26 132120063 (by decide +kernel) v264240126 v264240127
theorem v66060031 : checked 25 66060031 = true := join 25 66060031 (by decide +kernel) v132120062 v132120063
theorem v33030015 : checked 24 33030015 = true := join 24 33030015 (by decide +kernel) v66060030 v66060031
theorem v16515007 : checked 23 16515007 = true := join 23 16515007 (by decide +kernel) v33030014 v33030015
theorem v8257503 : checked 22 8257503 = true := join 22 8257503 (by decide +kernel) v16515006 v16515007
theorem v4128751 : checked 21 4128751 = true := join 21 4128751 (by decide +kernel) v8257502 v8257503
theorem v2064375 : checked 20 2064375 = true := join 20 2064375 (by decide +kernel) v4128750 v4128751
theorem v1032187 : checked 19 1032187 = true := join 19 1032187 (by decide +kernel) v2064374 v2064375
theorem v516093 : checked 18 516093 = true := join 18 516093 (by decide +kernel) v1032186 v1032187
theorem v258046 : checked 17 258046 = true := join 17 258046 (by decide +kernel) v516092 v516093
theorem v1032188 : checked 19 1032188 = true := by decide +kernel
theorem v2064378 : checked 20 2064378 = true := by decide +kernel
theorem v4128758 : checked 21 4128758 = true := by decide +kernel
theorem v8257518 : checked 22 8257518 = true := by decide +kernel
theorem v16515038 : checked 23 16515038 = true := by decide +kernel
theorem v33030078 : checked 24 33030078 = true := by decide +kernel
theorem v66060158 : checked 25 66060158 = true := by decide +kernel
theorem v132120318 : checked 26 132120318 = true := by decide +kernel
theorem v264240638 : checked 27 264240638 = true := by decide +kernel
theorem v528481278 : checked 28 528481278 = true := by decide +kernel
theorem v1056962558 : checked 29 1056962558 = true := by decide +kernel
theorem v2113925118 : checked 30 2113925118 = true := by decide +kernel
theorem v4227850238 : checked 31 4227850238 = true := by decide +kernel
theorem v8455700478 : checked 32 8455700478 = true := by decide +kernel
theorem v16911400958 : checked 33 16911400958 = true := by decide +kernel
theorem v33822801918 : checked 34 33822801918 = true := by decide +kernel
theorem v67645603838 : checked 35 67645603838 = true := by decide +kernel
theorem v135291207678 : checked 36 135291207678 = true := by decide +kernel
theorem v270582415358 : checked 37 270582415358 = true := by decide +kernel
theorem v541164830718 : checked 38 541164830718 = true := by decide +kernel
theorem v1082329661438 : checked 39 1082329661438 = true := by decide +kernel
theorem v2164659322878 : checked 40 2164659322878 = true := by decide +kernel
theorem v4329318645758 : checked 41 4329318645758 = true := by decide +kernel
theorem v8658637291518 : checked 42 8658637291518 = true := by decide +kernel
theorem v17317274583038 : checked 43 17317274583038 = true := by decide +kernel
theorem v34634549166078 : checked 44 34634549166078 = true := by decide +kernel
theorem v34634549166079 : checked 44 34634549166079 = true := by decide +kernel
theorem v17317274583039 : checked 43 17317274583039 = true := join 43 17317274583039 (by decide +kernel) v34634549166078 v34634549166079
theorem v8658637291519 : checked 42 8658637291519 = true := join 42 8658637291519 (by decide +kernel) v17317274583038 v17317274583039
theorem v4329318645759 : checked 41 4329318645759 = true := join 41 4329318645759 (by decide +kernel) v8658637291518 v8658637291519
theorem v2164659322879 : checked 40 2164659322879 = true := join 40 2164659322879 (by decide +kernel) v4329318645758 v4329318645759
theorem v1082329661439 : checked 39 1082329661439 = true := join 39 1082329661439 (by decide +kernel) v2164659322878 v2164659322879
theorem v541164830719 : checked 38 541164830719 = true := join 38 541164830719 (by decide +kernel) v1082329661438 v1082329661439
theorem v270582415359 : checked 37 270582415359 = true := join 37 270582415359 (by decide +kernel) v541164830718 v541164830719
theorem v135291207679 : checked 36 135291207679 = true := join 36 135291207679 (by decide +kernel) v270582415358 v270582415359
theorem v67645603839 : checked 35 67645603839 = true := join 35 67645603839 (by decide +kernel) v135291207678 v135291207679
theorem v33822801919 : checked 34 33822801919 = true := join 34 33822801919 (by decide +kernel) v67645603838 v67645603839
theorem v16911400959 : checked 33 16911400959 = true := join 33 16911400959 (by decide +kernel) v33822801918 v33822801919
theorem v8455700479 : checked 32 8455700479 = true := join 32 8455700479 (by decide +kernel) v16911400958 v16911400959
theorem v4227850239 : checked 31 4227850239 = true := join 31 4227850239 (by decide +kernel) v8455700478 v8455700479
theorem v2113925119 : checked 30 2113925119 = true := join 30 2113925119 (by decide +kernel) v4227850238 v4227850239
theorem v1056962559 : checked 29 1056962559 = true := join 29 1056962559 (by decide +kernel) v2113925118 v2113925119
theorem v528481279 : checked 28 528481279 = true := join 28 528481279 (by decide +kernel) v1056962558 v1056962559
theorem v264240639 : checked 27 264240639 = true := join 27 264240639 (by decide +kernel) v528481278 v528481279
theorem v132120319 : checked 26 132120319 = true := join 26 132120319 (by decide +kernel) v264240638 v264240639
theorem v66060159 : checked 25 66060159 = true := join 25 66060159 (by decide +kernel) v132120318 v132120319
theorem v33030079 : checked 24 33030079 = true := join 24 33030079 (by decide +kernel) v66060158 v66060159
theorem v16515039 : checked 23 16515039 = true := join 23 16515039 (by decide +kernel) v33030078 v33030079
theorem v8257519 : checked 22 8257519 = true := join 22 8257519 (by decide +kernel) v16515038 v16515039
theorem v4128759 : checked 21 4128759 = true := join 21 4128759 (by decide +kernel) v8257518 v8257519
theorem v2064379 : checked 20 2064379 = true := join 20 2064379 (by decide +kernel) v4128758 v4128759
theorem v1032189 : checked 19 1032189 = true := join 19 1032189 (by decide +kernel) v2064378 v2064379
theorem v516094 : checked 18 516094 = true := join 18 516094 (by decide +kernel) v1032188 v1032189

end Erdos789
