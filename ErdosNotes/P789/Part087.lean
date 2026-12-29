import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v8056 : checked 12 8056 = true := by decide +kernel
theorem v16114 : checked 13 16114 = true := by decide +kernel
theorem v32230 : checked 14 32230 = true := by decide +kernel
theorem v64462 : checked 15 64462 = true := by decide +kernel
theorem v128926 : checked 16 128926 = true := by decide +kernel
theorem v128927 : checked 16 128927 = true := by decide +kernel
theorem v64463 : checked 15 64463 = true := join 15 64463 (by decide +kernel) v128926 v128927
theorem v32231 : checked 14 32231 = true := join 14 32231 (by decide +kernel) v64462 v64463
theorem v16115 : checked 13 16115 = true := join 13 16115 (by decide +kernel) v32230 v32231
theorem v8057 : checked 12 8057 = true := join 12 8057 (by decide +kernel) v16114 v16115
theorem v4028 : checked 11 4028 = true := join 11 4028 (by decide +kernel) v8056 v8057
theorem v16116 : checked 13 16116 = true := by decide +kernel
theorem v32234 : checked 14 32234 = true := by decide +kernel
theorem v64470 : checked 15 64470 = true := by decide +kernel
theorem v128942 : checked 16 128942 = true := by decide +kernel
theorem v257886 : checked 17 257886 = true := by decide +kernel
theorem v257887 : checked 17 257887 = true := by decide +kernel
theorem v128943 : checked 16 128943 = true := join 16 128943 (by decide +kernel) v257886 v257887
theorem v64471 : checked 15 64471 = true := join 15 64471 (by decide +kernel) v128942 v128943
theorem v32235 : checked 14 32235 = true := join 14 32235 (by decide +kernel) v64470 v64471
theorem v16117 : checked 13 16117 = true := join 13 16117 (by decide +kernel) v32234 v32235
theorem v8058 : checked 12 8058 = true := join 12 8058 (by decide +kernel) v16116 v16117
theorem v32236 : checked 14 32236 = true := by decide +kernel
theorem v64474 : checked 15 64474 = true := by decide +kernel
theorem v128950 : checked 16 128950 = true := by decide +kernel
theorem v257902 : checked 17 257902 = true := by decide +kernel
theorem v257903 : checked 17 257903 = true := by decide +kernel
theorem v128951 : checked 16 128951 = true := join 16 128951 (by decide +kernel) v257902 v257903
theorem v64475 : checked 15 64475 = true := join 15 64475 (by decide +kernel) v128950 v128951
theorem v32237 : checked 14 32237 = true := join 14 32237 (by decide +kernel) v64474 v64475
theorem v16118 : checked 13 16118 = true := join 13 16118 (by decide +kernel) v32236 v32237
theorem v64476 : checked 15 64476 = true := by decide +kernel
theorem v128954 : checked 16 128954 = true := by decide +kernel
theorem v257910 : checked 17 257910 = true := by decide +kernel
theorem v515822 : checked 18 515822 = true := by decide +kernel
theorem v515823 : checked 18 515823 = true := by decide +kernel
theorem v257911 : checked 17 257911 = true := join 17 257911 (by decide +kernel) v515822 v515823
theorem v128955 : checked 16 128955 = true := join 16 128955 (by decide +kernel) v257910 v257911
theorem v64477 : checked 15 64477 = true := join 15 64477 (by decide +kernel) v128954 v128955
theorem v32238 : checked 14 32238 = true := join 14 32238 (by decide +kernel) v64476 v64477
theorem v64478 : checked 15 64478 = true := by decide +kernel
theorem v257916 : checked 17 257916 = true := by decide +kernel
theorem v515834 : checked 18 515834 = true := by decide +kernel
theorem v1031670 : checked 19 1031670 = true := by decide +kernel
theorem v2063342 : checked 20 2063342 = true := by decide +kernel
theorem v4126686 : checked 21 4126686 = true := by decide +kernel
theorem v4126687 : checked 21 4126687 = true := by decide +kernel
theorem v2063343 : checked 20 2063343 = true := join 20 2063343 (by decide +kernel) v4126686 v4126687
theorem v1031671 : checked 19 1031671 = true := join 19 1031671 (by decide +kernel) v2063342 v2063343
theorem v515835 : checked 18 515835 = true := join 18 515835 (by decide +kernel) v1031670 v1031671
theorem v257917 : checked 17 257917 = true := join 17 257917 (by decide +kernel) v515834 v515835
theorem v128958 : checked 16 128958 = true := join 16 128958 (by decide +kernel) v257916 v257917
theorem v257918 : checked 17 257918 = true := by decide +kernel
theorem v515838 : checked 18 515838 = true := by decide +kernel
theorem v1031678 : checked 19 1031678 = true := by decide +kernel
theorem v2063358 : checked 20 2063358 = true := by decide +kernel
theorem v4126718 : checked 21 4126718 = true := by decide +kernel
theorem v8253438 : checked 22 8253438 = true := by decide +kernel
theorem v16506878 : checked 23 16506878 = true := by decide +kernel
theorem v33013758 : checked 24 33013758 = true := by decide +kernel
theorem v66027518 : checked 25 66027518 = true := by decide +kernel
theorem v132055038 : checked 26 132055038 = true := by decide +kernel
theorem v264110078 : checked 27 264110078 = true := by decide +kernel
theorem v528220158 : checked 28 528220158 = true := by decide +kernel
theorem v1056440318 : checked 29 1056440318 = true := by decide +kernel
theorem v2112880638 : checked 30 2112880638 = true := by decide +kernel
theorem v4225761278 : checked 31 4225761278 = true := by decide +kernel
theorem v8451522558 : checked 32 8451522558 = true := by decide +kernel
theorem v16903045118 : checked 33 16903045118 = true := by decide +kernel
theorem v33806090238 : checked 34 33806090238 = true := by decide +kernel
theorem v67612180478 : checked 35 67612180478 = true := by decide +kernel
theorem v135224360958 : checked 36 135224360958 = true := by decide +kernel
theorem v270448721918 : checked 37 270448721918 = true := by decide +kernel
theorem v540897443838 : checked 38 540897443838 = true := by decide +kernel
theorem v1081794887678 : checked 39 1081794887678 = true := by decide +kernel
theorem v2163589775358 : checked 40 2163589775358 = true := by decide +kernel
theorem v4327179550718 : checked 41 4327179550718 = true := by decide +kernel
theorem v8654359101438 : checked 42 8654359101438 = true := by decide +kernel
theorem v17308718202878 : checked 43 17308718202878 = true := by decide +kernel
theorem v34617436405758 : checked 44 34617436405758 = true := by decide +kernel
theorem v34617436405759 : checked 44 34617436405759 = true := by decide +kernel
theorem v17308718202879 : checked 43 17308718202879 = true := join 43 17308718202879 (by decide +kernel) v34617436405758 v34617436405759
theorem v8654359101439 : checked 42 8654359101439 = true := join 42 8654359101439 (by decide +kernel) v17308718202878 v17308718202879
theorem v4327179550719 : checked 41 4327179550719 = true := join 41 4327179550719 (by decide +kernel) v8654359101438 v8654359101439
theorem v2163589775359 : checked 40 2163589775359 = true := join 40 2163589775359 (by decide +kernel) v4327179550718 v4327179550719
theorem v1081794887679 : checked 39 1081794887679 = true := join 39 1081794887679 (by decide +kernel) v2163589775358 v2163589775359
theorem v540897443839 : checked 38 540897443839 = true := join 38 540897443839 (by decide +kernel) v1081794887678 v1081794887679
theorem v270448721919 : checked 37 270448721919 = true := join 37 270448721919 (by decide +kernel) v540897443838 v540897443839
theorem v135224360959 : checked 36 135224360959 = true := join 36 135224360959 (by decide +kernel) v270448721918 v270448721919
theorem v67612180479 : checked 35 67612180479 = true := join 35 67612180479 (by decide +kernel) v135224360958 v135224360959
theorem v33806090239 : checked 34 33806090239 = true := join 34 33806090239 (by decide +kernel) v67612180478 v67612180479
theorem v16903045119 : checked 33 16903045119 = true := join 33 16903045119 (by decide +kernel) v33806090238 v33806090239
theorem v8451522559 : checked 32 8451522559 = true := join 32 8451522559 (by decide +kernel) v16903045118 v16903045119
theorem v4225761279 : checked 31 4225761279 = true := join 31 4225761279 (by decide +kernel) v8451522558 v8451522559
theorem v2112880639 : checked 30 2112880639 = true := join 30 2112880639 (by decide +kernel) v4225761278 v4225761279
theorem v1056440319 : checked 29 1056440319 = true := join 29 1056440319 (by decide +kernel) v2112880638 v2112880639
theorem v528220159 : checked 28 528220159 = true := join 28 528220159 (by decide +kernel) v1056440318 v1056440319
theorem v264110079 : checked 27 264110079 = true := join 27 264110079 (by decide +kernel) v528220158 v528220159
theorem v132055039 : checked 26 132055039 = true := join 26 132055039 (by decide +kernel) v264110078 v264110079
theorem v66027519 : checked 25 66027519 = true := join 25 66027519 (by decide +kernel) v132055038 v132055039
theorem v33013759 : checked 24 33013759 = true := join 24 33013759 (by decide +kernel) v66027518 v66027519
theorem v16506879 : checked 23 16506879 = true := join 23 16506879 (by decide +kernel) v33013758 v33013759
theorem v8253439 : checked 22 8253439 = true := join 22 8253439 (by decide +kernel) v16506878 v16506879
theorem v4126719 : checked 21 4126719 = true := join 21 4126719 (by decide +kernel) v8253438 v8253439
theorem v2063359 : checked 20 2063359 = true := join 20 2063359 (by decide +kernel) v4126718 v4126719
theorem v1031679 : checked 19 1031679 = true := join 19 1031679 (by decide +kernel) v2063358 v2063359
theorem v515839 : checked 18 515839 = true := join 18 515839 (by decide +kernel) v1031678 v1031679
theorem v257919 : checked 17 257919 = true := join 17 257919 (by decide +kernel) v515838 v515839
theorem v128959 : checked 16 128959 = true := join 16 128959 (by decide +kernel) v257918 v257919
theorem v64479 : checked 15 64479 = true := join 15 64479 (by decide +kernel) v128958 v128959
theorem v32239 : checked 14 32239 = true := join 14 32239 (by decide +kernel) v64478 v64479
theorem v16119 : checked 13 16119 = true := join 13 16119 (by decide +kernel) v32238 v32239
theorem v8059 : checked 12 8059 = true := join 12 8059 (by decide +kernel) v16118 v16119
theorem v4029 : checked 11 4029 = true := join 11 4029 (by decide +kernel) v8058 v8059
theorem v2014 : checked 10 2014 = true := join 10 2014 (by decide +kernel) v4028 v4029
theorem v16120 : checked 13 16120 = true := by decide +kernel
theorem v32242 : checked 14 32242 = true := by decide +kernel
theorem v64486 : checked 15 64486 = true := by decide +kernel
theorem v128974 : checked 16 128974 = true := by decide +kernel
theorem v128975 : checked 16 128975 = true := by decide +kernel
theorem v64487 : checked 15 64487 = true := join 15 64487 (by decide +kernel) v128974 v128975
theorem v32243 : checked 14 32243 = true := join 14 32243 (by decide +kernel) v64486 v64487
theorem v16121 : checked 13 16121 = true := join 13 16121 (by decide +kernel) v32242 v32243
theorem v8060 : checked 12 8060 = true := join 12 8060 (by decide +kernel) v16120 v16121
theorem v32244 : checked 14 32244 = true := by decide +kernel
theorem v64490 : checked 15 64490 = true := by decide +kernel
theorem v128982 : checked 16 128982 = true := by decide +kernel
theorem v257966 : checked 17 257966 = true := by decide +kernel
theorem v515934 : checked 18 515934 = true := by decide +kernel
theorem v1031870 : checked 19 1031870 = true := by decide +kernel
theorem v1031871 : checked 19 1031871 = true := by decide +kernel
theorem v515935 : checked 18 515935 = true := join 18 515935 (by decide +kernel) v1031870 v1031871
theorem v257967 : checked 17 257967 = true := join 17 257967 (by decide +kernel) v515934 v515935
theorem v128983 : checked 16 128983 = true := join 16 128983 (by decide +kernel) v257966 v257967
theorem v64491 : checked 15 64491 = true := join 15 64491 (by decide +kernel) v128982 v128983
theorem v32245 : checked 14 32245 = true := join 14 32245 (by decide +kernel) v64490 v64491
theorem v16122 : checked 13 16122 = true := join 13 16122 (by decide +kernel) v32244 v32245
theorem v64492 : checked 15 64492 = true := by decide +kernel
theorem v128986 : checked 16 128986 = true := by decide +kernel
theorem v257974 : checked 17 257974 = true := by decide +kernel
theorem v257975 : checked 17 257975 = true := by decide +kernel
theorem v128987 : checked 16 128987 = true := join 16 128987 (by decide +kernel) v257974 v257975
theorem v64493 : checked 15 64493 = true := join 15 64493 (by decide +kernel) v128986 v128987
theorem v32246 : checked 14 32246 = true := join 14 32246 (by decide +kernel) v64492 v64493
theorem v128988 : checked 16 128988 = true := by decide +kernel
theorem v128989 : checked 16 128989 = true := by decide +kernel
theorem v64494 : checked 15 64494 = true := join 15 64494 (by decide +kernel) v128988 v128989
theorem v257980 : checked 17 257980 = true := by decide +kernel
theorem v515962 : checked 18 515962 = true := by decide +kernel
theorem v1031926 : checked 19 1031926 = true := by decide +kernel
theorem v2063854 : checked 20 2063854 = true := by decide +kernel
theorem v4127710 : checked 21 4127710 = true := by decide +kernel
theorem v4127711 : checked 21 4127711 = true := by decide +kernel
theorem v2063855 : checked 20 2063855 = true := join 20 2063855 (by decide +kernel) v4127710 v4127711
theorem v1031927 : checked 19 1031927 = true := join 19 1031927 (by decide +kernel) v2063854 v2063855
theorem v515963 : checked 18 515963 = true := join 18 515963 (by decide +kernel) v1031926 v1031927
theorem v257981 : checked 17 257981 = true := join 17 257981 (by decide +kernel) v515962 v515963
theorem v128990 : checked 16 128990 = true := join 16 128990 (by decide +kernel) v257980 v257981
theorem v515964 : checked 18 515964 = true := by decide +kernel
theorem v1031930 : checked 19 1031930 = true := by decide +kernel
theorem v2063862 : checked 20 2063862 = true := by decide +kernel
theorem v4127726 : checked 21 4127726 = true := by decide +kernel
theorem v8255454 : checked 22 8255454 = true := by decide +kernel
theorem v16510910 : checked 23 16510910 = true := by decide +kernel
theorem v33021822 : checked 24 33021822 = true := by decide +kernel
theorem v66043646 : checked 25 66043646 = true := by decide +kernel
theorem v132087294 : checked 26 132087294 = true := by decide +kernel
theorem v264174590 : checked 27 264174590 = true := by decide +kernel
theorem v528349182 : checked 28 528349182 = true := by decide +kernel
theorem v528349183 : checked 28 528349183 = true := by decide +kernel
theorem v264174591 : checked 27 264174591 = true := join 27 264174591 (by decide +kernel) v528349182 v528349183
theorem v132087295 : checked 26 132087295 = true := join 26 132087295 (by decide +kernel) v264174590 v264174591
theorem v66043647 : checked 25 66043647 = true := join 25 66043647 (by decide +kernel) v132087294 v132087295
theorem v33021823 : checked 24 33021823 = true := join 24 33021823 (by decide +kernel) v66043646 v66043647
theorem v16510911 : checked 23 16510911 = true := join 23 16510911 (by decide +kernel) v33021822 v33021823
theorem v8255455 : checked 22 8255455 = true := join 22 8255455 (by decide +kernel) v16510910 v16510911
theorem v4127727 : checked 21 4127727 = true := join 21 4127727 (by decide +kernel) v8255454 v8255455
theorem v2063863 : checked 20 2063863 = true := join 20 2063863 (by decide +kernel) v4127726 v4127727
theorem v1031931 : checked 19 1031931 = true := join 19 1031931 (by decide +kernel) v2063862 v2063863
theorem v515965 : checked 18 515965 = true := join 18 515965 (by decide +kernel) v1031930 v1031931
theorem v257982 : checked 17 257982 = true := join 17 257982 (by decide +kernel) v515964 v515965
theorem v515966 : checked 18 515966 = true := by decide +kernel
theorem v1031934 : checked 19 1031934 = true := by decide +kernel
theorem v2063870 : checked 20 2063870 = true := by decide +kernel
theorem v4127742 : checked 21 4127742 = true := by decide +kernel
theorem v8255486 : checked 22 8255486 = true := by decide +kernel
theorem v16510974 : checked 23 16510974 = true := by decide +kernel
theorem v33021950 : checked 24 33021950 = true := by decide +kernel
theorem v66043902 : checked 25 66043902 = true := by decide +kernel
theorem v132087806 : checked 26 132087806 = true := by decide +kernel
theorem v264175614 : checked 27 264175614 = true := by decide +kernel
theorem v528351230 : checked 28 528351230 = true := by decide +kernel
theorem v1056702462 : checked 29 1056702462 = true := by decide +kernel
theorem v2113404926 : checked 30 2113404926 = true := by decide +kernel
theorem v4226809854 : checked 31 4226809854 = true := by decide +kernel
theorem v8453619710 : checked 32 8453619710 = true := by decide +kernel
theorem v16907239422 : checked 33 16907239422 = true := by decide +kernel
theorem v33814478846 : checked 34 33814478846 = true := by decide +kernel
theorem v67628957694 : checked 35 67628957694 = true := by decide +kernel
theorem v135257915390 : checked 36 135257915390 = true := by decide +kernel
theorem v270515830782 : checked 37 270515830782 = true := by decide +kernel
theorem v541031661566 : checked 38 541031661566 = true := by decide +kernel
theorem v1082063323134 : checked 39 1082063323134 = true := by decide +kernel
theorem v2164126646270 : checked 40 2164126646270 = true := by decide +kernel
theorem v4328253292542 : checked 41 4328253292542 = true := by decide +kernel
theorem v8656506585086 : checked 42 8656506585086 = true := by decide +kernel
theorem v17313013170174 : checked 43 17313013170174 = true := by decide +kernel
theorem v34626026340350 : checked 44 34626026340350 = true := by decide +kernel
theorem v69252052680702 : checked 45 69252052680702 = true := by decide +kernel
theorem v69252052680703 : checked 45 69252052680703 = true := by decide +kernel
theorem v34626026340351 : checked 44 34626026340351 = true := join 44 34626026340351 (by decide +kernel) v69252052680702 v69252052680703
theorem v17313013170175 : checked 43 17313013170175 = true := join 43 17313013170175 (by decide +kernel) v34626026340350 v34626026340351
theorem v8656506585087 : checked 42 8656506585087 = true := join 42 8656506585087 (by decide +kernel) v17313013170174 v17313013170175
theorem v4328253292543 : checked 41 4328253292543 = true := join 41 4328253292543 (by decide +kernel) v8656506585086 v8656506585087
theorem v2164126646271 : checked 40 2164126646271 = true := join 40 2164126646271 (by decide +kernel) v4328253292542 v4328253292543
theorem v1082063323135 : checked 39 1082063323135 = true := join 39 1082063323135 (by decide +kernel) v2164126646270 v2164126646271
theorem v541031661567 : checked 38 541031661567 = true := join 38 541031661567 (by decide +kernel) v1082063323134 v1082063323135
theorem v270515830783 : checked 37 270515830783 = true := join 37 270515830783 (by decide +kernel) v541031661566 v541031661567
theorem v135257915391 : checked 36 135257915391 = true := join 36 135257915391 (by decide +kernel) v270515830782 v270515830783
theorem v67628957695 : checked 35 67628957695 = true := join 35 67628957695 (by decide +kernel) v135257915390 v135257915391
theorem v33814478847 : checked 34 33814478847 = true := join 34 33814478847 (by decide +kernel) v67628957694 v67628957695
theorem v16907239423 : checked 33 16907239423 = true := join 33 16907239423 (by decide +kernel) v33814478846 v33814478847
theorem v8453619711 : checked 32 8453619711 = true := join 32 8453619711 (by decide +kernel) v16907239422 v16907239423
theorem v4226809855 : checked 31 4226809855 = true := join 31 4226809855 (by decide +kernel) v8453619710 v8453619711
theorem v2113404927 : checked 30 2113404927 = true := join 30 2113404927 (by decide +kernel) v4226809854 v4226809855
theorem v1056702463 : checked 29 1056702463 = true := join 29 1056702463 (by decide +kernel) v2113404926 v2113404927
theorem v528351231 : checked 28 528351231 = true := join 28 528351231 (by decide +kernel) v1056702462 v1056702463
theorem v264175615 : checked 27 264175615 = true := join 27 264175615 (by decide +kernel) v528351230 v528351231
theorem v132087807 : checked 26 132087807 = true := join 26 132087807 (by decide +kernel) v264175614 v264175615
theorem v66043903 : checked 25 66043903 = true := join 25 66043903 (by decide +kernel) v132087806 v132087807
theorem v33021951 : checked 24 33021951 = true := join 24 33021951 (by decide +kernel) v66043902 v66043903
theorem v16510975 : checked 23 16510975 = true := join 23 16510975 (by decide +kernel) v33021950 v33021951
theorem v8255487 : checked 22 8255487 = true := join 22 8255487 (by decide +kernel) v16510974 v16510975
theorem v4127743 : checked 21 4127743 = true := join 21 4127743 (by decide +kernel) v8255486 v8255487
theorem v2063871 : checked 20 2063871 = true := join 20 2063871 (by decide +kernel) v4127742 v4127743
theorem v1031935 : checked 19 1031935 = true := join 19 1031935 (by decide +kernel) v2063870 v2063871
theorem v515967 : checked 18 515967 = true := join 18 515967 (by decide +kernel) v1031934 v1031935
theorem v257983 : checked 17 257983 = true := join 17 257983 (by decide +kernel) v515966 v515967
theorem v128991 : checked 16 128991 = true := join 16 128991 (by decide +kernel) v257982 v257983
theorem v64495 : checked 15 64495 = true := join 15 64495 (by decide +kernel) v128990 v128991
theorem v32247 : checked 14 32247 = true := join 14 32247 (by decide +kernel) v64494 v64495
theorem v16123 : checked 13 16123 = true := join 13 16123 (by decide +kernel) v32246 v32247
theorem v8061 : checked 12 8061 = true := join 12 8061 (by decide +kernel) v16122 v16123
theorem v4030 : checked 11 4030 = true := join 11 4030 (by decide +kernel) v8060 v8061

end Erdos789
