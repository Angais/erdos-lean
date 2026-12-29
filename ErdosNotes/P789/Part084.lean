import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2004 : checked 10 2004 = true := by decide +kernel
theorem v4010 : checked 11 4010 = true := by decide +kernel
theorem v8022 : checked 12 8022 = true := by decide +kernel
theorem v16046 : checked 13 16046 = true := by decide +kernel
theorem v32094 : checked 14 32094 = true := by decide +kernel
theorem v64190 : checked 15 64190 = true := by decide +kernel
theorem v128382 : checked 16 128382 = true := by decide +kernel
theorem v256766 : checked 17 256766 = true := by decide +kernel
theorem v513534 : checked 18 513534 = true := by decide +kernel
theorem v1027070 : checked 19 1027070 = true := by decide +kernel
theorem v2054142 : checked 20 2054142 = true := by decide +kernel
theorem v4108286 : checked 21 4108286 = true := by decide +kernel
theorem v8216574 : checked 22 8216574 = true := by decide +kernel
theorem v16433150 : checked 23 16433150 = true := by decide +kernel
theorem v32866302 : checked 24 32866302 = true := by decide +kernel
theorem v65732606 : checked 25 65732606 = true := by decide +kernel
theorem v65732607 : checked 25 65732607 = true := by decide +kernel
theorem v32866303 : checked 24 32866303 = true := join 24 32866303 (by decide +kernel) v65732606 v65732607
theorem v16433151 : checked 23 16433151 = true := join 23 16433151 (by decide +kernel) v32866302 v32866303
theorem v8216575 : checked 22 8216575 = true := join 22 8216575 (by decide +kernel) v16433150 v16433151
theorem v4108287 : checked 21 4108287 = true := join 21 4108287 (by decide +kernel) v8216574 v8216575
theorem v2054143 : checked 20 2054143 = true := join 20 2054143 (by decide +kernel) v4108286 v4108287
theorem v1027071 : checked 19 1027071 = true := join 19 1027071 (by decide +kernel) v2054142 v2054143
theorem v513535 : checked 18 513535 = true := join 18 513535 (by decide +kernel) v1027070 v1027071
theorem v256767 : checked 17 256767 = true := join 17 256767 (by decide +kernel) v513534 v513535
theorem v128383 : checked 16 128383 = true := join 16 128383 (by decide +kernel) v256766 v256767
theorem v64191 : checked 15 64191 = true := join 15 64191 (by decide +kernel) v128382 v128383
theorem v32095 : checked 14 32095 = true := join 14 32095 (by decide +kernel) v64190 v64191
theorem v16047 : checked 13 16047 = true := join 13 16047 (by decide +kernel) v32094 v32095
theorem v8023 : checked 12 8023 = true := join 12 8023 (by decide +kernel) v16046 v16047
theorem v4011 : checked 11 4011 = true := join 11 4011 (by decide +kernel) v8022 v8023
theorem v2005 : checked 10 2005 = true := join 10 2005 (by decide +kernel) v4010 v4011
theorem v1002 : checked 9 1002 = true := join 9 1002 (by decide +kernel) v2004 v2005
theorem v4012 : checked 11 4012 = true := by decide +kernel
theorem v8026 : checked 12 8026 = true := by decide +kernel
theorem v16054 : checked 13 16054 = true := by decide +kernel
theorem v32110 : checked 14 32110 = true := by decide +kernel
theorem v64222 : checked 15 64222 = true := by decide +kernel
theorem v128446 : checked 16 128446 = true := by decide +kernel
theorem v256894 : checked 17 256894 = true := by decide +kernel
theorem v513790 : checked 18 513790 = true := by decide +kernel
theorem v1027582 : checked 19 1027582 = true := by decide +kernel
theorem v1027583 : checked 19 1027583 = true := by decide +kernel
theorem v513791 : checked 18 513791 = true := join 18 513791 (by decide +kernel) v1027582 v1027583
theorem v256895 : checked 17 256895 = true := join 17 256895 (by decide +kernel) v513790 v513791
theorem v128447 : checked 16 128447 = true := join 16 128447 (by decide +kernel) v256894 v256895
theorem v64223 : checked 15 64223 = true := join 15 64223 (by decide +kernel) v128446 v128447
theorem v32111 : checked 14 32111 = true := join 14 32111 (by decide +kernel) v64222 v64223
theorem v16055 : checked 13 16055 = true := join 13 16055 (by decide +kernel) v32110 v32111
theorem v8027 : checked 12 8027 = true := join 12 8027 (by decide +kernel) v16054 v16055
theorem v4013 : checked 11 4013 = true := join 11 4013 (by decide +kernel) v8026 v8027
theorem v2006 : checked 10 2006 = true := join 10 2006 (by decide +kernel) v4012 v4013
theorem v8028 : checked 12 8028 = true := by decide +kernel
theorem v16058 : checked 13 16058 = true := by decide +kernel
theorem v32118 : checked 14 32118 = true := by decide +kernel
theorem v64238 : checked 15 64238 = true := by decide +kernel
theorem v128478 : checked 16 128478 = true := by decide +kernel
theorem v256958 : checked 17 256958 = true := by decide +kernel
theorem v513918 : checked 18 513918 = true := by decide +kernel
theorem v1027838 : checked 19 1027838 = true := by decide +kernel
theorem v2055678 : checked 20 2055678 = true := by decide +kernel
theorem v2055679 : checked 20 2055679 = true := by decide +kernel
theorem v1027839 : checked 19 1027839 = true := join 19 1027839 (by decide +kernel) v2055678 v2055679
theorem v513919 : checked 18 513919 = true := join 18 513919 (by decide +kernel) v1027838 v1027839
theorem v256959 : checked 17 256959 = true := join 17 256959 (by decide +kernel) v513918 v513919
theorem v128479 : checked 16 128479 = true := join 16 128479 (by decide +kernel) v256958 v256959
theorem v64239 : checked 15 64239 = true := join 15 64239 (by decide +kernel) v128478 v128479
theorem v32119 : checked 14 32119 = true := join 14 32119 (by decide +kernel) v64238 v64239
theorem v16059 : checked 13 16059 = true := join 13 16059 (by decide +kernel) v32118 v32119
theorem v8029 : checked 12 8029 = true := join 12 8029 (by decide +kernel) v16058 v16059
theorem v4014 : checked 11 4014 = true := join 11 4014 (by decide +kernel) v8028 v8029
theorem v16060 : checked 13 16060 = true := by decide +kernel
theorem v32122 : checked 14 32122 = true := by decide +kernel
theorem v64246 : checked 15 64246 = true := by decide +kernel
theorem v128494 : checked 16 128494 = true := by decide +kernel
theorem v256990 : checked 17 256990 = true := by decide +kernel
theorem v513982 : checked 18 513982 = true := by decide +kernel
theorem v513983 : checked 18 513983 = true := by decide +kernel
theorem v256991 : checked 17 256991 = true := join 17 256991 (by decide +kernel) v513982 v513983
theorem v128495 : checked 16 128495 = true := join 16 128495 (by decide +kernel) v256990 v256991
theorem v64247 : checked 15 64247 = true := join 15 64247 (by decide +kernel) v128494 v128495
theorem v32123 : checked 14 32123 = true := join 14 32123 (by decide +kernel) v64246 v64247
theorem v16061 : checked 13 16061 = true := join 13 16061 (by decide +kernel) v32122 v32123
theorem v8030 : checked 12 8030 = true := join 12 8030 (by decide +kernel) v16060 v16061
theorem v32124 : checked 14 32124 = true := by decide +kernel
theorem v64250 : checked 15 64250 = true := by decide +kernel
theorem v128502 : checked 16 128502 = true := by decide +kernel
theorem v257006 : checked 17 257006 = true := by decide +kernel
theorem v257007 : checked 17 257007 = true := by decide +kernel
theorem v128503 : checked 16 128503 = true := join 16 128503 (by decide +kernel) v257006 v257007
theorem v64251 : checked 15 64251 = true := join 15 64251 (by decide +kernel) v128502 v128503
theorem v32125 : checked 14 32125 = true := join 14 32125 (by decide +kernel) v64250 v64251
theorem v16062 : checked 13 16062 = true := join 13 16062 (by decide +kernel) v32124 v32125
theorem v64252 : checked 15 64252 = true := by decide +kernel
theorem v128506 : checked 16 128506 = true := by decide +kernel
theorem v257014 : checked 17 257014 = true := by decide +kernel
theorem v514030 : checked 18 514030 = true := by decide +kernel
theorem v1028062 : checked 19 1028062 = true := by decide +kernel
theorem v2056126 : checked 20 2056126 = true := by decide +kernel
theorem v4112254 : checked 21 4112254 = true := by decide +kernel
theorem v8224510 : checked 22 8224510 = true := by decide +kernel
theorem v16449022 : checked 23 16449022 = true := by decide +kernel
theorem v32898046 : checked 24 32898046 = true := by decide +kernel
theorem v32898047 : checked 24 32898047 = true := by decide +kernel
theorem v16449023 : checked 23 16449023 = true := join 23 16449023 (by decide +kernel) v32898046 v32898047
theorem v8224511 : checked 22 8224511 = true := join 22 8224511 (by decide +kernel) v16449022 v16449023
theorem v4112255 : checked 21 4112255 = true := join 21 4112255 (by decide +kernel) v8224510 v8224511
theorem v2056127 : checked 20 2056127 = true := join 20 2056127 (by decide +kernel) v4112254 v4112255
theorem v1028063 : checked 19 1028063 = true := join 19 1028063 (by decide +kernel) v2056126 v2056127
theorem v514031 : checked 18 514031 = true := join 18 514031 (by decide +kernel) v1028062 v1028063
theorem v257015 : checked 17 257015 = true := join 17 257015 (by decide +kernel) v514030 v514031
theorem v128507 : checked 16 128507 = true := join 16 128507 (by decide +kernel) v257014 v257015
theorem v64253 : checked 15 64253 = true := join 15 64253 (by decide +kernel) v128506 v128507
theorem v32126 : checked 14 32126 = true := join 14 32126 (by decide +kernel) v64252 v64253
theorem v128508 : checked 16 128508 = true := by decide +kernel
theorem v257018 : checked 17 257018 = true := by decide +kernel
theorem v514038 : checked 18 514038 = true := by decide +kernel
theorem v1028078 : checked 19 1028078 = true := by decide +kernel
theorem v1028079 : checked 19 1028079 = true := by decide +kernel
theorem v514039 : checked 18 514039 = true := join 18 514039 (by decide +kernel) v1028078 v1028079
theorem v257019 : checked 17 257019 = true := join 17 257019 (by decide +kernel) v514038 v514039
theorem v128509 : checked 16 128509 = true := join 16 128509 (by decide +kernel) v257018 v257019
theorem v64254 : checked 15 64254 = true := join 15 64254 (by decide +kernel) v128508 v128509
theorem v257020 : checked 17 257020 = true := by decide +kernel
theorem v514042 : checked 18 514042 = true := by decide +kernel
theorem v1028086 : checked 19 1028086 = true := by decide +kernel
theorem v2056174 : checked 20 2056174 = true := by decide +kernel
theorem v4112350 : checked 21 4112350 = true := by decide +kernel
theorem v8224702 : checked 22 8224702 = true := by decide +kernel
theorem v16449406 : checked 23 16449406 = true := by decide +kernel
theorem v16449407 : checked 23 16449407 = true := by decide +kernel
theorem v8224703 : checked 22 8224703 = true := join 22 8224703 (by decide +kernel) v16449406 v16449407
theorem v4112351 : checked 21 4112351 = true := join 21 4112351 (by decide +kernel) v8224702 v8224703
theorem v2056175 : checked 20 2056175 = true := join 20 2056175 (by decide +kernel) v4112350 v4112351
theorem v1028087 : checked 19 1028087 = true := join 19 1028087 (by decide +kernel) v2056174 v2056175
theorem v514043 : checked 18 514043 = true := join 18 514043 (by decide +kernel) v1028086 v1028087
theorem v257021 : checked 17 257021 = true := join 17 257021 (by decide +kernel) v514042 v514043
theorem v128510 : checked 16 128510 = true := join 16 128510 (by decide +kernel) v257020 v257021
theorem v514044 : checked 18 514044 = true := by decide +kernel
theorem v1028090 : checked 19 1028090 = true := by decide +kernel
theorem v2056182 : checked 20 2056182 = true := by decide +kernel
theorem v4112366 : checked 21 4112366 = true := by decide +kernel
theorem v8224734 : checked 22 8224734 = true := by decide +kernel
theorem v16449470 : checked 23 16449470 = true := by decide +kernel
theorem v32898942 : checked 24 32898942 = true := by decide +kernel
theorem v65797886 : checked 25 65797886 = true := by decide +kernel
theorem v131595774 : checked 26 131595774 = true := by decide +kernel
theorem v263191550 : checked 27 263191550 = true := by decide +kernel
theorem v526383102 : checked 28 526383102 = true := by decide +kernel
theorem v1052766206 : checked 29 1052766206 = true := by decide +kernel
theorem v2105532414 : checked 30 2105532414 = true := by decide +kernel
theorem v2105532415 : checked 30 2105532415 = true := by decide +kernel
theorem v1052766207 : checked 29 1052766207 = true := join 29 1052766207 (by decide +kernel) v2105532414 v2105532415
theorem v526383103 : checked 28 526383103 = true := join 28 526383103 (by decide +kernel) v1052766206 v1052766207
theorem v263191551 : checked 27 263191551 = true := join 27 263191551 (by decide +kernel) v526383102 v526383103
theorem v131595775 : checked 26 131595775 = true := join 26 131595775 (by decide +kernel) v263191550 v263191551
theorem v65797887 : checked 25 65797887 = true := join 25 65797887 (by decide +kernel) v131595774 v131595775
theorem v32898943 : checked 24 32898943 = true := join 24 32898943 (by decide +kernel) v65797886 v65797887
theorem v16449471 : checked 23 16449471 = true := join 23 16449471 (by decide +kernel) v32898942 v32898943
theorem v8224735 : checked 22 8224735 = true := join 22 8224735 (by decide +kernel) v16449470 v16449471
theorem v4112367 : checked 21 4112367 = true := join 21 4112367 (by decide +kernel) v8224734 v8224735
theorem v2056183 : checked 20 2056183 = true := join 20 2056183 (by decide +kernel) v4112366 v4112367
theorem v1028091 : checked 19 1028091 = true := join 19 1028091 (by decide +kernel) v2056182 v2056183
theorem v514045 : checked 18 514045 = true := join 18 514045 (by decide +kernel) v1028090 v1028091
theorem v257022 : checked 17 257022 = true := join 17 257022 (by decide +kernel) v514044 v514045
theorem v1028092 : checked 19 1028092 = true := by decide +kernel
theorem v2056186 : checked 20 2056186 = true := by decide +kernel
theorem v2056187 : checked 20 2056187 = true := by decide +kernel
theorem v1028093 : checked 19 1028093 = true := join 19 1028093 (by decide +kernel) v2056186 v2056187
theorem v514046 : checked 18 514046 = true := join 18 514046 (by decide +kernel) v1028092 v1028093
theorem v2056188 : checked 20 2056188 = true := by decide +kernel
theorem v4112378 : checked 21 4112378 = true := by decide +kernel
theorem v4112379 : checked 21 4112379 = true := by decide +kernel
theorem v2056189 : checked 20 2056189 = true := join 20 2056189 (by decide +kernel) v4112378 v4112379
theorem v1028094 : checked 19 1028094 = true := join 19 1028094 (by decide +kernel) v2056188 v2056189
theorem v2056190 : checked 20 2056190 = true := by decide +kernel
theorem v8224764 : checked 22 8224764 = true := by decide +kernel
theorem v16449530 : checked 23 16449530 = true := by decide +kernel
theorem v32899062 : checked 24 32899062 = true := by decide +kernel
theorem v32899063 : checked 24 32899063 = true := by decide +kernel
theorem v16449531 : checked 23 16449531 = true := join 23 16449531 (by decide +kernel) v32899062 v32899063
theorem v8224765 : checked 22 8224765 = true := join 22 8224765 (by decide +kernel) v16449530 v16449531
theorem v4112382 : checked 21 4112382 = true := join 21 4112382 (by decide +kernel) v8224764 v8224765
theorem v8224766 : checked 22 8224766 = true := by decide +kernel
theorem v16449534 : checked 23 16449534 = true := by decide +kernel
theorem v32899070 : checked 24 32899070 = true := by decide +kernel
theorem v65798142 : checked 25 65798142 = true := by decide +kernel
theorem v131596286 : checked 26 131596286 = true := by decide +kernel
theorem v263192574 : checked 27 263192574 = true := by decide +kernel
theorem v526385150 : checked 28 526385150 = true := by decide +kernel
theorem v1052770302 : checked 29 1052770302 = true := by decide +kernel
theorem v2105540606 : checked 30 2105540606 = true := by decide +kernel
theorem v4211081214 : checked 31 4211081214 = true := by decide +kernel
theorem v8422162430 : checked 32 8422162430 = true := by decide +kernel
theorem v16844324862 : checked 33 16844324862 = true := by decide +kernel
theorem v33688649726 : checked 34 33688649726 = true := by decide +kernel
theorem v67377299454 : checked 35 67377299454 = true := by decide +kernel
theorem v134754598910 : checked 36 134754598910 = true := by decide +kernel
theorem v269509197822 : checked 37 269509197822 = true := by decide +kernel
theorem v539018395646 : checked 38 539018395646 = true := by decide +kernel
theorem v1078036791294 : checked 39 1078036791294 = true := by decide +kernel
theorem v2156073582590 : checked 40 2156073582590 = true := by decide +kernel
theorem v4312147165182 : checked 41 4312147165182 = true := by decide +kernel
theorem v8624294330366 : checked 42 8624294330366 = true := by decide +kernel
theorem v17248588660734 : checked 43 17248588660734 = true := by decide +kernel
theorem v34497177321470 : checked 44 34497177321470 = true := by decide +kernel
theorem v68994354642942 : checked 45 68994354642942 = true := by decide +kernel
theorem v137988709285886 : checked 46 137988709285886 = true := by decide +kernel
theorem v275977418571774 : checked 47 275977418571774 = true := by decide +kernel
theorem v275977418571775 : checked 47 275977418571775 = true := by decide +kernel
theorem v137988709285887 : checked 46 137988709285887 = true := join 46 137988709285887 (by decide +kernel) v275977418571774 v275977418571775
theorem v68994354642943 : checked 45 68994354642943 = true := join 45 68994354642943 (by decide +kernel) v137988709285886 v137988709285887
theorem v34497177321471 : checked 44 34497177321471 = true := join 44 34497177321471 (by decide +kernel) v68994354642942 v68994354642943
theorem v17248588660735 : checked 43 17248588660735 = true := join 43 17248588660735 (by decide +kernel) v34497177321470 v34497177321471
theorem v8624294330367 : checked 42 8624294330367 = true := join 42 8624294330367 (by decide +kernel) v17248588660734 v17248588660735
theorem v4312147165183 : checked 41 4312147165183 = true := join 41 4312147165183 (by decide +kernel) v8624294330366 v8624294330367
theorem v2156073582591 : checked 40 2156073582591 = true := join 40 2156073582591 (by decide +kernel) v4312147165182 v4312147165183
theorem v1078036791295 : checked 39 1078036791295 = true := join 39 1078036791295 (by decide +kernel) v2156073582590 v2156073582591
theorem v539018395647 : checked 38 539018395647 = true := join 38 539018395647 (by decide +kernel) v1078036791294 v1078036791295
theorem v269509197823 : checked 37 269509197823 = true := join 37 269509197823 (by decide +kernel) v539018395646 v539018395647
theorem v134754598911 : checked 36 134754598911 = true := join 36 134754598911 (by decide +kernel) v269509197822 v269509197823
theorem v67377299455 : checked 35 67377299455 = true := join 35 67377299455 (by decide +kernel) v134754598910 v134754598911
theorem v33688649727 : checked 34 33688649727 = true := join 34 33688649727 (by decide +kernel) v67377299454 v67377299455
theorem v16844324863 : checked 33 16844324863 = true := join 33 16844324863 (by decide +kernel) v33688649726 v33688649727
theorem v8422162431 : checked 32 8422162431 = true := join 32 8422162431 (by decide +kernel) v16844324862 v16844324863
theorem v4211081215 : checked 31 4211081215 = true := join 31 4211081215 (by decide +kernel) v8422162430 v8422162431
theorem v2105540607 : checked 30 2105540607 = true := join 30 2105540607 (by decide +kernel) v4211081214 v4211081215
theorem v1052770303 : checked 29 1052770303 = true := join 29 1052770303 (by decide +kernel) v2105540606 v2105540607
theorem v526385151 : checked 28 526385151 = true := join 28 526385151 (by decide +kernel) v1052770302 v1052770303
theorem v263192575 : checked 27 263192575 = true := join 27 263192575 (by decide +kernel) v526385150 v526385151
theorem v131596287 : checked 26 131596287 = true := join 26 131596287 (by decide +kernel) v263192574 v263192575
theorem v65798143 : checked 25 65798143 = true := join 25 65798143 (by decide +kernel) v131596286 v131596287
theorem v32899071 : checked 24 32899071 = true := join 24 32899071 (by decide +kernel) v65798142 v65798143
theorem v16449535 : checked 23 16449535 = true := join 23 16449535 (by decide +kernel) v32899070 v32899071
theorem v8224767 : checked 22 8224767 = true := join 22 8224767 (by decide +kernel) v16449534 v16449535
theorem v4112383 : checked 21 4112383 = true := join 21 4112383 (by decide +kernel) v8224766 v8224767
theorem v2056191 : checked 20 2056191 = true := join 20 2056191 (by decide +kernel) v4112382 v4112383
theorem v1028095 : checked 19 1028095 = true := join 19 1028095 (by decide +kernel) v2056190 v2056191
theorem v514047 : checked 18 514047 = true := join 18 514047 (by decide +kernel) v1028094 v1028095
theorem v257023 : checked 17 257023 = true := join 17 257023 (by decide +kernel) v514046 v514047
theorem v128511 : checked 16 128511 = true := join 16 128511 (by decide +kernel) v257022 v257023
theorem v64255 : checked 15 64255 = true := join 15 64255 (by decide +kernel) v128510 v128511
theorem v32127 : checked 14 32127 = true := join 14 32127 (by decide +kernel) v64254 v64255
theorem v16063 : checked 13 16063 = true := join 13 16063 (by decide +kernel) v32126 v32127
theorem v8031 : checked 12 8031 = true := join 12 8031 (by decide +kernel) v16062 v16063
theorem v4015 : checked 11 4015 = true := join 11 4015 (by decide +kernel) v8030 v8031
theorem v2007 : checked 10 2007 = true := join 10 2007 (by decide +kernel) v4014 v4015
theorem v1003 : checked 9 1003 = true := join 9 1003 (by decide +kernel) v2006 v2007
theorem v501 : checked 8 501 = true := join 8 501 (by decide +kernel) v1002 v1003

end Erdos789
