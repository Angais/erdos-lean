import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v500 : checked 8 500 = true := by decide +kernel
theorem v1002 : checked 9 1002 = true := by decide +kernel
theorem v2006 : checked 10 2006 = true := by decide +kernel
theorem v4014 : checked 11 4014 = true := by decide +kernel
theorem v8030 : checked 12 8030 = true := by decide +kernel
theorem v16062 : checked 13 16062 = true := by decide +kernel
theorem v32126 : checked 14 32126 = true := by decide +kernel
theorem v64254 : checked 15 64254 = true := by decide +kernel
theorem v128510 : checked 16 128510 = true := by decide +kernel
theorem v257022 : checked 17 257022 = true := by decide +kernel
theorem v514046 : checked 18 514046 = true := by decide +kernel
theorem v1028094 : checked 19 1028094 = true := by decide +kernel
theorem v2056190 : checked 20 2056190 = true := by decide +kernel
theorem v4112382 : checked 21 4112382 = true := by decide +kernel
theorem v4112383 : checked 21 4112383 = true := by decide +kernel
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
theorem v250 : checked 7 250 = true := join 7 250 (by decide +kernel) v500 v501
theorem v1004 : checked 9 1004 = true := by decide +kernel
theorem v2010 : checked 10 2010 = true := by decide +kernel
theorem v4022 : checked 11 4022 = true := by decide +kernel
theorem v8046 : checked 12 8046 = true := by decide +kernel
theorem v16094 : checked 13 16094 = true := by decide +kernel
theorem v32190 : checked 14 32190 = true := by decide +kernel
theorem v64382 : checked 15 64382 = true := by decide +kernel
theorem v128766 : checked 16 128766 = true := by decide +kernel
theorem v257534 : checked 17 257534 = true := by decide +kernel
theorem v515070 : checked 18 515070 = true := by decide +kernel
theorem v1030142 : checked 19 1030142 = true := by decide +kernel
theorem v2060286 : checked 20 2060286 = true := by decide +kernel
theorem v4120574 : checked 21 4120574 = true := by decide +kernel
theorem v8241150 : checked 22 8241150 = true := by decide +kernel
theorem v8241151 : checked 22 8241151 = true := by decide +kernel
theorem v4120575 : checked 21 4120575 = true := join 21 4120575 (by decide +kernel) v8241150 v8241151
theorem v2060287 : checked 20 2060287 = true := join 20 2060287 (by decide +kernel) v4120574 v4120575
theorem v1030143 : checked 19 1030143 = true := join 19 1030143 (by decide +kernel) v2060286 v2060287
theorem v515071 : checked 18 515071 = true := join 18 515071 (by decide +kernel) v1030142 v1030143
theorem v257535 : checked 17 257535 = true := join 17 257535 (by decide +kernel) v515070 v515071
theorem v128767 : checked 16 128767 = true := join 16 128767 (by decide +kernel) v257534 v257535
theorem v64383 : checked 15 64383 = true := join 15 64383 (by decide +kernel) v128766 v128767
theorem v32191 : checked 14 32191 = true := join 14 32191 (by decide +kernel) v64382 v64383
theorem v16095 : checked 13 16095 = true := join 13 16095 (by decide +kernel) v32190 v32191
theorem v8047 : checked 12 8047 = true := join 12 8047 (by decide +kernel) v16094 v16095
theorem v4023 : checked 11 4023 = true := join 11 4023 (by decide +kernel) v8046 v8047
theorem v2011 : checked 10 2011 = true := join 10 2011 (by decide +kernel) v4022 v4023
theorem v1005 : checked 9 1005 = true := join 9 1005 (by decide +kernel) v2010 v2011
theorem v502 : checked 8 502 = true := join 8 502 (by decide +kernel) v1004 v1005
theorem v2012 : checked 10 2012 = true := by decide +kernel
theorem v4026 : checked 11 4026 = true := by decide +kernel
theorem v8054 : checked 12 8054 = true := by decide +kernel
theorem v16110 : checked 13 16110 = true := by decide +kernel
theorem v32222 : checked 14 32222 = true := by decide +kernel
theorem v64446 : checked 15 64446 = true := by decide +kernel
theorem v128894 : checked 16 128894 = true := by decide +kernel
theorem v257790 : checked 17 257790 = true := by decide +kernel
theorem v515582 : checked 18 515582 = true := by decide +kernel
theorem v1031166 : checked 19 1031166 = true := by decide +kernel
theorem v2062334 : checked 20 2062334 = true := by decide +kernel
theorem v2062335 : checked 20 2062335 = true := by decide +kernel
theorem v1031167 : checked 19 1031167 = true := join 19 1031167 (by decide +kernel) v2062334 v2062335
theorem v515583 : checked 18 515583 = true := join 18 515583 (by decide +kernel) v1031166 v1031167
theorem v257791 : checked 17 257791 = true := join 17 257791 (by decide +kernel) v515582 v515583
theorem v128895 : checked 16 128895 = true := join 16 128895 (by decide +kernel) v257790 v257791
theorem v64447 : checked 15 64447 = true := join 15 64447 (by decide +kernel) v128894 v128895
theorem v32223 : checked 14 32223 = true := join 14 32223 (by decide +kernel) v64446 v64447
theorem v16111 : checked 13 16111 = true := join 13 16111 (by decide +kernel) v32222 v32223
theorem v8055 : checked 12 8055 = true := join 12 8055 (by decide +kernel) v16110 v16111
theorem v4027 : checked 11 4027 = true := join 11 4027 (by decide +kernel) v8054 v8055
theorem v2013 : checked 10 2013 = true := join 10 2013 (by decide +kernel) v4026 v4027
theorem v1006 : checked 9 1006 = true := join 9 1006 (by decide +kernel) v2012 v2013
theorem v4028 : checked 11 4028 = true := by decide +kernel
theorem v8058 : checked 12 8058 = true := by decide +kernel
theorem v16118 : checked 13 16118 = true := by decide +kernel
theorem v32238 : checked 14 32238 = true := by decide +kernel
theorem v64478 : checked 15 64478 = true := by decide +kernel
theorem v128958 : checked 16 128958 = true := by decide +kernel
theorem v257918 : checked 17 257918 = true := by decide +kernel
theorem v515838 : checked 18 515838 = true := by decide +kernel
theorem v1031678 : checked 19 1031678 = true := by decide +kernel
theorem v2063358 : checked 20 2063358 = true := by decide +kernel
theorem v4126718 : checked 21 4126718 = true := by decide +kernel
theorem v4126719 : checked 21 4126719 = true := by decide +kernel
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
theorem v8060 : checked 12 8060 = true := by decide +kernel
theorem v16122 : checked 13 16122 = true := by decide +kernel
theorem v32246 : checked 14 32246 = true := by decide +kernel
theorem v64494 : checked 15 64494 = true := by decide +kernel
theorem v128990 : checked 16 128990 = true := by decide +kernel
theorem v257982 : checked 17 257982 = true := by decide +kernel
theorem v515966 : checked 18 515966 = true := by decide +kernel
theorem v1031934 : checked 19 1031934 = true := by decide +kernel
theorem v2063870 : checked 20 2063870 = true := by decide +kernel
theorem v2063871 : checked 20 2063871 = true := by decide +kernel
theorem v1031935 : checked 19 1031935 = true := join 19 1031935 (by decide +kernel) v2063870 v2063871
theorem v515967 : checked 18 515967 = true := join 18 515967 (by decide +kernel) v1031934 v1031935
theorem v257983 : checked 17 257983 = true := join 17 257983 (by decide +kernel) v515966 v515967
theorem v128991 : checked 16 128991 = true := join 16 128991 (by decide +kernel) v257982 v257983
theorem v64495 : checked 15 64495 = true := join 15 64495 (by decide +kernel) v128990 v128991
theorem v32247 : checked 14 32247 = true := join 14 32247 (by decide +kernel) v64494 v64495
theorem v16123 : checked 13 16123 = true := join 13 16123 (by decide +kernel) v32246 v32247
theorem v8061 : checked 12 8061 = true := join 12 8061 (by decide +kernel) v16122 v16123
theorem v4030 : checked 11 4030 = true := join 11 4030 (by decide +kernel) v8060 v8061
theorem v16124 : checked 13 16124 = true := by decide +kernel
theorem v32250 : checked 14 32250 = true := by decide +kernel
theorem v64502 : checked 15 64502 = true := by decide +kernel
theorem v129006 : checked 16 129006 = true := by decide +kernel
theorem v258014 : checked 17 258014 = true := by decide +kernel
theorem v516030 : checked 18 516030 = true := by decide +kernel
theorem v1032062 : checked 19 1032062 = true := by decide +kernel
theorem v2064126 : checked 20 2064126 = true := by decide +kernel
theorem v4128254 : checked 21 4128254 = true := by decide +kernel
theorem v4128255 : checked 21 4128255 = true := by decide +kernel
theorem v2064127 : checked 20 2064127 = true := join 20 2064127 (by decide +kernel) v4128254 v4128255
theorem v1032063 : checked 19 1032063 = true := join 19 1032063 (by decide +kernel) v2064126 v2064127
theorem v516031 : checked 18 516031 = true := join 18 516031 (by decide +kernel) v1032062 v1032063
theorem v258015 : checked 17 258015 = true := join 17 258015 (by decide +kernel) v516030 v516031
theorem v129007 : checked 16 129007 = true := join 16 129007 (by decide +kernel) v258014 v258015
theorem v64503 : checked 15 64503 = true := join 15 64503 (by decide +kernel) v129006 v129007
theorem v32251 : checked 14 32251 = true := join 14 32251 (by decide +kernel) v64502 v64503
theorem v16125 : checked 13 16125 = true := join 13 16125 (by decide +kernel) v32250 v32251
theorem v8062 : checked 12 8062 = true := join 12 8062 (by decide +kernel) v16124 v16125
theorem v32252 : checked 14 32252 = true := by decide +kernel
theorem v64506 : checked 15 64506 = true := by decide +kernel
theorem v129014 : checked 16 129014 = true := by decide +kernel
theorem v258030 : checked 17 258030 = true := by decide +kernel
theorem v516062 : checked 18 516062 = true := by decide +kernel
theorem v1032126 : checked 19 1032126 = true := by decide +kernel
theorem v2064254 : checked 20 2064254 = true := by decide +kernel
theorem v4128510 : checked 21 4128510 = true := by decide +kernel
theorem v4128511 : checked 21 4128511 = true := by decide +kernel
theorem v2064255 : checked 20 2064255 = true := join 20 2064255 (by decide +kernel) v4128510 v4128511
theorem v1032127 : checked 19 1032127 = true := join 19 1032127 (by decide +kernel) v2064254 v2064255
theorem v516063 : checked 18 516063 = true := join 18 516063 (by decide +kernel) v1032126 v1032127
theorem v258031 : checked 17 258031 = true := join 17 258031 (by decide +kernel) v516062 v516063
theorem v129015 : checked 16 129015 = true := join 16 129015 (by decide +kernel) v258030 v258031
theorem v64507 : checked 15 64507 = true := join 15 64507 (by decide +kernel) v129014 v129015
theorem v32253 : checked 14 32253 = true := join 14 32253 (by decide +kernel) v64506 v64507
theorem v16126 : checked 13 16126 = true := join 13 16126 (by decide +kernel) v32252 v32253
theorem v64508 : checked 15 64508 = true := by decide +kernel
theorem v129018 : checked 16 129018 = true := by decide +kernel
theorem v258038 : checked 17 258038 = true := by decide +kernel
theorem v516078 : checked 18 516078 = true := by decide +kernel
theorem v1032158 : checked 19 1032158 = true := by decide +kernel
theorem v2064318 : checked 20 2064318 = true := by decide +kernel
theorem v4128638 : checked 21 4128638 = true := by decide +kernel
theorem v4128639 : checked 21 4128639 = true := by decide +kernel
theorem v2064319 : checked 20 2064319 = true := join 20 2064319 (by decide +kernel) v4128638 v4128639
theorem v1032159 : checked 19 1032159 = true := join 19 1032159 (by decide +kernel) v2064318 v2064319
theorem v516079 : checked 18 516079 = true := join 18 516079 (by decide +kernel) v1032158 v1032159
theorem v258039 : checked 17 258039 = true := join 17 258039 (by decide +kernel) v516078 v516079
theorem v129019 : checked 16 129019 = true := join 16 129019 (by decide +kernel) v258038 v258039
theorem v64509 : checked 15 64509 = true := join 15 64509 (by decide +kernel) v129018 v129019
theorem v32254 : checked 14 32254 = true := join 14 32254 (by decide +kernel) v64508 v64509
theorem v129020 : checked 16 129020 = true := by decide +kernel
theorem v258042 : checked 17 258042 = true := by decide +kernel
theorem v516086 : checked 18 516086 = true := by decide +kernel
theorem v1032174 : checked 19 1032174 = true := by decide +kernel
theorem v2064350 : checked 20 2064350 = true := by decide +kernel
theorem v4128702 : checked 21 4128702 = true := by decide +kernel
theorem v8257406 : checked 22 8257406 = true := by decide +kernel
theorem v8257407 : checked 22 8257407 = true := by decide +kernel
theorem v4128703 : checked 21 4128703 = true := join 21 4128703 (by decide +kernel) v8257406 v8257407
theorem v2064351 : checked 20 2064351 = true := join 20 2064351 (by decide +kernel) v4128702 v4128703
theorem v1032175 : checked 19 1032175 = true := join 19 1032175 (by decide +kernel) v2064350 v2064351
theorem v516087 : checked 18 516087 = true := join 18 516087 (by decide +kernel) v1032174 v1032175
theorem v258043 : checked 17 258043 = true := join 17 258043 (by decide +kernel) v516086 v516087
theorem v129021 : checked 16 129021 = true := join 16 129021 (by decide +kernel) v258042 v258043
theorem v64510 : checked 15 64510 = true := join 15 64510 (by decide +kernel) v129020 v129021
theorem v258044 : checked 17 258044 = true := by decide +kernel
theorem v516090 : checked 18 516090 = true := by decide +kernel
theorem v1032182 : checked 19 1032182 = true := by decide +kernel
theorem v2064366 : checked 20 2064366 = true := by decide +kernel
theorem v2064367 : checked 20 2064367 = true := by decide +kernel
theorem v1032183 : checked 19 1032183 = true := join 19 1032183 (by decide +kernel) v2064366 v2064367
theorem v516091 : checked 18 516091 = true := join 18 516091 (by decide +kernel) v1032182 v1032183
theorem v258045 : checked 17 258045 = true := join 17 258045 (by decide +kernel) v516090 v516091
theorem v129022 : checked 16 129022 = true := join 16 129022 (by decide +kernel) v258044 v258045
theorem v516092 : checked 18 516092 = true := by decide +kernel
theorem v1032186 : checked 19 1032186 = true := by decide +kernel
theorem v2064374 : checked 20 2064374 = true := by decide +kernel
theorem v4128750 : checked 21 4128750 = true := by decide +kernel
theorem v4128751 : checked 21 4128751 = true := by decide +kernel
theorem v2064375 : checked 20 2064375 = true := join 20 2064375 (by decide +kernel) v4128750 v4128751
theorem v1032187 : checked 19 1032187 = true := join 19 1032187 (by decide +kernel) v2064374 v2064375
theorem v516093 : checked 18 516093 = true := join 18 516093 (by decide +kernel) v1032186 v1032187
theorem v258046 : checked 17 258046 = true := join 17 258046 (by decide +kernel) v516092 v516093
theorem v1032188 : checked 19 1032188 = true := by decide +kernel
theorem v2064378 : checked 20 2064378 = true := by decide +kernel
theorem v4128758 : checked 21 4128758 = true := by decide +kernel
theorem v4128759 : checked 21 4128759 = true := by decide +kernel
theorem v2064379 : checked 20 2064379 = true := join 20 2064379 (by decide +kernel) v4128758 v4128759
theorem v1032189 : checked 19 1032189 = true := join 19 1032189 (by decide +kernel) v2064378 v2064379
theorem v516094 : checked 18 516094 = true := join 18 516094 (by decide +kernel) v1032188 v1032189
theorem v1032190 : checked 19 1032190 = true := by decide +kernel
theorem v4128764 : checked 21 4128764 = true := by decide +kernel
theorem v4128765 : checked 21 4128765 = true := by decide +kernel
theorem v2064382 : checked 20 2064382 = true := join 20 2064382 (by decide +kernel) v4128764 v4128765
theorem v4128766 : checked 21 4128766 = true := by decide +kernel
theorem v8257534 : checked 22 8257534 = true := by decide +kernel
theorem v16515070 : checked 23 16515070 = true := by decide +kernel
theorem v33030142 : checked 24 33030142 = true := by decide +kernel
theorem v66060286 : checked 25 66060286 = true := by decide +kernel
theorem v132120574 : checked 26 132120574 = true := by decide +kernel
theorem v264241150 : checked 27 264241150 = true := by decide +kernel
theorem v528482302 : checked 28 528482302 = true := by decide +kernel
theorem v1056964606 : checked 29 1056964606 = true := by decide +kernel
theorem v2113929214 : checked 30 2113929214 = true := by decide +kernel
theorem v4227858430 : checked 31 4227858430 = true := by decide +kernel
theorem v8455716862 : checked 32 8455716862 = true := by decide +kernel
theorem v16911433726 : checked 33 16911433726 = true := by decide +kernel
theorem v33822867454 : checked 34 33822867454 = true := by decide +kernel
theorem v33822867455 : checked 34 33822867455 = true := by decide +kernel
theorem v16911433727 : checked 33 16911433727 = true := join 33 16911433727 (by decide +kernel) v33822867454 v33822867455
theorem v8455716863 : checked 32 8455716863 = true := join 32 8455716863 (by decide +kernel) v16911433726 v16911433727
theorem v4227858431 : checked 31 4227858431 = true := join 31 4227858431 (by decide +kernel) v8455716862 v8455716863
theorem v2113929215 : checked 30 2113929215 = true := join 30 2113929215 (by decide +kernel) v4227858430 v4227858431
theorem v1056964607 : checked 29 1056964607 = true := join 29 1056964607 (by decide +kernel) v2113929214 v2113929215
theorem v528482303 : checked 28 528482303 = true := join 28 528482303 (by decide +kernel) v1056964606 v1056964607
theorem v264241151 : checked 27 264241151 = true := join 27 264241151 (by decide +kernel) v528482302 v528482303
theorem v132120575 : checked 26 132120575 = true := join 26 132120575 (by decide +kernel) v264241150 v264241151
theorem v66060287 : checked 25 66060287 = true := join 25 66060287 (by decide +kernel) v132120574 v132120575
theorem v33030143 : checked 24 33030143 = true := join 24 33030143 (by decide +kernel) v66060286 v66060287
theorem v16515071 : checked 23 16515071 = true := join 23 16515071 (by decide +kernel) v33030142 v33030143
theorem v8257535 : checked 22 8257535 = true := join 22 8257535 (by decide +kernel) v16515070 v16515071
theorem v4128767 : checked 21 4128767 = true := join 21 4128767 (by decide +kernel) v8257534 v8257535
theorem v2064383 : checked 20 2064383 = true := join 20 2064383 (by decide +kernel) v4128766 v4128767
theorem v1032191 : checked 19 1032191 = true := join 19 1032191 (by decide +kernel) v2064382 v2064383
theorem v516095 : checked 18 516095 = true := join 18 516095 (by decide +kernel) v1032190 v1032191
theorem v258047 : checked 17 258047 = true := join 17 258047 (by decide +kernel) v516094 v516095
theorem v129023 : checked 16 129023 = true := join 16 129023 (by decide +kernel) v258046 v258047
theorem v64511 : checked 15 64511 = true := join 15 64511 (by decide +kernel) v129022 v129023
theorem v32255 : checked 14 32255 = true := join 14 32255 (by decide +kernel) v64510 v64511
theorem v16127 : checked 13 16127 = true := join 13 16127 (by decide +kernel) v32254 v32255
theorem v8063 : checked 12 8063 = true := join 12 8063 (by decide +kernel) v16126 v16127
theorem v4031 : checked 11 4031 = true := join 11 4031 (by decide +kernel) v8062 v8063
theorem v2015 : checked 10 2015 = true := join 10 2015 (by decide +kernel) v4030 v4031
theorem v1007 : checked 9 1007 = true := join 9 1007 (by decide +kernel) v2014 v2015
theorem v503 : checked 8 503 = true := join 8 503 (by decide +kernel) v1006 v1007
theorem v251 : checked 7 251 = true := join 7 251 (by decide +kernel) v502 v503
theorem v125 : checked 6 125 = true := join 6 125 (by decide +kernel) v250 v251

end Erdos789.Middle
