import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v917500 : checked 19 917500 = true := by decide +kernel
theorem v1835002 : checked 20 1835002 = true := by decide +kernel
theorem v3670006 : checked 21 3670006 = true := by decide +kernel
theorem v7340014 : checked 22 7340014 = true := by decide +kernel
theorem v14680030 : checked 23 14680030 = true := by decide +kernel
theorem v29360062 : checked 24 29360062 = true := by decide +kernel
theorem v58720126 : checked 25 58720126 = true := by decide +kernel
theorem v117440254 : checked 26 117440254 = true := by decide +kernel
theorem v234880510 : checked 27 234880510 = true := by decide +kernel
theorem v469761022 : checked 28 469761022 = true := by decide +kernel
theorem v939522046 : checked 29 939522046 = true := by decide +kernel
theorem v1879044094 : checked 30 1879044094 = true := by decide +kernel
theorem v3758088190 : checked 31 3758088190 = true := by decide +kernel
theorem v7516176382 : checked 32 7516176382 = true := by decide +kernel
theorem v15032352766 : checked 33 15032352766 = true := by decide +kernel
theorem v30064705534 : checked 34 30064705534 = true := by decide +kernel
theorem v60129411070 : checked 35 60129411070 = true := by decide +kernel
theorem v120258822142 : checked 36 120258822142 = true := by decide +kernel
theorem v240517644286 : checked 37 240517644286 = true := by decide +kernel
theorem v481035288574 : checked 38 481035288574 = true := by decide +kernel
theorem v962070577150 : checked 39 962070577150 = true := by decide +kernel
theorem v1924141154302 : checked 40 1924141154302 = true := by decide +kernel
theorem v3848282308606 : checked 41 3848282308606 = true := by decide +kernel
theorem v7696564617214 : checked 42 7696564617214 = true := by decide +kernel
theorem v7696564617215 : checked 42 7696564617215 = true := by decide +kernel
theorem v3848282308607 : checked 41 3848282308607 = true := join 41 3848282308607 (by decide +kernel) v7696564617214 v7696564617215
theorem v1924141154303 : checked 40 1924141154303 = true := join 40 1924141154303 (by decide +kernel) v3848282308606 v3848282308607
theorem v962070577151 : checked 39 962070577151 = true := join 39 962070577151 (by decide +kernel) v1924141154302 v1924141154303
theorem v481035288575 : checked 38 481035288575 = true := join 38 481035288575 (by decide +kernel) v962070577150 v962070577151
theorem v240517644287 : checked 37 240517644287 = true := join 37 240517644287 (by decide +kernel) v481035288574 v481035288575
theorem v120258822143 : checked 36 120258822143 = true := join 36 120258822143 (by decide +kernel) v240517644286 v240517644287
theorem v60129411071 : checked 35 60129411071 = true := join 35 60129411071 (by decide +kernel) v120258822142 v120258822143
theorem v30064705535 : checked 34 30064705535 = true := join 34 30064705535 (by decide +kernel) v60129411070 v60129411071
theorem v15032352767 : checked 33 15032352767 = true := join 33 15032352767 (by decide +kernel) v30064705534 v30064705535
theorem v7516176383 : checked 32 7516176383 = true := join 32 7516176383 (by decide +kernel) v15032352766 v15032352767
theorem v3758088191 : checked 31 3758088191 = true := join 31 3758088191 (by decide +kernel) v7516176382 v7516176383
theorem v1879044095 : checked 30 1879044095 = true := join 30 1879044095 (by decide +kernel) v3758088190 v3758088191
theorem v939522047 : checked 29 939522047 = true := join 29 939522047 (by decide +kernel) v1879044094 v1879044095
theorem v469761023 : checked 28 469761023 = true := join 28 469761023 (by decide +kernel) v939522046 v939522047
theorem v234880511 : checked 27 234880511 = true := join 27 234880511 (by decide +kernel) v469761022 v469761023
theorem v117440255 : checked 26 117440255 = true := join 26 117440255 (by decide +kernel) v234880510 v234880511
theorem v58720127 : checked 25 58720127 = true := join 25 58720127 (by decide +kernel) v117440254 v117440255
theorem v29360063 : checked 24 29360063 = true := join 24 29360063 (by decide +kernel) v58720126 v58720127
theorem v14680031 : checked 23 14680031 = true := join 23 14680031 (by decide +kernel) v29360062 v29360063
theorem v7340015 : checked 22 7340015 = true := join 22 7340015 (by decide +kernel) v14680030 v14680031
theorem v3670007 : checked 21 3670007 = true := join 21 3670007 (by decide +kernel) v7340014 v7340015
theorem v1835003 : checked 20 1835003 = true := join 20 1835003 (by decide +kernel) v3670006 v3670007
theorem v917501 : checked 19 917501 = true := join 19 917501 (by decide +kernel) v1835002 v1835003
theorem v458750 : checked 18 458750 = true := join 18 458750 (by decide +kernel) v917500 v917501
theorem v3670008 : checked 21 3670008 = true := by decide +kernel
theorem v7340018 : checked 22 7340018 = true := by decide +kernel
theorem v14680038 : checked 23 14680038 = true := by decide +kernel
theorem v14680039 : checked 23 14680039 = true := by decide +kernel
theorem v7340019 : checked 22 7340019 = true := join 22 7340019 (by decide +kernel) v14680038 v14680039
theorem v3670009 : checked 21 3670009 = true := join 21 3670009 (by decide +kernel) v7340018 v7340019
theorem v1835004 : checked 20 1835004 = true := join 20 1835004 (by decide +kernel) v3670008 v3670009
theorem v7340020 : checked 22 7340020 = true := by decide +kernel
theorem v14680042 : checked 23 14680042 = true := by decide +kernel
theorem v14680043 : checked 23 14680043 = true := by decide +kernel
theorem v7340021 : checked 22 7340021 = true := join 22 7340021 (by decide +kernel) v14680042 v14680043
theorem v3670010 : checked 21 3670010 = true := join 21 3670010 (by decide +kernel) v7340020 v7340021
theorem v14680044 : checked 23 14680044 = true := by decide +kernel
theorem v14680045 : checked 23 14680045 = true := by decide +kernel
theorem v7340022 : checked 22 7340022 = true := join 22 7340022 (by decide +kernel) v14680044 v14680045
theorem v14680046 : checked 23 14680046 = true := by decide +kernel
theorem v29360094 : checked 24 29360094 = true := by decide +kernel
theorem v58720190 : checked 25 58720190 = true := by decide +kernel
theorem v117440382 : checked 26 117440382 = true := by decide +kernel
theorem v234880766 : checked 27 234880766 = true := by decide +kernel
theorem v469761534 : checked 28 469761534 = true := by decide +kernel
theorem v939523070 : checked 29 939523070 = true := by decide +kernel
theorem v1879046142 : checked 30 1879046142 = true := by decide +kernel
theorem v3758092286 : checked 31 3758092286 = true := by decide +kernel
theorem v7516184574 : checked 32 7516184574 = true := by decide +kernel
theorem v15032369150 : checked 33 15032369150 = true := by decide +kernel
theorem v30064738302 : checked 34 30064738302 = true := by decide +kernel
theorem v60129476606 : checked 35 60129476606 = true := by decide +kernel
theorem v120258953214 : checked 36 120258953214 = true := by decide +kernel
theorem v240517906430 : checked 37 240517906430 = true := by decide +kernel
theorem v481035812862 : checked 38 481035812862 = true := by decide +kernel
theorem v962071625726 : checked 39 962071625726 = true := by decide +kernel
theorem v1924143251454 : checked 40 1924143251454 = true := by decide +kernel
theorem v3848286502910 : checked 41 3848286502910 = true := by decide +kernel
theorem v7696573005822 : checked 42 7696573005822 = true := by decide +kernel
theorem v15393146011646 : checked 43 15393146011646 = true := by decide +kernel
theorem v30786292023294 : checked 44 30786292023294 = true := by decide +kernel
theorem v61572584046590 : checked 45 61572584046590 = true := by decide +kernel
theorem v123145168093182 : checked 46 123145168093182 = true := by decide +kernel
theorem v123145168093183 : checked 46 123145168093183 = true := by decide +kernel
theorem v61572584046591 : checked 45 61572584046591 = true := join 45 61572584046591 (by decide +kernel) v123145168093182 v123145168093183
theorem v30786292023295 : checked 44 30786292023295 = true := join 44 30786292023295 (by decide +kernel) v61572584046590 v61572584046591
theorem v15393146011647 : checked 43 15393146011647 = true := join 43 15393146011647 (by decide +kernel) v30786292023294 v30786292023295
theorem v7696573005823 : checked 42 7696573005823 = true := join 42 7696573005823 (by decide +kernel) v15393146011646 v15393146011647
theorem v3848286502911 : checked 41 3848286502911 = true := join 41 3848286502911 (by decide +kernel) v7696573005822 v7696573005823
theorem v1924143251455 : checked 40 1924143251455 = true := join 40 1924143251455 (by decide +kernel) v3848286502910 v3848286502911
theorem v962071625727 : checked 39 962071625727 = true := join 39 962071625727 (by decide +kernel) v1924143251454 v1924143251455
theorem v481035812863 : checked 38 481035812863 = true := join 38 481035812863 (by decide +kernel) v962071625726 v962071625727
theorem v240517906431 : checked 37 240517906431 = true := join 37 240517906431 (by decide +kernel) v481035812862 v481035812863
theorem v120258953215 : checked 36 120258953215 = true := join 36 120258953215 (by decide +kernel) v240517906430 v240517906431
theorem v60129476607 : checked 35 60129476607 = true := join 35 60129476607 (by decide +kernel) v120258953214 v120258953215
theorem v30064738303 : checked 34 30064738303 = true := join 34 30064738303 (by decide +kernel) v60129476606 v60129476607
theorem v15032369151 : checked 33 15032369151 = true := join 33 15032369151 (by decide +kernel) v30064738302 v30064738303
theorem v7516184575 : checked 32 7516184575 = true := join 32 7516184575 (by decide +kernel) v15032369150 v15032369151
theorem v3758092287 : checked 31 3758092287 = true := join 31 3758092287 (by decide +kernel) v7516184574 v7516184575
theorem v1879046143 : checked 30 1879046143 = true := join 30 1879046143 (by decide +kernel) v3758092286 v3758092287
theorem v939523071 : checked 29 939523071 = true := join 29 939523071 (by decide +kernel) v1879046142 v1879046143
theorem v469761535 : checked 28 469761535 = true := join 28 469761535 (by decide +kernel) v939523070 v939523071
theorem v234880767 : checked 27 234880767 = true := join 27 234880767 (by decide +kernel) v469761534 v469761535
theorem v117440383 : checked 26 117440383 = true := join 26 117440383 (by decide +kernel) v234880766 v234880767
theorem v58720191 : checked 25 58720191 = true := join 25 58720191 (by decide +kernel) v117440382 v117440383
theorem v29360095 : checked 24 29360095 = true := join 24 29360095 (by decide +kernel) v58720190 v58720191
theorem v14680047 : checked 23 14680047 = true := join 23 14680047 (by decide +kernel) v29360094 v29360095
theorem v7340023 : checked 22 7340023 = true := join 22 7340023 (by decide +kernel) v14680046 v14680047
theorem v3670011 : checked 21 3670011 = true := join 21 3670011 (by decide +kernel) v7340022 v7340023
theorem v1835005 : checked 20 1835005 = true := join 20 1835005 (by decide +kernel) v3670010 v3670011
theorem v917502 : checked 19 917502 = true := join 19 917502 (by decide +kernel) v1835004 v1835005
theorem v3670012 : checked 21 3670012 = true := by decide +kernel
theorem v7340026 : checked 22 7340026 = true := by decide +kernel
theorem v14680054 : checked 23 14680054 = true := by decide +kernel
theorem v29360110 : checked 24 29360110 = true := by decide +kernel
theorem v58720222 : checked 25 58720222 = true := by decide +kernel
theorem v117440446 : checked 26 117440446 = true := by decide +kernel
theorem v234880894 : checked 27 234880894 = true := by decide +kernel
theorem v469761790 : checked 28 469761790 = true := by decide +kernel
theorem v939523582 : checked 29 939523582 = true := by decide +kernel
theorem v1879047166 : checked 30 1879047166 = true := by decide +kernel
theorem v3758094334 : checked 31 3758094334 = true := by decide +kernel
theorem v7516188670 : checked 32 7516188670 = true := by decide +kernel
theorem v15032377342 : checked 33 15032377342 = true := by decide +kernel
theorem v30064754686 : checked 34 30064754686 = true := by decide +kernel
theorem v60129509374 : checked 35 60129509374 = true := by decide +kernel
theorem v120259018750 : checked 36 120259018750 = true := by decide +kernel
theorem v240518037502 : checked 37 240518037502 = true := by decide +kernel
theorem v481036075006 : checked 38 481036075006 = true := by decide +kernel
theorem v962072150014 : checked 39 962072150014 = true := by decide +kernel
theorem v1924144300030 : checked 40 1924144300030 = true := by decide +kernel
theorem v3848288600062 : checked 41 3848288600062 = true := by decide +kernel
theorem v7696577200126 : checked 42 7696577200126 = true := by decide +kernel
theorem v15393154400254 : checked 43 15393154400254 = true := by decide +kernel
theorem v30786308800510 : checked 44 30786308800510 = true := by decide +kernel
theorem v61572617601022 : checked 45 61572617601022 = true := by decide +kernel
theorem v61572617601023 : checked 45 61572617601023 = true := by decide +kernel
theorem v30786308800511 : checked 44 30786308800511 = true := join 44 30786308800511 (by decide +kernel) v61572617601022 v61572617601023
theorem v15393154400255 : checked 43 15393154400255 = true := join 43 15393154400255 (by decide +kernel) v30786308800510 v30786308800511
theorem v7696577200127 : checked 42 7696577200127 = true := join 42 7696577200127 (by decide +kernel) v15393154400254 v15393154400255
theorem v3848288600063 : checked 41 3848288600063 = true := join 41 3848288600063 (by decide +kernel) v7696577200126 v7696577200127
theorem v1924144300031 : checked 40 1924144300031 = true := join 40 1924144300031 (by decide +kernel) v3848288600062 v3848288600063
theorem v962072150015 : checked 39 962072150015 = true := join 39 962072150015 (by decide +kernel) v1924144300030 v1924144300031
theorem v481036075007 : checked 38 481036075007 = true := join 38 481036075007 (by decide +kernel) v962072150014 v962072150015
theorem v240518037503 : checked 37 240518037503 = true := join 37 240518037503 (by decide +kernel) v481036075006 v481036075007
theorem v120259018751 : checked 36 120259018751 = true := join 36 120259018751 (by decide +kernel) v240518037502 v240518037503
theorem v60129509375 : checked 35 60129509375 = true := join 35 60129509375 (by decide +kernel) v120259018750 v120259018751
theorem v30064754687 : checked 34 30064754687 = true := join 34 30064754687 (by decide +kernel) v60129509374 v60129509375
theorem v15032377343 : checked 33 15032377343 = true := join 33 15032377343 (by decide +kernel) v30064754686 v30064754687
theorem v7516188671 : checked 32 7516188671 = true := join 32 7516188671 (by decide +kernel) v15032377342 v15032377343
theorem v3758094335 : checked 31 3758094335 = true := join 31 3758094335 (by decide +kernel) v7516188670 v7516188671
theorem v1879047167 : checked 30 1879047167 = true := join 30 1879047167 (by decide +kernel) v3758094334 v3758094335
theorem v939523583 : checked 29 939523583 = true := join 29 939523583 (by decide +kernel) v1879047166 v1879047167
theorem v469761791 : checked 28 469761791 = true := join 28 469761791 (by decide +kernel) v939523582 v939523583
theorem v234880895 : checked 27 234880895 = true := join 27 234880895 (by decide +kernel) v469761790 v469761791
theorem v117440447 : checked 26 117440447 = true := join 26 117440447 (by decide +kernel) v234880894 v234880895
theorem v58720223 : checked 25 58720223 = true := join 25 58720223 (by decide +kernel) v117440446 v117440447
theorem v29360111 : checked 24 29360111 = true := join 24 29360111 (by decide +kernel) v58720222 v58720223
theorem v14680055 : checked 23 14680055 = true := join 23 14680055 (by decide +kernel) v29360110 v29360111
theorem v7340027 : checked 22 7340027 = true := join 22 7340027 (by decide +kernel) v14680054 v14680055
theorem v3670013 : checked 21 3670013 = true := join 21 3670013 (by decide +kernel) v7340026 v7340027
theorem v1835006 : checked 20 1835006 = true := join 20 1835006 (by decide +kernel) v3670012 v3670013

end Erdos789
