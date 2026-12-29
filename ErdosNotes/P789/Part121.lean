import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16769020 : checked 23 16769020 = true := by decide +kernel
theorem v33538042 : checked 24 33538042 = true := by decide +kernel
theorem v67076086 : checked 25 67076086 = true := by decide +kernel
theorem v134152174 : checked 26 134152174 = true := by decide +kernel
theorem v268304350 : checked 27 268304350 = true := by decide +kernel
theorem v536608702 : checked 28 536608702 = true := by decide +kernel
theorem v1073217406 : checked 29 1073217406 = true := by decide +kernel
theorem v2146434814 : checked 30 2146434814 = true := by decide +kernel
theorem v4292869630 : checked 31 4292869630 = true := by decide +kernel
theorem v8585739262 : checked 32 8585739262 = true := by decide +kernel
theorem v17171478526 : checked 33 17171478526 = true := by decide +kernel
theorem v34342957054 : checked 34 34342957054 = true := by decide +kernel
theorem v68685914110 : checked 35 68685914110 = true := by decide +kernel
theorem v137371828222 : checked 36 137371828222 = true := by decide +kernel
theorem v274743656446 : checked 37 274743656446 = true := by decide +kernel
theorem v549487312894 : checked 38 549487312894 = true := by decide +kernel
theorem v1098974625790 : checked 39 1098974625790 = true := by decide +kernel
theorem v1098974625791 : checked 39 1098974625791 = true := by decide +kernel
theorem v549487312895 : checked 38 549487312895 = true := join 38 549487312895 (by decide +kernel) v1098974625790 v1098974625791
theorem v274743656447 : checked 37 274743656447 = true := join 37 274743656447 (by decide +kernel) v549487312894 v549487312895
theorem v137371828223 : checked 36 137371828223 = true := join 36 137371828223 (by decide +kernel) v274743656446 v274743656447
theorem v68685914111 : checked 35 68685914111 = true := join 35 68685914111 (by decide +kernel) v137371828222 v137371828223
theorem v34342957055 : checked 34 34342957055 = true := join 34 34342957055 (by decide +kernel) v68685914110 v68685914111
theorem v17171478527 : checked 33 17171478527 = true := join 33 17171478527 (by decide +kernel) v34342957054 v34342957055
theorem v8585739263 : checked 32 8585739263 = true := join 32 8585739263 (by decide +kernel) v17171478526 v17171478527
theorem v4292869631 : checked 31 4292869631 = true := join 31 4292869631 (by decide +kernel) v8585739262 v8585739263
theorem v2146434815 : checked 30 2146434815 = true := join 30 2146434815 (by decide +kernel) v4292869630 v4292869631
theorem v1073217407 : checked 29 1073217407 = true := join 29 1073217407 (by decide +kernel) v2146434814 v2146434815
theorem v536608703 : checked 28 536608703 = true := join 28 536608703 (by decide +kernel) v1073217406 v1073217407
theorem v268304351 : checked 27 268304351 = true := join 27 268304351 (by decide +kernel) v536608702 v536608703
theorem v134152175 : checked 26 134152175 = true := join 26 134152175 (by decide +kernel) v268304350 v268304351
theorem v67076087 : checked 25 67076087 = true := join 25 67076087 (by decide +kernel) v134152174 v134152175
theorem v33538043 : checked 24 33538043 = true := join 24 33538043 (by decide +kernel) v67076086 v67076087
theorem v16769021 : checked 23 16769021 = true := join 23 16769021 (by decide +kernel) v33538042 v33538043
theorem v8384510 : checked 22 8384510 = true := join 22 8384510 (by decide +kernel) v16769020 v16769021
theorem v33538044 : checked 24 33538044 = true := by decide +kernel
theorem v67076090 : checked 25 67076090 = true := by decide +kernel
theorem v134152182 : checked 26 134152182 = true := by decide +kernel
theorem v268304366 : checked 27 268304366 = true := by decide +kernel
theorem v536608734 : checked 28 536608734 = true := by decide +kernel
theorem v1073217470 : checked 29 1073217470 = true := by decide +kernel
theorem v2146434942 : checked 30 2146434942 = true := by decide +kernel
theorem v4292869886 : checked 31 4292869886 = true := by decide +kernel
theorem v8585739774 : checked 32 8585739774 = true := by decide +kernel
theorem v17171479550 : checked 33 17171479550 = true := by decide +kernel
theorem v34342959102 : checked 34 34342959102 = true := by decide +kernel
theorem v68685918206 : checked 35 68685918206 = true := by decide +kernel
theorem v137371836414 : checked 36 137371836414 = true := by decide +kernel
theorem v274743672830 : checked 37 274743672830 = true := by decide +kernel
theorem v549487345662 : checked 38 549487345662 = true := by decide +kernel
theorem v1098974691326 : checked 39 1098974691326 = true := by decide +kernel
theorem v2197949382654 : checked 40 2197949382654 = true := by decide +kernel
theorem v4395898765310 : checked 41 4395898765310 = true := by decide +kernel
theorem v8791797530622 : checked 42 8791797530622 = true := by decide +kernel
theorem v8791797530623 : checked 42 8791797530623 = true := by decide +kernel
theorem v4395898765311 : checked 41 4395898765311 = true := join 41 4395898765311 (by decide +kernel) v8791797530622 v8791797530623
theorem v2197949382655 : checked 40 2197949382655 = true := join 40 2197949382655 (by decide +kernel) v4395898765310 v4395898765311
theorem v1098974691327 : checked 39 1098974691327 = true := join 39 1098974691327 (by decide +kernel) v2197949382654 v2197949382655
theorem v549487345663 : checked 38 549487345663 = true := join 38 549487345663 (by decide +kernel) v1098974691326 v1098974691327
theorem v274743672831 : checked 37 274743672831 = true := join 37 274743672831 (by decide +kernel) v549487345662 v549487345663
theorem v137371836415 : checked 36 137371836415 = true := join 36 137371836415 (by decide +kernel) v274743672830 v274743672831
theorem v68685918207 : checked 35 68685918207 = true := join 35 68685918207 (by decide +kernel) v137371836414 v137371836415
theorem v34342959103 : checked 34 34342959103 = true := join 34 34342959103 (by decide +kernel) v68685918206 v68685918207
theorem v17171479551 : checked 33 17171479551 = true := join 33 17171479551 (by decide +kernel) v34342959102 v34342959103
theorem v8585739775 : checked 32 8585739775 = true := join 32 8585739775 (by decide +kernel) v17171479550 v17171479551
theorem v4292869887 : checked 31 4292869887 = true := join 31 4292869887 (by decide +kernel) v8585739774 v8585739775
theorem v2146434943 : checked 30 2146434943 = true := join 30 2146434943 (by decide +kernel) v4292869886 v4292869887
theorem v1073217471 : checked 29 1073217471 = true := join 29 1073217471 (by decide +kernel) v2146434942 v2146434943
theorem v536608735 : checked 28 536608735 = true := join 28 536608735 (by decide +kernel) v1073217470 v1073217471
theorem v268304367 : checked 27 268304367 = true := join 27 268304367 (by decide +kernel) v536608734 v536608735
theorem v134152183 : checked 26 134152183 = true := join 26 134152183 (by decide +kernel) v268304366 v268304367
theorem v67076091 : checked 25 67076091 = true := join 25 67076091 (by decide +kernel) v134152182 v134152183
theorem v33538045 : checked 24 33538045 = true := join 24 33538045 (by decide +kernel) v67076090 v67076091
theorem v16769022 : checked 23 16769022 = true := join 23 16769022 (by decide +kernel) v33538044 v33538045
theorem v67076092 : checked 25 67076092 = true := by decide +kernel
theorem v134152186 : checked 26 134152186 = true := by decide +kernel
theorem v268304374 : checked 27 268304374 = true := by decide +kernel
theorem v536608750 : checked 28 536608750 = true := by decide +kernel
theorem v1073217502 : checked 29 1073217502 = true := by decide +kernel
theorem v2146435006 : checked 30 2146435006 = true := by decide +kernel
theorem v4292870014 : checked 31 4292870014 = true := by decide +kernel
theorem v8585740030 : checked 32 8585740030 = true := by decide +kernel
theorem v17171480062 : checked 33 17171480062 = true := by decide +kernel
theorem v34342960126 : checked 34 34342960126 = true := by decide +kernel
theorem v68685920254 : checked 35 68685920254 = true := by decide +kernel
theorem v137371840510 : checked 36 137371840510 = true := by decide +kernel
theorem v274743681022 : checked 37 274743681022 = true := by decide +kernel
theorem v549487362046 : checked 38 549487362046 = true := by decide +kernel
theorem v1098974724094 : checked 39 1098974724094 = true := by decide +kernel
theorem v2197949448190 : checked 40 2197949448190 = true := by decide +kernel
theorem v2197949448191 : checked 40 2197949448191 = true := by decide +kernel
theorem v1098974724095 : checked 39 1098974724095 = true := join 39 1098974724095 (by decide +kernel) v2197949448190 v2197949448191
theorem v549487362047 : checked 38 549487362047 = true := join 38 549487362047 (by decide +kernel) v1098974724094 v1098974724095
theorem v274743681023 : checked 37 274743681023 = true := join 37 274743681023 (by decide +kernel) v549487362046 v549487362047
theorem v137371840511 : checked 36 137371840511 = true := join 36 137371840511 (by decide +kernel) v274743681022 v274743681023
theorem v68685920255 : checked 35 68685920255 = true := join 35 68685920255 (by decide +kernel) v137371840510 v137371840511
theorem v34342960127 : checked 34 34342960127 = true := join 34 34342960127 (by decide +kernel) v68685920254 v68685920255
theorem v17171480063 : checked 33 17171480063 = true := join 33 17171480063 (by decide +kernel) v34342960126 v34342960127
theorem v8585740031 : checked 32 8585740031 = true := join 32 8585740031 (by decide +kernel) v17171480062 v17171480063
theorem v4292870015 : checked 31 4292870015 = true := join 31 4292870015 (by decide +kernel) v8585740030 v8585740031
theorem v2146435007 : checked 30 2146435007 = true := join 30 2146435007 (by decide +kernel) v4292870014 v4292870015
theorem v1073217503 : checked 29 1073217503 = true := join 29 1073217503 (by decide +kernel) v2146435006 v2146435007
theorem v536608751 : checked 28 536608751 = true := join 28 536608751 (by decide +kernel) v1073217502 v1073217503
theorem v268304375 : checked 27 268304375 = true := join 27 268304375 (by decide +kernel) v536608750 v536608751
theorem v134152187 : checked 26 134152187 = true := join 26 134152187 (by decide +kernel) v268304374 v268304375
theorem v67076093 : checked 25 67076093 = true := join 25 67076093 (by decide +kernel) v134152186 v134152187
theorem v33538046 : checked 24 33538046 = true := join 24 33538046 (by decide +kernel) v67076092 v67076093
theorem v134152188 : checked 26 134152188 = true := by decide +kernel
theorem v268304378 : checked 27 268304378 = true := by decide +kernel
theorem v536608758 : checked 28 536608758 = true := by decide +kernel
theorem v1073217518 : checked 29 1073217518 = true := by decide +kernel
theorem v2146435038 : checked 30 2146435038 = true := by decide +kernel
theorem v4292870078 : checked 31 4292870078 = true := by decide +kernel
theorem v8585740158 : checked 32 8585740158 = true := by decide +kernel
theorem v17171480318 : checked 33 17171480318 = true := by decide +kernel
theorem v34342960638 : checked 34 34342960638 = true := by decide +kernel
theorem v68685921278 : checked 35 68685921278 = true := by decide +kernel
theorem v137371842558 : checked 36 137371842558 = true := by decide +kernel
theorem v274743685118 : checked 37 274743685118 = true := by decide +kernel
theorem v549487370238 : checked 38 549487370238 = true := by decide +kernel
theorem v1098974740478 : checked 39 1098974740478 = true := by decide +kernel
theorem v2197949480958 : checked 40 2197949480958 = true := by decide +kernel
theorem v2197949480959 : checked 40 2197949480959 = true := by decide +kernel
theorem v1098974740479 : checked 39 1098974740479 = true := join 39 1098974740479 (by decide +kernel) v2197949480958 v2197949480959
theorem v549487370239 : checked 38 549487370239 = true := join 38 549487370239 (by decide +kernel) v1098974740478 v1098974740479
theorem v274743685119 : checked 37 274743685119 = true := join 37 274743685119 (by decide +kernel) v549487370238 v549487370239
theorem v137371842559 : checked 36 137371842559 = true := join 36 137371842559 (by decide +kernel) v274743685118 v274743685119
theorem v68685921279 : checked 35 68685921279 = true := join 35 68685921279 (by decide +kernel) v137371842558 v137371842559
theorem v34342960639 : checked 34 34342960639 = true := join 34 34342960639 (by decide +kernel) v68685921278 v68685921279
theorem v17171480319 : checked 33 17171480319 = true := join 33 17171480319 (by decide +kernel) v34342960638 v34342960639
theorem v8585740159 : checked 32 8585740159 = true := join 32 8585740159 (by decide +kernel) v17171480318 v17171480319
theorem v4292870079 : checked 31 4292870079 = true := join 31 4292870079 (by decide +kernel) v8585740158 v8585740159
theorem v2146435039 : checked 30 2146435039 = true := join 30 2146435039 (by decide +kernel) v4292870078 v4292870079
theorem v1073217519 : checked 29 1073217519 = true := join 29 1073217519 (by decide +kernel) v2146435038 v2146435039
theorem v536608759 : checked 28 536608759 = true := join 28 536608759 (by decide +kernel) v1073217518 v1073217519
theorem v268304379 : checked 27 268304379 = true := join 27 268304379 (by decide +kernel) v536608758 v536608759
theorem v134152189 : checked 26 134152189 = true := join 26 134152189 (by decide +kernel) v268304378 v268304379
theorem v67076094 : checked 25 67076094 = true := join 25 67076094 (by decide +kernel) v134152188 v134152189
theorem v268304380 : checked 27 268304380 = true := by decide +kernel
theorem v536608762 : checked 28 536608762 = true := by decide +kernel
theorem v1073217526 : checked 29 1073217526 = true := by decide +kernel
theorem v2146435054 : checked 30 2146435054 = true := by decide +kernel
theorem v4292870110 : checked 31 4292870110 = true := by decide +kernel
theorem v8585740222 : checked 32 8585740222 = true := by decide +kernel
theorem v17171480446 : checked 33 17171480446 = true := by decide +kernel
theorem v34342960894 : checked 34 34342960894 = true := by decide +kernel
theorem v68685921790 : checked 35 68685921790 = true := by decide +kernel
theorem v137371843582 : checked 36 137371843582 = true := by decide +kernel
theorem v274743687166 : checked 37 274743687166 = true := by decide +kernel
theorem v549487374334 : checked 38 549487374334 = true := by decide +kernel
theorem v1098974748670 : checked 39 1098974748670 = true := by decide +kernel
theorem v2197949497342 : checked 40 2197949497342 = true := by decide +kernel
theorem v4395898994686 : checked 41 4395898994686 = true := by decide +kernel
theorem v8791797989374 : checked 42 8791797989374 = true := by decide +kernel
theorem v8791797989375 : checked 42 8791797989375 = true := by decide +kernel
theorem v4395898994687 : checked 41 4395898994687 = true := join 41 4395898994687 (by decide +kernel) v8791797989374 v8791797989375
theorem v2197949497343 : checked 40 2197949497343 = true := join 40 2197949497343 (by decide +kernel) v4395898994686 v4395898994687
theorem v1098974748671 : checked 39 1098974748671 = true := join 39 1098974748671 (by decide +kernel) v2197949497342 v2197949497343
theorem v549487374335 : checked 38 549487374335 = true := join 38 549487374335 (by decide +kernel) v1098974748670 v1098974748671
theorem v274743687167 : checked 37 274743687167 = true := join 37 274743687167 (by decide +kernel) v549487374334 v549487374335
theorem v137371843583 : checked 36 137371843583 = true := join 36 137371843583 (by decide +kernel) v274743687166 v274743687167
theorem v68685921791 : checked 35 68685921791 = true := join 35 68685921791 (by decide +kernel) v137371843582 v137371843583
theorem v34342960895 : checked 34 34342960895 = true := join 34 34342960895 (by decide +kernel) v68685921790 v68685921791
theorem v17171480447 : checked 33 17171480447 = true := join 33 17171480447 (by decide +kernel) v34342960894 v34342960895
theorem v8585740223 : checked 32 8585740223 = true := join 32 8585740223 (by decide +kernel) v17171480446 v17171480447
theorem v4292870111 : checked 31 4292870111 = true := join 31 4292870111 (by decide +kernel) v8585740222 v8585740223
theorem v2146435055 : checked 30 2146435055 = true := join 30 2146435055 (by decide +kernel) v4292870110 v4292870111
theorem v1073217527 : checked 29 1073217527 = true := join 29 1073217527 (by decide +kernel) v2146435054 v2146435055
theorem v536608763 : checked 28 536608763 = true := join 28 536608763 (by decide +kernel) v1073217526 v1073217527
theorem v268304381 : checked 27 268304381 = true := join 27 268304381 (by decide +kernel) v536608762 v536608763
theorem v134152190 : checked 26 134152190 = true := join 26 134152190 (by decide +kernel) v268304380 v268304381
theorem v536608764 : checked 28 536608764 = true := by decide +kernel
theorem v1073217530 : checked 29 1073217530 = true := by decide +kernel
theorem v2146435062 : checked 30 2146435062 = true := by decide +kernel
theorem v4292870126 : checked 31 4292870126 = true := by decide +kernel
theorem v8585740254 : checked 32 8585740254 = true := by decide +kernel
theorem v17171480510 : checked 33 17171480510 = true := by decide +kernel
theorem v34342961022 : checked 34 34342961022 = true := by decide +kernel
theorem v68685922046 : checked 35 68685922046 = true := by decide +kernel
theorem v137371844094 : checked 36 137371844094 = true := by decide +kernel
theorem v274743688190 : checked 37 274743688190 = true := by decide +kernel
theorem v549487376382 : checked 38 549487376382 = true := by decide +kernel
theorem v1098974752766 : checked 39 1098974752766 = true := by decide +kernel
theorem v2197949505534 : checked 40 2197949505534 = true := by decide +kernel
theorem v4395899011070 : checked 41 4395899011070 = true := by decide +kernel
theorem v4395899011071 : checked 41 4395899011071 = true := by decide +kernel
theorem v2197949505535 : checked 40 2197949505535 = true := join 40 2197949505535 (by decide +kernel) v4395899011070 v4395899011071
theorem v1098974752767 : checked 39 1098974752767 = true := join 39 1098974752767 (by decide +kernel) v2197949505534 v2197949505535
theorem v549487376383 : checked 38 549487376383 = true := join 38 549487376383 (by decide +kernel) v1098974752766 v1098974752767
theorem v274743688191 : checked 37 274743688191 = true := join 37 274743688191 (by decide +kernel) v549487376382 v549487376383
theorem v137371844095 : checked 36 137371844095 = true := join 36 137371844095 (by decide +kernel) v274743688190 v274743688191
theorem v68685922047 : checked 35 68685922047 = true := join 35 68685922047 (by decide +kernel) v137371844094 v137371844095
theorem v34342961023 : checked 34 34342961023 = true := join 34 34342961023 (by decide +kernel) v68685922046 v68685922047
theorem v17171480511 : checked 33 17171480511 = true := join 33 17171480511 (by decide +kernel) v34342961022 v34342961023
theorem v8585740255 : checked 32 8585740255 = true := join 32 8585740255 (by decide +kernel) v17171480510 v17171480511
theorem v4292870127 : checked 31 4292870127 = true := join 31 4292870127 (by decide +kernel) v8585740254 v8585740255
theorem v2146435063 : checked 30 2146435063 = true := join 30 2146435063 (by decide +kernel) v4292870126 v4292870127
theorem v1073217531 : checked 29 1073217531 = true := join 29 1073217531 (by decide +kernel) v2146435062 v2146435063
theorem v536608765 : checked 28 536608765 = true := join 28 536608765 (by decide +kernel) v1073217530 v1073217531
theorem v268304382 : checked 27 268304382 = true := join 27 268304382 (by decide +kernel) v536608764 v536608765

end Erdos789
