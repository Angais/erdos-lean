import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v8388596 : checked 22 8388596 = true := by decide +kernel
theorem v16777194 : checked 23 16777194 = true := by decide +kernel
theorem v33554390 : checked 24 33554390 = true := by decide +kernel
theorem v67108782 : checked 25 67108782 = true := by decide +kernel
theorem v134217566 : checked 26 134217566 = true := by decide +kernel
theorem v268435134 : checked 27 268435134 = true := by decide +kernel
theorem v536870270 : checked 28 536870270 = true := by decide +kernel
theorem v1073740542 : checked 29 1073740542 = true := by decide +kernel
theorem v2147481086 : checked 30 2147481086 = true := by decide +kernel
theorem v4294962174 : checked 31 4294962174 = true := by decide +kernel
theorem v8589924350 : checked 32 8589924350 = true := by decide +kernel
theorem v17179848702 : checked 33 17179848702 = true := by decide +kernel
theorem v34359697406 : checked 34 34359697406 = true := by decide +kernel
theorem v68719394814 : checked 35 68719394814 = true := by decide +kernel
theorem v137438789630 : checked 36 137438789630 = true := by decide +kernel
theorem v274877579262 : checked 37 274877579262 = true := by decide +kernel
theorem v549755158526 : checked 38 549755158526 = true := by decide +kernel
theorem v1099510317054 : checked 39 1099510317054 = true := by decide +kernel
theorem v2199020634110 : checked 40 2199020634110 = true := by decide +kernel
theorem v4398041268222 : checked 41 4398041268222 = true := by decide +kernel
theorem v8796082536446 : checked 42 8796082536446 = true := by decide +kernel
theorem v17592165072894 : checked 43 17592165072894 = true := by decide +kernel
theorem v17592165072895 : checked 43 17592165072895 = true := by decide +kernel
theorem v8796082536447 : checked 42 8796082536447 = true := join 42 8796082536447 (by decide +kernel) v17592165072894 v17592165072895
theorem v4398041268223 : checked 41 4398041268223 = true := join 41 4398041268223 (by decide +kernel) v8796082536446 v8796082536447
theorem v2199020634111 : checked 40 2199020634111 = true := join 40 2199020634111 (by decide +kernel) v4398041268222 v4398041268223
theorem v1099510317055 : checked 39 1099510317055 = true := join 39 1099510317055 (by decide +kernel) v2199020634110 v2199020634111
theorem v549755158527 : checked 38 549755158527 = true := join 38 549755158527 (by decide +kernel) v1099510317054 v1099510317055
theorem v274877579263 : checked 37 274877579263 = true := join 37 274877579263 (by decide +kernel) v549755158526 v549755158527
theorem v137438789631 : checked 36 137438789631 = true := join 36 137438789631 (by decide +kernel) v274877579262 v274877579263
theorem v68719394815 : checked 35 68719394815 = true := join 35 68719394815 (by decide +kernel) v137438789630 v137438789631
theorem v34359697407 : checked 34 34359697407 = true := join 34 34359697407 (by decide +kernel) v68719394814 v68719394815
theorem v17179848703 : checked 33 17179848703 = true := join 33 17179848703 (by decide +kernel) v34359697406 v34359697407
theorem v8589924351 : checked 32 8589924351 = true := join 32 8589924351 (by decide +kernel) v17179848702 v17179848703
theorem v4294962175 : checked 31 4294962175 = true := join 31 4294962175 (by decide +kernel) v8589924350 v8589924351
theorem v2147481087 : checked 30 2147481087 = true := join 30 2147481087 (by decide +kernel) v4294962174 v4294962175
theorem v1073740543 : checked 29 1073740543 = true := join 29 1073740543 (by decide +kernel) v2147481086 v2147481087
theorem v536870271 : checked 28 536870271 = true := join 28 536870271 (by decide +kernel) v1073740542 v1073740543
theorem v268435135 : checked 27 268435135 = true := join 27 268435135 (by decide +kernel) v536870270 v536870271
theorem v134217567 : checked 26 134217567 = true := join 26 134217567 (by decide +kernel) v268435134 v268435135
theorem v67108783 : checked 25 67108783 = true := join 25 67108783 (by decide +kernel) v134217566 v134217567
theorem v33554391 : checked 24 33554391 = true := join 24 33554391 (by decide +kernel) v67108782 v67108783
theorem v16777195 : checked 23 16777195 = true := join 23 16777195 (by decide +kernel) v33554390 v33554391
theorem v8388597 : checked 22 8388597 = true := join 22 8388597 (by decide +kernel) v16777194 v16777195
theorem v4194298 : checked 21 4194298 = true := join 21 4194298 (by decide +kernel) v8388596 v8388597
theorem v16777196 : checked 23 16777196 = true := by decide +kernel
theorem v33554394 : checked 24 33554394 = true := by decide +kernel
theorem v67108790 : checked 25 67108790 = true := by decide +kernel
theorem v134217582 : checked 26 134217582 = true := by decide +kernel
theorem v268435166 : checked 27 268435166 = true := by decide +kernel
theorem v536870334 : checked 28 536870334 = true := by decide +kernel
theorem v1073740670 : checked 29 1073740670 = true := by decide +kernel
theorem v2147481342 : checked 30 2147481342 = true := by decide +kernel
theorem v4294962686 : checked 31 4294962686 = true := by decide +kernel
theorem v8589925374 : checked 32 8589925374 = true := by decide +kernel
theorem v17179850750 : checked 33 17179850750 = true := by decide +kernel
theorem v34359701502 : checked 34 34359701502 = true := by decide +kernel
theorem v68719403006 : checked 35 68719403006 = true := by decide +kernel
theorem v137438806014 : checked 36 137438806014 = true := by decide +kernel
theorem v274877612030 : checked 37 274877612030 = true := by decide +kernel
theorem v549755224062 : checked 38 549755224062 = true := by decide +kernel
theorem v1099510448126 : checked 39 1099510448126 = true := by decide +kernel
theorem v2199020896254 : checked 40 2199020896254 = true := by decide +kernel
theorem v4398041792510 : checked 41 4398041792510 = true := by decide +kernel
theorem v4398041792511 : checked 41 4398041792511 = true := by decide +kernel
theorem v2199020896255 : checked 40 2199020896255 = true := join 40 2199020896255 (by decide +kernel) v4398041792510 v4398041792511
theorem v1099510448127 : checked 39 1099510448127 = true := join 39 1099510448127 (by decide +kernel) v2199020896254 v2199020896255
theorem v549755224063 : checked 38 549755224063 = true := join 38 549755224063 (by decide +kernel) v1099510448126 v1099510448127
theorem v274877612031 : checked 37 274877612031 = true := join 37 274877612031 (by decide +kernel) v549755224062 v549755224063
theorem v137438806015 : checked 36 137438806015 = true := join 36 137438806015 (by decide +kernel) v274877612030 v274877612031
theorem v68719403007 : checked 35 68719403007 = true := join 35 68719403007 (by decide +kernel) v137438806014 v137438806015
theorem v34359701503 : checked 34 34359701503 = true := join 34 34359701503 (by decide +kernel) v68719403006 v68719403007
theorem v17179850751 : checked 33 17179850751 = true := join 33 17179850751 (by decide +kernel) v34359701502 v34359701503
theorem v8589925375 : checked 32 8589925375 = true := join 32 8589925375 (by decide +kernel) v17179850750 v17179850751
theorem v4294962687 : checked 31 4294962687 = true := join 31 4294962687 (by decide +kernel) v8589925374 v8589925375
theorem v2147481343 : checked 30 2147481343 = true := join 30 2147481343 (by decide +kernel) v4294962686 v4294962687
theorem v1073740671 : checked 29 1073740671 = true := join 29 1073740671 (by decide +kernel) v2147481342 v2147481343
theorem v536870335 : checked 28 536870335 = true := join 28 536870335 (by decide +kernel) v1073740670 v1073740671
theorem v268435167 : checked 27 268435167 = true := join 27 268435167 (by decide +kernel) v536870334 v536870335
theorem v134217583 : checked 26 134217583 = true := join 26 134217583 (by decide +kernel) v268435166 v268435167
theorem v67108791 : checked 25 67108791 = true := join 25 67108791 (by decide +kernel) v134217582 v134217583
theorem v33554395 : checked 24 33554395 = true := join 24 33554395 (by decide +kernel) v67108790 v67108791
theorem v16777197 : checked 23 16777197 = true := join 23 16777197 (by decide +kernel) v33554394 v33554395
theorem v8388598 : checked 22 8388598 = true := join 22 8388598 (by decide +kernel) v16777196 v16777197
theorem v33554396 : checked 24 33554396 = true := by decide +kernel
theorem v67108794 : checked 25 67108794 = true := by decide +kernel
theorem v134217590 : checked 26 134217590 = true := by decide +kernel
theorem v268435182 : checked 27 268435182 = true := by decide +kernel
theorem v536870366 : checked 28 536870366 = true := by decide +kernel
theorem v1073740734 : checked 29 1073740734 = true := by decide +kernel
theorem v2147481470 : checked 30 2147481470 = true := by decide +kernel
theorem v4294962942 : checked 31 4294962942 = true := by decide +kernel
theorem v8589925886 : checked 32 8589925886 = true := by decide +kernel
theorem v17179851774 : checked 33 17179851774 = true := by decide +kernel
theorem v34359703550 : checked 34 34359703550 = true := by decide +kernel
theorem v68719407102 : checked 35 68719407102 = true := by decide +kernel
theorem v137438814206 : checked 36 137438814206 = true := by decide +kernel
theorem v274877628414 : checked 37 274877628414 = true := by decide +kernel
theorem v549755256830 : checked 38 549755256830 = true := by decide +kernel
theorem v1099510513662 : checked 39 1099510513662 = true := by decide +kernel
theorem v2199021027326 : checked 40 2199021027326 = true := by decide +kernel
theorem v4398042054654 : checked 41 4398042054654 = true := by decide +kernel
theorem v8796084109310 : checked 42 8796084109310 = true := by decide +kernel
theorem v8796084109311 : checked 42 8796084109311 = true := by decide +kernel
theorem v4398042054655 : checked 41 4398042054655 = true := join 41 4398042054655 (by decide +kernel) v8796084109310 v8796084109311
theorem v2199021027327 : checked 40 2199021027327 = true := join 40 2199021027327 (by decide +kernel) v4398042054654 v4398042054655
theorem v1099510513663 : checked 39 1099510513663 = true := join 39 1099510513663 (by decide +kernel) v2199021027326 v2199021027327
theorem v549755256831 : checked 38 549755256831 = true := join 38 549755256831 (by decide +kernel) v1099510513662 v1099510513663
theorem v274877628415 : checked 37 274877628415 = true := join 37 274877628415 (by decide +kernel) v549755256830 v549755256831
theorem v137438814207 : checked 36 137438814207 = true := join 36 137438814207 (by decide +kernel) v274877628414 v274877628415
theorem v68719407103 : checked 35 68719407103 = true := join 35 68719407103 (by decide +kernel) v137438814206 v137438814207
theorem v34359703551 : checked 34 34359703551 = true := join 34 34359703551 (by decide +kernel) v68719407102 v68719407103
theorem v17179851775 : checked 33 17179851775 = true := join 33 17179851775 (by decide +kernel) v34359703550 v34359703551
theorem v8589925887 : checked 32 8589925887 = true := join 32 8589925887 (by decide +kernel) v17179851774 v17179851775
theorem v4294962943 : checked 31 4294962943 = true := join 31 4294962943 (by decide +kernel) v8589925886 v8589925887
theorem v2147481471 : checked 30 2147481471 = true := join 30 2147481471 (by decide +kernel) v4294962942 v4294962943
theorem v1073740735 : checked 29 1073740735 = true := join 29 1073740735 (by decide +kernel) v2147481470 v2147481471
theorem v536870367 : checked 28 536870367 = true := join 28 536870367 (by decide +kernel) v1073740734 v1073740735
theorem v268435183 : checked 27 268435183 = true := join 27 268435183 (by decide +kernel) v536870366 v536870367
theorem v134217591 : checked 26 134217591 = true := join 26 134217591 (by decide +kernel) v268435182 v268435183
theorem v67108795 : checked 25 67108795 = true := join 25 67108795 (by decide +kernel) v134217590 v134217591
theorem v33554397 : checked 24 33554397 = true := join 24 33554397 (by decide +kernel) v67108794 v67108795
theorem v16777198 : checked 23 16777198 = true := join 23 16777198 (by decide +kernel) v33554396 v33554397
theorem v67108796 : checked 25 67108796 = true := by decide +kernel
theorem v134217594 : checked 26 134217594 = true := by decide +kernel
theorem v268435190 : checked 27 268435190 = true := by decide +kernel
theorem v536870382 : checked 28 536870382 = true := by decide +kernel
theorem v1073740766 : checked 29 1073740766 = true := by decide +kernel
theorem v2147481534 : checked 30 2147481534 = true := by decide +kernel
theorem v4294963070 : checked 31 4294963070 = true := by decide +kernel
theorem v8589926142 : checked 32 8589926142 = true := by decide +kernel
theorem v17179852286 : checked 33 17179852286 = true := by decide +kernel
theorem v34359704574 : checked 34 34359704574 = true := by decide +kernel
theorem v68719409150 : checked 35 68719409150 = true := by decide +kernel
theorem v137438818302 : checked 36 137438818302 = true := by decide +kernel
theorem v274877636606 : checked 37 274877636606 = true := by decide +kernel
theorem v549755273214 : checked 38 549755273214 = true := by decide +kernel
theorem v1099510546430 : checked 39 1099510546430 = true := by decide +kernel
theorem v2199021092862 : checked 40 2199021092862 = true := by decide +kernel
theorem v2199021092863 : checked 40 2199021092863 = true := by decide +kernel
theorem v1099510546431 : checked 39 1099510546431 = true := join 39 1099510546431 (by decide +kernel) v2199021092862 v2199021092863
theorem v549755273215 : checked 38 549755273215 = true := join 38 549755273215 (by decide +kernel) v1099510546430 v1099510546431
theorem v274877636607 : checked 37 274877636607 = true := join 37 274877636607 (by decide +kernel) v549755273214 v549755273215
theorem v137438818303 : checked 36 137438818303 = true := join 36 137438818303 (by decide +kernel) v274877636606 v274877636607
theorem v68719409151 : checked 35 68719409151 = true := join 35 68719409151 (by decide +kernel) v137438818302 v137438818303
theorem v34359704575 : checked 34 34359704575 = true := join 34 34359704575 (by decide +kernel) v68719409150 v68719409151
theorem v17179852287 : checked 33 17179852287 = true := join 33 17179852287 (by decide +kernel) v34359704574 v34359704575
theorem v8589926143 : checked 32 8589926143 = true := join 32 8589926143 (by decide +kernel) v17179852286 v17179852287
theorem v4294963071 : checked 31 4294963071 = true := join 31 4294963071 (by decide +kernel) v8589926142 v8589926143
theorem v2147481535 : checked 30 2147481535 = true := join 30 2147481535 (by decide +kernel) v4294963070 v4294963071
theorem v1073740767 : checked 29 1073740767 = true := join 29 1073740767 (by decide +kernel) v2147481534 v2147481535
theorem v536870383 : checked 28 536870383 = true := join 28 536870383 (by decide +kernel) v1073740766 v1073740767
theorem v268435191 : checked 27 268435191 = true := join 27 268435191 (by decide +kernel) v536870382 v536870383
theorem v134217595 : checked 26 134217595 = true := join 26 134217595 (by decide +kernel) v268435190 v268435191
theorem v67108797 : checked 25 67108797 = true := join 25 67108797 (by decide +kernel) v134217594 v134217595
theorem v33554398 : checked 24 33554398 = true := join 24 33554398 (by decide +kernel) v67108796 v67108797
theorem v134217596 : checked 26 134217596 = true := by decide +kernel
theorem v268435194 : checked 27 268435194 = true := by decide +kernel
theorem v536870390 : checked 28 536870390 = true := by decide +kernel
theorem v1073740782 : checked 29 1073740782 = true := by decide +kernel
theorem v2147481566 : checked 30 2147481566 = true := by decide +kernel
theorem v4294963134 : checked 31 4294963134 = true := by decide +kernel
theorem v8589926270 : checked 32 8589926270 = true := by decide +kernel
theorem v17179852542 : checked 33 17179852542 = true := by decide +kernel
theorem v34359705086 : checked 34 34359705086 = true := by decide +kernel
theorem v68719410174 : checked 35 68719410174 = true := by decide +kernel
theorem v137438820350 : checked 36 137438820350 = true := by decide +kernel
theorem v274877640702 : checked 37 274877640702 = true := by decide +kernel
theorem v549755281406 : checked 38 549755281406 = true := by decide +kernel
theorem v1099510562814 : checked 39 1099510562814 = true := by decide +kernel
theorem v2199021125630 : checked 40 2199021125630 = true := by decide +kernel
theorem v4398042251262 : checked 41 4398042251262 = true := by decide +kernel
theorem v8796084502526 : checked 42 8796084502526 = true := by decide +kernel
theorem v8796084502527 : checked 42 8796084502527 = true := by decide +kernel
theorem v4398042251263 : checked 41 4398042251263 = true := join 41 4398042251263 (by decide +kernel) v8796084502526 v8796084502527
theorem v2199021125631 : checked 40 2199021125631 = true := join 40 2199021125631 (by decide +kernel) v4398042251262 v4398042251263
theorem v1099510562815 : checked 39 1099510562815 = true := join 39 1099510562815 (by decide +kernel) v2199021125630 v2199021125631
theorem v549755281407 : checked 38 549755281407 = true := join 38 549755281407 (by decide +kernel) v1099510562814 v1099510562815
theorem v274877640703 : checked 37 274877640703 = true := join 37 274877640703 (by decide +kernel) v549755281406 v549755281407
theorem v137438820351 : checked 36 137438820351 = true := join 36 137438820351 (by decide +kernel) v274877640702 v274877640703
theorem v68719410175 : checked 35 68719410175 = true := join 35 68719410175 (by decide +kernel) v137438820350 v137438820351
theorem v34359705087 : checked 34 34359705087 = true := join 34 34359705087 (by decide +kernel) v68719410174 v68719410175
theorem v17179852543 : checked 33 17179852543 = true := join 33 17179852543 (by decide +kernel) v34359705086 v34359705087
theorem v8589926271 : checked 32 8589926271 = true := join 32 8589926271 (by decide +kernel) v17179852542 v17179852543
theorem v4294963135 : checked 31 4294963135 = true := join 31 4294963135 (by decide +kernel) v8589926270 v8589926271
theorem v2147481567 : checked 30 2147481567 = true := join 30 2147481567 (by decide +kernel) v4294963134 v4294963135
theorem v1073740783 : checked 29 1073740783 = true := join 29 1073740783 (by decide +kernel) v2147481566 v2147481567
theorem v536870391 : checked 28 536870391 = true := join 28 536870391 (by decide +kernel) v1073740782 v1073740783
theorem v268435195 : checked 27 268435195 = true := join 27 268435195 (by decide +kernel) v536870390 v536870391
theorem v134217597 : checked 26 134217597 = true := join 26 134217597 (by decide +kernel) v268435194 v268435195
theorem v67108798 : checked 25 67108798 = true := join 25 67108798 (by decide +kernel) v134217596 v134217597
theorem v268435196 : checked 27 268435196 = true := by decide +kernel
theorem v536870394 : checked 28 536870394 = true := by decide +kernel
theorem v1073740790 : checked 29 1073740790 = true := by decide +kernel
theorem v2147481582 : checked 30 2147481582 = true := by decide +kernel
theorem v4294963166 : checked 31 4294963166 = true := by decide +kernel
theorem v8589926334 : checked 32 8589926334 = true := by decide +kernel
theorem v17179852670 : checked 33 17179852670 = true := by decide +kernel
theorem v34359705342 : checked 34 34359705342 = true := by decide +kernel
theorem v68719410686 : checked 35 68719410686 = true := by decide +kernel
theorem v137438821374 : checked 36 137438821374 = true := by decide +kernel
theorem v274877642750 : checked 37 274877642750 = true := by decide +kernel
theorem v549755285502 : checked 38 549755285502 = true := by decide +kernel
theorem v1099510571006 : checked 39 1099510571006 = true := by decide +kernel
theorem v2199021142014 : checked 40 2199021142014 = true := by decide +kernel
theorem v2199021142015 : checked 40 2199021142015 = true := by decide +kernel
theorem v1099510571007 : checked 39 1099510571007 = true := join 39 1099510571007 (by decide +kernel) v2199021142014 v2199021142015
theorem v549755285503 : checked 38 549755285503 = true := join 38 549755285503 (by decide +kernel) v1099510571006 v1099510571007
theorem v274877642751 : checked 37 274877642751 = true := join 37 274877642751 (by decide +kernel) v549755285502 v549755285503
theorem v137438821375 : checked 36 137438821375 = true := join 36 137438821375 (by decide +kernel) v274877642750 v274877642751
theorem v68719410687 : checked 35 68719410687 = true := join 35 68719410687 (by decide +kernel) v137438821374 v137438821375
theorem v34359705343 : checked 34 34359705343 = true := join 34 34359705343 (by decide +kernel) v68719410686 v68719410687
theorem v17179852671 : checked 33 17179852671 = true := join 33 17179852671 (by decide +kernel) v34359705342 v34359705343
theorem v8589926335 : checked 32 8589926335 = true := join 32 8589926335 (by decide +kernel) v17179852670 v17179852671
theorem v4294963167 : checked 31 4294963167 = true := join 31 4294963167 (by decide +kernel) v8589926334 v8589926335
theorem v2147481583 : checked 30 2147481583 = true := join 30 2147481583 (by decide +kernel) v4294963166 v4294963167
theorem v1073740791 : checked 29 1073740791 = true := join 29 1073740791 (by decide +kernel) v2147481582 v2147481583
theorem v536870395 : checked 28 536870395 = true := join 28 536870395 (by decide +kernel) v1073740790 v1073740791
theorem v268435197 : checked 27 268435197 = true := join 27 268435197 (by decide +kernel) v536870394 v536870395
theorem v134217598 : checked 26 134217598 = true := join 26 134217598 (by decide +kernel) v268435196 v268435197
theorem v536870396 : checked 28 536870396 = true := by decide +kernel
theorem v1073740794 : checked 29 1073740794 = true := by decide +kernel
theorem v2147481590 : checked 30 2147481590 = true := by decide +kernel
theorem v4294963182 : checked 31 4294963182 = true := by decide +kernel
theorem v8589926366 : checked 32 8589926366 = true := by decide +kernel
theorem v17179852734 : checked 33 17179852734 = true := by decide +kernel
theorem v34359705470 : checked 34 34359705470 = true := by decide +kernel
theorem v68719410942 : checked 35 68719410942 = true := by decide +kernel
theorem v137438821886 : checked 36 137438821886 = true := by decide +kernel
theorem v274877643774 : checked 37 274877643774 = true := by decide +kernel
theorem v549755287550 : checked 38 549755287550 = true := by decide +kernel
theorem v1099510575102 : checked 39 1099510575102 = true := by decide +kernel
theorem v2199021150206 : checked 40 2199021150206 = true := by decide +kernel
theorem v4398042300414 : checked 41 4398042300414 = true := by decide +kernel
theorem v4398042300415 : checked 41 4398042300415 = true := by decide +kernel
theorem v2199021150207 : checked 40 2199021150207 = true := join 40 2199021150207 (by decide +kernel) v4398042300414 v4398042300415
theorem v1099510575103 : checked 39 1099510575103 = true := join 39 1099510575103 (by decide +kernel) v2199021150206 v2199021150207
theorem v549755287551 : checked 38 549755287551 = true := join 38 549755287551 (by decide +kernel) v1099510575102 v1099510575103
theorem v274877643775 : checked 37 274877643775 = true := join 37 274877643775 (by decide +kernel) v549755287550 v549755287551
theorem v137438821887 : checked 36 137438821887 = true := join 36 137438821887 (by decide +kernel) v274877643774 v274877643775
theorem v68719410943 : checked 35 68719410943 = true := join 35 68719410943 (by decide +kernel) v137438821886 v137438821887
theorem v34359705471 : checked 34 34359705471 = true := join 34 34359705471 (by decide +kernel) v68719410942 v68719410943
theorem v17179852735 : checked 33 17179852735 = true := join 33 17179852735 (by decide +kernel) v34359705470 v34359705471
theorem v8589926367 : checked 32 8589926367 = true := join 32 8589926367 (by decide +kernel) v17179852734 v17179852735
theorem v4294963183 : checked 31 4294963183 = true := join 31 4294963183 (by decide +kernel) v8589926366 v8589926367
theorem v2147481591 : checked 30 2147481591 = true := join 30 2147481591 (by decide +kernel) v4294963182 v4294963183
theorem v1073740795 : checked 29 1073740795 = true := join 29 1073740795 (by decide +kernel) v2147481590 v2147481591
theorem v536870397 : checked 28 536870397 = true := join 28 536870397 (by decide +kernel) v1073740794 v1073740795
theorem v268435198 : checked 27 268435198 = true := join 27 268435198 (by decide +kernel) v536870396 v536870397
theorem v1073740796 : checked 29 1073740796 = true := by decide +kernel
theorem v2147481594 : checked 30 2147481594 = true := by decide +kernel
theorem v4294963190 : checked 31 4294963190 = true := by decide +kernel
theorem v8589926382 : checked 32 8589926382 = true := by decide +kernel
theorem v17179852766 : checked 33 17179852766 = true := by decide +kernel
theorem v34359705534 : checked 34 34359705534 = true := by decide +kernel
theorem v68719411070 : checked 35 68719411070 = true := by decide +kernel
theorem v137438822142 : checked 36 137438822142 = true := by decide +kernel
theorem v274877644286 : checked 37 274877644286 = true := by decide +kernel
theorem v549755288574 : checked 38 549755288574 = true := by decide +kernel
theorem v1099510577150 : checked 39 1099510577150 = true := by decide +kernel
theorem v2199021154302 : checked 40 2199021154302 = true := by decide +kernel
theorem v4398042308606 : checked 41 4398042308606 = true := by decide +kernel
theorem v4398042308607 : checked 41 4398042308607 = true := by decide +kernel
theorem v2199021154303 : checked 40 2199021154303 = true := join 40 2199021154303 (by decide +kernel) v4398042308606 v4398042308607
theorem v1099510577151 : checked 39 1099510577151 = true := join 39 1099510577151 (by decide +kernel) v2199021154302 v2199021154303
theorem v549755288575 : checked 38 549755288575 = true := join 38 549755288575 (by decide +kernel) v1099510577150 v1099510577151
theorem v274877644287 : checked 37 274877644287 = true := join 37 274877644287 (by decide +kernel) v549755288574 v549755288575
theorem v137438822143 : checked 36 137438822143 = true := join 36 137438822143 (by decide +kernel) v274877644286 v274877644287
theorem v68719411071 : checked 35 68719411071 = true := join 35 68719411071 (by decide +kernel) v137438822142 v137438822143
theorem v34359705535 : checked 34 34359705535 = true := join 34 34359705535 (by decide +kernel) v68719411070 v68719411071
theorem v17179852767 : checked 33 17179852767 = true := join 33 17179852767 (by decide +kernel) v34359705534 v34359705535
theorem v8589926383 : checked 32 8589926383 = true := join 32 8589926383 (by decide +kernel) v17179852766 v17179852767
theorem v4294963191 : checked 31 4294963191 = true := join 31 4294963191 (by decide +kernel) v8589926382 v8589926383
theorem v2147481595 : checked 30 2147481595 = true := join 30 2147481595 (by decide +kernel) v4294963190 v4294963191
theorem v1073740797 : checked 29 1073740797 = true := join 29 1073740797 (by decide +kernel) v2147481594 v2147481595
theorem v536870398 : checked 28 536870398 = true := join 28 536870398 (by decide +kernel) v1073740796 v1073740797
theorem v2147481596 : checked 30 2147481596 = true := by decide +kernel
theorem v4294963194 : checked 31 4294963194 = true := by decide +kernel
theorem v8589926390 : checked 32 8589926390 = true := by decide +kernel
theorem v17179852782 : checked 33 17179852782 = true := by decide +kernel
theorem v34359705566 : checked 34 34359705566 = true := by decide +kernel
theorem v68719411134 : checked 35 68719411134 = true := by decide +kernel
theorem v137438822270 : checked 36 137438822270 = true := by decide +kernel
theorem v274877644542 : checked 37 274877644542 = true := by decide +kernel
theorem v549755289086 : checked 38 549755289086 = true := by decide +kernel
theorem v1099510578174 : checked 39 1099510578174 = true := by decide +kernel
theorem v2199021156350 : checked 40 2199021156350 = true := by decide +kernel
theorem v4398042312702 : checked 41 4398042312702 = true := by decide +kernel
theorem v8796084625406 : checked 42 8796084625406 = true := by decide +kernel
theorem v17592169250814 : checked 43 17592169250814 = true := by decide +kernel
theorem v35184338501630 : checked 44 35184338501630 = true := by decide +kernel
theorem v35184338501631 : checked 44 35184338501631 = true := by decide +kernel
theorem v17592169250815 : checked 43 17592169250815 = true := join 43 17592169250815 (by decide +kernel) v35184338501630 v35184338501631
theorem v8796084625407 : checked 42 8796084625407 = true := join 42 8796084625407 (by decide +kernel) v17592169250814 v17592169250815
theorem v4398042312703 : checked 41 4398042312703 = true := join 41 4398042312703 (by decide +kernel) v8796084625406 v8796084625407
theorem v2199021156351 : checked 40 2199021156351 = true := join 40 2199021156351 (by decide +kernel) v4398042312702 v4398042312703
theorem v1099510578175 : checked 39 1099510578175 = true := join 39 1099510578175 (by decide +kernel) v2199021156350 v2199021156351
theorem v549755289087 : checked 38 549755289087 = true := join 38 549755289087 (by decide +kernel) v1099510578174 v1099510578175
theorem v274877644543 : checked 37 274877644543 = true := join 37 274877644543 (by decide +kernel) v549755289086 v549755289087
theorem v137438822271 : checked 36 137438822271 = true := join 36 137438822271 (by decide +kernel) v274877644542 v274877644543
theorem v68719411135 : checked 35 68719411135 = true := join 35 68719411135 (by decide +kernel) v137438822270 v137438822271
theorem v34359705567 : checked 34 34359705567 = true := join 34 34359705567 (by decide +kernel) v68719411134 v68719411135
theorem v17179852783 : checked 33 17179852783 = true := join 33 17179852783 (by decide +kernel) v34359705566 v34359705567
theorem v8589926391 : checked 32 8589926391 = true := join 32 8589926391 (by decide +kernel) v17179852782 v17179852783
theorem v4294963195 : checked 31 4294963195 = true := join 31 4294963195 (by decide +kernel) v8589926390 v8589926391
theorem v2147481597 : checked 30 2147481597 = true := join 30 2147481597 (by decide +kernel) v4294963194 v4294963195
theorem v1073740798 : checked 29 1073740798 = true := join 29 1073740798 (by decide +kernel) v2147481596 v2147481597

end Erdos789
