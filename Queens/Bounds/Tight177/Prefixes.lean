import Queens.Bounds.Signal175.Envelope

namespace Queens.Tight177
open Queens.Signal175
open Finset

set_option maxHeartbeats 8000000 in
theorem prefix1 (u : ℕ → ℝ) (h : Envelope u)
    (mass : ∑ i ∈ range 10, u i ^ 4 ≤ 2472564/1000000) :
    (∑ i ∈ range 1, u i) ≤ 1 - 1950/100000 := by
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 0 (by decide) (25499/50000) (25499/50000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 0 1 (by decide) (689237/1000000) (351497/1000000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 0 2 (by decide) (196599/250000) (4319/15625) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 0 3 (by decide) (212863/250000) (47071/200000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 0 4 (by decide) (450691/500000) (42429/200000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 1 4 (by decide) (425389/500000) (392633/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  linarith only [mass,
    tangent (u 0) (98043/100000),
    tangent (u 1) (922487/1000000),
    tangent (u 2) (828437/1000000),
    tangent (u 3) (701963/1000000),
    tangent (u 4) (274007/500000),
    tangent (u 5) (372617/1000000),
    tangent (u 6) (36527/200000),
    tangent (u 7) (0),
    tangent (u 8) (0),
    tangent (u 9) (0),
    e1,
    e2,
    e3,
    e4,
    e5,
    e6,
    (h.bound 0 (by decide)).1,
    (h.bound 0 (by decide)).2,
    (h.bound 1 (by decide)).1,
    (h.bound 1 (by decide)).2,
    (h.bound 2 (by decide)).1,
    (h.bound 2 (by decide)).2,
    (h.bound 3 (by decide)).1,
    (h.bound 3 (by decide)).2,
    (h.bound 4 (by decide)).1,
    (h.bound 4 (by decide)).2,
    (h.bound 5 (by decide)).1,
    (h.bound 5 (by decide)).2,
    (h.bound 6 (by decide)).1,
    (h.bound 6 (by decide)).2,
    (h.bound 7 (by decide)).1,
    (h.bound 7 (by decide)).2,
    (h.bound 8 (by decide)).1,
    (h.bound 8 (by decide)).2,
    (h.bound 9 (by decide)).1,
    (h.bound 9 (by decide)).2]

#print axioms prefix1

set_option maxHeartbeats 8000000 in
theorem prefix2 (u : ℕ → ℝ) (h : Envelope u)
    (mass : ∑ i ∈ range 10, u i ^ 4 ≤ 2472564/1000000) :
    (∑ i ∈ range 2, u i) ≤ 2 - 9700/100000 := by
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 1 (by decide) (689237/1000000) (351497/1000000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 0 2 (by decide) (196599/250000) (4319/15625) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 1 (by decide) (542013/1000000) (542013/1000000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 2 (by decide) (669579/1000000) (230749/500000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 0 4 (by decide) (450691/500000) (42429/200000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 1 4 (by decide) (425389/500000) (392633/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  linarith only [mass,
    tangent (u 0) (98043/100000),
    tangent (u 1) (922487/1000000),
    tangent (u 2) (828437/1000000),
    tangent (u 3) (701963/1000000),
    tangent (u 4) (274007/500000),
    tangent (u 5) (372617/1000000),
    tangent (u 6) (36527/200000),
    tangent (u 7) (0),
    tangent (u 8) (0),
    tangent (u 9) (0),
    e1,
    e2,
    e3,
    e4,
    e5,
    e6,
    (h.bound 0 (by decide)).1,
    (h.bound 0 (by decide)).2,
    (h.bound 1 (by decide)).1,
    (h.bound 1 (by decide)).2,
    (h.bound 2 (by decide)).1,
    (h.bound 2 (by decide)).2,
    (h.bound 3 (by decide)).1,
    (h.bound 3 (by decide)).2,
    (h.bound 4 (by decide)).1,
    (h.bound 4 (by decide)).2,
    (h.bound 5 (by decide)).1,
    (h.bound 5 (by decide)).2,
    (h.bound 6 (by decide)).1,
    (h.bound 6 (by decide)).2,
    (h.bound 7 (by decide)).1,
    (h.bound 7 (by decide)).2,
    (h.bound 8 (by decide)).1,
    (h.bound 8 (by decide)).2,
    (h.bound 9 (by decide)).1,
    (h.bound 9 (by decide)).2]

#print axioms prefix2

set_option maxHeartbeats 8000000 in
theorem prefix3 (u : ℕ → ℝ) (h : Envelope u)
    (mass : ∑ i ∈ range 10, u i ^ 4 ≤ 2472564/1000000) :
    (∑ i ∈ range 3, u i) ≤ 3 - 26560/100000 := by
  norm_num [sum_range_succ] at mass ⊢
  have e2 := h.edge 0 2 (by decide) (72207/100000) (177883/500000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 1 (by decide) (5447/10000) (5447/10000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 2 (by decide) (160303/250000) (60463/125000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 2 (by decide) (73483/125000) (73483/125000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 3 (by decide) (185831/250000) (536731/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 2 4 (by decide) (821443/1000000) (526719/1000000) (by norm_num) (by norm_num)
  norm_num at e7
  linarith only [mass,
    h.order 4 (by decide),
    tangent (u 0) (193169/200000),
    tangent (u 1) (57371/62500),
    tangent (u 2) (425269/500000),
    tangent (u 3) (685213/1000000),
    tangent (u 4) (286047/500000),
    tangent (u 5) (111707/250000),
    tangent (u 6) (199753/1000000),
    tangent (u 7) (27619/500000),
    tangent (u 8) (0),
    tangent (u 9) (0),
    e2,
    e3,
    e4,
    e5,
    e6,
    e7,
    (h.bound 0 (by decide)).1,
    (h.bound 0 (by decide)).2,
    (h.bound 1 (by decide)).1,
    (h.bound 1 (by decide)).2,
    (h.bound 2 (by decide)).1,
    (h.bound 2 (by decide)).2,
    (h.bound 3 (by decide)).1,
    (h.bound 3 (by decide)).2,
    (h.bound 4 (by decide)).1,
    (h.bound 4 (by decide)).2,
    (h.bound 5 (by decide)).1,
    (h.bound 5 (by decide)).2,
    (h.bound 6 (by decide)).1,
    (h.bound 6 (by decide)).2,
    (h.bound 7 (by decide)).1,
    (h.bound 7 (by decide)).2,
    (h.bound 8 (by decide)).1,
    (h.bound 8 (by decide)).2,
    (h.bound 9 (by decide)).1,
    (h.bound 9 (by decide)).2]

#print axioms prefix3

set_option maxHeartbeats 8000000 in
theorem prefix4 (u : ℕ → ℝ) (h : Envelope u)
    (mass : ∑ i ∈ range 10, u i ^ 4 ≤ 2472564/1000000) :
    (∑ i ∈ range 4, u i) ≤ 4 - 52090/100000 := by
  norm_num [sum_range_succ] at mass ⊢
  have e2 := h.edge 0 3 (by decide) (170731/250000) (91161/200000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 2 (by decide) (305213/500000) (534581/1000000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 3 (by decide) (654949/1000000) (512683/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 2 (by decide) (585421/1000000) (585421/1000000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 3 (by decide) (632507/1000000) (565361/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 3 3 (by decide) (153703/250000) (153703/250000) (by norm_num) (by norm_num)
  norm_num at e7
  linarith only [mass,
    h.order 2 (by decide),
    tangent (u 0) (921499/1000000),
    tangent (u 1) (890233/1000000),
    tangent (u 2) (854087/1000000),
    tangent (u 3) (813257/1000000),
    tangent (u 4) (261707/500000),
    tangent (u 5) (28683/62500),
    tangent (u 6) (15677/40000),
    tangent (u 7) (322773/1000000),
    tangent (u 8) (0),
    tangent (u 9) (0),
    e2,
    e3,
    e4,
    e5,
    e6,
    e7,
    (h.bound 0 (by decide)).1,
    (h.bound 0 (by decide)).2,
    (h.bound 1 (by decide)).1,
    (h.bound 1 (by decide)).2,
    (h.bound 2 (by decide)).1,
    (h.bound 2 (by decide)).2,
    (h.bound 3 (by decide)).1,
    (h.bound 3 (by decide)).2,
    (h.bound 4 (by decide)).1,
    (h.bound 4 (by decide)).2,
    (h.bound 5 (by decide)).1,
    (h.bound 5 (by decide)).2,
    (h.bound 6 (by decide)).1,
    (h.bound 6 (by decide)).2,
    (h.bound 7 (by decide)).1,
    (h.bound 7 (by decide)).2,
    (h.bound 8 (by decide)).1,
    (h.bound 8 (by decide)).2,
    (h.bound 9 (by decide)).1,
    (h.bound 9 (by decide)).2]

#print axioms prefix4

set_option maxHeartbeats 8000000 in
theorem prefix5 (u : ℕ → ℝ) (h : Envelope u)
    (mass : ∑ i ∈ range 10, u i ^ 4 ≤ 2472564/1000000) :
    (∑ i ∈ range 5, u i) ≤ 5 - 83890/100000 := by
  norm_num [sum_range_succ] at mass ⊢
  have e2 := h.edge 0 4 (by decide) (659837/1000000) (134481/250000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 3 (by decide) (630401/1000000) (56941/100000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 4 (by decide) (650967/1000000) (140439/250000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 3 (by decide) (621927/1000000) (592179/1000000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 4 (by decide) (40191/62500) (292491/500000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 3 3 (by decide) (19199/31250) (19199/31250) (by norm_num) (by norm_num)
  norm_num at e7
  have e8 := h.edge 3 4 (by decide) (12721/20000) (24307/40000) (by norm_num) (by norm_num)
  norm_num at e8
  have e9 := h.edge 4 4 (by decide) (39369/62500) (39369/62500) (by norm_num) (by norm_num)
  norm_num at e9
  linarith only [mass,
    h.order 3 (by decide),
    tangent (u 0) (868413/1000000),
    tangent (u 1) (425593/500000),
    tangent (u 2) (832989/1000000),
    tangent (u 3) (203461/250000),
    tangent (u 4) (793771/1000000),
    tangent (u 5) (387743/1000000),
    tangent (u 6) (5569/15625),
    tangent (u 7) (81171/250000),
    tangent (u 8) (292581/1000000),
    tangent (u 9) (52029/200000),
    e2,
    e3,
    e4,
    e5,
    e6,
    e7,
    e8,
    e9,
    (h.bound 0 (by decide)).1,
    (h.bound 0 (by decide)).2,
    (h.bound 1 (by decide)).1,
    (h.bound 1 (by decide)).2,
    (h.bound 2 (by decide)).1,
    (h.bound 2 (by decide)).2,
    (h.bound 3 (by decide)).1,
    (h.bound 3 (by decide)).2,
    (h.bound 4 (by decide)).1,
    (h.bound 4 (by decide)).2,
    (h.bound 5 (by decide)).1,
    (h.bound 5 (by decide)).2,
    (h.bound 6 (by decide)).1,
    (h.bound 6 (by decide)).2,
    (h.bound 7 (by decide)).1,
    (h.bound 7 (by decide)).2,
    (h.bound 8 (by decide)).1,
    (h.bound 8 (by decide)).2,
    (h.bound 9 (by decide)).1,
    (h.bound 9 (by decide)).2]

#print axioms prefix5

set_option maxHeartbeats 8000000 in
theorem prefix6 (u : ℕ → ℝ) (h : Envelope u)
    (mass : ∑ i ∈ range 10, u i ^ 4 ≤ 2472564/1000000) :
    (∑ i ∈ range 6, u i) ≤ 6 - 115690/100000 := by
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 5 (by decide) (128401/200000) (121703/200000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 1 4 (by decide) (158847/250000) (307647/500000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 2 3 (by decide) (628731/1000000) (38877/62500) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 5 (by decide) (640531/1000000) (306941/500000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 4 (by decide) (63393/100000) (124121/200000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 5 (by decide) (319553/500000) (77403/125000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 3 4 (by decide) (15813/25000) (156473/250000) (by norm_num) (by norm_num)
  norm_num at e7
  have e8 := h.edge 3 5 (by decide) (19929/31250) (624543/1000000) (by norm_num) (by norm_num)
  norm_num at e8
  linarith only [mass,
    tangent (u 0) (405713/500000),
    tangent (u 1) (806697/1000000),
    tangent (u 2) (200479/250000),
    tangent (u 3) (398541/500000),
    tangent (u 4) (792197/1000000),
    tangent (u 5) (787261/1000000),
    tangent (u 6) (139209/500000),
    tangent (u 7) (6767/25000),
    tangent (u 8) (10517/40000),
    tangent (u 9) (255153/1000000),
    e1,
    e2,
    e3,
    e4,
    e5,
    e6,
    e7,
    e8,
    (h.bound 0 (by decide)).1,
    (h.bound 0 (by decide)).2,
    (h.bound 1 (by decide)).1,
    (h.bound 1 (by decide)).2,
    (h.bound 2 (by decide)).1,
    (h.bound 2 (by decide)).2,
    (h.bound 3 (by decide)).1,
    (h.bound 3 (by decide)).2,
    (h.bound 4 (by decide)).1,
    (h.bound 4 (by decide)).2,
    (h.bound 5 (by decide)).1,
    (h.bound 5 (by decide)).2,
    (h.bound 6 (by decide)).1,
    (h.bound 6 (by decide)).2,
    (h.bound 7 (by decide)).1,
    (h.bound 7 (by decide)).2,
    (h.bound 8 (by decide)).1,
    (h.bound 8 (by decide)).2,
    (h.bound 9 (by decide)).1,
    (h.bound 9 (by decide)).2]

#print axioms prefix6

end Queens.Tight177
