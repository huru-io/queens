import Queens.Bounds.Chain178.Signals

namespace Queens.Chain178
open Finset

set_option maxHeartbeats 4000000 in
theorem trial0 (u : ℕ → ℝ) (h : Profile u) :
    3588/10000 ≤ 1*(1-u 1) + 2*(1-u 2) + 1*(1-u 4) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have e1 := h.edge 1 2 3 (by decide) (415889/1000000) (333359/500000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 1 4 5 (by decide) (594237/1000000) (279411/500000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 2 3 5 (by decide) (403077/500000) (33527/100000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 2 4 6 (by decide) (343167/500000) (402609/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 5 7 (by decide) (885577/1000000) (308699/1000000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 6 8 (by decide) (409553/500000) (16489/50000) (by norm_num) (by norm_num)
  norm_num at e6
  linarith only [m,
    (h.bound 1).1,
    (h.bound 1).2,
    (h.bound 2).1,
    (h.bound 2).2,
    (h.bound 3).1,
    (h.bound 3).2,
    (h.bound 4).1,
    (h.bound 4).2,
    (h.bound 5).1,
    (h.bound 5).2,
    (h.bound 6).1,
    (h.bound 6).2,
    (h.bound 7).1,
    (h.bound 7).2,
    (h.bound 8).1,
    (h.bound 8).2,
    Signal175.tangent (u 1) (35031/40000),
    Signal175.tangent (u 2) (238397/250000),
    Signal175.tangent (u 3) (27591/40000),
    Signal175.tangent (u 4) (429101/500000),
    Signal175.tangent (u 5) (251903/500000),
    Signal175.tangent (u 6) (331903/500000),
    Signal175.tangent (u 7) (55079/250000),
    Signal175.tangent (u 8) (203897/500000),
    e1,
    e2,
    e3,
    e4,
    e5,
    e6]

#print axioms trial0

set_option maxHeartbeats 4000000 in
theorem trial1 (u : ℕ → ℝ) (h : Profile u) :
    75/100 ≤ 1*(1-u 1) + 2*(1-u 2) + 2*(1-u 4) + 1*(1-u 8) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have e1 := h.edge 1 2 3 (by decide) (464209/1000000) (713107/1000000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 1 4 5 (by decide) (464209/1000000) (713107/1000000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 4 3 (by decide) (464209/1000000) (713107/1000000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 8 7 (by decide) (542067/1000000) (4277/6250) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 4 6 (by decide) (1103/2000) (1103/2000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 8 6 (by decide) (620417/1000000) (509857/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  linarith only [m,
    (h.bound 1).1,
    (h.bound 1).2,
    (h.bound 2).1,
    (h.bound 2).2,
    (h.bound 3).1,
    (h.bound 3).2,
    (h.bound 4).1,
    (h.bound 4).2,
    (h.bound 5).1,
    (h.bound 5).2,
    (h.bound 6).1,
    (h.bound 6).2,
    (h.bound 7).1,
    (h.bound 7).2,
    (h.bound 8).1,
    (h.bound 8).2,
    Signal175.tangent (u 1) (761477/1000000),
    Signal175.tangent (u 2) (453309/500000),
    Signal175.tangent (u 3) (416863/1000000),
    Signal175.tangent (u 4) (453309/500000),
    Signal175.tangent (u 5) (416863/1000000),
    Signal175.tangent (u 6) (643913/1000000),
    Signal175.tangent (u 7) (20039/62500),
    Signal175.tangent (u 8) (21453/25000),
    e1,
    e2,
    e3,
    e4,
    e5,
    e6]

#print axioms trial1

set_option maxHeartbeats 4000000 in
theorem trial2 (u : ℕ → ℝ) (h : Profile u) :
    44/100 ≤ 2*(1-u 1) + 2*(1-u 2) + 1*(1-u 4) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have e1 := h.edge 1 2 3 (by decide) (540689/1000000) (263751/500000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 1 4 5 (by decide) (14133/20000) (208567/500000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 6 7 (by decide) (429451/500000) (71219/200000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 2 4 6 (by decide) (140469/200000) (424957/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 6 8 (by decide) (428567/500000) (72849/200000) (by norm_num) (by norm_num)
  norm_num at e5
  linarith only [m,
    (h.bound 1).1,
    (h.bound 1).2,
    (h.bound 2).1,
    (h.bound 2).2,
    (h.bound 3).1,
    (h.bound 3).2,
    (h.bound 4).1,
    (h.bound 4).2,
    (h.bound 5).1,
    (h.bound 5).2,
    (h.bound 6).1,
    (h.bound 6).2,
    (h.bound 7).1,
    (h.bound 7).2,
    (h.bound 8).1,
    (h.bound 8).2,
    Signal175.tangent (u 1) (234443/250000),
    Signal175.tangent (u 2) (58407/62500),
    Signal175.tangent (u 3) (376381/500000),
    Signal175.tangent (u 4) (808669/1000000),
    Signal175.tangent (u 5) (69259/125000),
    Signal175.tangent (u 6) (546329/1000000),
    Signal175.tangent (u 7) (44297/200000),
    Signal175.tangent (u 8) (212433/1000000),
    e1,
    e2,
    e3,
    e4,
    e5]

#print axioms trial2

set_option maxHeartbeats 4000000 in
theorem trial3 (u : ℕ → ℝ) (h : Profile u) :
    44/100 ≤ 1*(1-u 1) + 2*(1-u 2) + 2*(1-u 4) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have e1 := h.edge 1 2 3 (by decide) (89349/200000) (339107/500000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 1 4 5 (by decide) (89349/200000) (339107/500000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 4 3 (by decide) (89349/200000) (339107/500000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 2 4 6 (by decide) (538097/1000000) (538097/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 6 8 (by decide) (757401/1000000) (101889/250000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 3 4 7 (by decide) (378537/1000000) (847323/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  linarith only [m,
    (h.bound 1).1,
    (h.bound 1).2,
    (h.bound 2).1,
    (h.bound 2).2,
    (h.bound 3).1,
    (h.bound 3).2,
    (h.bound 4).1,
    (h.bound 4).2,
    (h.bound 5).1,
    (h.bound 5).2,
    (h.bound 6).1,
    (h.bound 6).2,
    (h.bound 7).1,
    (h.bound 7).2,
    (h.bound 8).1,
    (h.bound 8).2,
    Signal175.tangent (u 1) (827773/1000000),
    Signal175.tangent (u 2) (2323/2500),
    Signal175.tangent (u 3) (140453/250000),
    Signal175.tangent (u 4) (2323/2500),
    Signal175.tangent (u 5) (140453/250000),
    Signal175.tangent (u 6) (726827/1000000),
    Signal175.tangent (u 7) (108149/500000),
    Signal175.tangent (u 8) (84307/200000),
    e1,
    e2,
    e3,
    e4,
    e5,
    e6]

#print axioms trial3

end Queens.Chain178
