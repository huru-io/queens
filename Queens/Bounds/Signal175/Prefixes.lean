import Queens.Bounds.Signal175.Envelope

namespace Queens.Signal175
open Finset

set_option maxHeartbeats 8000000 in
theorem prefix1 (u : ℕ → ℝ) (h : Envelope u) :
    (∑ i ∈ range 1, u i) ≤ 1 - 1915/100000 := by
  have mass := h.mass
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 0 (by decide) (509789/1000000) (509789/1000000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 0 1 (by decide) (688797/1000000) (351141/1000000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 0 2 (by decide) (78567/100000) (275881/1000000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 0 3 (by decide) (850393/1000000) (234607/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 0 4 (by decide) (449963/500000) (211129/1000000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 0 5 (by decide) (117739/125000) (39773/200000) (by norm_num) (by norm_num)
  norm_num at e6
  linarith only [mass,
    tangent (u 0) (490399/500000),
    tangent (u 1) (92393/100000),
    tangent (u 2) (831579/1000000),
    tangent (u 3) (176823/250000),
    tangent (u 4) (277921/500000),
    tangent (u 5) (191523/500000),
    tangent (u 6) (195539/1000000),
    tangent (u 7) (523/1000000),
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
theorem prefix2 (u : ℕ → ℝ) (h : Envelope u) :
    (∑ i ∈ range 2, u i) ≤ 2 - 9520/100000 := by
  have mass := h.mass
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 1 (by decide) (688797/1000000) (351141/1000000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 0 2 (by decide) (78567/100000) (275881/1000000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 1 (by decide) (541167/1000000) (541167/1000000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 0 3 (by decide) (850393/1000000) (234607/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 1 3 (by decide) (765291/1000000) (8283/20000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 0 5 (by decide) (117739/125000) (39773/200000) (by norm_num) (by norm_num)
  norm_num at e6
  linarith only [mass,
    tangent (u 0) (490399/500000),
    tangent (u 1) (92393/100000),
    tangent (u 2) (831579/1000000),
    tangent (u 3) (176823/250000),
    tangent (u 4) (277921/500000),
    tangent (u 5) (191523/500000),
    tangent (u 6) (195539/1000000),
    tangent (u 7) (523/1000000),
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
theorem prefix3 (u : ℕ → ℝ) (h : Envelope u) :
    (∑ i ∈ range 3, u i) ≤ 3 - 26100/100000 := by
  have mass := h.mass
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 0 (by decide) (258441/500000) (258441/500000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 0 2 (by decide) (362387/500000) (5482/15625) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 1 (by decide) (543709/1000000) (543709/1000000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 2 (by decide) (641557/1000000) (481281/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 2 (by decide) (293451/500000) (293451/500000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 3 (by decide) (739091/1000000) (267837/500000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 2 4 (by decide) (408971/500000) (524757/1000000) (by norm_num) (by norm_num)
  norm_num at e7
  linarith only [mass,
    tangent (u 0) (483669/500000),
    tangent (u 1) (91961/100000),
    tangent (u 2) (851931/1000000),
    tangent (u 3) (691363/1000000),
    tangent (u 4) (288867/500000),
    tangent (u 5) (451571/1000000),
    tangent (u 6) (210649/1000000),
    tangent (u 7) (64769/1000000),
    tangent (u 8) (0),
    tangent (u 9) (0),
    e1,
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
theorem prefix4 (u : ℕ → ℝ) (h : Envelope u) :
    (∑ i ∈ range 4, u i) ≤ 4 - 51300/100000 := by
  have mass := h.mass
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 0 (by decide) (541083/1000000) (541083/1000000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 0 3 (by decide) (684937/1000000) (225431/500000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 2 (by decide) (122053/200000) (53209/100000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 1 3 (by decide) (327879/500000) (509423/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 2 (by decide) (584267/1000000) (584267/1000000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 3 (by decide) (126489/200000) (70437/125000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 3 3 (by decide) (307069/500000) (307069/500000) (by norm_num) (by norm_num)
  norm_num at e7
  linarith only [mass,
    tangent (u 0) (115509/125000),
    tangent (u 1) (223121/250000),
    tangent (u 2) (855773/1000000),
    tangent (u 3) (16283/20000),
    tangent (u 4) (530397/1000000),
    tangent (u 5) (232347/500000),
    tangent (u 6) (99081/250000),
    tangent (u 7) (4071/12500),
    tangent (u 8) (0),
    tangent (u 9) (0),
    e1,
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
theorem prefix5 (u : ℕ → ℝ) (h : Envelope u) :
    (∑ i ∈ range 5, u i) ≤ 5 - 82800/100000 := by
  have mass := h.mass
  norm_num [sum_range_succ] at mass ⊢
  have e1 := h.edge 0 4 (by decide) (660807/1000000) (266871/500000) (by norm_num) (by norm_num)
  norm_num at e1
  have e2 := h.edge 1 3 (by decide) (315079/500000) (566587/1000000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 4 (by decide) (325709/500000) (69817/125000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 2 3 (by decide) (155301/250000) (590231/1000000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 2 4 (by decide) (643067/1000000) (116533/200000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 3 3 (by decide) (613241/1000000) (613241/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 3 4 (by decide) (39731/62500) (151553/250000) (by norm_num) (by norm_num)
  norm_num at e7
  have e8 := h.edge 4 4 (by decide) (629253/1000000) (629253/1000000) (by norm_num) (by norm_num)
  norm_num at e8
  linarith only [mass,
    tangent (u 0) (1743/2000),
    tangent (u 1) (853817/1000000),
    tangent (u 2) (835089/1000000),
    tangent (u 3) (40767/50000),
    tangent (u 4) (794593/1000000),
    tangent (u 5) (394747/1000000),
    tangent (u 6) (181187/500000),
    tangent (u 7) (329557/1000000),
    tangent (u 8) (148169/500000),
    tangent (u 9) (65689/250000),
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

#print axioms prefix5

set_option maxHeartbeats 8000000 in
theorem prefix6 (u : ℕ → ℝ) (h : Envelope u) :
    (∑ i ∈ range 6, u i) ≤ 6 - 114300/100000 := by
  have mass := h.mass
  norm_num [sum_range_succ] at mass ⊢
  have e2 := h.edge 0 5 (by decide) (32081/50000) (302757/500000) (by norm_num) (by norm_num)
  norm_num at e2
  have e3 := h.edge 1 4 (by decide) (158623/250000) (612827/1000000) (by norm_num) (by norm_num)
  norm_num at e3
  have e4 := h.edge 2 3 (by decide) (627317/1000000) (124019/200000) (by norm_num) (by norm_num)
  norm_num at e4
  have e5 := h.edge 1 5 (by decide) (639999/1000000) (611279/1000000) (by norm_num) (by norm_num)
  norm_num at e5
  have e6 := h.edge 2 4 (by decide) (632889/1000000) (618529/1000000) (by norm_num) (by norm_num)
  norm_num at e6
  have e7 := h.edge 2 5 (by decide) (319217/500000) (77127/125000) (by norm_num) (by norm_num)
  norm_num at e7
  have e8 := h.edge 3 4 (by decide) (315671/500000) (312101/500000) (by norm_num) (by norm_num)
  norm_num at e8
  have e9 := h.edge 3 5 (by decide) (159231/250000) (24909/40000) (by norm_num) (by norm_num)
  norm_num at e9
  linarith only [mass,
    h.order 4 (by decide),
    tangent (u 0) (25449/31250),
    tangent (u 1) (809327/1000000),
    tangent (u 2) (32169/40000),
    tangent (u 3) (799063/1000000),
    tangent (u 4) (396921/500000),
    tangent (u 5) (394281/500000),
    tangent (u 6) (285291/1000000),
    tangent (u 7) (55401/200000),
    tangent (u 8) (134349/500000),
    tangent (u 9) (260371/1000000),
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

#print axioms prefix6

end Queens.Signal175
