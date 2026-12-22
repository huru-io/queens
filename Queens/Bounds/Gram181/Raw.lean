import Queens.Bounds.Gram181.Square
import Queens.Bounds.Path180.Four
import Queens.Bounds.Chain178.Final

namespace Queens.Gram181
open Finset

set_option maxHeartbeats 8000000 in
theorem raw121 (u : ℕ → ℝ) (h : Profile u) :
    3916/10000 ≤ 1*(1-u 1) + 2*(1-u 2) + 1*(1-u 4) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 5 (fun i => if i=0 then 1 else if i=1 then 2 else if i=2 then 4 else if i=3 then 6 else 8)
    (fun i => if i=0 then 23716267/100000000 else if i=1 then 2264811/4000000 else if i=2 then 14448191/50000000 else if i=3 then 481441/25000000 else 221301/50000000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (35297/40000),
    Signal175.tangent (u 2) (9518493/10000000),
    Signal175.tangent (u 3) (3706019/5000000),
    Signal175.tangent (u 4) (4110943/5000000),
    Signal175.tangent (u 5) (1318707/2500000),
    Signal175.tangent (u 6) (6351243/10000000),
    Signal175.tangent (u 7) (2242523/10000000),
    Signal175.tangent (u 8) (4447019/10000000),
    Signal175.tangent (u 9) (128211/1000000),
    Signal175.tangent (u 10) (632631/2500000),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (1432597/10000000),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (555193/10000000),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (134961/5000000)]

#print axioms raw121

set_option maxHeartbeats 8000000 in
theorem raw1221 (u : ℕ → ℝ) (h : Profile u) :
    9122/10000 ≤ 1*(1-u 1) + 2*(1-u 2) + 2*(1-u 4) + 1*(1-u 8) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 4 (fun i => if i=0 then 1 else if i=1 then 2 else if i=2 then 4 else 8)
    (fun i => if i=0 then 237859/1250000 else if i=1 then 18985807/50000000 else if i=2 then 315887/781250 else 20640163/100000000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (3635029/5000000),
    Signal175.tangent (u 2) (1164381/1250000),
    Signal175.tangent (u 3) (2951553/5000000),
    Signal175.tangent (u 4) (8955319/10000000),
    Signal175.tangent (u 5) (4733833/10000000),
    Signal175.tangent (u 6) (6838071/10000000),
    Signal175.tangent (u 7) (1891647/5000000),
    Signal175.tangent (u 8) (1766671/2500000),
    Signal175.tangent (u 9) (1891647/5000000),
    Signal175.tangent (u 10) (2381533/5000000),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (4863857/10000000),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (0),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (19283/62500)]

#print axioms raw1221

set_option maxHeartbeats 8000000 in
theorem raw221 (u : ℕ → ℝ) (h : Profile u) :
    4653/10000 ≤ 2*(1-u 1) + 2*(1-u 2) + 1*(1-u 4) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 5 (fun i => if i=0 then 1 else if i=1 then 2 else if i=2 then 4 else if i=3 then 6 else 8)
    (fun i => if i=0 then 21616599/50000000 else if i=1 then 896491/2000000 else if i=2 then 21719463/100000000 else if i=3 then 149619/25000000 else 311797/100000000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (190739/200000),
    Signal175.tangent (u 2) (72874/78125),
    Signal175.tangent (u 3) (978339/1250000),
    Signal175.tangent (u 4) (3808199/5000000),
    Signal175.tangent (u 5) (169933/312500),
    Signal175.tangent (u 6) (52491/100000),
    Signal175.tangent (u 7) (233979/1250000),
    Signal175.tangent (u 8) (161/500),
    Signal175.tangent (u 9) (261937/2000000),
    Signal175.tangent (u 10) (825201/5000000),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (525121/5000000),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (78617/2500000),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (50209/2500000)]

#print axioms raw221

set_option maxHeartbeats 8000000 in
theorem raw122 (u : ℕ → ℝ) (h : Profile u) :
    5424/10000 ≤ 1*(1-u 1) + 2*(1-u 2) + 2*(1-u 4) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 3 (fun i => if i=0 then 1 else if i=1 then 2 else 4)
    (fun i => if i=0 then 153059/800000 else if i=1 then 45984639/100000000 else 4670569/10000000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (4032117/5000000),
    Signal175.tangent (u 2) (9603213/10000000),
    Signal175.tangent (u 3) (667629/1000000),
    Signal175.tangent (u 4) (4326151/5000000),
    Signal175.tangent (u 5) (132817/250000),
    Signal175.tangent (u 6) (7116421/10000000),
    Signal175.tangent (u 7) (0),
    Signal175.tangent (u 8) (1419419/2500000),
    Signal175.tangent (u 9) (0),
    Signal175.tangent (u 10) (0),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (0),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (0),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (0)]

#print axioms raw122

set_option maxHeartbeats 8000000 in
theorem raw12221 (u : ℕ → ℝ) (h : Profile u) :
    14700/10000 ≤ 1*(1-u 1) + 2*(1-u 2) + 2*(1-u 4) + 2*(1-u 8) + 1*(1-u 16) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 4 (fun i => if i=0 then 1 else if i=1 then 2 else if i=2 then 4 else 8)
    (fun i => if i=0 then 771241/4000000 else if i=1 then 33881839/100000000 else if i=2 then 4235797/12500000 else 1134127/3125000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (809479/1250000),
    Signal175.tangent (u 2) (4260429/5000000),
    Signal175.tangent (u 3) (4678479/10000000),
    Signal175.tangent (u 4) (8686329/10000000),
    Signal175.tangent (u 5) (1856697/5000000),
    Signal175.tangent (u 6) (2855921/5000000),
    Signal175.tangent (u 7) (3799267/10000000),
    Signal175.tangent (u 8) (8048283/10000000),
    Signal175.tangent (u 9) (3799267/10000000),
    Signal175.tangent (u 10) (4584713/10000000),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (2292459/5000000),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (0),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (332467/400000)]

#print axioms raw12221

set_option maxHeartbeats 8000000 in
theorem raw2221 (u : ℕ → ℝ) (h : Profile u) :
    9528/10000 ≤ 2*(1-u 1) + 2*(1-u 2) + 2*(1-u 4) + 1*(1-u 8) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 3 (fun i => if i=0 then 1 else if i=1 then 2 else 4)
    (fun i => if i=0 then 306587/781250 else if i=1 then 37165883/100000000 else 19593241/50000000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (8617003/10000000),
    Signal175.tangent (u 2) (9002467/10000000),
    Signal175.tangent (u 3) (6102719/10000000),
    Signal175.tangent (u 4) (8351277/10000000),
    Signal175.tangent (u 5) (610761/1250000),
    Signal175.tangent (u 6) (4798309/10000000),
    Signal175.tangent (u 7) (0),
    Signal175.tangent (u 8) (4264701/5000000),
    Signal175.tangent (u 9) (0),
    Signal175.tangent (u 10) (0),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (0),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (0),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (0)]

#print axioms raw2221

set_option maxHeartbeats 8000000 in
theorem raw1222 (u : ℕ → ℝ) (h : Profile u) :
    11640/10000 ≤ 1*(1-u 1) + 2*(1-u 2) + 2*(1-u 4) + 2*(1-u 8) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 4 (fun i => if i=0 then 1 else if i=1 then 2 else if i=2 then 4 else 8)
    (fun i => if i=0 then 3456491/20000000 else if i=1 then 31744849/100000000 else if i=2 then 33736457/100000000 else 37643139/100000000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (3394811/5000000),
    Signal175.tangent (u 2) (8938093/10000000),
    Signal175.tangent (u 3) (8407/16000),
    Signal175.tangent (u 4) (4510169/5000000),
    Signal175.tangent (u 5) (4212259/10000000),
    Signal175.tangent (u 6) (6622611/10000000),
    Signal175.tangent (u 7) (4368951/10000000),
    Signal175.tangent (u 8) (489143/625000),
    Signal175.tangent (u 9) (4368951/10000000),
    Signal175.tangent (u 10) (5350567/10000000),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (27301/50000),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (0),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (35117/78125)]

#print axioms raw1222

set_option maxHeartbeats 8000000 in
theorem raw111 (u : ℕ → ℝ) (h : Profile u) :
    3368/10000 ≤ 1*(1-u 1) + 1*(1-u 2) + 1*(1-u 4) := by
  have m := h.mass
  norm_num [sum_range_succ] at m
  have g := h.gram 3 (fun i => if i=0 then 1 else if i=1 then 2 else 4)
    (fun i => if i=0 then 17749627/50000000 else if i=1 then 37292743/100000000 else 501751/1250000)
    (by intro i hi; simp only [mem_range] at hi; interval_cases i <;> norm_num)
  norm_num [sum_range_succ,h.zero] at g
  linarith only [g,
    m,
    (h.bound 1).1,
    (h.bound 2).1,
    (h.bound 3).1,
    (h.bound 4).1,
    (h.bound 5).1,
    (h.bound 6).1,
    (h.bound 7).1,
    (h.bound 8).1,
    (h.bound 9).1,
    (h.bound 10).1,
    (h.bound 11).1,
    (h.bound 12).1,
    (h.bound 13).1,
    (h.bound 14).1,
    (h.bound 15).1,
    (h.bound 16).1,
    Signal175.tangent (u 1) (2279823/2500000),
    Signal175.tangent (u 2) (1170129/1250000),
    Signal175.tangent (u 3) (7261933/10000000),
    Signal175.tangent (u 4) (1018849/1250000),
    Signal175.tangent (u 5) (5833599/10000000),
    Signal175.tangent (u 6) (5930231/10000000),
    Signal175.tangent (u 7) (0),
    Signal175.tangent (u 8) (1205923/2500000),
    Signal175.tangent (u 9) (0),
    Signal175.tangent (u 10) (0),
    Signal175.tangent (u 11) (0),
    Signal175.tangent (u 12) (0),
    Signal175.tangent (u 13) (0),
    Signal175.tangent (u 14) (0),
    Signal175.tangent (u 15) (0),
    Signal175.tangent (u 16) (0)]

#print axioms raw111

end Queens.Gram181
