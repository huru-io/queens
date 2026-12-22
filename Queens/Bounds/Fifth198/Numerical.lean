import Queens.Bounds.Fifth198.Level
namespace Queens.Fifth198
open Finset
noncomputable section

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem numerical : 1002/100 ≤ ∑ i ∈ Finset.range 64,
    (level (cutoff (i+1))-level (cutoff i))*((1-(radius (i+1)+1/20000)/(112/1000))^2 -1/1000000) := by
  norm_num [sum_range_succ,level,cutoff,radius]

#print axioms numerical
end
end Queens.Fifth198
