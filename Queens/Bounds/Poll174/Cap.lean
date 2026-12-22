import Queens.Bounds.Poll174.Clipped
import Queens.Bounds.Poll174.Energy

namespace Queens.Poll174
open Finset
variable {N : ℕ} [NeZero N]

theorem collision (S : Finset (ZMod N)) (small : 2*S.card ≤ N) :
    6 * (∑ x, (rep S S x)^2) ≤
      2*(2*S.card^3+S.card) + 3*(S.card - 1)*(N / N.minFac)^2 := by
  apply energy S S _ _ rfl rfl
  exact fun t ht h => clipped S S t ht h h (by omega)

omit [NeZero N] in
theorem numerical {k E H : ℕ} (d : 1111*N ≤ 10000*k) (h : 111*H ≤ k)
    (lo : 112 ≤ k) (e : 6*E ≤ 2*(2*k^3+k) + 3*(k-1)*H^2) :
    500*N*E ≤ 3001*k^4 := by
  have s := Nat.mul_le_mul_right k (Nat.pow_le_pow_left lo 2)
  have u := Nat.mul_le_mul_right k (Nat.pow_le_pow_left h 2)
  have v := Nat.mul_le_mul_right (H^2) (Nat.sub_le k 1)
  have a : 10000*E ≤ 6668*k^3 := by linarith only [s,u,v,e]
  linarith only [Nat.mul_le_mul_right k a,Nat.mul_le_mul_right E d,Nat.zero_le (k^4)]

theorem raw (S : Finset (ZMod N)) (rough : 1000 < N.minFac)
    (dense : 1111*N ≤ 10000*S.card) (small : 2*S.card ≤ N) :
    500*N*(∑ x, (rep S S x)^2) ≤ 3001*S.card^4 := by
  have hn := Nat.le_of_dvd (NeZero.pos N) (Nat.minFac_dvd N)
  have big := Nat.mul_le_mul_right (N/N.minFac) rough.le
  have le := Nat.mul_div_le N N.minFac
  exact numerical dense (by omega) (by omega) (collision S small)

#print axioms collision
#print axioms numerical
#print axioms raw
end Queens.Poll174
