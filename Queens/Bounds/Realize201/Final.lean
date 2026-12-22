import Queens.Bounds.Realize201.Mean
import Queens.Bounds.Realize201.Reduce
import Queens.Bounds.Sinc201.Grid

namespace Queens.Realize201
open Finset Mask173 Connect192 FourMass198
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def count (a : G) := (560684*addOrderOf a+5000000)/5000001
def witness (a : G) := block a (count a)

set_option maxHeartbeats 1600000 in
theorem realize (rough : 10000 < N.minFac) (a : G) (nz : a ≠ 0) :
    560684*N ≤ 5000001*#(witness a) ∧ 2*#(witness a) ≤ N ∧
    1388/1000 < excess (witness a) ∧ active (witness a) = orbit a := by
  have big := large rough a nz
  let k := count a
  let S := block a k
  have pos : 0 < k := by unfold k count;omega
  have kd : 2*k ≤ addOrderOf a := by unfold k count;omega
  have lo : 560684*addOrderOf a ≤ 5000001*k := by unfold k count;omega
  have hi : 5000001*k ≤ 560684*addOrderOf a+5000001 := by unfold k count;omega
  have card : #S = k*width a := length a k (by omega)
  have dense : 560684*N ≤ 5000001*#S := by
    rw [card]
    nlinarith only [Nat.mul_le_mul_left (width a) lo,size a]
  have small : 2*#S ≤ N := by
    rw [card]
    nlinarith only [Nat.mul_le_mul_left (width a) kd,size a]
  obtain ⟨strong,h⟩ := Sinc201.menu (addOrderOf a) k big pos hi
  have val (j : ℕ) : Sinc201.mean (addOrderOf a) k j = nu S ((j:G)*a) :=
    (amplitude a k j (by omega)).symm
  simp only [val,Nat.cast_one,Nat.cast_ofNat,one_mul] at h
  have high : 1388/1000 < excess S := by
    have b := below rough S a nz
    unfold four at b
    linarith only [h,b]
  refine ⟨dense,small,high,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · have h1 := strong 1 (by decide) (by decide)
    have h2 := strong 2 (by decide) (by decide)
    have h3 := strong 3 (by decide) (by decide)
    have h4 := strong 4 (by decide) (by decide)
    simp only [val,Nat.cast_one,Nat.cast_ofNat,one_mul] at h1 h2 h3 h4
    intro x hx
    change x ∈ active S
    refine (Connect192.mem S x).mpr ⟨fun e => (orbit_size rough a nz).2 (e ▸ hx),?_⟩
    simp only [orbit,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (try simp only [Connect192.sym]) <;> assumption
  · change #(active S) ≤ #(orbit a)
    rw [(Score198.four rough S dense small high.le).1,(orbit_size rough a nz).1]

theorem attained (rough : 10000 < N.minFac) (A : Finset G) :
    A ∈ menu N ↔ ∃ S : Finset G, 560684*N ≤ 5000001*#S ∧ 2*#S ≤ N ∧
      1388/1000 ≤ excess S ∧ active S = A := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨d,s,m,e⟩ := realize rough a (mem_erase.mp ha).1
    exact ⟨witness a,d,s,m.le,e⟩
  · rintro ⟨S,d,s,m,rfl⟩
    exact (rigidity rough S d s m).1

#print axioms realize
#print axioms attained
end
end Queens.Realize201
