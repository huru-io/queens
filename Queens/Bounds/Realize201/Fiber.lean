import Queens.Bounds.Grid198.Arc

namespace Queens.Realize201
open Finset
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def width (a : G) := Nat.gcd N a.val
def index (a x : G) := (x*a).val / width a
def key (a x : G) := (index a x,x.val / addOrderOf a)
def block (a : G) (k : ℕ) := univ.filter (fun x => index a x < k)

theorem width_pos (a : G) : 0 < width a := Nat.gcd_pos_of_pos_left a.val (NeZero.pos N)

theorem size (a : G) : width a * addOrderOf a = N := by
  have cast : (a.val:G) = a := by simp
  have t := ZMod.addOrderOf_coe a.val (NeZero.ne N)
  rw [cast] at t
  rw [t,width]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem large (rough : 10000 < N.minFac) (a : G) (ha : a ≠ 0) : 10000 < addOrderOf a := by
  have dp := addOrderOf_pos a
  have n : addOrderOf a ≠ 1 := by
    intro h
    have s := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf a ∣ 1 by rw [h])
    exact ha (by simpa using s)
  exact rough.trans_le (Nat.minFac_le_of_dvd (by omega : 2 ≤ addOrderOf a)
    ⟨width a,by rw [mul_comm,size]⟩)

omit [NeZero N] in
theorem recover (a x : G) : width a * index a x = (x*a).val := by
  apply Nat.mul_div_cancel'
  rw [ZMod.val_mul,Nat.dvd_mod_iff (show width a ∣ N from Nat.gcd_dvd_left _ _)]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

theorem injective (a : G) : Function.Injective (key a) := by
  intro x y e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  refine Grid198.fiber_inj a x y (ZMod.val_injective N ?_) v
  rw [← recover a x,← recover a y,u]

theorem box (a : G) :
    univ.image (key a) = range (addOrderOf a) ×ˢ range (width a) := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr
      change (x*a).val / width a < addOrderOf a
      rw [Nat.div_lt_iff_lt_mul (width_pos a),mul_comm (addOrderOf a),size]
      exact ZMod.val_lt _
    · apply mem_range.mpr
      change x.val / addOrderOf a < width a
      rw [Nat.div_lt_iff_lt_mul (addOrderOf_pos a),size]
      exact ZMod.val_lt _
  · rw [card_image_of_injective _ (injective a),card_univ,ZMod.card,card_product,
        card_range,card_range,mul_comm,size]

theorem partial_box (a : G) (k : ℕ) (hk : k ≤ addOrderOf a) :
    (block a k).image (key a) = range k ×ˢ range (width a) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hm := mem_image_of_mem (key a) (mem_univ x)
    rw [box] at hm
    exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp hx).2,(mem_product.mp hm).2⟩
  · intro hy
    obtain ⟨u,v⟩ := mem_product.mp hy
    have all : y ∈ univ.image (key a) := by
      rw [box];exact mem_product.mpr ⟨range_mono hk u,v⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp all
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,mem_range.mp u⟩,rfl⟩

theorem length (a : G) (k : ℕ) (hk : k ≤ addOrderOf a) :
    #(block a k) = k * width a := by
  rw [← card_image_of_injective _ (injective a),partial_box _ _ hk,card_product,card_range,card_range]

#print axioms large
#print axioms box
#print axioms partial_box
#print axioms length
end
end Queens.Realize201
