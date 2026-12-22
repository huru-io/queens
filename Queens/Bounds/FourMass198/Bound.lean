import Queens.Bounds.FourMass198.Count
namespace Queens.FourMass198
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


theorem bound0 (a b c d : ℕ) (ha : 0 < a) (_ab : a < b) (bc : b < c) (_cd : c < d)
    (other : ¬ (b = 2*a ∧ c = 3*a ∧ (d = 4*a ∨ d = 5*a)))
    (h17 : a+d = b+c) (h5 : a+c = d) :
    tally a b c d ≤ 10 := by
  have hG0 : (if a+c = d then 3 else 0) ≤ 3 := by
    by_cases t5 : a+c = d
    · simp only [ite_eq_left t5]; decide
    simp only [ite_eq_right t5]; decide
  have hG1 : (if a+d = b+c then 3 else 0) ≤ 3 := by
    by_cases t17 : a+d = b+c
    · simp only [ite_eq_left t17]; decide
    simp only [ite_eq_right t17]; decide
  have hG2 : (if 2*a = b then 1 else 0) ≤ 1 := by
    by_cases t0 : 2*a = b
    · simp only [ite_eq_left t0]; decide
    simp only [ite_eq_right t0]; decide
  have hG3 : (if 2*b = c then 1 else 0) + (if a+2*b = c then 1 else 0) ≤ 1 := by
    by_cases t6 : 2*b = c
    · simp only [ite_eq_left t6, ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t12 : a+2*b = c
    · simp only [ite_eq_right t6, ite_eq_left t12]; decide
    simp only [ite_eq_right t6, ite_eq_right t12]; decide
  have hG4 : (if 2*a+b = c then 1 else 0) ≤ 1 := by
    by_cases t10 : 2*a+b = c
    · simp only [ite_eq_left t10]; decide
    simp only [ite_eq_right t10]; decide
  have hG5 : (if a+2*b = d then 1 else 0) ≤ 1 := by
    by_cases t13 : a+2*b = d
    · simp only [ite_eq_left t13]; decide
    simp only [ite_eq_right t13]; decide
  unfold tally
  simp only [ite_eq_right (by omega : ¬ 2*a = c),
      ite_eq_right (by omega : ¬ 2*a = d),
      ite_eq_right (by omega : ¬ a+b = c),
      ite_eq_right (by omega : ¬ a+b = d),
      ite_eq_right (by omega : ¬ 2*b = d),
      ite_eq_right (by omega : ¬ b+c = d),
      ite_eq_right (by omega : ¬ 2*c = d),
      ite_eq_right (by omega : ¬ 2*a+b = d),
      ite_eq_right (by omega : ¬ a+b+c = d),
      ite_eq_right (by omega : ¬ a+c = 2*b),
      ite_eq_right (by omega : ¬ a+d = 2*b),
      ite_eq_right (by omega : ¬ 2*a+c = d),
      ite_eq_right (by omega : ¬ a+2*c = d),
      ite_eq_right (by omega : ¬ a+d = 2*c),
      ite_eq_right (by omega : ¬ 2*b+c = d),
      ite_eq_right (by omega : ¬ b+2*c = d),
      ite_eq_right (by omega : ¬ b+d = 2*c)]
  linarith only [hG0, hG1, hG2, hG3, hG4, hG5]


theorem bound1 (a b c d : ℕ) (ha : 0 < a) (ab : a < b) (bc : b < c) (_cd : c < d)
    (_other : ¬ (b = 2*a ∧ c = 3*a ∧ (d = 4*a ∨ d = 5*a)))
    (h17 : a+d = b+c) (h5 : ¬ a+c = d) :
    tally a b c d ≤ 10 := by
  have hG0 : (if a+d = b+c then 3 else 0) ≤ 3 := by
    by_cases t17 : a+d = b+c
    · simp only [ite_eq_left t17]; decide
    simp only [ite_eq_right t17]; decide
  have hG1 : (if a+b = d then 3 else 0) + (if a+b = c then 3 else 0) + (if 2*a+b = c then 1 else 0) + (if 2*a = d then 1 else 0) + (if 2*b = c then 1 else 0) + (if a+2*b = c then 1 else 0) ≤ 3 := by
    by_cases t4 : a+b = d
    · simp only [ite_eq_left t4, ite_eq_right (by omega : ¬ a+b = c), ite_eq_right (by omega : ¬ 2*a+b = c), ite_eq_right (by omega : ¬ 2*a = d), ite_eq_right (by omega : ¬ 2*b = c), ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t3 : a+b = c
    · simp only [ite_eq_right t4, ite_eq_left t3, ite_eq_right (by omega : ¬ 2*a+b = c), ite_eq_right (by omega : ¬ 2*a = d), ite_eq_right (by omega : ¬ 2*b = c), ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t10 : 2*a+b = c
    · simp only [ite_eq_right t4, ite_eq_right t3, ite_eq_left t10, ite_eq_right (by omega : ¬ 2*a = d), ite_eq_right (by omega : ¬ 2*b = c), ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t2 : 2*a = d
    · simp only [ite_eq_right t4, ite_eq_right t3, ite_eq_right t10, ite_eq_left t2, ite_eq_right (by omega : ¬ 2*b = c), ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t6 : 2*b = c
    · simp only [ite_eq_right t4, ite_eq_right t3, ite_eq_right t10, ite_eq_right t2, ite_eq_left t6, ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t12 : a+2*b = c
    · simp only [ite_eq_right t4, ite_eq_right t3, ite_eq_right t10, ite_eq_right t2, ite_eq_right t6, ite_eq_left t12]; decide
    simp only [ite_eq_right t4, ite_eq_right t3, ite_eq_right t10, ite_eq_right t2, ite_eq_right t6, ite_eq_right t12]; decide
  have hG2 : (if 2*a+c = d then 1 else 0) + (if 2*a = c then 1 else 0) + (if 2*a+b = d then 1 else 0) ≤ 1 := by
    by_cases t18 : 2*a+c = d
    · simp only [ite_eq_left t18, ite_eq_right (by omega : ¬ 2*a = c), ite_eq_right (by omega : ¬ 2*a+b = d)]; decide
    by_cases t1 : 2*a = c
    · simp only [ite_eq_right t18, ite_eq_left t1, ite_eq_right (by omega : ¬ 2*a+b = d)]; decide
    by_cases t11 : 2*a+b = d
    · simp only [ite_eq_right t18, ite_eq_right t1, ite_eq_left t11]; decide
    simp only [ite_eq_right t18, ite_eq_right t1, ite_eq_right t11]; decide
  have hG3 : (if a+c = 2*b then 1 else 0) + (if 2*b = d then 1 else 0) ≤ 1 := by
    by_cases t15 : a+c = 2*b
    · simp only [ite_eq_left t15, ite_eq_right (by omega : ¬ 2*b = d)]; decide
    by_cases t7 : 2*b = d
    · simp only [ite_eq_right t15, ite_eq_left t7]; decide
    simp only [ite_eq_right t15, ite_eq_right t7]; decide
  have hG4 : (if b+d = 2*c then 1 else 0) ≤ 1 := by
    by_cases t23 : b+d = 2*c
    · simp only [ite_eq_left t23]; decide
    simp only [ite_eq_right t23]; decide
  have hG5 : (if a+2*b = d then 1 else 0) ≤ 1 := by
    by_cases t13 : a+2*b = d
    · simp only [ite_eq_left t13]; decide
    simp only [ite_eq_right t13]; decide
  unfold tally
  simp only [ite_eq_right (by omega : ¬ 2*a = b),
      ite_eq_right (by omega : ¬ a+c = d),
      ite_eq_right (by omega : ¬ b+c = d),
      ite_eq_right (by omega : ¬ 2*c = d),
      ite_eq_right (by omega : ¬ a+b+c = d),
      ite_eq_right (by omega : ¬ a+d = 2*b),
      ite_eq_right (by omega : ¬ a+2*c = d),
      ite_eq_right (by omega : ¬ a+d = 2*c),
      ite_eq_right (by omega : ¬ 2*b+c = d),
      ite_eq_right (by omega : ¬ b+2*c = d)]
  linarith only [hG0, hG1, hG2, hG3, hG4, hG5]


theorem bound2 (a b c d : ℕ) (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (other : ¬ (b = 2*a ∧ c = 3*a ∧ (d = 4*a ∨ d = 5*a)))
    (h17 : ¬ a+d = b+c) (h8 : b+c = d) :
    tally a b c d ≤ 10 := by
  have hG0 : (if b+c = d then 3 else 0) ≤ 3 := by
    by_cases t8 : b+c = d
    · simp only [ite_eq_left t8]; decide
    simp only [ite_eq_right t8]; decide
  have hG1 : (if a+b = c then 3 else 0) + (if 2*a = b then 1 else 0) + (if a+c = 2*b then 1 else 0) ≤ 3 := by
    by_cases t3 : a+b = c
    · simp only [ite_eq_left t3, ite_eq_right (by omega : ¬ 2*a = b), ite_eq_right (by omega : ¬ a+c = 2*b)]; decide
    by_cases t0 : 2*a = b
    · simp only [ite_eq_right t3, ite_eq_left t0, ite_eq_right (by omega : ¬ a+c = 2*b)]; decide
    by_cases t15 : a+c = 2*b
    · simp only [ite_eq_right t3, ite_eq_right t0, ite_eq_left t15]; decide
    simp only [ite_eq_right t3, ite_eq_right t0, ite_eq_right t15]; decide
  have hG2 : (if 2*a+b = c then 1 else 0) + (if 2*a = c then 1 else 0) + (if a+2*b = c then 1 else 0) + (if a+2*b = d then 1 else 0) ≤ 1 := by
    by_cases t10 : 2*a+b = c
    · simp only [ite_eq_left t10, ite_eq_right (by omega : ¬ 2*a = c), ite_eq_right (by omega : ¬ a+2*b = c), ite_eq_right (by omega : ¬ a+2*b = d)]; decide
    by_cases t1 : 2*a = c
    · simp only [ite_eq_right t10, ite_eq_left t1, ite_eq_right (by omega : ¬ a+2*b = c), ite_eq_right (by omega : ¬ a+2*b = d)]; decide
    by_cases t12 : a+2*b = c
    · simp only [ite_eq_right t10, ite_eq_right t1, ite_eq_left t12, ite_eq_right (by omega : ¬ a+2*b = d)]; decide
    by_cases t13 : a+2*b = d
    · simp only [ite_eq_right t10, ite_eq_right t1, ite_eq_right t12, ite_eq_left t13]; decide
    simp only [ite_eq_right t10, ite_eq_right t1, ite_eq_right t12, ite_eq_right t13]; decide
  have hG3 : (if 2*a+c = d then 1 else 0) + (if 2*a+b = d then 1 else 0) + (if a+d = 2*c then 1 else 0) ≤ 1 := by
    by_cases t18 : 2*a+c = d
    · simp only [ite_eq_left t18, ite_eq_right (by omega : ¬ 2*a+b = d), ite_eq_right (by omega : ¬ a+d = 2*c)]; decide
    by_cases t11 : 2*a+b = d
    · simp only [ite_eq_right t18, ite_eq_left t11, ite_eq_right (by omega : ¬ a+d = 2*c)]; decide
    by_cases t20 : a+d = 2*c
    · simp only [ite_eq_right t18, ite_eq_right t11, ite_eq_left t20]; decide
    simp only [ite_eq_right t18, ite_eq_right t11, ite_eq_right t20]; decide
  have hG4 : (if 2*b = c then 1 else 0) ≤ 1 := by
    by_cases t6 : 2*b = c
    · simp only [ite_eq_left t6]; decide
    simp only [ite_eq_right t6]; decide
  have hG5 : (if b+d = 2*c then 1 else 0) ≤ 1 := by
    by_cases t23 : b+d = 2*c
    · simp only [ite_eq_left t23]; decide
    simp only [ite_eq_right t23]; decide
  unfold tally
  simp only [ite_eq_right (by omega : ¬ 2*a = d),
      ite_eq_right (by omega : ¬ a+b = d),
      ite_eq_right (by omega : ¬ a+c = d),
      ite_eq_right (by omega : ¬ 2*b = d),
      ite_eq_right (by omega : ¬ 2*c = d),
      ite_eq_right (by omega : ¬ a+b+c = d),
      ite_eq_right (by omega : ¬ a+d = 2*b),
      ite_eq_right (by omega : ¬ a+d = b+c),
      ite_eq_right (by omega : ¬ a+2*c = d),
      ite_eq_right (by omega : ¬ 2*b+c = d),
      ite_eq_right (by omega : ¬ b+2*c = d)]
  linarith only [hG0, hG1, hG2, hG3, hG4, hG5]


theorem bound3 (a b c d : ℕ) (ha : 0 < a) (ab : a < b) (_bc : b < c) (cd : c < d)
    (_other : ¬ (b = 2*a ∧ c = 3*a ∧ (d = 4*a ∨ d = 5*a)))
    (h17 : ¬ a+d = b+c) (h8 : ¬ b+c = d) (h3 : a+b = c) :
    tally a b c d ≤ 10 := by
  have hG0 : (if a+b = c then 3 else 0) ≤ 3 := by
    by_cases t3 : a+b = c
    · simp only [ite_eq_left t3]; decide
    simp only [ite_eq_right t3]; decide
  have hG1 : (if a+c = d then 3 else 0) + (if a+b+c = d then 3 else 0) + (if a+2*c = d then 1 else 0) + (if b+2*c = d then 1 else 0) + (if 2*a+c = d then 1 else 0) ≤ 3 := by
    by_cases t5 : a+c = d
    · simp only [ite_eq_left t5, ite_eq_right (by omega : ¬ a+b+c = d), ite_eq_right (by omega : ¬ a+2*c = d), ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a+c = d)]; decide
    by_cases t14 : a+b+c = d
    · simp only [ite_eq_right t5, ite_eq_left t14, ite_eq_right (by omega : ¬ a+2*c = d), ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a+c = d)]; decide
    by_cases t19 : a+2*c = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_left t19, ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a+c = d)]; decide
    by_cases t22 : b+2*c = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t19, ite_eq_left t22, ite_eq_right (by omega : ¬ 2*a+c = d)]; decide
    by_cases t18 : 2*a+c = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t19, ite_eq_right t22, ite_eq_left t18]; decide
    simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t19, ite_eq_right t22, ite_eq_right t18]; decide
  have hG2 : (if 2*a = b then 1 else 0) + (if a+d = 2*b then 1 else 0) ≤ 1 := by
    by_cases t0 : 2*a = b
    · simp only [ite_eq_left t0, ite_eq_right (by omega : ¬ a+d = 2*b)]; decide
    by_cases t16 : a+d = 2*b
    · simp only [ite_eq_right t0, ite_eq_left t16]; decide
    simp only [ite_eq_right t0, ite_eq_right t16]; decide
  have hG3 : (if a+c = 2*b then 1 else 0) + (if 2*a+b = d then 1 else 0) ≤ 1 := by
    by_cases t15 : a+c = 2*b
    · simp only [ite_eq_left t15, ite_eq_right (by omega : ¬ 2*a+b = d)]; decide
    by_cases t11 : 2*a+b = d
    · simp only [ite_eq_right t15, ite_eq_left t11]; decide
    simp only [ite_eq_right t15, ite_eq_right t11]; decide
  have hG4 : (if 2*c = d then 1 else 0) + (if 2*b+c = d then 1 else 0) + (if b+d = 2*c then 1 else 0) ≤ 1 := by
    by_cases t9 : 2*c = d
    · simp only [ite_eq_left t9, ite_eq_right (by omega : ¬ 2*b+c = d), ite_eq_right (by omega : ¬ b+d = 2*c)]; decide
    by_cases t21 : 2*b+c = d
    · simp only [ite_eq_right t9, ite_eq_left t21, ite_eq_right (by omega : ¬ b+d = 2*c)]; decide
    by_cases t23 : b+d = 2*c
    · simp only [ite_eq_right t9, ite_eq_right t21, ite_eq_left t23]; decide
    simp only [ite_eq_right t9, ite_eq_right t21, ite_eq_right t23]; decide
  unfold tally
  simp only [ite_eq_right (by omega : ¬ 2*a = c),
      ite_eq_right (by omega : ¬ 2*a = d),
      ite_eq_right (by omega : ¬ a+b = d),
      ite_eq_right (by omega : ¬ 2*b = c),
      ite_eq_right (by omega : ¬ 2*b = d),
      ite_eq_right (by omega : ¬ b+c = d),
      ite_eq_right (by omega : ¬ 2*a+b = c),
      ite_eq_right (by omega : ¬ a+2*b = c),
      ite_eq_right (by omega : ¬ a+2*b = d),
      ite_eq_right (by omega : ¬ a+d = b+c),
      ite_eq_right (by omega : ¬ a+d = 2*c)]
  linarith only [hG0, hG1, hG2, hG3, hG4]


theorem bound4 (a b c d : ℕ) (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (_other : ¬ (b = 2*a ∧ c = 3*a ∧ (d = 4*a ∨ d = 5*a)))
    (h17 : ¬ a+d = b+c) (h8 : ¬ b+c = d) (h3 : ¬ a+b = c) :
    tally a b c d ≤ 10 := by
  have hG0 : (if a+c = d then 3 else 0) + (if a+b+c = d then 3 else 0) + (if a+b = d then 3 else 0) + (if 2*a+c = d then 1 else 0) + (if 2*b+c = d then 1 else 0) + (if 2*a+b = d then 1 else 0) + (if b+2*c = d then 1 else 0) + (if 2*a = d then 1 else 0) ≤ 3 := by
    by_cases t5 : a+c = d
    · simp only [ite_eq_left t5, ite_eq_right (by omega : ¬ a+b+c = d), ite_eq_right (by omega : ¬ a+b = d), ite_eq_right (by omega : ¬ 2*a+c = d), ite_eq_right (by omega : ¬ 2*b+c = d), ite_eq_right (by omega : ¬ 2*a+b = d), ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a = d)]; decide
    by_cases t14 : a+b+c = d
    · simp only [ite_eq_right t5, ite_eq_left t14, ite_eq_right (by omega : ¬ a+b = d), ite_eq_right (by omega : ¬ 2*a+c = d), ite_eq_right (by omega : ¬ 2*b+c = d), ite_eq_right (by omega : ¬ 2*a+b = d), ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a = d)]; decide
    by_cases t4 : a+b = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_left t4, ite_eq_right (by omega : ¬ 2*a+c = d), ite_eq_right (by omega : ¬ 2*b+c = d), ite_eq_right (by omega : ¬ 2*a+b = d), ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a = d)]; decide
    by_cases t18 : 2*a+c = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t4, ite_eq_left t18, ite_eq_right (by omega : ¬ 2*b+c = d), ite_eq_right (by omega : ¬ 2*a+b = d), ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a = d)]; decide
    by_cases t21 : 2*b+c = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t4, ite_eq_right t18, ite_eq_left t21, ite_eq_right (by omega : ¬ 2*a+b = d), ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a = d)]; decide
    by_cases t11 : 2*a+b = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t4, ite_eq_right t18, ite_eq_right t21, ite_eq_left t11, ite_eq_right (by omega : ¬ b+2*c = d), ite_eq_right (by omega : ¬ 2*a = d)]; decide
    by_cases t22 : b+2*c = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t4, ite_eq_right t18, ite_eq_right t21, ite_eq_right t11, ite_eq_left t22, ite_eq_right (by omega : ¬ 2*a = d)]; decide
    by_cases t2 : 2*a = d
    · simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t4, ite_eq_right t18, ite_eq_right t21, ite_eq_right t11, ite_eq_right t22, ite_eq_left t2]; decide
    simp only [ite_eq_right t5, ite_eq_right t14, ite_eq_right t4, ite_eq_right t18, ite_eq_right t21, ite_eq_right t11, ite_eq_right t22, ite_eq_right t2]; decide
  have hG1 : (if 2*a = b then 1 else 0) + (if a+c = 2*b then 1 else 0) ≤ 1 := by
    by_cases t0 : 2*a = b
    · simp only [ite_eq_left t0, ite_eq_right (by omega : ¬ a+c = 2*b)]; decide
    by_cases t15 : a+c = 2*b
    · simp only [ite_eq_right t0, ite_eq_left t15]; decide
    simp only [ite_eq_right t0, ite_eq_right t15]; decide
  have hG2 : (if 2*a+b = c then 1 else 0) + (if 2*a = c then 1 else 0) + (if a+2*b = c then 1 else 0) ≤ 1 := by
    by_cases t10 : 2*a+b = c
    · simp only [ite_eq_left t10, ite_eq_right (by omega : ¬ 2*a = c), ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t1 : 2*a = c
    · simp only [ite_eq_right t10, ite_eq_left t1, ite_eq_right (by omega : ¬ a+2*b = c)]; decide
    by_cases t12 : a+2*b = c
    · simp only [ite_eq_right t10, ite_eq_right t1, ite_eq_left t12]; decide
    simp only [ite_eq_right t10, ite_eq_right t1, ite_eq_right t12]; decide
  have hG3 : (if a+d = 2*c then 1 else 0) + (if b+d = 2*c then 1 else 0) + (if 2*c = d then 1 else 0) + (if a+2*c = d then 1 else 0) ≤ 1 := by
    by_cases t20 : a+d = 2*c
    · simp only [ite_eq_left t20, ite_eq_right (by omega : ¬ b+d = 2*c), ite_eq_right (by omega : ¬ 2*c = d), ite_eq_right (by omega : ¬ a+2*c = d)]; decide
    by_cases t23 : b+d = 2*c
    · simp only [ite_eq_right t20, ite_eq_left t23, ite_eq_right (by omega : ¬ 2*c = d), ite_eq_right (by omega : ¬ a+2*c = d)]; decide
    by_cases t9 : 2*c = d
    · simp only [ite_eq_right t20, ite_eq_right t23, ite_eq_left t9, ite_eq_right (by omega : ¬ a+2*c = d)]; decide
    by_cases t19 : a+2*c = d
    · simp only [ite_eq_right t20, ite_eq_right t23, ite_eq_right t9, ite_eq_left t19]; decide
    simp only [ite_eq_right t20, ite_eq_right t23, ite_eq_right t9, ite_eq_right t19]; decide
  have hG4 : (if 2*b = c then 1 else 0) + (if 2*b = d then 1 else 0) + (if a+d = 2*b then 1 else 0) ≤ 1 := by
    by_cases t6 : 2*b = c
    · simp only [ite_eq_left t6, ite_eq_right (by omega : ¬ 2*b = d), ite_eq_right (by omega : ¬ a+d = 2*b)]; decide
    by_cases t7 : 2*b = d
    · simp only [ite_eq_right t6, ite_eq_left t7, ite_eq_right (by omega : ¬ a+d = 2*b)]; decide
    by_cases t16 : a+d = 2*b
    · simp only [ite_eq_right t6, ite_eq_right t7, ite_eq_left t16]; decide
    simp only [ite_eq_right t6, ite_eq_right t7, ite_eq_right t16]; decide
  have hG5 : (if a+2*b = d then 1 else 0) ≤ 1 := by
    by_cases t13 : a+2*b = d
    · simp only [ite_eq_left t13]; decide
    simp only [ite_eq_right t13]; decide
  unfold tally
  simp only [ite_eq_right (by omega : ¬ a+b = c),
      ite_eq_right (by omega : ¬ b+c = d),
      ite_eq_right (by omega : ¬ a+d = b+c)]
  linarith only [hG0, hG1, hG2, hG3, hG4, hG5]

theorem count (a b c d : ℕ) (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (high : 11 ≤ tally a b c d) : b = 2*a ∧ c = 3*a ∧ (d = 4*a ∨ d = 5*a) := by
  by_contra other
  suffices tally a b c d ≤ 10 by omega
  by_cases h17 : a+d = b+c
  · by_cases h5 : a+c = d
    · exact bound0 a b c d ha ab bc cd other h17 h5
    · exact bound1 a b c d ha ab bc cd other h17 h5
  · by_cases h8 : b+c = d
    · exact bound2 a b c d ha ab bc cd other h17 h8
    · by_cases h3 : a+b = c
      · exact bound3 a b c d ha ab bc cd other h17 h8 h3
      · exact bound4 a b c d ha ab bc cd other h17 h8 h3

#print axioms count
end Queens.FourMass198
