import Target

/-! Row sums and even-row parity sums of the step-m Eulerian triangle.

The recurrence holds on the whole row 1 ≤ k ≤ n + 1, boundary entries included, because the
entries outside the triangle are 0. Summing it gives S(n+1) = (m(n-1) + 2) S(n), hence the
product formula. Induction on the row gives the symmetry T(n, k) = T(n, n + 1 - k); for even n
this pairs the terms of the alternating sum with opposite signs, so that sum vanishes, and the
odd-index and even-index sums are each half of the row sum. -/

theorem euler_T_succ (m : ℝ) (n k : ℕ) : stepEulerT m (n + 1) k =
    if k < 1 ∨ n + 1 < k then 0 else if k = 1 ∨ k = n + 1 then 1
    else (m * (((n + 1 : ℕ) : ℝ) - (k : ℝ)) + 1) * stepEulerT m n (k - 1)
      + (m * ((k : ℝ) - 1) + 1) * stepEulerT m n k := by
  rfl

theorem euler_T_zero (m : ℝ) (n : ℕ) : stepEulerT m n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [euler_T_succ, ite_eq_left (Or.inl Nat.zero_lt_one)]

theorem euler_T_above (m : ℝ) (n k : ℕ) (h : n < k) : stepEulerT m n k = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [euler_T_succ, ite_eq_left (Or.inr h)]

theorem euler_T_one (m : ℝ) (n : ℕ) (hn : 1 ≤ n) : stepEulerT m n 1 = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [euler_T_succ, ite_eq_right (show ¬(1 < 1 ∨ n + 1 < 1) by omega),
    ite_eq_left (show 1 = 1 ∨ 1 = n + 1 from Or.inl rfl)]

theorem euler_T_diag (m : ℝ) (n : ℕ) (hn : 1 ≤ n) : stepEulerT m n n = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [euler_T_succ, ite_eq_right (show ¬(n + 1 < 1 ∨ n + 1 < n + 1) by omega),
    ite_eq_left (show n + 1 = 1 ∨ n + 1 = n + 1 from Or.inr rfl)]

/-- The recurrence holds on the whole row `1 ≤ k ≤ n + 1`, boundary entries included. -/
theorem euler_T_rec (m : ℝ) (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) :
    stepEulerT m (n + 1) k =
      (m * (((n + 1 : ℕ) : ℝ) - (k : ℝ)) + 1) * stepEulerT m n (k - 1)
        + (m * ((k : ℝ) - 1) + 1) * stepEulerT m n k := by
  rw [euler_T_succ, ite_eq_right (show ¬(k < 1 ∨ n + 1 < k) by omega)]
  by_cases h : k = 1 ∨ k = n + 1
  · rw [ite_eq_left h]
    rcases h with rfl | rfl
    · rw [Nat.sub_self, euler_T_zero, euler_T_one m n hn]
      push_cast
      ring
    · rw [Nat.add_sub_cancel, euler_T_diag m n hn, euler_T_above m n (n + 1) (Nat.lt_succ_self n)]
      ring
  · rw [ite_eq_right h]

theorem euler_Icc_to_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (show ¬(1 ≤ 0) by omega), Finset.sum_empty, Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ]

theorem euler_row_succ (m : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), stepEulerT m (n + 1) (i + 1) =
      (m * ((n : ℝ) - 1) + 2) * ∑ i ∈ Finset.range n, stepEulerT m n (i + 1) := by
  have h1 : ∀ i ∈ Finset.range (n + 1), stepEulerT m (n + 1) (i + 1) =
      (m * ((n : ℝ) - i) + 1) * stepEulerT m n i +
        (m * (i : ℝ) + 1) * stepEulerT m n (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [euler_T_rec m n (i + 1) hn (by omega) (by omega), Nat.add_sub_cancel]
    push_cast
    ring
  have hA : ∑ i ∈ Finset.range (n + 1), (m * ((n : ℝ) - i) + 1) * stepEulerT m n i =
      ∑ i ∈ Finset.range n, (m * ((n : ℝ) - i - 1) + 1) * stepEulerT m n (i + 1) := by
    rw [Finset.sum_range_succ', euler_T_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring
  have hB : ∑ i ∈ Finset.range (n + 1), (m * (i : ℝ) + 1) * stepEulerT m n (i + 1) =
      ∑ i ∈ Finset.range n, (m * (i : ℝ) + 1) * stepEulerT m n (i + 1) := by
    rw [Finset.sum_range_succ, euler_T_above m n (n + 1) (Nat.lt_succ_self n), mul_zero, add_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem euler_row_prod (m : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, stepEulerT m n (i + 1) =
      ∏ j ∈ Finset.range (n - 1), (m * (j : ℝ) + 2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [euler_T_one m 1 le_rfl]
    · rw [euler_row_succ m n h0, ih h0, show n + 1 - 1 = (n - 1) + 1 by omega,
        Finset.prod_range_succ]
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hc]
      ring

/-- Mirror symmetry `T(n, i+1) = T(n, j+1)` whenever `i + j + 1 = n`. -/
theorem euler_T_symm (m : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∀ i j, i + j + 1 = n → stepEulerT m n (i + 1) = stepEulerT m n (j + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i j hij
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi
      subst hj
      rfl
    · have key : ∀ a b, a + b = n → stepEulerT m n (a + 1) = stepEulerT m n b := by
        intro a b hab
        rcases b with _ | b
        · rw [euler_T_zero, euler_T_above m n (a + 1) (by omega)]
        · exact ih h0 a b (by omega)
      rw [euler_T_rec m n (i + 1) h0 (by omega) (by omega), euler_T_rec m n (j + 1) h0 (by omega) (by omega),
        Nat.add_sub_cancel, Nat.add_sub_cancel, key i j (by omega), ← key j i (by omega)]
      have hc : (n : ℝ) = (i : ℝ) + (j : ℝ) := by exact_mod_cast (show n = i + j by omega)
      push_cast
      rw [hc]
      ring

theorem euler_alt_zero (m : ℝ) (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    ∑ i ∈ Finset.range n, stepEulerT m n (i + 1) * (-1 : ℝ) ^ i = 0 := by
  have hrefl : ∑ j ∈ Finset.range n,
      stepEulerT m n (n - 1 - j + 1) * (-1 : ℝ) ^ (n - 1 - j) =
      ∑ j ∈ Finset.range n, stepEulerT m n (j + 1) * (-1 : ℝ) ^ j :=
    Finset.sum_range_reflect (fun i => stepEulerT m n (i + 1) * (-1 : ℝ) ^ i) n
  have hneg : ∀ j ∈ Finset.range n,
      stepEulerT m n (n - 1 - j + 1) * (-1 : ℝ) ^ (n - 1 - j) =
        -(stepEulerT m n (j + 1) * (-1 : ℝ) ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [euler_T_symm m n hn (n - 1 - j) j (by omega)]
    have hodd : Odd (n - 1 - j + j) := by
      rw [show n - 1 - j + j = n - 1 by omega]
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩
    have hp : (-1 : ℝ) ^ (n - 1 - j) * (-1 : ℝ) ^ j = -1 := by
      rw [← pow_add, hodd.neg_one_pow]
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    linear_combination (-(stepEulerT m n (j + 1) * (-1 : ℝ) ^ (n - 1 - j))) * hsq +
      (stepEulerT m n (j + 1) * (-1 : ℝ) ^ j) * hp
  have hA : ∑ j ∈ Finset.range n,
      stepEulerT m n (n - 1 - j + 1) * (-1 : ℝ) ^ (n - 1 - j) =
      -∑ j ∈ Finset.range n, stepEulerT m n (j + 1) * (-1 : ℝ) ^ j := by
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  rw [hrefl] at hA
  linarith

theorem euler_parity_split (m : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (if Odd k then stepEulerT m n k else 0)) +
        (∑ k ∈ Finset.Icc 1 n, (if Even k then stepEulerT m n k else 0)) =
      ∑ k ∈ Finset.Icc 1 n, stepEulerT m n k ∧
    (∑ k ∈ Finset.Icc 1 n, (if Odd k then stepEulerT m n k else 0)) -
        (∑ k ∈ Finset.Icc 1 n, (if Even k then stepEulerT m n k else 0)) =
      ∑ k ∈ Finset.Icc 1 n, stepEulerT m n k * (-1 : ℝ) ^ (k - 1) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rcases Nat.even_or_odd k with h | h
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr h), ite_eq_left h, zero_add]
    · rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.mpr h), add_zero]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    rcases Nat.even_or_odd k with h | h
    · have ho : Odd (k - 1) := by
        obtain ⟨r, hr⟩ := h
        exact ⟨r - 1, by omega⟩
      rw [ite_eq_right (Nat.not_odd_iff_even.mpr h), ite_eq_left h, ho.neg_one_pow]
      ring
    · have he : Even (k - 1) := by
        obtain ⟨r, hr⟩ := h
        exact ⟨r, by omega⟩
      rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.mpr h), he.neg_one_pow]
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro m
  refine ⟨fun n hn => ?_, fun n hn he => ?_⟩
  · rw [euler_Icc_to_range]
    exact euler_row_prod m n hn
  · have halt : ∑ k ∈ Finset.Icc 1 n, stepEulerT m n k * (-1 : ℝ) ^ (k - 1) = 0 := by
      rw [euler_Icc_to_range]
      simp only [Nat.add_sub_cancel]
      exact euler_alt_zero m n hn he
    obtain ⟨h1, h2⟩ := euler_parity_split m n
    rw [Finset.sum_filter, Finset.sum_filter]
    refine ⟨halt, ?_, ?_⟩ <;> linarith
