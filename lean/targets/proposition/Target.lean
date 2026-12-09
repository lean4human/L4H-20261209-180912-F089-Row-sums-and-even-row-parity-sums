import Mathlib

-- Step-m Eulerian triangle T_m(n,k), note.tex eqs. (boundary),(recurrence):
-- T_m(n,1)=T_m(n,n)=1 (n ≥ 1) and, for 1<k<n,
-- T_m(n,k) = (m(n-k)+1) T_m(n-1,k-1) + (m(k-1)+1) T_m(n-1,k).
-- Values outside the triangle 1 ≤ k ≤ n are set to 0 and never used inside it.
def stepEulerT {R : Type*} [CommRing R] (m : R) : ℕ → ℕ → R
  | 0, _ => 0
  | n + 1, k =>
    if k < 1 ∨ n + 1 < k then 0
    else if k = 1 ∨ k = n + 1 then 1
    else (m * (((n + 1 : ℕ) : R) - (k : R)) + 1) * stepEulerT m n (k - 1)
      + (m * ((k : R) - 1) + 1) * stepEulerT m n k

-- Corollary (cor:sums): row sums S_n(m) = ∏_{j=0}^{n-2} (mj+2) (empty product 1 at n = 1),
-- and for even n: R_{m,n}(-1) = 0 and odd-index sum = even-index sum = S_n(m)/2.
def wishpool_target_prop : Prop :=
  ∀ m : ℝ,
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, stepEulerT m n k
        = ∏ j ∈ Finset.range (n - 1), (m * (j : ℝ) + 2)) ∧
    (∀ n : ℕ, 1 ≤ n → Even n →
      (∑ k ∈ Finset.Icc 1 n, stepEulerT m n k * (-1 : ℝ) ^ (k - 1) = 0) ∧
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k), stepEulerT m n k
        = (∑ k ∈ Finset.Icc 1 n, stepEulerT m n k) / 2) ∧
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), stepEulerT m n k
        = (∑ k ∈ Finset.Icc 1 n, stepEulerT m n k) / 2))
