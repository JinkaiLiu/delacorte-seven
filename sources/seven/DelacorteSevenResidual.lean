import DelacorteSevenCoupled

/-! A small divisor-10 correction for the seven-by-seven board.
If the divisors 10 and 20 both have zero centroid, the cells of labels
10 and 30 must be opposite. Their low-debit radius classes are disjoint. -/
namespace DelacorteSevenResidual

open DelacorteSeven
open DelacorteSevenPrice

private theorem low_ten : ∀ c : I, debit 9 c < 4 → radius c = 9 ∨ radius c = 10 := by
  decide +kernel

private theorem low_thirty : ∀ c : I, debit 29 c < 20 → radius c = 13 ∨ radius c = 18 := by
  decide +kernel

private theorem norm_zero {u : V} (h : N u = 0) : u = 0 := by
  change u.1 ^ 2 + u.2 ^ 2 = 0 at h
  apply Prod.ext
  · change u.1 = 0
    apply (sq_eq_zero_iff).mp
    nlinarith [sq_nonneg u.2, sq_nonneg u.1]
  · change u.2 = 0
    apply (sq_eq_zero_iff).mp
    nlinarith [sq_nonneg u.1, sq_nonneg u.2]

private theorem expense_ten (p : I ≃ I) :
    expense p 10 = 4 * N ((v (p 9) + v (p 29)) + (v (p 19) + v (p 39))) := by
  have h : multiples 10 = {9, 19, 29, 39} := by decide +kernel
  rw [expense, h, show (Nat.totient 10 : ℤ) = 4 by decide +kernel]
  congr 2
  simp only [Finset.sum_insert (by decide : (9 : I) ∉ ({(19 : I), (29 : I), (39 : I)} : Finset I)),
    Finset.sum_insert (by decide : (19 : I) ∉ ({(29 : I), (39 : I)} : Finset I)),
    Finset.sum_pair (by decide : (29 : I) ≠ 39)]
  abel

private theorem expense_twenty (p : I ≃ I) :
    expense p 20 = 8 * N (v (p 19) + v (p 39)) := by
  have h : multiples 20 = {19, 39} := by decide +kernel
  rw [expense, h, show (Nat.totient 20 : ℤ) = 8 by decide +kernel,
    Finset.sum_pair (by decide : (19 : I) ≠ 39)]

theorem six_label_bound : SixLabelBound := by
  intro p
  have h15 := d15_floor p
  have h9 := debit_nonneg 9 (p 9)
  have h14 := debit_nonneg 14 (p 14)
  have h19 := debit_nonneg 19 (p 19)
  have h29 := debit_nonneg 29 (p 29)
  have h39 := debit_nonneg 39 (p 39)
  have h44 := debit_nonneg 44 (p 44)
  have e10 := expense_nonneg p 10
  have e15 := expense_nonneg p 15
  have e20 := expense_nonneg p 20
  by_contra! tooSmall
  have hA := low_ten (p 9) (by omega)
  have hB := low_thirty (p 29) (by omega)
  have hC : N (v (p 19) + v (p 39)) = 0 := by
    rw [expense_twenty] at e20 tooSmall
    omega
  have hD : N (v (p 9) + v (p 29)) = 0 := by
    rw [expense_ten, norm_zero hC, add_zero] at e10 tooSmall
    omega
  have hv := eq_neg_of_add_eq_zero_left (norm_zero hD)
  have he : radius (p 9) = radius (p 29) := by
    simp [radius, hv, N]
  omega

theorem upper_seven : OMA.S_oeis_a261177.a 7 ≤ 57258 := upper_of_six six_label_bound

#print axioms six_label_bound
#print axioms upper_seven
end DelacorteSevenResidual
