import DelacorteSevenCoupled

/-! Joint expenses from divisors 12, 18 and 24, using assignment gaps of labels 12, 18 and 36. The radii argument follows the earlier six-label proof of the independent reviewing seat. -/
namespace DelacorteSevenTwelve
open DelacorteSeven DelacorteSevenPrice

private theorem low12 : ∀ c : I, debit 11 c < 10 → radius c = 13 := by decide +kernel
private theorem low36 : ∀ c : I, debit 35 c < 10 → radius c = 18 := by decide +kernel

private theorem norm_zero {u : V} (h : N u = 0) : u = 0 := by
  change u.1 ^ 2 + u.2 ^ 2 = 0 at h
  apply Prod.ext
  · change u.1 = 0
    apply (sq_eq_zero_iff).mp
    nlinarith [sq_nonneg u.2, sq_nonneg u.1]
  · change u.2 = 0
    apply (sq_eq_zero_iff).mp
    nlinarith [sq_nonneg u.1, sq_nonneg u.2]


private theorem expense12 (p : I ≃ I) :
    expense p 12 = 4 * N ((v (p 11) + v (p 35)) + (v (p 23) + v (p 47))) := by
  have h : multiples 12 = {11, 23, 35, 47} := by decide +kernel
  rw [expense, h, show (Nat.totient 12 : ℤ) = 4 by decide +kernel]
  congr 2
  simp only [Finset.sum_insert (by decide : (11 : I) ∉ ({(23 : I), (35 : I), (47 : I)} : Finset I)),
    Finset.sum_insert (by decide : (23 : I) ∉ ({(35 : I), (47 : I)} : Finset I)),
    Finset.sum_pair (by decide : (35 : I) ≠ 47)]
  abel

private theorem expense24 (p : I ≃ I) :
    expense p 24 = 8 * N (v (p 23) + v (p 47)) := by
  have h : multiples 24 = {23, 47} := by decide +kernel
  rw [expense, h, show (Nat.totient 24 : ℤ) = 8 by decide +kernel,
    Finset.sum_pair (by decide : (23 : I) ≠ 47)]

theorem new_charge (p : I ≃ I)
    (h18 : 6 ≤ debit 17 (p 17) + debit 35 (p 35) + expense p 18) :
    10 ≤ debit 17 (p 17) + debit 35 (p 35) + expense p 18 + debit 11 (p 11) + expense p 12 + expense p 24 := by
  have h18row := debit_nonneg 17 (p 17)
  have h12 := debit_nonneg 11 (p 11)
  have h36 := debit_nonneg 35 (p 35)
  have e12 := expense_nonneg p 12
  have e18 := expense_nonneg p 18
  have e24 := expense_nonneg p 24
  by_contra! tooSmall
  have r12 := low12 (p 11) (by omega)
  have r36 := low36 (p 35) (by omega)
  have cancel : N (v (p 23) + v (p 47)) = 0 := by
    rw [expense24] at e24 tooSmall
    omega
  have opp : N (v (p 11) + v (p 35)) = 0 := by
    rw [expense12, norm_zero cancel, add_zero] at e12 tooSmall
    omega
  have hv := eq_neg_of_add_eq_zero_left (norm_zero opp)
  have he : radius (p 11) = radius (p 35) := by simp [radius, hv, N]
  omega

/-- Retain only the placements whose own price gap is smaller than the target. -/
private def low (i : I) (k : ℤ) := Finset.univ.filter (fun c : I => debit i c < k)
private theorem in_low {i c : I} {k : ℤ} (h : debit i c < k) : c ∈ low i k := by simpa [low] using h
private def pairs (a b : I) (d : ℕ) (k : ℤ) : Prop := ∀ x ∈ low a k, ∀ y ∈ low b k,
  x ≠ y → k ≤ debit a x + debit b y + (d.totient:ℤ)*N (v x+v y)
private def triples (a b c : I) (d : ℕ) (k : ℤ) : Prop := ∀ x ∈ low a k, ∀ y ∈ low b k, ∀ z ∈ low c k,
  x ≠ y → x ≠ z → y ≠ z → k ≤ debit a x + debit b y + debit c z + (d.totient:ℤ)*N (v x+(v y+v z))

private instance (a b : I) (d : ℕ) (k : ℤ) : Decidable (pairs a b d k) := by
  unfold pairs
  infer_instance
private instance (a b c : I) (d : ℕ) (k : ℤ) : Decidable (triples a b c d k) := by
  unfold triples
  infer_instance

private theorem realize2 (p : I ≃ I) (a b : I) (d : ℕ) (k : ℤ)
    (hab : a ≠ b) (tab : multiples d = {a,b}) (cert : pairs a b d k) :
    k ≤ debit a (p a)+debit b (p b)+expense p d := by
  have sa := debit_nonneg a (p a); have sb := debit_nonneg b (p b); have sd := expense_nonneg p d
  by_contra! small
  have h := cert (p a) (in_low (by omega)) (p b) (in_low (by omega)) (p.injective.ne hab)
  rw [expense,tab,Finset.sum_pair hab] at small
  omega

private theorem realize3 (p : I ≃ I) (a b c : I) (d : ℕ) (k : ℤ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (tab : multiples d = {a,b,c}) (cert : triples a b c d k) :
    k ≤ debit a (p a)+debit b (p b)+debit c (p c)+expense p d := by
  have sa := debit_nonneg a (p a); have sb := debit_nonneg b (p b)
  have sc := debit_nonneg c (p c); have sd := expense_nonneg p d
  by_contra! small
  have h := cert (p a) (in_low (by omega)) (p b) (in_low (by omega)) (p c) (in_low (by omega))
    (p.injective.ne hab) (p.injective.ne hac) (p.injective.ne hbc)
  rw [expense,tab,Finset.sum_insert (by simp [hab,hac]),Finset.sum_pair hbc] at small
  omega

private def labels : List I := [12,25,38,15,31,47,16,33,17,35,18,37,22,45,13,27,41,20,10,32,21,43,9,14,19,29,39,44,11]
private def groups : List ℕ := [13,16,17,18,19,23,14,21,11,22,10,15,20,12,24]

private theorem list_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℤ) (hn : l.Nodup) :
    (l.map f).sum = ∑ i∈l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hn
    simp [ha,ih nd]

private theorem total_cost (p : I ≃ I) (six : SixLabelBound) :
    160 ≤ (∑ i, debit i (p i)) + groupPenalty p := by
  let f (i : I) := debit i (p i)
  let g := expense p
  have t0 := realize3 p 12 25 38 13 6 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t2 := realize3 p 15 31 47 16 16 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have k0 := realize2 p 16 33 17 10 (by decide) (by decide +kernel) (by decide +kernel)
  have k1 := realize2 p 17 35 18 6 (by decide) (by decide +kernel) (by decide +kernel)
  have k2 := realize2 p 18 37 19 12 (by decide) (by decide +kernel) (by decide +kernel)
  have k6 := realize2 p 22 45 23 22 (by decide) (by decide +kernel) (by decide +kernel)
  have h18 := new_charge p k1
  have h14 := Blocks.joint14 p; have h11 := Blocks.joint11 p; have h6 := six p
  change 6 ≤ f 12+f 25+f 38+g 13 at t0
  change 16 ≤ f 15+f 31+f 47+g 16 at t2
  change 10 ≤ f 16+f 33+g 17 at k0
  change 12 ≤ f 18+f 37+g 19 at k2
  change 22 ≤ f 22+f 45+g 23 at k6
  change 10 ≤ f 17+f 35+g 18+f 11+g 12+g 24 at h18
  change 54 ≤ f 13+f 27+f 41+f 20+g 14+g 21 at h14
  change 10 ≤ f 10+f 32+f 21+f 43+g 11+g 22 at h11
  change 20 ≤ f 9+f 14+f 19+f 29+f 39+f 44+g 10+g 15+g 20 at h6
  have h : (160:ℤ) ≤ (labels.map f).sum + (groups.map g).sum := by
    simp only [labels,groups,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [t0,t2,k0,k2,k6,h18,h14,h11,h6]
  rw [list_sum labels f (by decide +kernel),list_sum groups g (by decide +kernel)] at h
  have hs : (∑ i∈labels.toFinset,f i) ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => debit_nonneg i _)
  have hg : (∑ j∈groups.toFinset,g j) ≤ groupPenalty p :=
    Finset.sum_le_sum_of_subset_of_nonneg (by decide +kernel : groups.toFinset ⊆ divisors) (fun i _ _ => expense_nonneg p i)
  exact h.trans (add_le_add hs hg)

private theorem split_debit : ∀ i c : I, debit i c = debit i 24 + debit 0 c - w i*radius c := by decide +kernel

theorem upper_with_six (six : SixLabelBound) : OMA.S_oeis_a261177.a 7 ≤ 57254 := by
  apply Finset.sup_le
  intro σ _
  let e : Cell ≃ I := σ.trans finProdFinEquiv
  let p : I ≃ I := e.symm.trans finProdFinEquiv
  have hm := total_cost p six
  have prices : (∑ i, debit i 24)+(∑ c, debit 0 c) = 38206 := by decide +kernel
  have hs : (∑ i, debit i (p i)) = 38206 - radial p := by
    calc
      _ = ∑ i, (debit i 24 + debit 0 (p i) - w i * radius (p i)) :=
        Finset.sum_congr rfl (fun i _ => split_debit i (p i))
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,p.sum_comp,prices,radial]
  have score := score_eq e
  change (OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) : ℤ) = 19208+radial p-groupPenalty p at score
  change OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) ≤ 57254
  omega

#print axioms new_charge
#print axioms upper_with_six
end DelacorteSevenTwelve

