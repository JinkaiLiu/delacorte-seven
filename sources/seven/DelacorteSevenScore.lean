import DelacorteDivisorVariance

/-! The divisor-moment method of @thehalvo, specialized to the 7×7 grid with integer-centered coordinates. The old six-cell proof supplies the same ordered-pair reindexing. -/
namespace DelacorteSeven

abbrev I := Fin 49
abbrev Cell := Fin 7 × Fin 7
abbrev V := ℤ × ℤ

/-- Integer coordinates relative to the center cell. -/
def v (i : I) : V :=
  let a := (finProdFinEquiv : Cell ≃ I).symm i
  (((a.1 : ℕ) : ℤ)-3,((a.2 : ℕ) : ℤ)-3)
def N (z : V) : ℤ := z.1^2 + z.2^2
def radius (i : I) : ℤ := N (v i)
def w : I → ℤ := ![0,24,32,48,36,72,42,72,62,76,40,112,36,84,92,96,32,114,36,116,98,84,44,152,36,60,62,108,0,148,0,96,72,56,78,154,0,60,68,140,0,156,0,108,122,68,0,176,42]
def divisors : Finset ℕ := Finset.Icc 2 24
private def late : Finset ℕ := Finset.Icc 25 49
private theorem all_cells : (∑ i : I, v i) = 0 ∧ (∑ i : I, radius i) = 392 := by decide +kernel
def multiples (d : ℕ) : Finset I := Finset.univ.filter (fun i => d ∣ i.val+1)
def moment (s : Finset I) (u : I → V) : ℤ :=
  (s.card : ℤ)*(∑ i ∈ s, N (u i)) - N (∑ i ∈ s, u i)
def radial (p : I ≃ I) : ℤ := ∑ i, w i * radius (p i)
def groupPenalty (p : I ≃ I) : ℤ :=
  ∑ d ∈ divisors, (Nat.totient d : ℤ)*N (∑ i ∈ multiples d, v (p i))
private def full (p : I ≃ I) : ℤ :=
  ∑ d ∈ Finset.range 50, (Nat.totient d : ℤ)*moment (multiples d) (fun i => v (p i))

private def coeff (d : ℕ) (i : I) : ℤ :=
  if d ∣ i.val+1 then (Nat.totient d : ℤ)*(multiples d).card else 0
/-- The tabulated weights agree with the divisor-count rule used by both programs. -/
theorem weights_exact : ∀ i : I, w i = ∑ d ∈ divisors,
    (if d ∣ i.val+1 then (Nat.totient d : ℤ)*(49/d : ℕ) else 0) := by decide +kernel

theorem group_sizes : ∀ d ∈ divisors, (multiples d).card = 49/d := by decide +kernel

private theorem coefficients (i : I) : ∑ d ∈ divisors, coeff d i = w i := by
  rw [weights_exact]
  apply Finset.sum_congr rfl
  intro d hd
  rw [coeff, group_sizes d hd]

private theorem weighted (p : I ≃ I) (d : ℕ) :
    (Nat.totient d : ℤ)*((multiples d).card * ∑ i ∈ multiples d, radius (p i)) =
    ∑ i : I, coeff d i * radius (p i) := by
  rw [← mul_assoc, Finset.mul_sum]
  unfold multiples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d ∣ i.val+1 <;> simp [coeff,multiples,h]

private theorem active_sum (p : I ≃ I) :
    (∑ d ∈ divisors, (Nat.totient d : ℤ)*moment (multiples d) (fun i => v (p i))) =
      radial p - groupPenalty p := by
  unfold moment groupPenalty radial
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  change (∑ d ∈ divisors, (Nat.totient d : ℤ)*((multiples d).card * ∑ i ∈ multiples d, radius (p i))) = _
  simp_rw [weighted p]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, coefficients]

private theorem full_eq (p : I ≃ I) : full p = 19208 + radial p - groupPenalty p := by
  have one : multiples 1 = Finset.univ := by decide +kernel
  have hU : (∑ i : I, v (p i)) = 0 := (p.sum_comp _).trans all_cells.1
  have hR : (∑ i : I, radius (p i)) = 392 := (p.sum_comp _).trans all_cells.2
  have base : moment (multiples 1) (fun i => v (p i)) = 19208 := by
    rw [one]
    change ((Finset.univ : Finset I).card : ℤ)*(∑ i : I, radius (p i)) - N (∑ i : I, v (p i)) = _
    rw [hR,hU]
    decide +kernel
  have single : ∀ d ∈ late, ∃ i : I, multiples d = {i} := by decide +kernel
  have tail : (∑ d ∈ late, (Nat.totient d : ℤ)*moment (multiples d) (fun i => v (p i))) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨i,hi⟩ := single _ hd
    simp [hi,moment]
  have parts : Finset.range 50 = {0,1} ∪ (divisors ∪ late) := by decide +kernel
  unfold full
  rw [parts, Finset.sum_union (by decide +kernel), Finset.sum_union (by decide +kernel), tail, active_sum]
  simp [base]
  ring

private theorem fst_total (s : Finset I) (u : I → V) : (∑ i ∈ s, u i).1 = ∑ i ∈ s, (u i).1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

private theorem snd_total (s : Finset I) (u : I → V) : (∑ i ∈ s, u i).2 = ∑ i ∈ s, (u i).2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

def ordered (p : I ≃ I) : ℤ :=
  ∑ i : I, ∑ j : I, ((i.val+1).gcd (j.val+1) : ℤ)*N (v (p i)-v (p j))

theorem ordered_formula (p : I ≃ I) : ordered p = 2*(19208 + radial p - groupPenalty p) := by
  rw [← full_eq]
  let u (i : I) := v (p i)
  have hv := DelacorteVariance.divisor_variance (ι := I) Finset.univ
    (fun i => i.val+1) (fun i => (u i).1) (fun i => (u i).2) 49
    (fun i _ => ⟨by omega,by have := i.isLt; omega⟩)
  change (∑ i : I, ∑ j : I, ((i.val+1).gcd (j.val+1) : ℤ)*
    (((u i).1-(u j).1)^2 + ((u i).2-(u j).2)^2)) = _
  rw [hv]
  unfold full
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change (Nat.totient d : ℤ) * (2 * (((multiples d).card : ℤ)*
    (∑ i ∈ multiples d, N (u i)) - ((∑ i ∈ multiples d, (u i).1)^2 + (∑ i ∈ multiples d, (u i).2)^2))) =
    2*((Nat.totient d : ℤ)*moment (multiples d) u)
  unfold moment
  rw [show N (∑ i ∈ multiples d, u i) = (∑ i ∈ multiples d, (u i).1)^2 + (∑ i ∈ multiples d, (u i).2)^2 by
    rw [N, fst_total, snd_total]]
  ring

private def distance (a b : Cell) : ℕ :=
  ((((a.1 : ℕ) : ℤ)-((b.1 : ℕ) : ℤ))^2 + (((a.2 : ℕ) : ℤ)-((b.2 : ℕ) : ℤ))^2).toNat
private theorem scale : ∀ a b : Cell,
    N (v (finProdFinEquiv a) - v (finProdFinEquiv b)) = (distance a b : ℤ) := by decide +kernel

private theorem reindex (e : Cell ≃ I) (g : Cell → Cell → ℤ) :
    (∑ i : I, ∑ j : I, g (e.symm i) (e.symm j)) = ∑ a : Cell, ∑ b : Cell, g a b := by
  calc
    _ = ∑ i : I, ∑ b : Cell, g (e.symm i) b := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.symm.sum_comp (g (e.symm i))
    _ = _ := e.symm.sum_comp (fun a => ∑ b : Cell, g a b)

/-- Symmetry pairs the two orders of each unordered pair, exactly accounting
for the natural-number division by two in the upstream score. -/
private theorem even_ordered {α : Type*} [DecidableEq α] (g : α → α → ℕ)
    (self : ∀ i, g i i = 0) (symm : ∀ i j, g i j = g j i) (s : Finset α) :
    Even (∑ i ∈ s, ∑ j ∈ s, g i j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have swap : (∑ j ∈ s, g j i) = ∑ j ∈ s, g i j :=
      Finset.sum_congr rfl (fun j _ => symm j i)
    obtain ⟨k,hk⟩ := ih
    simp only [Finset.sum_insert hi, self, zero_add, Finset.sum_add_distrib, swap, hk]
    exact ⟨(∑ j ∈ s, g i j)+k, by omega⟩

/-- Exact formula for the original unordered (natural-number) score of every filling. -/
theorem score_eq (e : Cell ≃ I) : (OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) : ℤ)
    = 19208 + radial (e.symm.trans finProdFinEquiv) - groupPenalty (e.symm.trans finProdFinEquiv) := by
  let p : I ≃ I := e.symm.trans finProdFinEquiv
  let g (a b : Cell) : ℕ := ((e a).val+1).gcd ((e b).val+1)*distance a b
  let raw : ℕ := ∑ a : Cell, ∑ b : Cell, g a b
  have ht : ordered p = (raw : ℤ) := by
    rw [show (raw : ℤ) = ∑ a : Cell, ∑ b : Cell, (g a b : ℤ) by simp only [raw, Nat.cast_sum]]
    rw [← reindex e (fun a b => (g a b : ℤ))]
    unfold ordered
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [g,p,Equiv.trans_apply,Equiv.apply_symm_apply,Nat.cast_mul]
    rw [scale (e.symm i) (e.symm j)]
  have metric0 : ∀ a : Cell, distance a a = 0 := by decide +kernel
  have metric_symm : ∀ a b : Cell, distance a b = distance b a := by decide +kernel
  have self (a : Cell) : g a a = 0 := by simp only [g,metric0, mul_zero]
  have symm (a b : Cell) : g a b = g b a := by
    unfold g
    rw [Nat.gcd_comm ((e a).val+1) ((e b).val+1), metric_symm a b]
  have hn : Even raw := even_ordered g self symm Finset.univ
  obtain ⟨k,hk⟩ := hn
  have hh := ordered_formula p
  change (((raw / 2 : ℕ) : ℤ)) = 19208 + radial p - groupPenalty p
  omega

/-- The permutation convention used in the supremum defining upstream a(7). -/
theorem upstream_score (σ : Equiv.Perm Cell) :
    (OMA.S_oeis_a261177.val 7 (fun a => (finProdFinEquiv (σ a)).val+1) : ℤ) =
      19208 + radial ((σ.trans finProdFinEquiv).symm.trans finProdFinEquiv) -
        groupPenalty ((σ.trans finProdFinEquiv).symm.trans finProdFinEquiv) := score_eq (σ.trans finProdFinEquiv)

#print axioms weights_exact
#print axioms score_eq
#print axioms upstream_score
end DelacorteSeven

