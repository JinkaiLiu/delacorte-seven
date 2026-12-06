import DelacorteSevenScore


/-! Independent two-label divisor corrections to the radial assignment dual.
A cell price is shared by all labels. Each of the eight divisor groups below has
two labels, and the sixteen labels are distinct. -/
namespace DelacorteSevenPrice
open DelacorteSeven
private def rowPrice (c : I) : ℤ := ((#[0,48,64,134,80,300,104,300,216,338,96,717,80,418,498,538,64,743,80,769,558,418,114,1255,80,200,216,665,0,1185,0,538,300,174,358,1291,0,200,264,1081,0,1327,0,665,847,264,0,1687,104] : Array ℤ)[c.val]?).getD 0
private def cellPrice (c : I) : ℤ := ((#[1481,739,422,348,422,739,1481,739,280,106,64,106,280,739,422,106,0,0,0,106,422,348,64,0,0,0,64,348,422,106,0,0,0,106,422,739,280,106,64,106,280,739,1481,739,422,348,422,739,1481] : Array ℤ)[c.val]?).getD 0
private def slack (i c : I) := rowPrice i + cellPrice c - w i * radius c
private abbrev D := Fin 8
private def divisor (j : D) : ℕ := j.val+17
private def left (j : D) : I := ⟨j.val+16,by omega⟩
private def right (j : D) : I := ⟨2*j.val+33,by omega⟩
private def minimum : D → ℤ := ![10,6,12,0,35,7,22,0]
private def charge (p : I ≃ I) (d : ℕ) := (d.totient:ℤ)*N (∑ i∈multiples d, v (p i))

private theorem slack_nonneg : ∀ i c, 0 ≤ slack i c := by decide +kernel
private theorem charge_nonneg (p : I ≃ I) (d : ℕ) : 0 ≤ charge p d := by unfold charge N; positivity
private theorem certified_pairs : ∀ j : D, ∀ a b : I, a ≠ b →
    minimum j ≤ slack (left j) a + slack (right j) b + ((divisor j).totient:ℤ)*N (v a+v b) := by decide +kernel

private theorem image_sum {ι α : Type*} [Fintype ι] [DecidableEq α] (e : ι ↪ α) (f : α → ℤ) :
    (∑ i : ι, f (e i)) = ∑ i ∈ Finset.univ.map e, f i := (Finset.sum_map _ _ _).symm

private theorem corrections (p : I ≃ I) : ∑ j, minimum j ≤ (∑ i, slack i (p i)) + groupPenalty p := by
  let l : D ↪ I := ⟨left,by decide +kernel⟩
  let r : D ↪ I := ⟨right,by decide +kernel⟩
  let d : D ↪ ℕ := ⟨divisor,by intro i j h; apply Fin.ext; change i.val+17=j.val+17 at h; omega⟩
  let A := Finset.univ.map l
  let B := Finset.univ.map r
  let C := Finset.univ.map d
  let f (i : I) := slack i (p i)
  have sep : Disjoint A B := by decide +kernel
  have sub : C ⊆ divisors := by decide +kernel
  have cost (j : D) : minimum j ≤ (f (l j)+f (r j))+charge p (d j) := by
    have ab : left j ≠ right j := (by decide +kernel : ∀ j : D, left j ≠ right j) j
    have tab : multiples (divisor j) = {left j,right j} :=
      (by decide +kernel : ∀ j : D, multiples (divisor j) = {left j,right j}) j
    have h := certified_pairs j (p (left j)) (p (right j)) (p.injective.ne ab)
    change minimum j ≤ (slack (left j) (p (left j)) + slack (right j) (p (right j))) + charge p (divisor j)
    simpa only [charge,tab,Finset.sum_pair ab] using h
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cost j)
  simp only [Finset.sum_add_distrib] at h
  rw [image_sum l f,image_sum r f,image_sum d (charge p)] at h
  change (∑ j, minimum j) ≤ (∑ i∈A,f i)+(∑ i∈B,f i)+∑ i∈C,charge p i at h
  rw [← Finset.sum_union sep] at h
  have hs : (∑ i ∈ A ∪ B, f i) ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => slack_nonneg i _)
  have ht : (∑ i ∈ C, charge p i) ≤ groupPenalty p :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => charge_nonneg p i)
  exact h.trans (add_le_add hs ht)

end DelacorteSevenPrice

/-! Three disjoint three-label groups further sharpen the size-seven upper bound.
Only cells whose individual assignment slack is below the claimed deduction can
obstruct its proof. The three tables name these exceptional cells. -/
namespace DelacorteSevenPrice
open DelacorteSeven
namespace Triple
abbrev T := Fin 3
def d : T → ℕ := ![13,15,16]
def first : T → I := ![12,14,15]
def second : T → I := ![25,29,31]
def third : T → I := ![38,44,47]
def m : T → ℤ := ![6,16,16]
def options1 : T → Finset I := ![{10,22,26,38},{2,4,14,20,28,34,44,46},{2,4,14,20,28,34,44,46}]
def options2 : T → Finset I := ![{8,12,36,40},{0,1,5,6,7,13,35,41,42,43,47,48},{2,4,14,20,28,34,44,46}]
def options3 : T → Finset I := ![{3,8,12,21,27,36,40,45},{1,5,7,13,35,41,43,47},{0,6,42,48}]
private theorem need : ∀ j : T, ∀ c : I,
    (slack (first j) c < m j → c∈options1 j) ∧
    (slack (second j) c < m j → c∈options2 j) ∧
    (slack (third j) c < m j → c∈options3 j) := by decide +kernel
private theorem short : ∀ j : T, ∀ a∈options1 j, ∀ b∈options2 j, ∀ c∈options3 j,
    a≠b → a≠c → b≠c → m j ≤ slack (first j) a + slack (second j) b + slack (third j) c +
      ((d j).totient:ℤ)*N (v a+v b+v c) := by decide +kernel
private theorem bound (p : I ≃ I) (j : T) :
    m j ≤ slack (first j) (p (first j)) + slack (second j) (p (second j)) + slack (third j) (p (third j)) +
      charge p (d j) := by
  have pos := charge_nonneg p (d j)
  have ha := slack_nonneg (first j) (p (first j))
  have hb := slack_nonneg (second j) (p (second j))
  have hc := slack_nonneg (third j) (p (third j))
  by_cases h1 : slack (first j) (p (first j)) < m j
  · by_cases h2 : slack (second j) (p (second j)) < m j
    · by_cases h3 : slack (third j) (p (third j)) < m j
      · obtain ⟨ab,ac,bc⟩ := (by decide +kernel : ∀ j:T, first j ≠ second j ∧ first j ≠ third j ∧ second j ≠ third j) j
        have s := short j _ ((need j _).1 h1) _ ((need j _).2.1 h2) _ ((need j _).2.2 h3)
          (p.injective.ne ab) (p.injective.ne ac) (p.injective.ne bc)
        have set := (by decide +kernel : ∀ j:T, multiples (d j) = {first j,second j,third j}) j
        have insert : first j ∉ ({second j,third j} : Finset I) := by simp [ab,ac]
        simpa only [charge,set,Finset.sum_insert insert,Finset.sum_pair bc,add_assoc] using s
      · omega
    · omega
  · omega


private def groups : List ℕ := [13,15,16,17,18,19,20,21,22,23]
private def everyLabel : List I := [12,25,38,14,29,44,15,31,47,16,33,17,35,18,37,19,39,20,41,21,43,22,45]

private theorem list_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℤ) (hn : l.Nodup) :
    (l.map f).sum = ∑ i∈l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hn
    simp [ha,ih nd]

private theorem real_pair (p : I ≃ I) (j : D) : minimum j ≤
    slack (left j) (p (left j)) + slack (right j) (p (right j)) + charge p (divisor j) := by
  have ab := (by decide +kernel : ∀ j:D, left j ≠ right j) j
  have tab := (by decide +kernel : ∀ j:D, multiples (divisor j)={left j,right j}) j
  have q := certified_pairs j (p (left j)) (p (right j)) (p.injective.ne ab)
  simpa only [charge,tab,Finset.sum_pair ab] using q

private theorem total_cost (p : I ≃ I) :
    130 ≤ (∑ i, slack i (p i)) + groupPenalty p := by
  let f (i : I) := slack i (p i)
  let g := charge p
  have tri := fun j => bound p j
  have pairs := fun j => real_pair p j
  have t (j : T) : m j ≤ f (first j) + f (second j) + f (third j) + g (d j) := tri j
  have u (j : D) : minimum j ≤ f (left j) + f (right j) + g (divisor j) := pairs j
  have localBound : (130:ℤ) ≤ (everyLabel.map f).sum + (groups.map g).sum := by
    have h0 := t 0; have h1 := t 1; have h2 := t 2
    have k0 := u 0; have k1 := u 1; have k2 := u 2; have k3 := u 3
    have k4 := u 4; have k5 := u 5; have k6 := u 6
    change 6 ≤ f 12+f 25+f 38+g 13 at h0
    change 16 ≤ f 14+f 29+f 44+g 15 at h1
    change 16 ≤ f 15+f 31+f 47+g 16 at h2
    change 10 ≤ f 16+f 33+g 17 at k0
    change 6 ≤ f 17+f 35+g 18 at k1
    change 12 ≤ f 18+f 37+g 19 at k2
    change 0 ≤ f 19+f 39+g 20 at k3
    change 35 ≤ f 20+f 41+g 21 at k4
    change 7 ≤ f 21+f 43+g 22 at k5
    change 22 ≤ f 22+f 45+g 23 at k6
    simp only [everyLabel,groups,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [h0,h1,h2,k0,k1,k2,k3,k4,k5,k6]
  rw [list_sum everyLabel f (by decide +kernel),list_sum groups g (by decide +kernel)] at localBound
  have hs : (∑ i∈everyLabel.toFinset,f i) ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => slack_nonneg i _)
  have hg : (∑ j∈groups.toFinset,g j) ≤ groupPenalty p :=
    Finset.sum_le_sum_of_subset_of_nonneg (by decide +kernel : groups.toFinset ⊆ divisors) (fun i _ _ => charge_nonneg p i)
  exact localBound.trans (add_le_add hs hg)
end Triple

/-- The public candidate 57,192 is within 92 points of the exact maximum. -/
theorem seven_upper_strong (e : Cell ≃ I) :
    OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) ≤ 57284 := by
  let p : I ≃ I := e.symm.trans finProdFinEquiv
  have hm := Triple.total_cost p
  have total : (∑ i, rowPrice i) + (∑ c,cellPrice c) = 38206 := by decide +kernel
  have exactSlack : (∑ i, slack i (p i)) = 38206 - radial p := by
    simp only [slack,Finset.sum_sub_distrib,Finset.sum_add_distrib,p.sum_comp,radial,total]
  have score := score_eq e
  change (OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) : ℤ) = 19208+radial p-groupPenalty p at score
  omega

theorem upper_seven : OMA.S_oeis_a261177.a 7 ≤ 57284 := by
  apply Finset.sup_le
  intro σ _
  exact seven_upper_strong (σ.trans finProdFinEquiv)

#print axioms seven_upper_strong
#print axioms upper_seven
end DelacorteSevenPrice

namespace DelacorteSevenPrice
open DelacorteSeven

namespace Blocks
private abbrev S := Fin 169
private def bucket (a b : I) : S := ⟨(a.val/7+b.val/7)*13+(a.val%7+b.val%7),by omega⟩
private def vector (t : S) : V := (((t.val/13:ℕ):ℤ)-6,((t.val%13:ℕ):ℤ)-6)
private theorem combine : ∀ a b : I, vector (bucket a b) = v a+v b := by decide +kernel
private def first14 (t : S) : ℤ := ((#[54,54,54,0,7,0,7,0,7,0,54,54,54,54,54,0,10,0,33,26,33,0,10,0,54,54,54,0,7,17,7,0,54,0,7,17,7,0,54,0,10,17,51,17,10,0,10,17,51,17,10,0,7,0,7,17,7,0,7,0,7,17,7,0,7,0,33,0,10,0,33,0,33,0,10,0,33,0,7,26,54,0,7,0,7,0,7,0,54,26,7,0,33,0,10,0,33,0,33,0,10,0,33,0,7,0,7,17,7,0,7,0,7,17,7,0,7,0,10,17,51,17,10,0,10,17,51,17,10,0,54,0,7,17,7,0,54,0,7,17,7,0,54,54,54,0,10,0,33,26,33,0,10,0,54,54,54,54,54,0,7,0,7,0,7,0,54,54,54] : Array ℤ)[t.val]?).getD 0
private def other14 (t : I) : ℤ := ((#[35,50,54,54,54,50,35,50,54,54,54,54,54,50,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,50,54,54,54,54,54,50,35,50,54,54,54,50,35] : Array ℤ)[t.val]?).getD 0
private def first11 (t : S) : ℤ := ((#[10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,4,2,0,2,4,10,10,10,10,10,10,10,4,2,4,10,4,2,4,10,10,10,10,10,4,2,0,2,6,2,0,2,4,10,10,10,4,2,0,2,4,4,4,2,0,2,4,10,10,2,4,2,4,2,0,2,4,2,4,2,10,10,0,10,6,4,0,10,0,4,6,10,0,10,10,2,4,2,4,2,0,2,4,2,4,2,10,10,4,2,0,2,4,4,4,2,0,2,4,10,10,10,4,2,0,2,6,2,0,2,4,10,10,10,10,10,4,2,4,10,4,2,4,10,10,10,10,10,10,10,4,2,0,2,4,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10] : Array ℤ)[t.val]?).getD 0
private def other11 (t : S) : ℤ := ((#[10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,7,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10] : Array ℤ)[t.val]?).getD 0

private def cheap : Finset I := {0,1,5,6,7,13,35,41,42,43,47,48}
private theorem prices14 : ∀ a b : I,
    first14 (bucket a b) ≤ slack 13 a + slack 27 b ∧
    other14 a ≤ slack 41 a + slack 20 b + 12*N (v a + v b) := by decide +kernel
private theorem prices11 : ∀ a b : I,
    first11 (bucket a b) ≤ slack 10 a + slack 32 b ∧
    other11 (bucket a b) ≤ slack 21 a + slack 43 b + 10*N (v a + v b) := by decide +kernel
private theorem norm_nonneg (z : V) : 0 ≤ N z := add_nonneg (sq_nonneg _) (sq_nonneg _)
private theorem bound14 (s : S) (c : I) : 54 ≤ first14 s + other14 c + 6*N (vector s + v c) := by
  by_cases hc : c∈cheap
  · exact (by decide +kernel : ∀ t:S, ∀ a∈cheap, 54 ≤ first14 t + other14 a + 6*N (vector t + v a)) s c hc
  · have hp := (by decide +kernel : ∀ a:I, a∉cheap → 54 ≤ other14 a) c hc
    have hn := (by decide +kernel : ∀ t:S, 0 ≤ first14 t) s
    calc
      54 ≤ other14 c := hp
      _ ≤ first14 s+other14 c := le_add_of_nonneg_left hn
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by decide) (norm_nonneg _))
private theorem bound11 (s t : S) : 10 ≤ first11 s + other11 t + 10*N (vector s+vector t) := by
  by_cases ht : t=84
  · subst t; exact (by decide +kernel : ∀ z:S, 10 ≤ first11 z+other11 84+10*N (vector z+vector 84)) s
  · have hp := (by decide +kernel : ∀ y:S, y≠84 → 10 ≤ other11 y) t ht
    have hn := (by decide +kernel : ∀ z:S, 0 ≤ first11 z) s
    calc
      10 ≤ other11 t := hp
      _ ≤ first11 s+other11 t := le_add_of_nonneg_left hn
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by decide) (norm_nonneg _))
private theorem charge14 (p : I ≃ I) : charge p 14 = 6 * N ((v (p 13)+v (p 27))+v (p 41)) := by
  have h : (∑ i∈multiples 14, v (p i)) = (v (p 13)+v (p 27))+v (p 41) := by
    rw [show multiples 14 = {13,27,41} by decide +kernel,Finset.sum_insert (by decide : (13 : I) ∉ ({27,41} : Finset I)),Finset.sum_pair (by decide : (27 : I) ≠ 41)]
    abel
  simp only [charge,h,show Nat.totient 14 = 6 by decide,Nat.cast_ofNat]
private theorem charge21 (p : I ≃ I) : charge p 21 = 12 * N (v (p 41)+v (p 20)) := by
  have h : (∑ i∈multiples 21, v (p i)) = v (p 41)+v (p 20) := by
    rw [show multiples 21 = {41,20} by decide +kernel,Finset.sum_pair (by decide : (41 : I) ≠ 20)]

  simp only [charge,h,show Nat.totient 21 = 12 by decide,Nat.cast_ofNat]
private theorem charge11 (p : I ≃ I) : charge p 11 = 10 * N ((v (p 10)+v (p 32))+(v (p 21)+v (p 43))) := by
  have h : (∑ i∈multiples 11, v (p i)) = (v (p 10)+v (p 32))+(v (p 21)+v (p 43)) := by
    rw [show multiples 11 = {10,32,21,43} by decide +kernel,Finset.sum_insert (by decide : (10 : I) ∉ ({32,21,43} : Finset I)),Finset.sum_insert (by decide : (32 : I) ∉ ({21,43} : Finset I)),Finset.sum_pair (by decide : (21 : I) ≠ 43)]
    abel
  simp only [charge,h,show Nat.totient 11 = 10 by decide,Nat.cast_ofNat]
private theorem charge22 (p : I ≃ I) : charge p 22 = 10 * N (v (p 21)+v (p 43)) := by
  have h : (∑ i∈multiples 22, v (p i)) = v (p 21)+v (p 43) := by
    rw [show multiples 22 = {21,43} by decide +kernel,Finset.sum_pair (by decide : (21 : I) ≠ 43)]

  simp only [charge,h,show Nat.totient 22 = 10 by decide,Nat.cast_ofNat]
theorem joint14 (p : I ≃ I) :
    54 ≤ slack 13 (p 13)+slack 27 (p 27)+slack 41 (p 41)+slack 20 (p 20)+charge p 14+charge p 21 := by
  have h := bound14 (bucket (p 13) (p 27)) (p 41)
  rw [combine] at h
  have h1 := (prices14 (p 13) (p 27)).1
  have h2 := (prices14 (p 41) (p 20)).2
  rw [charge14,charge21]
  linarith only [h,h1,h2]
theorem joint11 (p : I ≃ I) :
    10 ≤ slack 10 (p 10)+slack 32 (p 32)+slack 21 (p 21)+slack 43 (p 43)+charge p 11+charge p 22 := by
  have h := bound11 (bucket (p 10) (p 32)) (bucket (p 21) (p 43))
  rw [combine,combine] at h
  have h1 := (prices11 (p 10) (p 32)).1
  have h2 := (prices11 (p 21) (p 43)).2
  rw [charge11,charge22]
  linarith only [h,h1,h2]
private def groups : List ℕ := [13,15,16,17,18,19,20,21,22,23,14,11]
private def everyLabel : List I := [12,25,38,14,29,44,15,31,47,16,33,17,35,18,37,19,39,20,41,21,43,22,45,13,27,10,32]
private theorem total_cost (p : I ≃ I) :
    152 ≤ (∑ i, slack i (p i)) + groupPenalty p := by
  let f (i : I) := slack i (p i)
  let g := charge p
  have tri := fun j => Triple.bound p j
  have pairs := fun j => Triple.real_pair p j
  have t (j : Triple.T) : Triple.m j ≤ f (Triple.first j) + f (Triple.second j) + f (Triple.third j) + g (Triple.d j) := tri j
  have u (j : D) : minimum j ≤ f (left j) + f (right j) + g (divisor j) := pairs j
  have localBound : (152:ℤ) ≤ (everyLabel.map f).sum + (groups.map g).sum := by
    have h0 := t 0; have h1 := t 1; have h2 := t 2
    have k0 := u 0; have k1 := u 1; have k2 := u 2; have k3 := u 3
    have k4 := joint14 p; have k5 := joint11 p; have k6 := u 6
    change 6 ≤ f 12+f 25+f 38+g 13 at h0
    change 16 ≤ f 14+f 29+f 44+g 15 at h1
    change 16 ≤ f 15+f 31+f 47+g 16 at h2
    change 10 ≤ f 16+f 33+g 17 at k0
    change 6 ≤ f 17+f 35+g 18 at k1
    change 12 ≤ f 18+f 37+g 19 at k2
    change 0 ≤ f 19+f 39+g 20 at k3
    change 54 ≤ f 13 + f 27 + f 41 + f 20 + g 14 + g 21 at k4
    change 10 ≤ f 10 + f 32 + f 21 + f 43 + g 11 + g 22 at k5
    change 22 ≤ f 22+f 45+g 23 at k6
    simp only [everyLabel,groups,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [h0,h1,h2,k0,k1,k2,k3,k4,k5,k6]
  rw [Triple.list_sum everyLabel f (by decide +kernel),Triple.list_sum groups g (by decide +kernel)] at localBound
  have hs : (∑ i∈everyLabel.toFinset,f i) ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => slack_nonneg i _)
  have hg : (∑ j∈groups.toFinset,g j) ≤ groupPenalty p :=
    Finset.sum_le_sum_of_subset_of_nonneg (by decide +kernel : groups.toFinset ⊆ divisors) (fun i _ _ => charge_nonneg p i)
  exact localBound.trans (add_le_add hs hg)
end Blocks
/-- The public candidate 57,192 is within 70 points of the exact maximum. -/
theorem seven_upper_coupled (e : Cell ≃ I) :
    OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) ≤ 57262 := by
  let p : I ≃ I := e.symm.trans finProdFinEquiv
  have hm := Blocks.total_cost p
  have total : (∑ i, rowPrice i) + (∑ c,cellPrice c) = 38206 := by decide +kernel
  have exactSlack : (∑ i, slack i (p i)) = 38206 - radial p := by
    simp only [slack,Finset.sum_sub_distrib,Finset.sum_add_distrib,p.sum_comp,radial,total]
  have score := score_eq e
  change (OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) : ℤ) = 19208+radial p-groupPenalty p at score
  omega

theorem upper_coupled : OMA.S_oeis_a261177.a 7 ≤ 57262 := by
  apply Finset.sup_le
  intro σ _
  exact seven_upper_coupled (σ.trans finProdFinEquiv)

#print axioms Blocks.joint14
#print axioms Blocks.joint11
#print axioms seven_upper_coupled
#print axioms upper_coupled
end DelacorteSevenPrice

namespace DelacorteSevenPrice
open DelacorteSeven
/-- Row/column assignment slack. The public label index is the contest label minus one. -/
abbrev debit (i c : I) : ℤ := slack i c
/-- The dividend group has all labels divisible by d. -/
abbrev expense (p : I ≃ I) (d : ℕ) : ℤ := (d.totient:ℤ)*N (∑ i∈multiples d, v (p i))
theorem debit_nonneg (i c : I) : 0 ≤ debit i c := slack_nonneg i c
theorem expense_nonneg (p : I ≃ I) (d : ℕ) : 0 ≤ expense p d := charge_nonneg p d
theorem d15_floor (p : I ≃ I) :
    16 ≤ debit 14 (p 14)+debit 29 (p 29)+debit 44 (p 44)+expense p 15 := Triple.bound p 1
/-- Extra requirement for three groups on six jointly assigned labels. -/
def SixLabelBound : Prop := ∀ p : I ≃ I, 20 ≤ debit 9 (p 9)+debit 14 (p 14)+
  debit 19 (p 19)+debit 29 (p 29)+debit 39 (p 39)+debit 44 (p 44)+
  expense p 10+expense p 15+expense p 20
namespace Blocks
private def groupsSix : List ℕ := [13,15,16,17,18,19,20,21,22,23,14,11,10]
private def everyLabelSix : List I := [12,25,38,14,29,44,15,31,47,16,33,17,35,18,37,19,39,20,41,21,43,22,45,13,27,10,32,9]
private theorem total_six (p : I ≃ I) (six : SixLabelBound) :
    156 ≤ (∑ i, slack i (p i)) + groupPenalty p := by
  let f (i : I) := slack i (p i)
  let g := charge p
  have tri := fun j => Triple.bound p j
  have pairs := fun j => Triple.real_pair p j
  have t (j : Triple.T) : Triple.m j ≤ f (Triple.first j) + f (Triple.second j) + f (Triple.third j) + g (Triple.d j) := tri j
  have u (j : D) : minimum j ≤ f (left j) + f (right j) + g (divisor j) := pairs j
  have localBound : (156:ℤ) ≤ (everyLabelSix.map f).sum + (groupsSix.map g).sum := by
    have h0 := t 0; have h1 := six p; have h2 := t 2
    have k0 := u 0; have k1 := u 1; have k2 := u 2
    have k4 := joint14 p; have k5 := joint11 p; have k6 := u 6
    change 6 ≤ f 12+f 25+f 38+g 13 at h0
    change 20 ≤ f 9+f 14+f 19+f 29+f 39+f 44+g 10+g 15+g 20 at h1
    change 16 ≤ f 15+f 31+f 47+g 16 at h2
    change 10 ≤ f 16+f 33+g 17 at k0
    change 6 ≤ f 17+f 35+g 18 at k1
    change 12 ≤ f 18+f 37+g 19 at k2
    change 54 ≤ f 13 + f 27 + f 41 + f 20 + g 14 + g 21 at k4
    change 10 ≤ f 10 + f 32 + f 21 + f 43 + g 11 + g 22 at k5
    change 22 ≤ f 22+f 45+g 23 at k6
    simp only [everyLabelSix,groupsSix,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [h0,h1,h2,k0,k1,k2,k4,k5,k6]
  rw [Triple.list_sum everyLabelSix f (by decide +kernel),Triple.list_sum groupsSix g (by decide +kernel)] at localBound
  have hs : (∑ i∈everyLabelSix.toFinset,f i) ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => slack_nonneg i _)
  have hg : (∑ j∈groupsSix.toFinset,g j) ≤ groupPenalty p :=
    Finset.sum_le_sum_of_subset_of_nonneg (by decide +kernel : groupsSix.toFinset ⊆ divisors) (fun i _ _ => charge_nonneg p i)
  exact localBound.trans (add_le_add hs hg)
end Blocks
theorem upper_of_six (h : SixLabelBound) : OMA.S_oeis_a261177.a 7 ≤ 57258 := by
  apply Finset.sup_le
  intro σ _
  let e : Cell ≃ I := σ.trans finProdFinEquiv
  let p : I ≃ I := e.symm.trans finProdFinEquiv
  have hm := Blocks.total_six p h
  have total : (∑ i, rowPrice i) + (∑ c,cellPrice c) = 38206 := by decide +kernel
  have exactSlack : (∑ i, slack i (p i)) = 38206 - radial p := by
    simp only [slack,Finset.sum_sub_distrib,Finset.sum_add_distrib,p.sum_comp,radial,total]
  have score := score_eq e
  change (OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) : ℤ) = 19208+radial p-groupPenalty p at score
  change OMA.S_oeis_a261177.val 7 (fun a => (e a).val+1) ≤ 57258
  omega
#print axioms upper_of_six
end DelacorteSevenPrice


