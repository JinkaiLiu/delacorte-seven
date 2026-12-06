import OMAStatements.S_oeis_a261177

/-! The label automorphisms of the off-diagonal gcd matrix at order seven. -/
namespace DelacorteOrbit
abbrev Label := Fin 49
abbrev Cell := Fin 7 × Fin 7

def edge (i j : Label) : ℕ := if i = j then 0 else Nat.gcd (i.val+1) (j.val+1)

/-- Smallest one-based label in each interchangeable class. -/
def rep (i : Label) : ℕ := (#[
    1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 5, 26, 9, 28,
    1, 30, 1, 16, 33, 34, 35,
    36, 1, 38, 39, 40, 1, 42,
    1, 44, 45, 46, 1, 48, 7] : Array ℕ)[i.val]!

/-- Sum of cubes of the incident off-diagonal weights. -/
def fingerprint (i : Label) : ℕ := (#[
    48, 209, 438, 825, 1040, 1873, 2100,
    3065, 3246, 3805, 4038, 6857, 4440, 7049,
    7878, 10233, 4960, 9595, 6906, 11365, 11382,
    13509, 12214, 20745, 1040, 4601, 3246, 7665,
    48, 11917, 48, 10233, 4428, 5121, 3092,
    14579, 48, 7067, 4830, 13605, 48, 17605,
    48, 14125, 10686, 12375, 48, 27913, 2100] : Array ℕ)[i.val]!

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem fingerprint_eq : ∀ i : Label, fingerprint i = ∑ j : Label, (edge i j)^3 := by
  decide +kernel

theorem fibers : ∀ i j : Label, fingerprint i = fingerprint j ↔ rep i = rep j := by
  decide +kernel

theorem edge_rep : ∀ i j : Label, i ≠ j →
    edge i j = Nat.gcd (rep i) (rep j) := by
  decide +kernel

theorem label_automorphism_iff (e : Equiv.Perm Label) :
    (∀ i j, edge (e i) (e j) = edge i j) ↔ ∀ i, rep (e i) = rep i := by
  constructor
  · intro h i
    apply (fibers _ _).mp
    rw [fingerprint_eq, fingerprint_eq]
    calc
      _ = ∑ j : Label, (edge (e i) (e j))^3 := (Equiv.sum_comp e (fun j => (edge (e i) j)^3)).symm
      _ = _ := by simp only [h]
  · intro h i j
    by_cases hij : i = j
    · subst j
      simp [edge]
    · rw [edge_rep _ _ (e.injective.ne hij), edge_rep _ _ hij, h i, h j]

theorem val_relabel (e : Equiv.Perm Label) (h : ∀ i, rep (e i) = rep i)
    (b : Cell ≃ Label) :
    OMA.S_oeis_a261177.val 7 (fun p => (e (b p)).val+1) =
    OMA.S_oeis_a261177.val 7 (fun p => (b p).val+1) := by
  unfold OMA.S_oeis_a261177.val
  refine congrArg (fun s : ℕ => s / 2) ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hp : p = q
  · subst q
    simp
  · have hb := b.injective.ne hp
    have hg := (label_automorphism_iff e).2 h (b p) (b q)
    simp only [edge, if_neg hb, if_neg (e.injective.ne hb)] at hg
    rw [hg]


/-- The order-seven contest board with the labels 3 and 25 interchanged (zero-based). -/
private def runner (i : Label) : Label := ((#[
    23, 19, 15, 38, 14, 17, 41,
    43, 34, 37, 10, 48, 26, 11,
    31, 2, 1, 28, 16, 22, 9,
    8, 24, 40, 0, 46, 6, 7,
    13, 12, 36, 42, 30, 3, 21,
    29, 45, 33, 4, 18, 25, 44,
    35, 20, 5, 32, 27, 39, 47] : Array Label)[i.val]?).getD 0
private def inverseRunner (i : Label) : Label := ((#[
    24, 16, 15, 33, 38, 44, 26,
    27, 21, 20, 10, 13, 29, 28,
    4, 2, 18, 5, 39, 1, 43,
    34, 19, 0, 22, 40, 12, 46,
    17, 35, 32, 14, 45, 37, 8,
    42, 30, 9, 3, 47, 23, 6,
    31, 7, 41, 36, 25, 48, 11] : Array Label)[i.val]?).getD 0

theorem runner_up_attained : ∃ b : Cell ≃ Label,
    OMA.S_oeis_a261177.val 7 (fun p => (b p).val+1) = 57190 := by
  have inv : Function.LeftInverse inverseRunner runner := by
    change ∀ i : Label, inverseRunner (runner i) = i
    decide +kernel
  let e := Equiv.ofBijective runner inv.injective.bijective_of_finite
  refine ⟨finProdFinEquiv.trans e, ?_⟩
  change OMA.S_oeis_a261177.val 7 (fun p => (runner (finProdFinEquiv p)).val+1) = 57190
  decide +kernel

#print axioms runner_up_attained

#print axioms label_automorphism_iff
#print axioms val_relabel
end DelacorteOrbit
