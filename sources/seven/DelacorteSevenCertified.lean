import DelacorteSevenTwelve
import DelacorteSevenResidual

namespace DelacorteSevenTwelve

/-- The seven-by-seven maximum is at most 62 above the contest layout scoring 57,192. -/
theorem upper_seven : OMA.S_oeis_a261177.a 7 ≤ 57254 :=
  upper_with_six DelacorteSevenResidual.six_label_bound

#print axioms upper_seven
end DelacorteSevenTwelve
