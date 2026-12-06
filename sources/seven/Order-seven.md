# A certificate for the seven-by-seven Delacorte upper bound of 57,254

Every permutation of the numbers 1 through 49 on a seven-by-seven board has Delacorte score at most 57,254. A contest layout scores 57,192, leaving 62 between the construction and this bound. The score of a board is the sum over unordered pairs of cells of their squared Euclidean distance times the gcd of their labels. The upper-bound proof works from the platform’s definition of the maximum over all boards. The included integer scripts check the contest score and intermediate deductions.

## Earlier work

In November 2014, whitefox wrote the divisor-variance formula, including the squared sums of the coordinates of the labels divisible by each divisor. Pavlovsky published the radial upper bound 57,400 on December 8, 2014. He rewrote the formula using the board center and later listed seven-by-seven group penalties, including those for multiples of 12, 14 and 15. These ideas and the attainable score predate this certificate. The platform’s @thehalvo also described the divisor identity, and @Abomination81 verified contest layouts in its reduction. [whitefox’s formula](https://dxdy.ru/topic88308-45.html#p930921) · [2014 upper bounds](https://dxdy.ru/topic88308-225.html) · [Divisor formula](https://dxdy.ru/topic88308-270.html) · [Group penalties](https://dxdy.ru/topic88308-300.html#p946351) · [Contest](https://azspcs.com/Contest/DelacorteNumbers) · [Platform](https://lefttosolve.com/p/oeis-a261177)

The certificate uses integer prices for label placements and proves several group costs can be deducted simultaneously, accounting for shared labels. Two coupled blocks involve divisors 14 and 21, and divisors 11 and 22. A six-label bound covers divisors 10, 15 and 20. The last block uses the labels 12, 36, 18, 24 and 48. The final inequality is `DelacorteSevenTwelve.upper_seven`. Its upper endpoint is 146 below the December 8 table entry. Pavlovsky's later group deductions also bear on this comparison. The figure 146 compares the two explicit endpoints only. Whether a stronger upper bound was obtained elsewhere remains open in this comparison.

## Other orders

Pavlovsky’s December 8 table already gives 299,686, 1,104,084 and 3,221,808 at sides 9, 11 and 13. His December 12 parity corrections of 115 and 221 give 594,674 and 1,940,064 at sides 10 and 12. At side 8 he reported an exact maximum of 137,617 on September 10, 2015. We have not independently verified that exhaustive search. Our certificate for 137,830 is weaker. His table and parity correction also give a six-by-six upper bound of 21,438. The earlier six-by-six certificate in this Gist proves the upper bound 21,350. [Initial table](https://dxdy.ru/topic88308-225.html) · [Parity correction](https://dxdy.ru/topic88308-270.html) · [Eight-by-eight report](https://dxdy.ru/topic88308-360.html#p1052195) · [OEIS A261177](https://oeis.org/A261177)

## Reproduction

Clone the fixed Gist revision. With Lean 4.33.1, run `bash verify-order-seven.sh /path/to/built-lake-project`. The script checks the mathlib revision, builds the upstream statement and the seven-by-seven proof from source, checks the final theorem type and prints its axioms. The upstream problem file includes its original open conjecture declaration. The final theorem’s dependency audit checks that its proof uses only `propext`, `Classical.choice` and `Quot.sound`.

With Node.js 24 or later run `node DelacorteSevenBounds.verify.ts`, `node DelacorteSevenCoupled.verify.ts` and `node DelacorteSevenTwelve.verify.ts`. The integer scripts check individual deductions. The Lean dependency chain combines them into the stated final bound.

Magicalliuning prepared the certificate and this note with AI assistance.
