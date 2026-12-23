/*******************************************************************************
 * compute_examples.m
 *
 * Purpose:
 *   Main example computation file for product-quotient surfaces. Tests various
 *   curves and groups to find surfaces with interesting properties (trivial
 *   fundamental group, positive diagonal form number, etc.)
 *
 * Main functions:
 *   - runCyclic(a, b): Test cyclic group examples with primes in [a,b]
 *   - analyze_sub_curves(G, seq1, seq2): Analyze quotients by all subgroups
 *   - run_over_subgroups(G, seq): Iterate over subgroups, compute monodromy
 *
 * Examples included:
 *   - Hurwitz curve of genus 17 (main example)
 *   - Hurwitz curve of genus 14 (PSL(2,13))
 *   - Fricke-Macbeath curve (genus 7)
 *   - Accola-Maclachlan curves (genera 13, 15)
 *   - Various dihedral group examples
 *   - Max automorphism curves (genera 10, 13)
 *   - SL(2,3) and SL(2,5) examples
 *
 * Dependencies:
 *   - invariants.m: All surface invariant functions
 *   - intermediate_extensions.m: Genus computations
 *   - group_reps.m: FindBelyiCurve, SphGensUptoConj
 *
 * Usage:
 *   load "compute_examples.m";
 *   // Runs computations on Hurwitz curve of genus 17 by default
 ******************************************************************************/

load "invariants.m";
import "intermediate_extensions.m": Genus, GenusIntermediateExtension, IntermediateMonodromy, IntermediateMonodromyTake2;



import "group_reps.m" : FindBelyiCurve, FindBelyiCurveOrders, SphGensUptoConj, computeGroupRingDecomposition, computeRationalCohomology;

// first example I tried does work
G := AlternatingGroup(5);
seq1 := [G ! (1, 5, 2), G ! (1,4)(2,3), G ! (2,3)(4,5), G ! (1,4)(2,5), G ! (1,4)(2,5), G ! (1,4)(2,5)];
seq2 := [G ! (1,5,4,2,3), G ! (1,3,4,2,5), G ! (2,5,4), G ! (1,5,4,2,3), (G ! (1,5,4,2,3))^(-1)];


runData(G, seq1, seq2);


// chatGPT example that is not hyperbolic
G := AlternatingGroup(7);
seq1 := [G ! (1, 5, 2, 4, 6), G ! (2 , 7, 3, 6, 4), G ! (1, 3, 7, 2, 5)];
runData(G, seq1, seq1);

G := AlternatingGroup(6);
seq1 := [G ! (1, 6)(3, 4), G !  (2, 5, 4, 3, 6), G ! (1, 6, 4, 5, 2)];
seq2 := [ G! (1, 5, 6), G! (1, 4, 6)(2, 3, 5), G ! (1, 5, 3, 2)(4, 6)];
runData(G, seq1, seq2);