/*******************************************************************************
 * verify_examples.m
 *
 * Run with load "verify_examples.m";
 * For each H = D_7, D_6, A_4 in PSL(2,13), check:
 *   - trivial Pi1 for diagonal products, using every intermediate monodromy
 *     tuple for the first marked Hurwitz cover as in the original test;
 *   - the basket and (K^2, c_2, p_g, h^{1,1}, (K-E)^2) for all 36 ordered
 *     pairs of marked covers, including the partial twists.
 ******************************************************************************/

load "invariants.m";
import "intermediate_extensions.m": IntermediateMonodromy;
import "group_reps.m": SphGensUptoConj;

// A cyclic quotient 1/n(1,a) is unchanged by replacing a by its inverse
// modulo n. Keep all multiplicities when comparing baskets.
NormalizedBasket := function(B)
    return Sort([Min(r, Dual(r)) : r in B]);
end function;

ExpectedInvariants := function(name, H, pair)
    if name eq "D7" then
        // Each cover has one branch point of order seven. The rotation
        // classes agree exactly when their generators agree up to inversion.
        rotations := [[g : g in seq | Order(g) eq 7] : seq in pair];
        if [#s : s in rotations] ne [1,1] then
            error "Expected one order-seven generator on each side";
        end if;
        nodes := [1/2 : t in [1..36]];
        if IsConjugate(H, rotations[1][1], rotations[2][1]) then
            return nodes cat [1/7,6/7], <93,111,16,77,2>;
        end if;
        return nodes cat [3/7,4/7], <95,109,16,75,10>;
    elif name eq "D6" then
        return [1/2 : t in [1..42]] cat [1/3,1/3,2/3,2/3], <112,128,19,88,14>;
    elif name eq "A4" then
        return [1/2 : t in [1..18]] cat [1/3 : t in [1..8]] cat
               [2/3 : t in [1..8]], <110,118,18,80,18>;
    end if;
    error "Unexpected subgroup";
end function;

G := PSL(2, 13);

// Select conjugacy classes by order, independently of Magma's numbering.
classes := ConjugacyClasses(G);
byOrder := [[c[3] : c in classes | Order(c[3]) eq n] : n in [2,3,7]];
if [#s : s in byOrder] ne [1,1,3] then
    error "Unexpected conjugacy classes for PSL(2,13)";
end if;
allreps := [];
for z in byOrder[3] do
    reps := SphGensUptoConj(G, [byOrder[1][1], byOrder[2][1], z] : UseElements := true);
    if #reps ne 2 then
        error "Expected two marked covers per order-seven class";
    end if;
    allreps := allreps cat SetToSequence(reps);
end for;

// Order and number of involutions distinguish these three subgroup classes.
subs := [entry`subgroup : entry in Subgroups(G)];
for name in ["D7","D6","A4"] do
    size := name eq "D7" select 14 else 12;
    involutions := name eq "A4" select 3 else 7;
    candidates := [U : U in subs | Order(U) eq size and
                    #[g : g in U | Order(g) eq 2] eq involutions];
    if #candidates ne 1 then
        error "Expected a unique subgroup class for", name;
    end if;
    H := candidates[1];

    // IntermediateMonodromy checks genus(C/H) = 0, hence q = 0 for
    // every product below as required by HodgeDiamond.
    seqs := [];
    for i in [1..#allreps] do
        lifts, _ := IntermediateMonodromy(G, allreps[i], H);
        if #lifts eq 0 then
            error "Missing intermediate monodromy for", name, i;
        end if;
        if i eq 1 then
            for H_seq in lifts do
                orderPi1 := Order(Pi1_v2([H_seq, H_seq], H));
                print name, "Order of Pi1:", orderPi1;
                if orderPi1 ne 1 then
                    error "Nontrivial fundamental group for", name, H_seq;
                end if;
            end for;
        end if;
        // The numerical invariants depend only on the branch classes.
        Append(~seqs, lifts[1]);
    end for;

    checked := 0;
    mixed := 0;
    for i in [1..#seqs] do
        for j in [1..#seqs] do
            print name, "ordered pair", i, j;
            pair := [seqs[i], seqs[j]];
            expectedBasket, expected := ExpectedInvariants(name, H, pair);
            actualBasket := ComputeBasket(pair[1], pair[2], H);
            if NormalizedBasket(actualBasket) ne NormalizedBasket(expectedBasket) then
                error "Basket mismatch for", name, i, j, actualBasket, expectedBasket;
            end if;
            k2 := K2(pair, H);
            c2 := k2 - SegreNumber(pair, H);
            pg, h11 := HodgeDiamond(pair, H);
            diag := DiagonalFormNumber(pair, H);
            actual := <k2,c2,pg,h11,diag>;
            print "K^2, c2, pg, h11, (K-E)^2:", actual;
            if actual ne expected or diag le 0 then
                error "Invariant mismatch for", name, i, j, actual, expected;
            end if;
            if name eq "D7" and k2 eq 95 then
                mixed +:= 1;
            end if;
            checked +:= 1;
        end for;
    end for;
    if checked ne 36 or (name eq "D7" and mixed ne 24) then
        error "Unexpected pair counts for", name, checked, mixed;
    end if;
    print name, "ordered pairs verified:", checked;
end for;

print "All fundamental group tests and 108 numerical checks passed.";
