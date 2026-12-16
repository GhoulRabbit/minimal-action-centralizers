"""Finite checks for Proposition 8.1 and the endpoint count in Lemma 5.1.
Python 3.10 or later, standard library. Run from this directory.
"""
from itertools import combinations, permutations, product
from math import factorial, comb

def pattern_tests():
    totals = [0]*5
    for n in range(1, 6):
        I = range(n)
        assignments = list(product(range(3), repeat=n))
        T = len(assignments)
        full = (1 << T) - 1
        hit = {(i,j,d):sum(1 << k for k,t in enumerate(assignments)
                           if t[i] == t[j] == d)
               for i in I for j in I for d in range(2)}
        def miss(E):
            mask = full
            for e in E:
                mask &= ~hit[e]
            return mask.bit_count()
        count = 0
        for m in range(n+1):
            for starts in combinations(I,m):
                for ends in permutations(I,m):
                    for colors in product(range(2), repeat=m):
                        E = tuple(zip(starts,ends,colors))
                        count += 1
                        bad = miss(E)
                        totals[1] += T
                        totals[2] += any(i==j for i,j,_ in E)
                        totals[3] += any(i!=j and j in starts for i,j,_ in E)
                        for i,j,d in E:
                            rest = tuple(e for e in E if i not in e[:2] and j not in e[:2])
                            assert m - len(rest) <= 3
                            assert 10 * bad <= 9 * miss(rest)
                            totals[4] += 1
                        u = (m+2)//3
                        assert 10**u * bad <= 9**u * T
        assert count == sum(comb(n,m)**2 * factorial(m) * 2**m for m in range(n+1))
        totals[0] += count
    return totals

if __name__ == "__main__":
    values=pattern_tests()
    for label,value in zip(("directed partial matchings with labels",
                            "matching and assignment pairs",
                            "matchings with loops",
                            "matchings with a nonloop edge ending at a source",
                            "one-edge switching inequalities"),values):
        print(label,value)
