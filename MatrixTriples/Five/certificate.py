"""Standalone certificate for a simultaneous mapping on 2x2 matrices over F5.
Each pair stores two partners. The value assigned to x is adjugate(partner[x]).
No file input or nonstandard package is needed. Run with --json for the full table.
"""
from itertools import product
import json
import sys

CORE = [
    (0,0), (127,127), (226,226), (228,228), (428,428), (5,100),
    (6,50), (7,25), (8,75), (125,283), (130,275), (150,234),
    (156,400), (175,525), (182,550), (200,606), (225,407), (250,582),
    (255,450), (300,483), (306,575), (325,475), (334,350), (375,434),
    (380,600), (425,558), (500,534), (126,329), (128,328), (129,152),
    (151,176), (153,278), (154,227), (177,179), (178,353), (201,504),
    (202,229), (203,303), (204,376), (251,478), (252,254), (253,479),
    (276,351), (277,304), (279,327), (301,326), (302,354), (352,378),
    (379,604), (401,476), (403,453), (404,579), (426,451), (429,554),
    (454,529),
]
FREE = [
    (1,561), (2,385), (3,9), (4,366), (11,423), (12,22),
    (14,618), (15,294), (19,624), (20,446), (30,611), (31,528),
    (32,137), (33,420), (34,199), (35,594), (36,367), (37,269),
    (38,532), (39,56), (40,314), (41,80), (42,399), (46,212),
    (47,106), (49,365), (55,466), (57,472), (58,417), (59,418),
    (61,71), (62,527), (64,539), (65,74), (66,220), (67,262),
    (68,108), (70,292), (73,406), (82,599), (83,249), (85,87),
    (90,97), (92,339), (93,581), (98,186), (99,272), (107,431),
    (110,477), (114,221), (118,547), (119,576),
]
V = list(product(range(5),repeat=4))


def enc(a,b,c,d):
    return a%5*125 + b%5*25 + c%5*5 + d%5


def spin(x,t):
    a,b,c,d = V[x]
    return enc(a+t*c,b+t*(d-a)-t*t*c,c,d-t*c)


def adj(x):
    a,b,c,d = V[x]
    return enc(d,-b,-c,a)


def construct():
    s = {}
    for seeds,limit in ((CORE,1),(FREE,5)):
        for i,j in seeds:
            for t in range(limit):
                x,y = spin(i,t),spin(j,t)
                if x in s or y in s:
                    raise ValueError("repeated input")
                s[x],s[y] = y,x
    ids = list(range(625))
    if sorted(s)!=ids or any(s[s[x]]!=x for x in ids):
        raise ValueError("partner map")
    F = [adj(s[i]) for i in ids]
    P,S = [],[]
    for i,y in enumerate(F):
        a,b,c,d = V[i]
        e,f,g,h = V[y]
        P.append(enc(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
        S.append(enc(a+e,b+f,c+g,d+h))
    if sorted(F)!=ids or sorted(P)!=ids or sorted(S)!=ids:
        raise ValueError("column")
    return dict(q=5,s=[s[i] for i in ids],F=F,P=P,S=S,missing=[])


if __name__ == '__main__':
    table = construct()
    if '--json' in sys.argv:
        print(json.dumps(table,indent=1))
    else:
        print('PASS 625 inputs, three permutations, adjugate pairing involutive')
