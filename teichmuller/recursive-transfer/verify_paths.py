from collections import Counter
from itertools import combinations

flow = Counter()
def add(nodes, tags, units):
    assert len(nodes) == len(tags)+1
    for u, v, tag in zip(nodes, nodes[1:], tags):
        flow[tag, u, v] += units

for i, j in combinations(range(4), 2):
    add([i,j,i], "CC", 1)
    if (j-i) % 2:
        add([i,j,i], "PP", 9)
for i in range(4):
    a,b,c = ((i+r) % 4 for r in (1,2,3))
    add([i,a,b,i], "PPP", 9)
    add([4,i,a,b,c,4], "NCPPN", 10)
add([0,1,2,3,0], "PPPP", 52)

target = Counter()
for i in range(4):
    target["N",4,i] = target["N",i,4] = 10
    for j in range(4):
        if i != j:
            target["C",i,j] = 1+10*((j-i) % 4 == 1)
            target["P",i,j] = 9*target["C",i,j]
assert flow == target
print(52)
