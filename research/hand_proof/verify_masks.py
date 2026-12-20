"""Exhaustive direct extension test. Reads the masks actually embedded in the header."""
import re
from pathlib import Path
from collections import Counter
text=Path('pool.hpp').read_text()
allowed,*forbidden=[int(h,16) for h in re.findall(r'(0x[0-9a-f]+)ULL',text)]
assert __debug__ and len(forbidden)==len(set(forbidden))==27
word='56076467777735601'
def bit(i,k):
    return 1<<(i+17*(k-1))
slots=[(i,k,bit(i,k)) for i,d in enumerate(word) for k in (1,2,3) if int(d)&(1<<(k-1))]
assert len(slots)==34 and sum(z for i,k,z in slots)==allowed
assert all(i+k<=17 for i,k,z in slots)
assert all(f and f&allowed==f for f in forbidden)
rows=[s.split()[1:] for s in Path('previous/layouts.txt').read_text().splitlines()]
assert rows==[re.findall(r'"([1-7][0-7]*)"',x) for x in re.findall(r'layouts\[\d+\]=\{(.*?)\};',text)]
assert rows[-1][0]=='400'
for m in range(1,31):
    n=sum(map(len,rows[m-1])) if m<=22 else 33+sum(map(len,rows[m-19]))
    assert 5*n<=9*m

def good(s):
    return all(s&f!=f for f in forbidden)
counts=Counter()
def visit(blocks,last,s,live):
    counts['states']+=1
    for k,d in enumerate((10,10,9),1):
        if live>=d:continue
        counts['required']+=1
        assert any(all(i+k<=p or p+l<=i for p,l in blocks)
                   and good(s|z) for i,size,z in slots if size==k)
    for i,k,z in slots:
        if i>=last and live+k<=11 and good(s|z):
            visit(blocks+[(i,k)],i+k,s|z,live+k)
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    visit([],0,0,0)
    print('mask cardinalities',sorted(Counter(f.bit_count() for f in forbidden).items()))
    print(counts['states'],'admissible packings,',counts['required'],'required extensions checked')
