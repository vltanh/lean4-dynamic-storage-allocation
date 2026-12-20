"""Compute exact eventual periods of the full (unpruned except by dominance)
suffix game for a repeated binary word. No restriction to periodic responses."""
from machine import columns
from fractions import Fraction
import numpy as np

def game():
    edges,pending=columns()
    n=len(edges)
    a,wa,b,wb,c,wc=np.array(edges,dtype=np.int64).T
    inf=10**12
    end=np.array([0]*n+[inf]*len(pending),dtype=np.int64)
    def step(rows,x):
        out=[]
        for v in rows:
            clear=v[a]+wa
            pair=np.where(v[c]==inf,inf,v[c]+wc)
            options=[np.r_[np.minimum(clear,pair),v[pending]]]
            if x=='1':
                options.append(np.r_[v[b]+wb,end[n:]])
            for w in options:
                assert np.max(np.abs(w[w!=inf]))<10**8
                if any(np.all(y>=w) for y in out):
                    continue
                out=[y for y in out if not np.all(w>=y)]
                out.append(w)
        return out
    def run(s,limit=100):
        seen={}
        rows=[end]
        for j in range(limit):
            z=int(max(w[0] for w in rows))
            key=tuple(sorted(np.where(w==inf,inf,w-z).tobytes() for w in rows))
            if key in seen:
                i,old=seen[key]
                return i,j,z-old,len(rows),old
            seen[key]=j,z
            for u in s[::-1]:
                rows=step(rows,u)
        raise ValueError("no repeated profile found")
    return run

def main():
    run=game()
    for word in ['00011000111110001111','0001110001111000111110001111100011111','000111110001111100011111100011','11111000']:
        i,j,r,k,f=run(word)
        print(word,len(word),word.count('1'),i,j,r,k,f,Fraction(r,j-i))

if __name__=='__main__':main()
