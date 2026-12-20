"""Hand-proof allocator. Zero-based indices. Symbols 0,1,2 consume 1,1,2 positions."""
from functools import cache

def scan(a,b):
    raw=tuple(max(a[(j+b)%3],j) if b else a[(j+1)%3]for j in range(3))
    return tuple(v-raw[0] for v in raw),raw[0]

V=[(0,1,2),(0,1,1),(0,0,1)]
pol={
'4l':'''20 22 000 22
2 000 2 22
000 002 000 002
2 000 2 22
000 0000 000 22
2 02 2 22''',
'4h':'''20 22 20 22
2 02 2 22
20 002 20 22
2 20 2 22
02 020 02 22
2 02 2 22''',
'8l':'''0000000 000202 0000000 000202
000000 0000000 000000 000202
0000000 0000002 0000000 0000002
000000 0000000 000000 0000002
0000000 0000002 0000000 0000002
000000 0000000 000000 0000002''',
'8h':'''2022 000202 2220 000202
00002 2022 00020 000202
00022 000202 2202 000202
222 00022 0220 20220
00022 000202 0222 000202
0202 00022 00002 02202'''}
def arcs2(key):
 d=int(key[0]);rows=[]
 for i,r in enumerate(pol[key].splitlines()):
  row=[]
  for b,w in enumerate(r.split()):
   a=V[i//2];j=b!=0 if b!=3 else i%2
   word=w+'1'*(0,1,2,0)[b] if b!=0 else w+'1'
   assert sum(max(1,int(s))for s in word)==d+j-i%2
   v=0
   for t in word:
    a,y=scan(a,int(t));v+=y
   row.append((2*V.index(a)+int(j),sum(map(int,word)),v))
  rows.append(row)
 return rows
@cache
def rules(key):
    return [row.split() for row in pol[key].splitlines()],arcs2(key)

# (previous marker, input case, required transition volume)
patch={
 8:{(0,0,3):'000002',(0,0,5):'00022',(1,0,3):'00002',(1,0,5):'0202',
    (1,1,3):'000020',(1,1,5):'00022',(0,2,4):'000200',(0,2,6):'00022',
    (1,2,4):'00020',(1,3,4):'000202'},
 4:{(0,1,3):'020'}
}
ending=['1','1','11','']
# A, B, C, D. Objectives mW-nL and per-region rates for 8,4,dense respectively.
prices=[(3,0,4,6,2),(9,3,8,6,4),(12,6,0,3,4),(0,1,-4,-3,0)]
densepot=[([2,1,0,1,0,0,0,1,0],[2,1,0,1,0,0,0,1,0]),
          ([7,5,0,5,0,0,0,5,0],[7,2,0,2,0,0,0,2,0]),
          ([10,8,0,8,0,0,0,8,0],[10,2,0,2,0,0,0,2,0])]
# 8 then 4. Switch from upper case H to lower case L within either region.
paths=[
 [('8l',[6,4,5,3,3,2]),('4l',[4,4,3,1,1,1])],
 [('8h',[31,27,26,29,26,22]),('8l',[21,17,19,15,12,10]),('4l',[14,17,14,8,8,8])],
 [('8h',[38,38,32,38,32,32]),('4h',[32,35,32,26,26,23]),('4l',[20,23,20,14,14,11])],
 [('8h',[0,1,0,0,0,0]),('4h',[0]*6)]]
base=[('E',1,0),('J',0,0),('E',2,0),('E',2,0),('J',1,0),('E',3,0),
      ('E',3,0),('J',2,0),('E',4,0),('G',3,0),('E',5,0),('E',2,1),
      ('G',4,0),('E',3,1),('E',3,1),('J',2,1),('E',4,1),('E',4,1),
      ('E',5,1),('E',5,1),('J',4,1),('E',6,1),('G',5,1),('G',5,1)]
pads={'E':'','G':'000','J':'00011'}
prefix={'E':[('',1)],'G':[('000',1)],'J':[('2010',1),('2001',1),('00011',5),('0002',5)]}
constants={'E':[4,27,38,1],'G':[4,27,38,1],'J':[10,36,44,-2]}

def sizes(M):
    q,t=divmod(M-2,24)
    mode,y,z=base[t]
    y+=3*q
    z+=2*q
    return mode,M-pads[mode].count('1')-2*y-2*z,y,z
def layout(M):
    if M==1:return '1'
    mode,x,y,z=sizes(M)
    return pads[mode]+'00000011'*z+'0011'*y+'1'*x
def run(ds,cols,i,style):
    path=[]
    for d,c in zip(ds,cols):
        words,a=rules(str(d)+style)
        j,k,w=a[i][c]
        path.append((i,words[i][c]+ending[c],k))
        i=j
    return path,'0'*(1-i%2)
def plan(M,S):
    S=set(S)
    mask=layout(M)
    assert all(0<=i<len(mask)and mask[i]=='1'for i in S)
    if M==1:return []
    mode,x,y,z=sizes(M)
    def col(b):
        return (0 if b-2 in S else 1) if (b-2 in S)!=(b-1 in S) else (2 if b-1 in S else 3)
    pad,i0=prefix[mode][col(5) if mode=='J' else 0]
    b=len(pads[mode]);ds=[8]*z+[4]*y;cols=[]
    for d in ds:
        b+=d;cols.append(col(b))
    dense=[]
    i=b
    while i<len(mask):
        if i in S:dense.append('1');i+=1
        elif i+1<len(mask) and i+1 not in S:dense.append('2');i+=2
        else:dense.append('0');i+=1
    low,last=run(ds,cols,i0,'l')
    high,t=run(ds,cols,i0,'h')
    assert last==t
    T=M-(M-len(S))%2
    total=sum(map(int,pad))+sum(map(int,dense))+sum(v for i,s,v in low)
    used=[s for i,s,v in low]
    if total<T:
        for a,(i,s,v) in enumerate(high):
            change=v-low[a][2]
            if total+change>T:
                s=patch[ds[a]][i%2,cols[a],T-total+low[a][2]]+ending[cols[a]]
                change=T-total
            used[a]=s;total+=change
            if total==T:break
        assert total==T
    P=[];pos=0
    for c in pad+''.join(used)+last+''.join(dense):
        if c=='2':P.append(pos)
        if c=='1':assert pos in S
        pos+=max(1,int(c))
    assert pos==len(mask) and len(P)>=(T-len(S))//2
    return P[:(T-len(S))//2]

def check_tables():
    from lower import shapes
    for key in pol:
        print('rule',key)
        words,arcs=rules(key)
        for i,row in enumerate(arcs):
            print(i,*(word+'/'+''.join(map(str,e)) for word,e in zip(words[i],row)))
    for l,(m,n,r8,r4,r1) in enumerate(prices):
        if l<3:
            D=densepot[l]
            for h,t in enumerate(D):
                for a,v in zip(shapes,t):
                    assert v>=0
                    for b in range(h,3):
                        u,w=scan(a,b)
                        assert m*w-n*b+D[int(b==0)][shapes.index(u)]-v<=r1*max(1,b)
            tail=[m*w+D[0][shapes.index(a)] for i in range(6)
                  for a,w in ([scan(V[i//2],0)]if i%2==0 else [(V[i//2],0)])]
        else:tail=[0]*6
        print('tail',tail)
        nxt=None
        for key,u in reversed(paths[l]):
            d=int(key[0]);r=r8 if d==8 else r4
            a=arcs2(key)
            sl=[min(r-m*w+n*k+u[i]-u[j] for j,k,w in row)for i,row in enumerate(a)]
            assert min(sl)>=0
            print(l,key,'slack',sl)
            if nxt is None or nxt[0]!=key[0]:
                assert all(x>=y for x,y in zip(u,tail))
            else:
                v=tail;b=arcs2(nxt)
                worst=max(v[j]-u[i]+m*max(x-y for x,y in zip(V[i//2],V[j//2]))
                          for i in range(6) for j in range(i%2,6,2))
                assert worst<=0
                print('direct splice',d,worst)
                worsts={}
                for i in range(6):
                    for j in range(i%2,6,2):
                        for c in range(4):
                            h,K,_=a[i][c]
                            g,L,_=b[j][c]
                            assert h%2==g%2
                            for N in range(L+2,K,2):
                                k=(i%2,c,N)
                                s=patch[d][k]+ending[c]
                                assert sum(map(int,s))==N and sum(max(1,int(z))for z in s)==d+g%2-i%2
                                w=0;profile=V[i//2]
                                for ch in s:
                                    profile,inc=scan(profile,int(ch));w+=inc
                                correction=max(x-y for x,y in zip(profile,V[g//2]))
                                cost=m*(w+correction)-n*N-r+v[g]-u[i]
                                worsts[k]=max(worsts.get(k,-999),cost)
                                assert cost<=0
                assert set(worsts)==set(patch[d])
                print('patches',d,worsts)
            nxt,tail=key,u
        for mode,words in prefix.items():
            for word,i in words:
                a=V[0];w=0
                for s in word:
                    a,inc=scan(a,int(s));w+=inc
                assert m*(w+max(x-y for x,y in zip(a,V[i//2])))-n*sum(map(int,word))+tail[i]<=constants[mode][l]
    for M in range(2,26):
        mode,x,y,z=sizes(M)
        b=len(layout(M))-M
        assert layout(M).count('1')==M and b<=3*M//4+1 and x>=0
        A,B,C,D=constants[mode]
        slack=[3*(b+3)-2*x-6*y-4*z-A,9*(b+3)-3*M-4*x-6*y-8*z-B,12*(b+3)-6*M-4*x-3*y-C,
               (x-1)//2+3*y+4*z-D-M+1]
        assert min(slack[:3])>0 and slack[3]>=0
        print('base',M,mode,x,y,z,b,*slack)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    check_tables()
