"""Verify case coverage and optionally rerun the original staged exclusions."""
from regional import cases,compile_cpp,Path,run
import sys, csv
impl={'base':'cell_game','caps':'cell2','pair':'cell3','both':'bar','projection':'refined'}
def verify(replay):
    tasks=cases()
    rows=list(csv.DictReader(open('case_index.tsv'),delimiter='\t'))
    assert len(tasks)==len(rows)
    arcs=Path('residue.dat').read_text().splitlines()
    assert len(arcs)==12
    if replay:
        for src in impl.values():compile_cpp(src)
    unique=set()
    for r,k in zip(rows,tasks):
        assert tuple(int(r[j])for j in ['width','a','b','c'])==k
        n=k[0]
        s=tuple(int(r['tested '+x])for x in 'abc')
        assert all(0<=w<=z for w,z in zip(s,k[1:]))
        method=r['search'];code=int(r['local exit code'])
        assert method in impl and (-1 if method in ('pair','both') else 0)<=code<(1 if method=='pair' else 3)
        if (n,s,method)in unique:continue
        unique.add((n,s,method))
        if replay:
            cmd=['./'+impl[method],str(n)]
            if method=='pair':cmd.append('1')
            data=arcs if method in ('both','projection')else arcs[:9]
            text='\n'.join(data)+'\n'+' '.join(map(str,s))+'\n'
            got=list(map(int,run(cmd,text).split()))
            assert got==[n,*s,code], (n,s,method,got,code)
            print(*got,flush=True)
    print('Covered',len(tasks),'cases by',len(unique),'separate checks. Solver replay',replay)
if __name__=='__main__':verify(sys.argv[1:]==['--replay'])
