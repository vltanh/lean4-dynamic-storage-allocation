"""Reproduce regional search. Python 3.10+ and C++17. Run in this directory."""
import sys,subprocess,pathlib,collections,concurrent.futures
from allocator import *
if not __debug__:raise RuntimeError("enable assertions")
def compile_cpp(name):
    subprocess.run(['g++','-std=c++17','-O3',name+'.cpp','-o',name],check=True)
def run(cmd,data=''):
    return subprocess.run(cmd,input=data,text=True,stdout=subprocess.PIPE,check=True).stdout
def cases():
    compile_cpp('dual')
    raw=run(['./dual','23'],run([sys.executable,'filter.py']))
    allcases=[tuple(map(int,l.split()[:4])) for l in raw.splitlines()]
    def weaker(k,j):
        return k[0]==j[0] and k!=j and all(a<=b for a,b in zip(k[1:],j[1:]))
    minimal=[k for k in allcases if not any(weaker(j,k)for j in allcases)]
    def pad(k):
        for g in types.values():
            if g[0]>15:continue
            x,a,b,c=[u+v for u,v in zip(k,g)]
            if x<=23 and 70*a+63*b+162*c>164*x:return True
        return False
    tasks=[k for k in minimal if not pad(k)]
    print(len(allcases),len(minimal),len(tasks),flush=True)
    assert (len(allcases),len(minimal),len(tasks))==(608,413,201)
    return tasks
def check(k):
    n,a,b,c=k
    result=run(['./regional',str(n)],Path('residue.dat').read_text()+f'{a} {b} {c}\n')
    *row,stage=map(int,result.split())
    assert tuple(row)==k and 0<=stage<=2,(row,stage)
    return result
if __name__=='__main__':
    tasks=cases()
    if sys.argv[1:]==['--list']:
        for k in tasks:print(*k)
    else:
        compile_cpp('regional')
        with concurrent.futures.ThreadPoolExecutor(max_workers=int(sys.argv[1])if len(sys.argv)>1 else 1)as pool:
            jobs=[pool.submit(check,k)for k in tasks]
            for job in concurrent.futures.as_completed(jobs):print(job.result(),end='',flush=True)
        print('Regional inequality verified')
