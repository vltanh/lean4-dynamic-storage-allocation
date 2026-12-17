"""Check the trace widths, space accounting and paper inputs without timing."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
from measure import workloads
from traces import witness, churn, pack, first_fit, ff_bound


def check(data, row=None):
    oracle = first_fit(data)
    out = subprocess.check_output([sys.argv[1]], input=data)
    m, n, ff, width, scan, index, private, shared, _ = map(int, out.split())
    assert (m, ff) == oracle and n == data.count(b'\n') and width <= 9*m//5
    if row:
        assert (m,n,ff,width) == tuple(row[k] for k in ('peak','events','ff','reserve'))
        assert shared == row['policy_bytes'] == 944
        # Check recorded 64-bit layout even when replaying on a different ABI.
        q = (m-1)//30
        assert row['pool_bytes'] == 64+24*q+16*((q+63)//64)
        words = (max(ff,width)+63)//64
        assert row['scan_bytes'] == 16+8*(words+1)
        assert row['indexed_bytes'] == 56+8*(words+1+3*((words+63)//64))
        assert all(len(t)==15 and min(t)>0 for t in row['total_ns'].values())
    return m, ff, width


for m in range(1,122911):
    q = (m-1)//30
    assert 9*ff_bound(m) >= 17*m-38
    if m >= 256:
        r = m-30*q
        tail = {1:1,4:6}.get(r,(11*r-9)//6)
        assert 64*(ff_bound(m)-54*q-tail) > 64+24*q+16*((q+63)//64)+944
for m in [*range(1,109), 251, 255, 256, 257, 270, 540, 2700, 5400]:
    peak, ff, width = check(pack(witness(m)))
    assert (peak,ff) == (m,ff_bound(m))
    if m == 54:
        assert (ff,width) == (102,96)
for m in (1,2,3,30,31,62,63,64,65,127,128,129,2700,4100):
    for fifo in (True,False):
        check(pack(churn(m, fifo, count=6000)))

results = Path('results')
report = json.loads((results/'measurements.json').read_text())
for name,data in workloads():
    print(name, check(data,report['replay'][name]))
for name in ('table','cache'):
    data = gzip.decompress((results/(name+'.trace.gz')).read_bytes())
    print(name, check(data,report['replay'][name]))
