"""Record the replay and SQLite experiment. Never replace the paper's data."""
import gzip
import json
import os
from pathlib import Path
import platform
import shlex
from statistics import median, quantiles
import subprocess
import sys
from tempfile import TemporaryDirectory
from traces import witness, churn, pack, first_fit


def workloads():
    for t in (1, 5, 50):
        yield f'holes-{54*t}', pack(witness(54*t))
    for m in (270, 2700, 27000):
        yield f'fifo-{m}', pack(churn(m, True))
        yield f'mixed-{m}', pack(churn(m))


def run_sqlite(demo, name, dest):
    def execute(*args):
        r = subprocess.run([demo, name, *args], capture_output=True, check=True)
        return r.stdout, r.stderr.decode().strip()
    calibration, _ = execute('30000')
    m, _ = first_fit(calibration)
    data, info = execute(str(m))
    assert first_fit(data)[0] == m
    (dest / (name+'.trace.gz')).write_bytes(gzip.compress(data, mtime=0))
    print(info, flush=True)
    samples = {'stock': [], 'pool': []}
    # Each process runs one warmup and five timed open-to-close workloads.
    for i in range(15):
        for mode in (['stock','pool'] if i % 2 == 0 else ['pool','stock']):
            raw, _ = execute(str(m),mode)
            samples[mode].append(int(raw))
    return data, dict(library=info, runs_per_sample=5, total_ns=samples)


def measure(bench, data):
    out = subprocess.check_output([bench, '300000'], input=data)
    head, *times = [list(map(int,row.split())) for row in out.splitlines()]
    m,n,ff,width,scan,index,private,shared,rounds = head
    assert (m,ff) == first_fit(data) and len(times) == 15 and width*5 <= m*9
    return dict(peak=m, events=n, ff=ff, reserve=width, scan_bytes=scan,
                indexed_bytes=index, pool_bytes=private, policy_bytes=shared,
                rounds=rounds, total_ns=dict(zip(['scan','indexed','pool'], zip(*times))))


def per_event(entry):
    return [median(values)/(entry['rounds']*entry['events'])
            for values in entry['total_ns'].values()]


def display(results):
    print('trace                  peak     FF   pool    scan   index    pool (ns/event)')
    for name, r in results['replay'].items():
        print(f"{name:20} {r['peak']:6} {r['ff']:6} {r['reserve']:6}",
              *(f'{x:7.1f}' for x in per_event(r)))
    for name, r in results['sqlite'].items():
        for mode, values in r['total_ns'].items():
            ms = [x/(r['runs_per_sample']*1e6) for x in values]
            q1,q2,q3 = quantiles(ms, n=4)
            print(f'{name} {mode} median {q2:.3f} ms, IQR {q1:.3f}..{q3:.3f}')


def main(dest):
    assert __debug__
    dest.mkdir(parents=True, exist_ok=False)
    cc = [os.getenv('CC','cc'), '-O3', '-std=c11', '-pedantic', '-Wall', '-Wextra', '-Werror']
    flags = shlex.split(os.getenv('SQLITE_CFLAGS',''))
    libs = shlex.split(os.getenv('SQLITE_LIBS','-lsqlite3'))
    cpu = next((x.split(':')[1].strip() for x in Path('/proc/cpuinfo').read_text().splitlines()
                if x.startswith('model name')), 'unknown')
    info = dict(cpu=cpu, affinity=sorted(os.sched_getaffinity(0)), kernel=platform.release(),
                python=platform.python_version(), compiler=subprocess.check_output(
                    [cc[0],'--version'],text=True).splitlines()[0], flags=cc[1:],
                replay={}, sqlite={})
    with TemporaryDirectory() as tmp:
        bench, demo = Path(tmp)/'bench', Path(tmp)/'demo'
        subprocess.run(cc + ['bench.c','first_fit.c','tri.c','-o',bench], check=True)
        subprocess.run(cc + flags + ['sqlite_demo.c','tri.c',*libs,'-o',demo], check=True)
        for name, data in workloads():
            info['replay'][name] = measure(bench,data)
        for name in ('table','cache'):
            data, stats = run_sqlite(demo,name,dest)
            info['sqlite'][name] = stats
            info['replay'][name] = measure(bench,data)
    (dest/'measurements.json').write_text(json.dumps(info,indent=2)+'\n')
    display(info)


if __name__ == '__main__':
    if len(sys.argv) == 2:
        main(Path(sys.argv[1]))
    else:
        display(json.loads(Path('results/measurements.json').read_text()))
