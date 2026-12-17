"""Application section. Pass the report module to reuse its typesetting helpers."""
import json
from pathlib import Path
from statistics import median, quantiles


def render(r):
    p, sec, eq, table = r.p, r.sec, r.eq, r.table
    results = json.loads(Path('../../systems/results/measurements.json').read_text())
    runs = results['replay']
    r.start(23,'23    /    Systems     •     A worst-case comparison','Why first-fit can run out of space')
    p('First-fit always takes the lowest available start. How much can a different policy save on a single contiguous arena? We compare its required width with Theorem 5, using whole-block releases and no alignment beyond one position. Let F(M) be the worst width used by first-fit at peak at most M.')
    p('<b>Proposition 6.</b> Put M = 9u + v with 0 ≤ v ≤ 8. A sequence fixed in advance forces the following width. The release choices name blocks by their order of arrival. The proof uses no addresses returned by the allocator.')
    eq('F(M)  ≥  W  =  M + 4u + 3⌊(M − ⌈M/3⌉ − 2u) / 3⌋  ≥  (17M − 38)/9',11.8)
    sec('A sequence specified by allocation order')
    p('<b>1. Force the pairs past the units.</b> Allocate M units. Partition them in order into lengths v, 6u and 3u. Retain the first v. In the next segment keep the second of each two. In the last segment keep the last two of each three. The 4u holes are isolated and the last position is occupied. Allocate 2u pairs. First-fit appends all of them, attaining width M + 4u and returning to volume M.',10.95,14.8,7)
    p('<b>2. Refill the prefix.</b> Keep every second pair, starting with the second. Of the original units keep just the last of each three in the final segment. These survivors have volume 3u. Allocate M − 3u new units. First-fit fills the empty prefix of exactly that length, again reaching M. Retain its rightmost unit and every third unit going left. This leaves ⌈M/3⌉ units in all, including the original survivors.',10.95,14.8,7)
    p('<b>3. Force the triples past everything.</b> The refilled prefix and the original suffix each end in a live unit when nonempty. The last pair, if present, is live too. All gaps have length at most two. Each triple up to the budget must therefore append three positions. This gives W. Rounding the triple count loses at most two positions. Also ⌈M/3⌉ − 2u = u + ⌈v/3⌉ ≤ M/9 + 20/9, which proves the inequality.',10.95,14.8,7)
    sec('A failure with half the arena free')
    x, y = r.X, r.Y+3
    pitch = r.wid/96
    for j in range(96):
        live = j%3 == 2 if j < 54 else (j-54)%4 >= 2 if j < 78 else True
        r.box(x+j*pitch,y,pitch-0.7,17, r.green if live else '#D9E4E7')
    for lo,hi,title in [(0,54,'18 single units'),(54,78,'6 pairs'),(78,96,'6 triples')]:
        r.line(x+lo*pitch,y+22,x+hi*pitch-2,r.gray)
        r.label(x+(lo+hi)*pitch/2,y+35,title,'B',9,r.gray,'center')
    r.Y = y+44
    p('M = 54 in 96 positions. Green positions are live. After six triples, 48 free positions form 24 disjoint gaps of length two. A seventh triple would bring the volume to only 51. First-fit fails, while the C pool serves the entire sequence in 96 positions. First-fit needs 102 to finish.',10.65,14.3,7)
    p('For M = 54t the formula gives W = 102t. Theorem 5 needs at most 9M/5 for every admissible sequence, saving at least 4/85 of this first-fit requirement before bookkeeping.',10.65,14.3,7,r.gray)
    p('For a fixed trace, cutting the arena just below its high-water mark preserves every earlier first-fit choice up to the first request that crosses the cut. That request then fails. This explains why W is necessary on this trace. We claim neither tightness nor priority for the first-fit bound. See Robson (1977) on page 14.',10.65,14.3,0)
    r.end()

    r.start(24,'24    /    Systems     •     Implementation','A bounded pool with explicit byte costs')
    p('The C11 implementation returns granule indices. The caller supplies a payload arena, a control block and a scratch array. No request modifies payload bytes or allocates metadata. Serialize access to each pool. A release names the live start and length. The pool can recover the length from the start alone.')
    sec('Two directories suffice')
    p('Write M = 30q + r with 1 ≤ r ≤ 30. Each of q groups uses three 64-bit words. Within a word, three fields of 17 bits record starts by size. The high bits cache the load and, in the first word, occupancy of the dedicated triple. The remainder layout from page 18 occupies at most 53 positions. Its three start sets each fit in one word.',10.9,14.7,7)
    p('A group accepts units and pairs if any cell has load below ten. It accepts triples if the dedicated slot is free or a cell has load below nine. A bit per group per test, indexed by one summary bit per 64 groups, suffices. Two bit scans find the first eligible group. With no such group, try the final layout. Page 22 guarantees success for any admissible request.',10.9,14.7,7)
    p('Reconstruct busy positions by shifting the pair and triple starts. Discard overlapping targets. For each forbidden set, remove its one missing start if exactly one is missing. Take the first survivor. Releasing a block clears its start bit. Only the affected group and its summary can change in each directory. Each update examines at most three cell loads and 27 rows, with no scan over the pool.',10.9,14.7,5)
    sec('Including the policy tables')
    p('On the tested 64-bit ABI, the control block uses 64 bytes. The 28 masks and 30 triples of tail masks cost 944 bytes shared across pools. Charge all of them to one pool. With H the actual width and G bytes per granule, its payload and data structures together cost',10.9,14.7,5)
    eq('GH + B,       B = 64 + 24q + 16⌈q/64⌉ + 944  ≤  1,024 + 97M/120.',11.8)
    p('<b>Corollary 7.</b> For 256 ≤ M ≤ 122,910 and G ≥ 64, this total is smaller than the payload alone required by first-fit on page 23. Indeed W − H ≥ 4M/45 − 38/9. For M ≥ 266, multiplying by 64 exceeds the upper bound on B. At M = 256 through 265, page 18 gives W − H equal to 23, 22, 21, 20, 22, 22, 22, 24, 23, 22. Each exceeds B/64 = 19. The upper limit comes from the 4,096 group bits addressable by the directories.',10.85,14.35,6)
    rows = [['Peak M','FF payload','Pool payload','Metadata B','Net bytes saved']]
    for m in (54,270,2700):
        a = runs[f'holes-{m}']
        ff, cap, meta = 64*a['ff'],64*a['reserve'],a['pool_bytes']+a['policy_bytes']
        rows.append([f'{m:,}']+[f'{i:,}'.replace('-','−') for i in (ff,cap,meta,ff-cap-meta)])
    table(rows,[73,107,105,115,120],17.5,9.9)
    p('Byte counts use G = 64. The smallest example loses once it pays for its own tables. Counts exclude executable code, stack, alignment padding, synchronization and caller records. The payload units already include rounding.',10.4,13.6,0,r.gray)
    r.end()

    r.start(25,'25    /    Systems     •     Trace replay','What the extra reserve buys')
    p('We measure two distinct quantities. The FF column is the smallest width on which address-ordered first-fit completes that trace. The pool column is the C implementation’s fixed reservation for every trace at that peak M. A smaller FF entry is possible whenever the particular trace fragments little.')
    sec('Two implementations of the same first-fit rule')
    p('Scan tests a 64-bit bitmap word at a time. Index also tracks the words containing a legal start for each size. Both consider starts crossing a word boundary. We checked that they return identical addresses and verified the required width with a separate byte-array implementation. Every replay checks live intervals independently before timing.',10.95,14.8,7)
    rows = [['Trace','Peak M','FF','Pool','Scan ns','Index ns','Pool ns']]
    names = {'holes':'Page 23', 'fifo':'FIFO', 'mixed':'Random', 'table':'SQL table','cache':'SQL cache'}
    for name,a in runs.items():
        times = [median(a['total_ns'][k])/(a['rounds']*a['events']) for k in ('scan','indexed','pool')]
        rows.append([names[name.split('-')[0]]] + [f"{a[k]:,}" for k in ('peak','ff','reserve')] + [f'{x:.1f}' for x in times])
    table(rows,[88,68,68,68,76,76,76],18.6,10)
    p('Times are median elapsed nanoseconds per event, with allocations and releases combined. We time each first-fit variant with the larger of the two displayed widths so it can finish. The C pool always uses its own reserve. All implementations receive the size at release. The next page describes the SQL rows.',10.45,13.8,6,r.gray)
    p('<b>Workloads.</b> FIFO and Random each allocate 50,000 blocks. Fill to M with sizes uniform on the feasible sizes, drain to at most 90% by oldest or uniformly random live block, then repeat. Each trace ends by releasing all survivors. These seeded workloads test two release rules and do not estimate a distribution of real workloads.',10.8,14.3,6)
    p('<b>Protocol.</b> One thread on logical CPU 3 of an AMD EPYC 9V74 virtual machine, Linux 6.18.64, GCC 14.2.0 with -O3. One warmup per policy, then 15 batches in rotating order. Each batch repeats the trace to at least 300,000 events, using a monotonic clock. Measurements include trace access and handle storage. They exclude initialization, locks, payload access and I/O.',10.8,14.3,6)
    p('<b>Interpretation.</b> Only the constructed traces exhausted first-fit at the pool’s width. Scanning slowed at the largest size, where indexing was faster than the C pool. The thresholds guarantee capacity. The directories bound search depth. These measurements establish neither a general speed advantage nor a bound on elapsed time.',10.8,14.3,0)
    r.end()

    r.start(26,'26    /    Systems     •     SQLite case study','Testing a small-allocation pool in SQLite')
    p('Can an application actually use the pool? We installed a single-threaded overlay through SQLite’s memory-method interface. Requests through 192 bytes round up to 64, 128 or 192 bytes. Larger allocations stay with the original allocator. No overflow path silently moves a refused small request to the ordinary heap.',11.05,15.1,7)
    p('Size queries use the packed starts. A resize that changes pool classes or crosses the cutoff allocates the destination before releasing the original. The budget must cover both during the copy. The theorem applies to this rounded small-object volume, excluding all larger requests.',10.95,14.7,7)
    sec('Two in-memory workloads')
    p('<b>Table</b> creates and indexes 4,096 rows, updates even keys and deletes them. <b>Cache</b> adds 2,048 statement preparations, executions and resets, cycling through 128 handles with point, count and range queries. We checked all query results, closed each database and verified zero remaining pool volume after shutdown.',10.9,14.6,6)
    p('An initial run measured the peak. Repeating each workload at that budget gave the traces on page 25. The following times compare unmodified SQLite 3.46.1 with the overlay. Each cell reports the median and interquartile range in milliseconds per database run.',10.9,14.6,7)
    rows = [['Workload','Small requests','Peak M','Stock SQLite, ms','Pool overlay, ms']]
    for name in ('table','cache'):
        a, b = runs[name], results['sqlite'][name]
        row = [name.title(), f"{a['events']//2:,}", str(a['peak'])]
        for k in ('stock','pool'):
            qs = quantiles([x/(1e6*b['runs_per_sample']) for x in b['total_ns'][k]], n=4)
            row.append(f'{qs[1]:.2f}  [{qs[0]:.2f}, {qs[2]:.2f}]')
        rows.append(row)
    table(rows,[75,90,57,149,149],21,10.2)
    p('Each of 15 paired trials alternated which configuration ran first. Each process warmed up once and timed five complete open-to-close runs, without trace logging. SQLite initialization and pool creation were outside the timer. Hardware and compiler were as on page 25.',10.5,13.8,7,r.gray)
    p('First-fit used exactly the peak on both traces. Table times were close. The cache workload was about 16% slower by the ratio of medians with the overlay. Only ten requests in each recorded trace needed three units. These experiments give little reason to replace SQLite’s stock allocator for these workloads.',10.9,14.7,6)
    sec('When to consider the policy')
    p('A candidate device pool must have one contiguous extent, a bound on rounded live volume, whole releases, serialized operations and no extra alignment. Linux gen_pool uses first-fit by default. A port would have to coordinate both allocation and release with the pool’s bitmap and synchronization. We measured no kernel or device code.',10.85,14.4,7)
    r.ref('<b>SQLite.</b> Memory Allocation Routines. The overlay implements the documented allocator callbacks.', 'https://sqlite.org/c3ref/mem_methods.html')
    r.ref('<b>Linux kernel documentation.</b> The genalloc/genpool subsystem. See gen_pool_alloc and gen_pool_set_algo.', 'https://docs.kernel.org/core-api/genalloc.html')
    r.end()
