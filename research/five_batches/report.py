"""Optional typesetting script. Run from the directory with the certificates."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
root=Path('/usr/share/fonts/truetype')
for name,file in [('L','artifacts/lato/Lato_400Regular'),('B','artifacts/lato/Lato_700Bold'),('S','dejavu/DejaVuSerif'),('SB','dejavu/DejaVuSerif-Bold'),('M','dejavu/DejaVuSansMono'),('D','dejavu/DejaVuSans')]:
 path=root/(file+'.ttf')
 if not path.exists() and name in ('L','B'):
  path=root/'lato'/('Lato-Regular.ttf' if name=='L' else 'Lato-Bold.ttf')
 fm.registerFont(TTFont(name,str(path)))
fm.registerFontFamily('L',normal='L',bold='B',italic='L',boldItalic='B')
W,H=612,792
C=canvas.Canvas('../../docs/paper/allocation_five_batches.pdf',pagesize=(W,H),invariant=1)
C.setTitle('Successive refills in online storage allocation')
ink='#172D3B';green='#00695D';pale='#EAF4F1';gray='#496274';rule='#CDDCD9';orange='#AE511F'
X=46;R=W-X;wid=R-X
def label(x,y,s,font='L',size=10,color=ink,how='left'):
 C.setFillColor(HexColor(color));C.setFont(font,size)
 {'left':C.drawString,'center':C.drawCentredString,'right':C.drawRightString}[how](x,H-y,s)
def line(x,y,x2,color=rule,weight=.55):
 C.setStrokeColor(HexColor(color));C.setLineWidth(weight);C.line(x,H-y,x2,H-y)
def box(x,y,w,h,color):
 C.setFillColor(HexColor(color));C.rect(x,H-y-h,w,h,fill=1,stroke=0)
def start(page,tag,title):
 global Y
 label(X,35,'ALGORITHMS     /     MEMORY MANAGEMENT','B',8.6,green)
 label(R,35,'RESEARCH DRAFT     •     17 DEC 2026','B',8.6,gray,'right')
 line(X,46,R)
 label(X,70,tag.upper(),'B',9,green)
 label(X,101,title,'SB',20.4)
 assert fm.stringWidth(title,'SB',20.4)<wid,title
 Y=117
 label(X,762,'Successive refills in online storage allocation','L',9,gray)
 label(R,762,f'{page}    /    8','B',9,green,'right')
 line(X,745,R)
def end():
 print(C.getPageNumber(),'ends',round(Y))
 if Y>743:print("overflow",Y)
 C.showPage()
def p(t,size=11.4,lead=15.9,gap=8,color=ink):
 global Y
 if C.getPageNumber()==6 and size==11.4:size,lead,gap=10.8,14.15,6
 for c in sorted({x for x in t if ord(x) not in fm.getFont('L').face.charWidths}):t=t.replace(c,'<font name="D">'+c+'</font>')
 q=Paragraph(t,ParagraphStyle('p',fontName='L',fontSize=size,leading=lead,textColor=HexColor(color),spaceBefore=0,spaceAfter=0))
 _,h=q.wrap(wid,H)
 q.drawOn(C,X,H-Y-h);Y+=h+gap
def sec(s):
 global Y
 label(X,Y+16,s,'B',14,green);Y+=24
def eq(s,size=12):
 global Y
 assert fm.stringWidth(s,'D',size)<wid-12
 box(X,Y,wid,33,pale);label(W/2,Y+21,s,'D',size,green,'center');Y+=44
def table(rows,widths=None,ht=22,size=10):
 global Y
 widths=widths or [wid/len(rows[0])]*len(rows[0])
 for i,row in enumerate(rows):
  x=X
  if i==0:box(X,Y,wid,ht,ink)
  elif i%2:box(X,Y,wid,ht,'#F1F6F5')
  for j,t in enumerate(row):
   font='B' if i==0 or j==0 else 'L'
   if any(ord(c) not in fm.getFont(font).face.charWidths for c in t):font="D"
   assert fm.stringWidth(t,font,size)<widths[j]-5,(t,widths[j])
   label(x+7 if not j else x+widths[j]/2,Y+ht/2+size*.35,t,font,size,'#FFFFFF' if not i else ink,'left' if not j else 'center')
   x+=widths[j]
  Y+=ht
 line(X,Y,R);Y+=10

start(1,'01    /    The unrestricted game','Successive refills in storage allocation')
p('A deterministic allocator receives requests for contiguous blocks of one, two or three positions. Lifetimes are hidden. An adversary sees each placement and can release any live block. No block may move. Write N(M) for the least arena width sufficient whenever the live volume, including each arriving block, stays at most M.')
p('Both estimates below hold against unrestricted allocators or request sequences, as appropriate. The proofs combine hand arguments with finite integer checks. They leave a gap in the unrestricted game.')
eq('1,205,241 / 687,637   ≤   ρ   ≤   295 / 164',15)
table([['Limiting ratio','Earlier bound','New bound','Change'],['Lower','1.752727273','1.752728547','+0.000001274'],['Upper','1.800000000','1.798780488','−0.001219512']],[146,120,120,134],24,10.4)
p('Here ρ is the limit of N(M)/M. The new interval has width 0.046051941. The reference point is the previous four-batch analysis of this game. The comparison makes no priority claim.')
sec('Finite budgets')
eq('2,750,548 N(M)  ≥  4,820,964 M  −  6,271,287',12.6)
eq('N(M)  ≤  ⌊(295 M − 193) / 164⌋       for M ≥ 2',12.6)
p('For example, the supplied allocator uses 1,797 positions at M = 1,000 and 17,986 at M = 10,000. The latter saves 14 positions relative to 9M/5. These widths exclude metadata. For the smaller policy tables of the 9/5 construction, see the companion hand proof, pages 23–26, including byte costs, a first-fit comparison and a SQLite experiment.')
sec('What changed')
p('<b>Upper.</b> Three different regional strategies complement one another exactly. They give a repeatable unit of 295 positions. The construction answers arbitrary insertions and releases, with no restriction on the order of block sizes.')
p('<b>Lower.</b> The adversary makes the allocator refill with pairs three times. The proof tracks how a particular placement constrains the next response. It combines a lower bound on difficult binary patterns with a quantified allowance for all other patterns.',10.9,15,0)
end()
start(2,'02    /    Upper bound','Three complementary regions')
p('A region of width n with thresholds (a, b, c) must answer a request of size k when its current volume is strictly below threshold k. It must always permit whole-block releases. Each threshold is a nonnegative integer tested before insertion. The three strategies used in the repeating part are listed below.')
table([['Region','Width','Unit','Pair','Triple','Copies','Safe layouts'],['D','17','10','10','9','8','543,649'],['J','23','13','12','13','6','84,374,990'],['L','21','6','12','14','1','889,008'],['Total','295','164','164','164','15','']],[75,62,63,61,64,73,122],24,10.6)
p('<b>Why the thresholds add.</b> If all regions were at or above their respective thresholds for the next size, the total volume would be at least the sum. Otherwise choose any region below its threshold. Release a block in its original region. Thus sums of at least (M, M−1, M−2) suffice for the ordinary budget M.')
p('The six copies of J supply six more unit guarantees than pair guarantees. L has the opposite imbalance. The remaining surplus of eight in the triple guarantee pays for the deficit of one in each copy of D.')
sec('A finite strategy certificate')
p('A word uses 0 for a hole and k for a block of k positions. Its physical length counts a symbol k with length max(1,k). The certificate for each region is a directed acyclic graph encoding a finite set of safe words of the prescribed length. Node 0 accepts nothing. Node 1 accepts just the empty suffix. A later node has one child for each possible first symbol.')
p('First check that the all-hole word belongs. At every node, for k = 1, 2, 3 the language after the edge k must be contained in the language reached by taking k zero edges. This proves closure under releases, including releases in the middle of a word.')
p('For each k, compute the language of words that can enter the safe set by one insertion. Read the first symbol unchanged and recurse, or replace a leading block k in a safe word by k holes. Take the union of these alternatives. Over safe words outside this language compute the minimum live volume by adding symbol costs along paths in the product of the two graphs.')
p('The three minima equal the listed thresholds. Therefore the policy that chooses the first legal start returning to the safe set always works. This proof only needs the supplied graphs. It does not assume that the search producing them found every safe state.',10.9,14.7,0)
end()
start(3,'03    /    Finite budgets','Starting and repeating the allocator')
p('Two intermediate constructions give a convenient small-budget bound. Let Z denote the five-position fixed layout 60431 described below and R a dedicated triple of positions. The following sums use the thresholds on page 2.')
table([['Construction','Width','Thresholds','Role'],['J + 2D','57','(33, 32, 31)','Start at M = 33'],['Z + J + D','45','(25, 25, 25)','Increase M by 25'],['R + 3D','54','(30, 30, 30)','Increase M by 30'],['L + 6J + 8D','295','(164, 164, 164)','Increase M by 164']],[124,74,140,182],23,10.4)
sec('Small tails')
p('For a digit in a fixed layout, bits 1, 2 and 4 permit a unit, pair and triple to start at that position. For each requested size, give its starts nonnegative weights. Verify that every permitted block of size k intersects starts of total weight at most k, where intersection refers to the intervals they would occupy. If all starts are obstructed, the live volume is at least the total weight. This proves a threshold equal to the total.')
p('For Z = 60431, use unit weights (1,1), pair weights (2,1) and triple weights (2,1) in increasing start order. Thus Z supplies (2,3,3). The file tails covers M = 1 through 49. The checker verifies each fixed layout and the five additional adaptive regions used in the small allocations.')
p('For M ≥ 20 reduce by steps of 30 to the interval 20 through 49, then add the necessary copies of R + 3D. When M = 33 + 25i + 30j with i,j ≥ 0, use the first three constructions in the table instead. Checking i = 0 through 5 suffices since six increments of 25 equal five increments of 30.')
sec('Two uniform bounds')
p('The resulting width is ⌈(9M−12)/5⌉ except at the following budgets where this policy uses one more position.')
p('<b>1, 3, 4, 8, 13, 14, 18, 19, 23, 28, 38, 43, 48, 53, 68, 73, 78, 98, 103, 128.</b>')
p('The calculation through 158 suffices. Every larger budget extends a budget between 129 and 158 by increments of 30, and the choice of special form is preserved. For M = 2 through 165 the minimum of 295M − 164H is 193. Reduce any M ≥ 2 to this range in steps of 164. The last construction preserves the difference, proving the second bound. The program uses the smaller of the two widths.',10.9,14.7,0)
end()
start(4,'04    /    Lower bound','Why the same response matters')
p('Let X be a board of width H containing units and pairs, with volume V(X). Keep an arbitrary subset of its blocks. Sum g mod 3 over all remaining gaps of lengths g, including the two ends. Let W(X) be the maximum of this sum over the choices of survivors. A maximizing deletion followed by triples can reach volume at most H − W(X).')
p('For any score P define an operator T with positive integer multiplier t. First the adversary keeps S, then the allocator chooses Y by adding disjoint pairs to S. Any number of pairs, including zero, is allowed in this minimization.')
eq('Tₜ P(X) = max over S   min over Y   [ t P(Y) − V(Y) ]',12.3)
p('The maximum ranges over subsets S of X. The minimum ranges over extensions Y of S as just described. Set F = T₄ W, G = T₂ F and K = T₂ G. Every one of these scores is monotone when blocks are added, since the adversary can delete the additions.')
sec('A necessary test with five batches')
p('Start by requesting M units, producing a binary word U. Before each of three pair batches the adversary may release any blocks. Refill until the volume is at least M−1. Finally release any subset and request triples until the volume is at least M−2. A successful allocator must meet these targets for every deletion sequence.')
p('Work backwards. After the last pair batch W ≤ H−M+2. One step earlier the allocator has a reply of volume at least M−1 with this bound on W. The same reasoning applies recursively. The actual reply is an option in the relaxed minimum. Consequently')
eq('F ≤ 4H − 5M + 9,    G ≤ 8H − 11M + 19,    K(U) ≤ 16H − 23M + 39.',10.9)
p('Here F and G apply after the second and first pair batches respectively. Also G(U) ≤ 8H−11M+19 by running only two pair batches. The nesting matters. In K, the next adversarial deletion acts on the very board Y that earned the term −V(Y).')
sec('The cost of joining boards')
p('W(XY) ≥ W(X)+W(Y)−3. Combining two gaps can lose at most three in residues. If P has loss d at a cut, Tₜ P has loss at most td+2. Combine the two chosen survivor sets. Delete a possible new pair crossing the cut, using monotonicity of P and losing at most two from the volume term. The rest is a legal pair extension on each side. Thus the losses for F, G and K are 14, 30 and 62.',10.95,14.9,0)
end()
start(5,'05    /    Lower bound     •     Finite inequalities','Two certificates for the scores')
p('The input U is read from right to left. Write u for the current bit and m for the number of ones. The stored inequalities establish two statements, for boards of every width.')
eq('33 G(U) ≥ 119m − 11H + S,          33 K(U) ≥ 205m − 20H   on graph paths.',10.7)
p('The first certificate runs on every word, accumulating nonnegative edge slacks with sum S. The second applies to any path in the supplied 360-vertex graph, starting at any vertex. Its labels, reversed, form U.')
sec('Constructing a deterministic score machine')
p('For W store the three best values when j = 0,1,2 holes follow the prefix, starting at (0,1,2). A hole changes entry j to the old entry j+1 modulo 3. A block of size k gives the maximum of the old entry j+k modulo 3 and the old entry 0 plus j, by deleting or keeping it. Subtract the new entry 0 throughout and emit its increment. Scale by four and subtract k on block edges.')
p('Take minimum over pair fillings, then maximum over deletions, obtaining F. Each operation propagates a finite set of machine states with accumulated scores. In the minimum a pair can start on a hole only if its second position is also a hole, tracked by a pending state. In the maximum each deleted block becomes its length in holes.')
p('Normalize by a common offset and discard a state only when another with the same pending status dominates it on every continuation. For states i,j the upper bound on their score difference starts at zero and is closed under taking one common letter and adding its output difference. The checker computes this closure to a fixed point. Terminal offsets are moved onto transitions by adding destination offset minus source offset. Equal normalized transition tables are merged.')
sec('Checking G')
p('The resulting machine has 481 states. Change its output to 2F−V. A row gives lower bounds on the minimum filling score for one fixed survivor choice from each incoming state. There are 58 extra pending columns for possible pair completions. The empty suffix has zero clear scores and no valid pending completion.')
p('On a hole, take the minimum of emitting a hole and starting a pair. A pending pair consumes the hole. On a kept unit only its own edge applies, so incoming pending is impossible. Scale by 33 and subtract 119u−11. For each proposed target row one source row and one permitted deletion choice must dominate it in every coordinate. The smallest excess across the edge is its slack. A nonnegative initial column in at least one row of each family proves the first inequality by induction.',10.8,14.7,0)
sec('An example that fails after the additional refill')
p('Write B(k) for three holes and k units. The words P = B(2)B(5)B(4) and Q = B(3)B(4)B(5)B(5)B(5) trace cycles from vertices 108 and 228 respectively. Join 13r copies of P to 6r copies of Q. Then H = 482r and m = 275r. Using one cut gives 33K ≥ 205m−20H−2,046. Successful service would require 964r ≤ 3,333, impossible for r ≥ 4.',10.6,14.3,0)
end()
start(6,'06    /    Lower bound     •     Composition','The extra refill and the global bound')
p('For K use the same rows with outputs scaled by two, so they represent the innermost minimization in 2G. Above them alternate three lists. The first is a maximum over deletions from Y, the second a minimum over first pair placements, and the third a maximum over initial unit survivors. Keep clear and pending lists separately in the middle minimum.')
p('A first-response symbol k can be kept or replaced by max(1,k) holes at the inner deletion. A kept pair takes its complete transition in one step. Subtract k exactly once for the volume of Y. In the middle minimum, prepending a hole permits a hole from a clear suffix or a pair from a pending suffix. Its new pending list is the old clear list. A retained unit permits only a unit from a clear suffix and no pending continuation.')
p('To certify a maximum, every target alternative must be dominated by some generated alternative. For a minimum, every generated alternative must dominate some target alternative. These rules follow by taking the indicated extremum and remain true under every further update. At the outer level scale by 33 and subtract 205u−20. The empty suffix and the final readout are checked at every eligible vertex. This proves the path inequality with no assumptions on future choices.')
sec('Charging the switches')
p('Color each of the 78,305 states of the G certificate by a vertex of the second graph or leave it uncolored. Accept an edge when both colors exist and its bit carries the first color to the second. Accepted stretches obey the K inequality. On any other stretch, keep all units in the first deletion. By monotonicity K ≥ 2G−H, so the shortfall from 205m−20H is at most 35H−33m in scaled units.')
p('Each rejected stretch costs at most two joins at 33 × 62 each. Only a stretch at the very beginning can start at an uncolored vertex. The initial G state is uncolored, so that case can still require one join. We account for it below.')
p('On accepted edges charge zero. On rejected edges charge 35−33u plus 4,092 if the source is colored. For every edge i to j of slack z, the supplied potential verifies charge ≤ 10,000z + p(j) − p(i), with p(0) = 0 and 0 ≤ p ≤ 10,051. Summing gives')
eq('33 K(U) ≥ 205m − 20H − 10,000 S − 12,097.',12)
sec('Removing the additive error')
p('Add 10,000 copies of the G inequality. This cancels S. Both scores are subadditive under concatenation. For W, combining adjacent gaps cannot increase the sum of the residues. Each application of T preserves subadditivity by restricting the minimum to placements that do not cross the cut. Apply the combined inequality to r copies of U, divide by r and let r grow. The fixed error 12,097 disappears.')
eq('33(K + 10,000 G) ≥ 1,190,205 m − 110,020 H.',12)
p('For thresholds (a,b,c), set m = a. Backward induction gives G ≤ 8(H−c)−3b and K ≤ 16(H−c)−7b. Hence 1,190,205a + 990,231b + 2,640,528c ≤ 2,750,548H. Substituting (M,M−1,M−2) proves the finite lower bound for M ≥ 2. The case M = 1 is immediate.',10.55,14.2,0)
end()
start(7,'07    /    Restricted optimum','The limit of small independent regions')
p('Consider constructions that partition the arena into independently managed regions of at most 23 positions and guarantee service by adding thresholds. Each region may use any online policy, including one with arbitrary memory. For this class the optimum asymptotic ratio is exactly 295/164.')
eq('70a + 63b + 162c  ≤  164n       for every region of width n ≤ 23.',11.7)
p('Equality holds for D, J and L. Summing gives 164H ≥ 295M−387. In particular, at M = 33+164q, the start J + 2D and q repeating groups attain the exact regional optimum H = 57+295q. The restriction is essential to this conclusion.')
sec('Finite exhaustion')
p('Suppose a violating region exists. Each threshold is at most n, by repeated requests of the corresponding size. After a units have arrived, their binary placement U must satisfy W(U) ≤ n−c and the analogous pair residue bound W₂(U) ≤ n−b. It must also satisfy Tₜ W(U) ≤ t(n−c)−b for t = 2, 3, 4. This follows by one pair refill followed by triples.')
p('Enumerate all binary words of lengths 1 through 23. For each feasible b it suffices to keep the smallest violating c since every larger threshold is stronger. The residue and refill tests leave 608 profiles. Removing those above a weaker candidate at the same width leaves 413. If adding a verified region of width at most 15 produces another violation within width 23, test the larger width instead. This reduces the list to 201 by descending induction on width.')
p('For each remaining profile start with a language containing every reachable board. Repeatedly remove states that lack a required single insertion into the language or admit a deletion outside it. A successful allocator’s reachable boards are never removed, even with hidden internal state. Emptying this language or losing all layouts of a units disproves the guarantee.')
p('The replay first solves the projections omitting units or omitting triples. After deleting all blocks of one size, the resulting board is reachable and can continue with the other two sizes. Thus both projected membership tests are necessary. In each game the search also bounds the volume by the largest possible volume just after arrival. Every candidate fails, sometimes already at weaker thresholds.')
sec('Scope')
p('For equal thresholds m, optimal width D(m) is subadditive by composition. D(M−2) ≤ N(M) ≤ D(M) for M ≥ 3, proving existence of ρ by subadditivity. The unrestricted lower bound applies to arbitrary global policies. Page 8 proves that this unrestricted question is equivalent to extending the boxed inequality to all widths.',10.85,14.6,0)
end()
start(8,'08    /    Reduction     •     Hand proof','What would settle the unrestricted case')
p('<b>Proposition.</b> The unrestricted limiting ratio equals 295/164 if and only if every feasible threshold profile x = (a,b,c) in every width n satisfies 70a + 63b + 162c ≤ 164n. This includes policies that coordinate the whole arena.')
p('Sufficiency follows by taking the entire arena as a single region, substituting the ordinary thresholds (M,M−1,M−2) and passing to the limit. The reverse direction uses the three regions on page 2.')
sec('Balancing a hypothetical violation')
p('Let A have the threshold columns of D, J and L in that order. Let d = (17,23,21) be the row of widths, w = (70,63,162) the row of weights and g = (8,6,1) the column of copy counts. The table gives A on the left and an integer matrix B on the right.')
table([['Row','A · D','A · J','A · L','B · 1','B · 2','B · 3'],['1','10','13','6','−12','104','−84'],['2','10','12','12','32','−86','60'],['3','9','13','14','−22','13','10']],[70,75,75,75,75,75,75],22,10.6)
p('Direct multiplication gives the four identities below. Write e for the column of three ones and I for the identity matrix.')
eq('Ag = 164e,     dg = 295,     AB = 164I,     dB = w.',12)
p('Suppose a region of width n with threshold column x has excess δ = wx − 164n &gt; 0. Choose an integer q ≥ 1 large enough that z = qg − Bx is componentwise nonnegative. This is possible because each entry of g is positive.')
p('Take 164 copies of the proposed region and z copies of D, J and L according to their respective entries. Their combined thresholds and width are')
eq('164x + Az = 164q e,           164n + dz = 295q − δ.',12)
p('Repeating this group gives an unrestricted upper bound of (295q−δ)/(164q), strictly below 295/164. This proves necessity. The construction uses the violating policy only through the service guarantees it proves. The arithmetic in balance.py verifies the identities independently of the regional search.',11.1,15.4,0)
end()
C.save()
