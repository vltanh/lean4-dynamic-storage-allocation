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
C=canvas.Canvas('../../docs/paper/allocation_hand_proof.pdf',pagesize=(W,H),invariant=1)
C.setTitle('The cost of three-stage storage allocation')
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
 label(X,762,'The cost of three-stage storage allocation','L',9,gray)
 label(R,762,f'{page}    /    26','B',9,green,'right')
 line(X,745,R)
def end():
 print(C.getPageNumber(),'ends',round(Y))
 if Y>743:print("overflow",Y)
 C.showPage()
def p(t,size=11.15,lead=15.4,gap=8,color=ink):
 global Y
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

def ref(t,u):
 global Y
 p(t,10.75,14.1,2)
 text=u.replace('https://','')
 assert fm.stringWidth(text,'L',9.4)<wid
 label(X,Y+10,text,'L',9.4,green)
 C.linkURL(u,(X,H-Y-14,X+fm.stringWidth(text,'L',9.4),H-Y+1),relative=0)
 Y+=22

import json
import staged as st
import lower as lo
def vec(v):return '   '.join(str(x).replace('-','−')for x in v)
def cell(a,b):return str(a)+' / '+str(b).replace('-','−')
def num(a):return str(a).replace('-','−')
start(1,'01    /    Main results','The cost of three-stage storage allocation')
p('An online allocator can be forced to reserve 75% more space than its peak live volume using just one round each of unit, pair and triple requests. A matching construction gives the exact leading constant for this order under the freeing rule below, even without a peak estimate.',12.2,17,11)
sec('Theorem 1   ·   A hand proof with a finite bound')
p('Blocks occupy consecutive integer positions in a line of width H. They cannot move or split. A deterministic allocator sees arrivals and frees in time order, with no lifetime information. The adversary sees placements and may free named blocks. Bookkeeping space is excluded. A budget M ≥ 1 bounds total live volume after every event.')
p('In the staged game, requests have nondecreasing sizes in {1, 2, 3}. Within each size, permit any number of allocations and frees of that size. Between its first and last arrivals no smaller block may be freed. Between stages all frees are allowed. Stages may be skipped. Let B(M) be the minimum sufficient width when M is given.')
eq('max{M, M + ⌈(3M − 1)/4⌉ − 2}  ≤  B(M)  ≤  ⌊7M/4⌋ + 1',13.1)
p('The lower bound uses only three batches and two deletion rounds. The upper bound plans pair slots once, then protects enough space against every later choice of survivors. Pages 2–8 give a finite case proof. The small tables are printed in full. They were found with computational help. Their verification needs only arithmetic.')
sec('What changes if the assumptions change?')
table([['Setting','Conclusion','Evidence'],['Ordered, peak unknown','7M/4 + O(√M) at every prefix','Hand proof, p. 9'],['Ordered, offline','Exactly the peak','Hand proof, p. 8'],['All orders, sizes 1–3','7/4 ≤ limiting ratio ≤ 9/5','Hand proofs, pp. 3, 19–22'],['All orders, maximum 3 · 2ᵏ','Stronger lower bounds for all k ≥ 0','Pages 10–13']],[157,211,152],22,10)
p('Pages 16–18 also determine the exact optimum when every free permitted start must be safe. Pages 19–22 give a hand-checkable proof for the earlier adaptive construction. The five-batch paper improves both unrestricted bounds. Pages 23–26 compare a C implementation with first-fit, account for metadata and report two SQLite workloads.',10.5,14.2)
p('<b>Priority.</b> The classical game appears in Robson (1971). Li, Leong and Quek (2004) report the online range [5/3, 23/12]. The priority assessment on pages 14–15 distinguishes the original game from this precise staged restriction.',10.5,14.2,0,gray)
end()

start(2,'02    /    Hand proof     •     Common calculation','Counting unusable space')
p('For a pattern X of disjoint unit blocks and pairs, delete any subset of whole blocks. For each remaining gap of length g, including the two ends, exactly g mod 3 positions are unusable for triples. Write W(X) for the largest sum of these remainders over all choices of deletions. With no survivors the entire board is one gap.')
p('<b>Two elementary facts.</b> Adding optional blocks cannot decrease W, since they may be deleted. On joining two patterns W is at most the sum of the separate values, since merging end gaps can only decrease their total remainder.')
sec('Three numbers suffice for every continuation')
p('After a prefix define A(j) as its W after appending j holes. It is periodic with period three. Write a(j) = A(j) − A(0) for j = 0, 1, 2. The empty prefix has a = (0, 1, 2). Encode a hole by 0 and a whole block of length b by b. For the next symbol compute R as follows, reducing subscripts modulo three.')
eq('Hole:  R(j) = a(j + 1)          Block:  R(j) = max{a(j + b), j}',11.85)
p('For a block the two alternatives delete it or keep it. Keeping it separates the previous board from the final j holes. Put w = R(0) and replace a by R − w. Thus w is the change in W. In particular w may be negative when a hole completes a triple.')
p('The following entries give the next shape and the charge 4w − b, with b = 0 for a hole. These nine shapes are closed under all three operations, as direct substitution shows.')
T=[['Index','Shape a','Hole','Unit','Pair']]
for i,a in enumerate(lo.shapes):
 vals=[]
 for b in range(3):
  z,w=st.scan(a,b); vals.append(cell(lo.shapes.index(z),4*w-b))
 T.append([str(i),vec(a)]+vals)
table(T,[67,132,107,107,107],18.5,10.35)
p('<b>Boundary comparison.</b> For the same following word, starting at shape a instead of a′ increases the total future increment by at most δ(a,a′) = max over j of a(j) − a′(j). Indeed, the unnormalized maps on A preserve coordinatewise order and commute with adding a constant to all coordinates. Start with a ≤ a′ + δ and iterate.',10.95,14.8)
end()

start(3,'03    /    Hand proof     •     Lower bound','Choosing survivors before seeing pairs')
p('<b>Lemma.</b> For every set U of occupied unit positions there is S ⊆ U such that every packing P of pairs disjoint from S satisfies the following inequality, where L = |S| + 2|P|.')
eq('4 W(S ∪ P) − L ≥ 2 |U|',14)
p('Read the indicator of U from right to left. A row lower-bounds the remaining score 4 times the increments of W, less the placed load and twice the input ones. One fixed choice of retained units realizes a row against every pair packing and every incoming state. Distinct rows may use different choices. Columns 0–8 are the incoming shapes. A pair is scanned and charged at its first position. Columns p0, p2, p5 mean its second position is still due, with the indicated shape already reached.')
table([['Row']+list('012345678')+['p0','p2','p5']]+[[name]+[num(v)for v in row]for name,row in lo.rows.items()],[52]+[39]*12,16.8,9.7)
p('For input u, prepend a retained unit (+) or leave the position available (−). In a clear column take the unit transition for +. For − take the minimum of hole and pair, sending the pair to its pending column. Add the page 2 charge to the destination entry and subtract 2u. In pending column pi, − gives the old clear entry i less 2u and + is impossible, worth +∞.',10.85,14.25,6)
p('Start with A on the empty suffix. Its clear entries are nonpositive and a pending pair is impossible. Each cell below lists the new family and the source rows in output order. For example D on 0 produces E1 from D2 and E2 from D1. All minus transitions are equalities. For plus, substitution gives at least the printed row.',10.85,14.25,6)
table([['Old']+list(lo.rules)]+[[str(u)]+[lo.rules[g][u].replace('-','−')for g in lo.rules]for u in (0,1)],[52]+[78]*6,18,9.8)
p('For example A1 with 1+ yields clear entries (1, −1, −3, −1, −3, −3, −3, −1, −3), dominating D1. Induction proves all rows of the reached family. At the left end choose its first row, except choose F2 in F. Column 0 is nonnegative. This proves the lemma without seeing P.',10.65,14,6)
p('<b>Attack.</b> Request M units, keep S, then request pairs until L ≥ M − 1. Thus W ≥ ⌈(3M − 1)/4⌉. Delete to attain W. With surviving volume V, request ⌊(M − V)/3⌋ triples. Their volume is at least M − V − 2, while capacity is H − V − W. Hence H ≥ M + W − 2. A failure at any step already defeats the allocator.',10.65,14,0)
end()

start(4,'04    /    Hand proof     •     Upper bound','Plan all pairs at the first pair request')
sec('The sufficient condition')
p('Use exactly M marked positions for units in a board of width M + b. Allocate and recycle any marked positions. When the pair stage begins, let S be the occupied units. Our goal is a packing of disjoint pair slots P avoiding S, with the following load T and waste guarantee.')
eq('L = |S| + 2|P| = T = M − ((M − |S|) mod 2),      W(S ∪ P) ≤ b + 2',11.3)
p('The slots suffice for every pair request and are freely reusable. When triples begin, the remaining blocks are a subset of this pattern. If they have volume V, the free gaps can hold triple volume at least M − V − 2. This capacity is divisible by three, so it is at least 3⌊(M − V)/3⌋. Reserve disjoint triple slots and recycle them. A skipped pair stage can be planned just before the triples. No earlier block can disappear between arrivals of the current size.')
sec('How to lay out the marked positions')
p('Read the following regions in order from left to right. A 1 in the mask marks a possible unit. The dimensions for each M appear on page 8. For M = 1 one position suffices.')
table([['Region','Unit mask','Repetitions','Placement rule'],['Prefix E, G or J','empty, 000 or 00011','one','Fixed on p. 5'],['Width eight','00000011','z','Low or high'],['Width four','0011','y','Low or high'],['Dense suffix','1','x','Greedy pairs']],[147,150,88,135],21,10.4)
p('In the dense suffix scan left to right and place a pair whenever the next two positions are free. Remaining single holes cannot be adjacent, so the placed load is at least (x − 1)/2. This suffix is identical in every plan. The prefix is also fixed after observing S.')
sec('One change of rule reaches the desired load')
p('Compute two full paths across the width-eight and width-four cells, one using only low rules, the other only high rules. If the low plan already has load at least T, discard surplus pairs. Otherwise replace its steps one at a time from the left with the corresponding high steps. The high plan reaches at least M − 1, hence at least T by parity.')
p('At the first crossing keep the original low suffix. If the step overshoots T, replace just that step with an intermediate placement. All cuts match geometrically. We need no monotonicity of the individual changes. Pages 5–8 verify validity, load and W for this procedure.')
end()

start(5,'05    /    Hand proof     •     Local rules','Four placement tables')
p('Use profiles V₀ = (0,1,2), V₁ = (0,1,1), V₂ = (0,0,1). State i = 2p + h carries Vₚ and a tag h. Tag 1 means the scan ends at the cell boundary. Tag 0 means its last position remains as a hole to be processed next. For the two marked sites let L, R, B, E mean left only, right only, both or empty. The next tag is 0, 1, 1, h respectively. A step consumes d + h′ − h positions for cell width d. Process a final deferred hole before the dense suffix.',10.85,14.3,6)
p('Each entry is word/jkw. Append 1, 1, 11 or nothing to the word for L, R, B or E respectively. A 2 takes two positions. The three digits give destination state j, placed volume k and W increment w. Scan from Vₚ by page 2. For example 4L in state 1, column L gives 21, using three positions, load 3, increment 2 and state 0. The two paths always have the same tags.',10.85,14.3,6)
for d in [4,8]:
 rows=[['Rule  /  i','Left only','Right only','Both','Empty']]
 for lh in 'lh':
  key=str(d)+lh
  words,arcs=st.rules(key)
  for i,row in enumerate(arcs):
   rows.append([key.upper()+'   /   '+str(i)]+[word+'/'+''.join(map(str,e)) for word,e in zip(words[i],row)])
 table(rows,[64]+[114]*4,15.55,9.35)
p('<b>Prefix and starting state.</b> E emits nothing and G emits 000. Both start the tables at state 1. J emits one of the following complete words, using the same L, R, B, E convention as above. L gives 2010 and R gives 2001, both starting at 1. B gives 00011 and E gives 0002, both starting at 5. In each case the actual profile after the word is at most the indicated V, so page 2 bounds every continuation.',10.55,14,0)
end()

start(6,'06    /    Hand proof     •     Accounting','Four inequalities by telescoping')
p('We use four scores mW − nL. A bounds an all-low plan, B a crossing inside the eights, C a crossing inside the fours, and D the negative load of an all-high plan. Each row gives the allowed cost per cell and per dense position. The dense cost for D is handled separately by the count on page 4.',10.95,14.6)
table([['Case','m','n','Rate r₈','Rate r₄','Dense rate r₁']]+[[k]+[num(x) for x in v[:4]]+[str(v[4]) if k!='D' else 'see p. 4']for k,v in zip('ABCD',st.prices)],[80,65,65,97,97,116],17.4,10.1)
p('For each rule use a vector t, indexed 0 to 5. Substituting the three digits j,k,w on page 5 gives the next inequality for every entry. The maximum left side in each state equals the rate, except in A for 4L, state 2, where it is two less.',10.9,14.35,6)
eq('m w − n k + t(j) − t(i)  ≤  r  .',12.3)
rows=[['Case','8H','8L','4H','4L']]
for k,path in zip('ABCD',st.paths):
 d=dict(path);rows.append([k]+[vec(d[z])if z in d else '—'for z in ['8h','8l','4h','4l']])
table(rows,[48]+[118]*4,19,9.8)
p('Summing cancels the internal potentials. At the transition from eights to fours the ending vector dominates the next starting vector coordinatewise. Within a region the H to L change needs the comparison on page 7. At the end, the 4L or 4H vector pays for the dense suffix including the deferred hole.',10.85,14.4,6)
sec('Dense suffix check')
p('Use the nine shapes on page 2. Let f mean a hole is allowed next, g mean the preceding dense symbol was a hole. After a hole use g, otherwise f. For each permitted symbol b, of length ℓ = max(1,b), check mw − nb + next potential − current potential ≤ r₁ℓ. All terminal values are nonnegative.',10.8,14.1,5)
rows=[['Case','f, shapes 0–8','g, shapes 0–8','After allowing for tag, states 0–5']]
for k,(f,g),tail in zip('ABC',st.densepot,[[4,2,3,1,1,0],[14,7,9,5,5,0],[20,10,12,8,8,0]]):
 rows.append([k,vec(f),vec(g),vec(tail)])
table(rows,[48,148,148,176],18.5,9.5)
p('The last column uses f at Vₚ if h = 1. For h = 0, process a hole from Vₚ, charge mw without any dense allowance, then start at f for its resulting shape. Each last column fits under the corresponding 4L vector. This also covers zero-length regions.',10.65,14.1,0)
end()

start(7,'07    /    Hand proof     •     Crossing step','Joining the two paths at the target')
p('At the first crossing use case B for an eight or C for a four. Write u for its H vector, v for its L vector. Abbreviate the profile of state i by Q(i) = V indexed by ⌊i/2⌋. At a cut let i and j be the high and low states. They have the same tag, even when their profiles differ. The earlier high path ends with credit u(i). The later low path costs at most v(j) above its rates, plus the page 2 correction.')
eq('v(j) + m δ(Q(i), Q(j)) − u(i)  ≤  0')
p('For a cut immediately after a step reaching T, the maximum left side over equal tags is −3 in B and 0 in C. Use this comparison before transferring to the next region or the dense suffix.')
sec('If a step would pass T')
p('Now i,j are the two states just before the step. If the low step places l and the high step places K, the required load N is one of l + 2, l + 4, …, K − 2. The following table covers every possibility in the four rules. Append the same endings as on page 5. The column h gives the incoming tag.')
rows=[['Width','h','Input','N','Replacement word','Max excess']]
import ast
for line0 in Path('staged.log').read_text().splitlines():
 if not line0.startswith('patches'):continue
 _,d,r=line0.split(' ',2)
 for (h,c,N),cost in sorted(ast.literal_eval(r).items()):
  rows.append([d,str(h),'LRBE'[c],str(N),st.patch[int(d)][h,c,N],num(cost)])
table(rows,[70,58,70,57,155,110],17.5,10.1)
p('To check the last column, let g be the ordinary low destination from j. Scan the replacement from Q(i) to actual shape a, with increment w. For the indicated h, input and N, maximize the expression below over equal-tag i,j satisfying l &lt; N &lt; K. Each maximum involves at most nine pairs of states.')
eq('m [w + δ(a, Q(g))] − nN − r + v(g) − u(i)',12)
p('The word has the required length and places the marked units exactly. The displayed cost includes the entire change in the following low suffix, by the boundary comparison. All excesses are nonpositive. Thus B or C still applies when a replacement is needed.',10.75,14.4,0)
end()

start(8,'08    /    Hand proof     •     Completion','The finite bound and the offline optimum')
p('For each prefix, add its actual score to the initial vector on page 6. For E and G the four bounds (A,B,C,D) are (4,27,38,1). For J they are (10,36,44,−2), taking maxima over its four words. Denote these constants by a,c,e,f respectively. Summing the rates now gives the following bounds.',10.85,14.3,6)
table([['Case','Guaranteed inequality','Check needed'],['A','3W ≤ 2x + 6y + 4z + a','Right side < 3(b + 3)'],['B','9W ≤ 3M + 4x + 6y + 8z + c','Right side < 9(b + 3)'],['C','12W ≤ 6M + 4x + 3y + e','Right side < 12(b + 3)'],['D','L ≥ ⌊(x − 1)/2⌋ + 3y + 4z − f','Right side ≥ M − 1']],[60,266,194],20,10.4)
p('In B and C we used L = T ≤ M. In A discard any surplus slots, which cannot increase W. Write M = m + 24q, with 2 ≤ m ≤ 25. Use the indicated prefix and add (3q, 2q) to (y,z). Set x = M − 2y − 2z − 2[J] and b = 2y + 6z + 3[G or J], where brackets are indicators.',10.85,14.3,6)
rows=[['m','Prefix','y','z','b','m','Prefix','y','z','b']]
for i in range(2,14):
 rr=[]
 for m in [i,i+12]:
  mode,x,y,z=st.sizes(m)
  rr+=[str(m),mode,str(y),str(z),str(len(st.layout(m))-m)]
 rows.append(rr)
table(rows,[48,65,49,49,49]*2,16.4,9.95)
p('On these 24 rows x ≥ 0 and b ≤ ⌊3m/4⌋ + 1. The minimum margins in the last column of the first table are 1, 1, 4 and 0, respectively. Each increment adds 14 to x and 18 to b. The four right sides increase by 54, 162, 209 and 24. Hence the tests persist. Integrality gives W ≤ b + 2. This proves Theorem 1.',10.8,14.2,5)
sec('Why an offline allocator needs exactly the peak')
p('Use the actual peak. At pair entry put units surviving to triples at the left and the other units at the right. Place pairs surviving to triples flush against the left group in the free middle. At triple entry all survivors form a prefix. Each stage can realize prescribed survivor slots by permuting equal-size slot labels for its entire duration after simulating that stage. This preserves disjointness and requires no runtime move. Empty stages can be inserted at boundaries. Thus the offline optimum is the peak, also on the lower-bound traces.',10.75,14.2,0)
end()

start(9,'09    /    Hand proof     •     Extensions','A single allocator with no peak forecast')
p('<b>Theorem 2.</b> On ordered inputs one online allocator, learning only the current request, uses at every prefix of positive peak M at most the following width. Thus 7/4 is sharp even if the performance denominator is the offline optimum and the allocator is never told M.')
eq('H  ≤  7M/4 + 4√M + 5',13.2)
sec('Growing the unit region')
p('Open consecutive independent boards for budgets 1, 3, …, 2j − 1. Open the next only when all marked unit slots are full. Write K = j² for total budget, with j = K = 0 if the unit stage is empty. At opening, the previous capacity (j − 1)² was exhausted. Thus K ≤ M + 2j and j ≤ 1 + √M. The additive costs above 7/4 times budget are bounded alternately by 1/4 and 3/4 by the floor in Theorem 1. Thus the width is at most 7K/4 + j/2 ≤ 7M/4 + 4j.')
sec('Pair requests and the growing tail')
p('Freeze the unit count in each board and plan the full number of pairs there. If there are V units in total, the reserved pair volume is at least K − V − j by parity. Reuse slots before appending disjoint pairs to a tail. Its length t is at most max(0, M − K + j), by considering the last extension. The same reasoning applies when a stage is empty.')
p('The current width is at most 7K/4 + j/2 + t. If t is positive this is at most M + 3K/4 + 3j/2 ≤ 7M/4 + 3j. If t is zero, K ≤ M + 2j gives 7M/4 + 4j. Both bounds are uniform in the history.')
sec('Triple requests')
p('The main boards have total W at most 3K/4 + 5j/2. The aligned tail has W ≤ t/2 + 1. Indeed, with p surviving pairs all p + 1 gaps are even and g mod 3 ≤ (g + 2)/2. Summing proves the claim. Subadditivity and the bounds on K,t give W ≤ 3M/4 + 4j + 1. Use and recycle all gap slots before appending a new triple. At each extension the width equals live volume plus the original gap remainders, hence is at most M + W. The previous width remains a separate possible maximum.')
sec('A bounded amount of earlier-size freeing')
p('For a separate known-budget variant let R bound the total volume of earlier sizes freed strictly between the first and last requests of later stages. Reserve R + 3 extra positions if R is positive. Use normal slots first. If r units disappear during pairs, at most 2⌈r/2⌉ ≤ r + 1 extra pair positions are needed from the left. At triple entry plan from the main survivors. If s earlier volume disappears during triples, extra triples from the right take at most 3⌈s/3⌉ ≤ s + 2. The bounds follow by considering the last extension of each reserve. Since r + s ≤ R, they fit. In particular R = o(M) preserves the sharp ratio.',10.7,14.1,0)
end()
start(10,'10    /    Larger sizes     •     Projection','Beyond the three-size game')
p('<b>Theorem 3.</b> Let N(M,h) be the necessary board for arbitrary requests of integer sizes up to h. For k ≥ 0 put D = 2ᵏ. Whenever h ≥ 3D the following bound holds. Take b = 1 with the finite hand tables on pages 11–12, or b = 4 with the larger computer-checked certificate. Here b is a precision parameter, unrelated to the spare width above.')
eq('N(M,h) ≥ (7/4 + k/2 − ε) M − 9D/2 + 9/4 + k/2',12.3)
p('The loss ε is zero if k ≤ b. Otherwise ε = 5 / 2^(b + 4). In particular the hand version loses at most 5/32 and the larger certificate at most 5/256. For k = 0 use the stronger integral conclusion on page 1. The requests need only sizes 1, 2, 4, …, D, 2D and 3D, in this order. The result is a lower bound for the full game because that game permits these inputs.')
table([['Maximum h','Using powers alone¹','Hand lower bound','With larger certificate'],['3','3/2','7/4','7/4'],['6–7','2','9/4','9/4'],['12–15','5/2','83/32','11/4'],['24–31','3','99/32','13/4'],['48–63','7/2','115/32','15/4'],['3D to 4D − 1, k ≥ 5','k/2 + 3/2','k/2 + 51/32','k/2 + 443/256']],[130,125,123,142],19.5,9.95)
p('¹ Leading coefficients as M grows for fixed h. The powers-only benchmark takes the largest power of two that fits, using Robson (1974). The larger certificate improves this benchmark by at least 59/256 on every indicated band. The leading logarithmic coefficient as h grows is unchanged.',10.55,14.2)
sec('Start with Robson’s nested grids')
p('Fix a successful deterministic allocator on H positions. At level i use grid spacing d = 2ⁱ, initially all positions. Fill with size d until live volume Vᵢ lies in [M − d + 1, M]. Each live block contains exactly one grid point. To move up, keep either the odd or even grid points, by a fair independent coin, and free all blocks missing them. New length 2d blocks each contain exactly one new grid point.')
p('Let qᵢ be live count after filling and Oᵢ = d qᵢ − Vᵢ. New blocks add zero to O. Since each old block survives with probability one half, conditional mean next O is Oᵢ + Vᵢ/2. Starting at zero and summing gives E Oₖ ≥ (kM − D + 1 + k)/2. The coins only average legal adversarial branches. Every successful width must handle all of them.',10.95,14.65,0)
end()

start(11,'11    /    Larger sizes     •     Weighted lemma','An occupied marker can cost less than one')
p('On the final grid every old block is represented by one occupied position. Its cost is its true length divided by D. A new block of length 2D or 3D hits two or three consecutive grid positions. Ignoring all other collisions only makes the allocator stronger. The weighted version of page 3 is what lets this projection preserve the earlier fragmentation.')
sec('Weighted survivor lemma')
p('Let the grid contain q occupied markers with costs from {0, 1/s, 2/s, 4/s, …, 1}, for s = 2 or 16. Their total cost is V. An empty marker differs from a zero-cost occupied one. For a retained subset S and disjoint pairs P let L be the cost of S plus twice the pair count. Define W* by maximizing, over further deletions, the sum of gap remainders plus 1 − c for each surviving marker of cost c. Pairs have cost two and no bonus.')
eq('There exists S such that every P satisfies  4W* − L ≥ 4q − 2V.',11.85)
p('For unit costs this is exactly the lemma on page 3. Here are all the recurrences needed to check the extension. Multiply every quantity by s. An occupied input has integer scaled cost C. Write e = 4s − 2C for the input charge, or e = 0 at an empty input. At a block of length t and scaled cost F, use the following map with cyclic indices.')
eq('R(j) = max{a(j + t), s(j + t) − F},     w = R(0),     a′ = R − w',11.65)
p('Indeed, keeping the block yields j empty positions and bonus t − F/s. For a hole use R(j) = a(j + 1), F = 0. Start at (0,s,2s). The scaled transition score is 4w − F − e. A retained input forces a unit with F = C. An unretained input takes the minimum over a hole and a pair with F = 2s. Charge a pair in full, then process its pending position at score −e. A retained position cannot discharge a pending pair.')
sec('Induction for every input length')
p('A family is valid on a suffix when each of its rows is realized as a simultaneous lower bound for all incoming states by one retention choice. For each target row the transition table specifies a source row and a sign. Apply the preceding recurrence and check componentwise domination of the target. An impossible continuation has value +∞. This preserves validity. If the initial clear column has a nonnegative entry in every family, the desired S exists at the left boundary.')
p('For example, in the half-cost table start from its empty-suffix lower row G1, and prepend a cost-one marker. In clear shape (0,2,4), retaining this marker gives scaled increment 2, scaled cost 2 and charge 4. The new shape is (0,2,2), where G1 has value zero. Hence this entry is 8 − 2 − 4 = 2, the first entry of M1. The unretained choice gives the alternative M2.',10.75,14.1,6)
p('Page 12 prints the complete s = 2 induction in compact form. For s = 16, the identical test uses the supplied data. Neither case assumes that the allocator must actually be able to realize every grid packing.',10.7,14.15,0,gray)
end()
start(12,'12    /    Larger sizes     •     Hand tables for s = 2','The half-cost case in full')
p('Omit the first coordinate 0. In order, the 21 clear shapes are the pairs below. Pending shapes in order are (−2,0), (−1,1), (0,2), (1,3), (2,4). Substitution on page 11 gives closure.',10.75,14.1,4)
shape2=[(2,4),(2,-2),(-2,0),(2,3),(2,2),(-4,-2),(1,3),(0,2),(1,-2),(-1,1),(1,2),(0,-2),(2,-1),(2,0),(-3,-1),(2,1),(1,-1),(-3,-2),(-2,-2),(-1,-2),(-2,-1)]
for ss in [shape2[:11],shape2[11:]]:
 label(W/2,Y+10,'     '.join(('(%s,%s)'%(num(a),num(b)))for a,b in ss),'D',9.95,green,'center');Y+=14
Y+=6
p('Each row gives its initial score r and 26 digits in clear then pending order. Digit d stands for <b>r + 4 − 4d</b>. For example the first digit 1 always means r. Start with family G. Its single row has all clear entries ≤ 0. Every family has at least one r ≥ 0.',10.7,14,5)
s2=json.loads(Path('weighted2.json').read_text())
assert s2['seed']==[6,[0]]
abc='ABCDEFGHIJKLMNO'
lines=[]
for i,group in enumerate(s2['families']):
 for j,v in enumerate(group,1):
  assert all((v[0]-x)%4==0 for x in v)
  st0=''.join(str(1+(v[0]-x)//4)for x in v)
  assert len(st0)==26
  lines.append([abc[i]+str(j),num(v[0]),st0[:7]+'  '+st0[7:14]+'  '+st0[14:21]+'   '+st0[21:]])
lines.append(['','',''])
table([['Row','r','Clear digits   /   pending']*2]+[x+y for x,y in zip(lines[:14],lines[14:])],[34,28,198]*2,13.85,9.1)
p('For each input the letter names the new family. The following signed source row numbers produce its rows in order. For example G on cost 1 gives M1 from G1+ and M2 from G1−. As on page 3 take the minimum only for the unretained choice. The scaled costs for the last three columns are 0, 1 and 2.',10.6,13.8,5)
rows=[['Old','Empty','Cost 0','Cost 1/2','Cost 1']]
for i,edges in enumerate(s2['edges']):
 line0=[abc[i]]
 for h,(k,ids) in enumerate(edges):
  line0.append(abc[k]+'   '+' '.join(str(1+(a//2 if h else a))+('+' if h and a%2 else '−')for a in ids))
 rows.append(line0)
table(rows,[52]+[117]*4,13.9,9.4)
end()

start(13,'13    /    Larger sizes     •     Completing the proof','From marker costs to physical width')
sec('Precision and the two error terms')
p('Put s = 2ᵇ. If k ≤ b every cost is exact. Otherwise round the costs 1/(2s) up to 1/s and all smaller costs down to zero. Let A be the physical volume rounded up, B the volume rounded down. The total error upward is A and the total error downward is B. Write Vₖ for true old volume. Then the weighted lemma starts at V = (Vₖ + A − B)/D.')
p('Keep the S chosen by the lemma, then fill with physical pairs of size 2D. Their projected placements form an admissible P. Its total rounded load with S satisfies DL ≥ M − 2D + 1 − B. Delete to attain W* for the rounded costs. Evaluating those same deletions at true costs yields waste at least W* − B/D. Both conclusions are valid even if a rounded marker has zero cost.')
p('Finally fill with size 3D. Let G be the number of grid points on the board. Each survivor consumes its projected length in markers and contributes its true physical volume divided by D to the load. Their difference is exactly the bonus used on page 11. Unused markers include at least every gap remainder. Hence')
eq('DG ≥ M − 3D + 1 + DW* − B ≥ M − 3D + 1 + Dqₖ − DV/2 + DL/4 − B.',10.85)
p('Insert the bounds for V,L and use Dqₖ = Oₖ + Vₖ, Vₖ ≥ M − D + 1. We obtain DG ≥ 7M/4 + Oₖ − 4D + 7/4 − A/2 − 3B/4. Every address is on the final grid with probability 1/D, so E[DG] = H exactly. The estimate for E Oₖ on page 10 gives the finite constant in Theorem 3.')
sec('Bounding the loss independently of k')
p('For k &gt; b consider level t = k − b − 1. Its new blocks eventually contribute to A, and older ones to B. Let X,Y be their respective volumes immediately after that fill. Then X + Y ≤ M and E Y ≤ M/2 by the preceding thinning, also true at t = 0. Each such block survives the next b + 1 thinnings with probability 2 to the power −(b + 1). Thus the expected loss is at most (M/2 + M/8)/2^(b + 1), as claimed. This completes the proof.')
sec('What depends on software')
p('The s = 16 certificate contains 825 families, 4,380 rows and 5,775 column transitions on 414 clear and 33 pending shapes. The checker regenerates the shapes, verifies every row inequality from the stored source indices, checks the empty suffix and tests every initial column. A finite lower value replaces infinity only at impossible continuations. The search procedure is unnecessary to verify the file. Theorems 1–2 and Theorem 3 for b = 1 are independent of this large certificate.',10.7,14.2,0)
p('A separate implementation checked 15,295 source-to-target row comparisons at scale 16. For the small table it checked 102. The main three-size construction was also tested on 143,555 plans, including every unit subset through M = 16. These tests supplement the inductions. None of these arguments has been formally checked in Lean.',10.6,14,0,gray)
end()

start(14,'14    /    Literature     •     Attribution','What the historical sources establish')
p('<b>Proposed priority statement.</b> To the best of our knowledge, this is the first sharp 7/4 asymptotic bound for the three-stage game defined on page 1. For arbitrary order the bounds improve both endpoints of the reported [5/3, 23/12] interval to [7/4, 9/5]. We found no prior instance of the weighted survivor inequality or of the resulting improvement on the bands 3 · 2ᵏ through 4 · 2ᵏ − 1.',11.35,15.65,9)
sec('The original question and its age')
ref('<b>J. M. Robson (1971).</b> An Estimate of the Store Size Necessary for Dynamic Storage Allocation. JACM 18, 416–423, §1–3 and reference 1. Defines the attacker–defender game, solves maximum size two and establishes existence of a limiting factor for fixed maximum size. The paper records receipt in November 1969 and credits R. L. Graham, Bounds for dynamic storage allocation strategies, unpublished. This establishes a 55-year published lineage as of 2026. It does not date the exact restriction introduced here.','https://doi.org/10.1145/321650.321658')
ref('<b>P. R. Wilson, M. S. Johnstone, M. Neely and D. Boles (1995).</b> Dynamic Storage Allocation: A Survey and Critical Review. Its historical discussion records Graham’s Bell Labs report and mentions possible earlier motivation from a McIlroy memo. Neither private document was recovered. The survey also points to GGU72, which needs separate inspection.','https://www.cs.hmc.edu/~oneill/gc-library/Wilson-Alloc-Survey-1995.pdf')
ref('<b>M. R. Garey, R. L. Graham and J. D. Ullman (1972).</b> Worst-case analysis of memory allocation algorithms. STOC, 143–150. Despite a matching title, the actual model in the abstract is list bin packing. Minimizing the number of bins does not capture live blocks, selective freeing and contiguous gaps on one board.','https://doi.org/10.1145/800152.804907')
ref('<b>J. M. Robson (1974).</b> Bounds for Some Functions Concerning Dynamic Storage Allocation. JACM 21, 491–499. Result 1 gives M(1 + ½ log₂ n) − n + 1 when requests are powers of two up to n and n divides M. It yields a lower bound for arbitrary sizes. The nested grids on page 10 come from this work. Our extension changes the last stages and charges the true volumes of their surviving blockers.','https://doi.org/10.1145/321832.321846')
ref('<b>K. K. Shen and J. L. Peterson (1974).</b> A Weighted Buddy Method for Dynamic Storage Allocation. CACM 17, 558–562, with 1975 correction. Powers of two and three times powers of two were already used together. Their method and simulation comparisons establish precedent for the size classes. Theorem 3 quantifies a worst case over every placement policy, including policies without buddy alignment.','https://jklp.org/profession/papers/wbuddy/paper.html')
ref('<b>J. M. Robson (1977).</b> Worst case fragmentation of first fit and best fit storage allocation strategies. The Computer Journal 20, 242–244. The worst case of a specified strategy can exceed the worst case achieved by a policy chosen optimally. Here the lower bound applies to every policy.','https://doi.org/10.1093/comjnl/20.3.242')
end()

start(15,'15    /    Literature     •     Numerical comparison','Which result is directly comparable?')
ref('<b>S. C. Li, H. W. Leong and S. K. Quek (2004).</b> New Approximation Algorithms for Some Dynamic Storage Allocation Problems. COCOON, 339–348. Section 2, Theorem 3(b) reports 5/3 ≤ N(3) ≤ 23/12 for online allocation. Theorem 7 concerns an offline factor of 1.7. The online summary is less explicit about departure information than the game on page 1. Both reported endpoints can be obtained in our model by the arguments below.','https://doi.org/10.1007/978-3-540-27798-9_37')
p('<b>Model check.</b> Keep a most populated address class modulo three among M units. Its t ≥ M/3 survivors force ⌈H/3⌉ ≥ t + ⌊(M − t)/3⌋, giving 5M/3 − O(1). Conversely, for M divisible by 36 combine M/6 six-position cells allowing every start, M/4 three-position cells allowing only pairs and triples from the first position, and M/18 dedicated triples. The minimum local volumes blocking each size are at least (6,3,2), (0,2,2) and (0,0,3), since disjoint test intervals must all be hit. They sum to at least M for every size, at width 23M/12. Rounding adds a constant.',10.65,14.05,7)
ref('<b>M. G. Luby, J. Naor and A. Orda (1996).</b> Tight Bounds for Dynamic Storage Allocation. SIAM J. Discrete Math. 9, 155–166. The 2004 paper cites Knuth, Robson and a bibliographically inconsistent [LuNO74] together. The matching SIAM record concerns competitive analysis including first fit. It cannot by itself establish who first derived each endpoint. We credit the 2004 paper with reporting them.','https://doi.org/10.1137/S089548019325647X')
ref('<b>J. Naor, A. Orda and Y. Petruschka (2000).</b> Dynamic storage allocation with known durations. Discrete Applied Mathematics 100, 203–213. Revealing durations at arrival changes the information available before the adversary selects survivors.','https://doi.org/10.1016/S0166-218X(99)00175-4')
ref('<b>A. L. Buchsbaum et al. (2004).</b> OPT Versus LOAD in Dynamic Storage Allocation. SIAM J. Comput. 33. Their asymptotic offline estimate at small maximum size relative to load differs from the exact offline equality for every staged trace on page 8.','https://doi.org/10.1137/S0097539703423941')
ref('<b>M. A. Bender et al. (2026 preprint).</b> Tight Bounds for Memory Allocation With and Without Request Fragmentation. The analysis includes growing size ranges, randomized policies and aggregate splitting. It addresses a different asymptotic regime from the fixed-three optimum.','https://arxiv.org/abs/2608.28462')
ref('<b>SQLite, Dynamic Memory Allocation, §4.</b> Documents how Robson-style bounds guide provisioning of a power-of-two heap. The present staged guarantee needs its own placement and lifetime constraints. It gives no direct reduction of an SQLite or Linux heap.','https://www.sqlite.org/malloc.html')
p('<b>Scope of search, 17 December 2026.</b> Checked citation trails, primary texts, abstracts and indexes for the game, small sizes, the fractions above, ordered batches, weighted buddies and online fragmentation. Unpublished work, textbook exercises and unindexed variants may remain. Priority is provisional. The results have not undergone peer review.',10.3,13.5,0,gray)
end()


import fixed as fx
import arbitrary as ar
start(16,'16    /    Arbitrary order     •     Fixed allowed starts','The cost of allowing any free start')
p('<b>Theorem 4.</b> Fix the permitted starting addresses for each of the three sizes in advance. Require safety under every choice among the unoccupied permitted intervals. For every positive M the minimum width is as follows.')
eq('F(M) = ⌈(11M − 14)/6⌉,     except F(1) = 1 and F(4) = 6.',12.2)
p('At each address record the allowed lengths by bits of values 1, 2 and 4. For k = 1, 2, 3 write d(k) for the minimum volume of disjoint allowed blocks hitting every allowed k-interval. Thus d(1) is the number of unit starts. Safety is equivalent to d(k) ≥ M − k + 1 for all k. Indeed a cheaper blocking family can be allocated in any order and followed by a failed request. Conversely every failure exhibits a blocking family.')
sec('The inequality behind the lower bound')
eq('3 d(1) + 2 d(2) + 6 d(3) ≤ 6H',13)
p('For k = 2 and 3 separately, process a suffix from right to left. Record minimum additional cost to hit its k-targets. Index 0 has no prior constraint. Indices 1 and 2 mean that many positions are already covered by an earlier block. Indices D1 to D(k − 1) require a hit within the first one to k − 1 positions, respectively, to meet an earlier target. At the empty word the first three costs are zero and deadlines cost infinity. A valid word never actually needs a block extending beyond the right edge.')
p('Let v be one such vector. Prepend digit a. Compute z = min of b + v[b − 1] over its permitted lengths b, or infinity if none. The new busy entries are v[0],v[1]. In the other entries take the minimum of z and the cost of skipping. Deadline D1 cannot skip. Otherwise shorten any incoming deadline by one. If a permits k, also impose deadline D(k − 1). Use the earliest resulting deadline in v, or v[0] if none. This is exhaustive since a block at the first site hits all outstanding targets.')
p('Once the inequality is proved, substituting the three required thresholds gives 6H ≥ 3M + 2(M − 1) + 6(M − 2) = 11M − 14. Rounding up gives the stated lower bound. Requiring every choice to be safe is essential for this implication. A deterministic policy can avoid ever reaching a cheap blocking family.')
sec('The exception at four')
p('Width five would have at least four unit starts. Its middle site must be unmarked because it hits every triple, and d(3) ≥ 2. Units at the second and fourth sites would then hit all pairs, contradicting d(2) ≥ 3. Smaller widths cannot help since unused positions may always be appended. The case M = 1 is immediate. Page 18 supplies the other direction.')
end()

start(17,'17    /    Arbitrary order     •     Fixed allowed starts','A 31-row induction for every width')
p('Represent the lower bound on 6H − 3d(1) less twice the pair cost at state i and six times the triple cost at state j by D − 2s[i] − 6t[j]. First entries of s,t are zero and omitted. For a new digit, apply page 16 to s,t. Subtract the respective first entries x,y throughout to normalize. Add 6 − 3[a odd] − 2x − 6y to D. This transformation preserves lower bounds since each minimum cost becomes a maximum after negation and the two choices are independent.',10.7,14,5)
p('Use the indicated successor row (E,u,v). Check D − E ≥ 2 max(s − u) + 6 max(t − v) after the update. Ignore coordinates where the subtracted entry is infinite, shown by *. This gives componentwise domination. For the last two digits 00, 01, 10, 11, 20, 21, 30, 31 start in rows 0, 2, 2, 3, 1, 4, 3, 5 respectively by the empty-word recurrence. These are all legal endings. Widths 0 and 1 are immediate. All D are nonnegative, proving the inequality at i = j = 0.',10.7,14,7)
rows=[['ID','D','Pair s','Triple t']+list('01234567')]
for i,((s,t),d,v) in enumerate(fx.finish()):
 rows.append([str(i),str(d),vec(s[1:]).replace('inf','*'),vec(t[1:]).replace('inf','*')]+list(map(str,v)))
table(rows,[40,33,80,95]+[34]*8,13.8,9.3)
end()

start(18,'18    /    Arbitrary order     •     Fixed allowed starts','Attaining every finite optimum')
p('Each row defines a cell. For each size separately, assign weights to permitted targets in increasing start order. Unit weights are all one. For every allowed blocker, the total weight of intersected targets is at most its length, by inspection of the words. Thus the weight totals certify the stated lower bounds on d. For example I permits pairs at 0 and 3, with weights 2 and 1. Its triples at 0 and 2 have the same weights. A blocker meeting both triples must pay at least three.',10.9,14.5,7)
# For a pair at a triple intersection, I permits no pair crossing that intersection.
t,layouts=fx.layouts()
codes={word:chr(65+i)for i,word in enumerate(fx.words)}
rows=[['ID','Allowed starts','Pair weights','Triple weights','Thresholds']]
for w,a,b in zip(fx.words,fx.pairweights,fx.tripleweights):
 rows.append([codes[w],w,a or '—',b or '—',vec(t[w])])
table(rows,[47,162,111,104,96],15.5,9.75)
p('Concatenate cells without cross-boundary starts. Thresholds add. In each row below sum the three columns of thresholds to get at least (M, M − 1, M − 2). Widths are the sum of word lengths. The final group adds 18 to each threshold and 33 to width, preserving the ceiling formula for M above 22.',10.8,14.3,6)
rlist=[[str(i) if i<23 else '+18',''.join(codes[w]for w in r),str(sum(map(len,r)))]for i,r in enumerate(layouts,1)]+[['','','']]
rows=[['M','Cells','H']*3]+[rlist[i]+rlist[i+8]+rlist[i+16]for i in range(8)]
table(rows,[40,95,38]*3,17.2,10.05)
p('Consequently the fixed-start leading factor is 11/6. The next construction reduces it to 9/5 by forbidding specific combinations of otherwise permitted starts. Its advantage is at least M/30 − O(1) positions over any rule subject to the universal choice requirement.',10.65,14,0)
end()
start(19,'19    /    Arbitrary order     •     Adaptive starts','A 17-position cell for the 9/5 bound')
p('<b>Theorem 5.</b> For arbitrary request order and known budget M, width ⌊9M/5⌋ suffices. We give a hand check of the 17-position policy, replacing the earlier enumeration of 114,836 packings. A cell accepts a unit, pair or triple whenever its volume is below 10, 10 or 9 respectively. All blocks are disjoint. Write U, P, T followed by a zero-based starting address. These are the only allowed starts.',10.95,14.5,6)
table([['Size','Starting positions']]+[[k,vec([i for i,n,z0 in ar.slots if n==b])]for b,k in enumerate(['U','P','T'],1)],[76,444],17.5,10.3)
p('Additionally, no row of the following list may be fully present. Deletions automatically preserve both conditions. On arrival choose any allowed disjoint insertion preserving them. To prove availability, suppose instead that a size cannot be inserted below its threshold.',10.95,14.5,6)
rlist=[[str(i),ar.name(f)]for i,f in enumerate(ar.forbidden,1)]+[['','']]
table([['ID','Forbidden set']*2]+[rlist[i]+rlist[i+14]for i in range(14)],[43,217]*2,16.8,9.95)
sec('A common way to check failure')
p('A target is any allowed start of the requested size with its interval. Every target not met by a live block must complete some forbidden set if inserted. Call these unmet targets Z and choose one witnessing row for each. The same row cannot witness two distinct targets, because all its other members must be live. Let S be the union of the chosen rows after removing their respective missing targets.')
p('Thus S must be disjoint, contain no forbidden set, miss every interval in Z and fit below the threshold. Every target outside Z that S misses must be hit by further live blocks. These necessary conditions reduce all cases to short tables. No assumption about the order of earlier operations is needed.',10.9,14.4,0)
end()
start(20,'20    /    Arbitrary order     •     Units and pairs','Paying for the unmet targets')
sec('Units below volume ten')
p('Of the ten unit starts, the occupied ones each cost a position. Charge each missing one to the live block indicated by its witness row below. The capacity of a charged block is the number of its positions outside the ten unit starts. The groups partition all 27 rows.',10.85,14.25,6)
g=[]
for block,ids in ar.groups.items():
 zz=next(z for z in ar.op if ar.op[z]==block)
 msk=sum(z for i,n,z in ar.slots if n==1)
 g.append([block,vec(ids),str(ar.cost[zz]-(ar.O[zz]&msk).bit_count())])
table([['Block','Rows','Capacity']*2]+[g[i]+g[i+5]for i in range(5)],[55,142,63]*2,16.5,9.5)
p('To check a group of capacity c, take c + 1 rows. Their nonunit blocks must be disjoint and avoid all their unit sites. Each row needs a private unit absent from all the other rows. No such selection exists. For P3, row 9 covers the U7 site in row 1. For P4, row 15 has no private unit among 4, 14, 15. For T3 the same holds for row 20. In the two long groups test the 20 and 35 triples respectively by these same two tests. Thus ten positions are required.',10.7,14,5)
sec('Pairs below volume ten')
p('For the targets still needing hits, charge 2 each for P1 and P14, 1 each for P3 and P4. Among P6 through P12 charge 1 for a largest set with no consecutive indices, taking the leftmost available repeatedly and skipping its neighbor. By inspection of the starts on page 19, a block meets weight at most its own length. Add this weight to the volume of S.',10.75,14.15,6)
p('The table lists all possible sets Z by pair indices, with the number of witness choices and the minimum sum. Start with the empty choice. For each new index in increasing order try the rows containing it. Keep a choice exactly when S passes the four tests on page 19. A failed test persists on extending the choice.',10.7,14,5)
vals=sorted(ar.pair().items(),key=lambda x:(len(x[0].split()),[int(a[1:])for a in x[0].split()]))
tmp=[[n.replace('P','').replace(' ',', ') or 'empty',str(len(rr)),str(min(t for t,v in rr))]for n,rr in vals]
table([['Unmet','Choices','Min.']*2]+[tmp[i]+tmp[i+7]for i in range(7)],[108,83,69]*2,16.2,9.85)
p('For checking the choices, the candidate rows for P1 are 11, 12, 22–27. For P3 use 1, 8, 9, 23, 24. For P4 use 4, 11, 14–17, 25–27. For P6 use 2, 3, 5, 13, 22. For P7 use 8, 9. For P14 use 3, 6, 8, 10, 11, 16, 17. The surviving triples of rows are (2, 24, 26) and (2, 24, 27).',10.55,13.7,6)
p('Only the singleton P1 or P14 with witness 11 can give nine. Each leaves P6, P9 and P12 to hit with three positions. This requires U7, one of U9 and U10, and one of U12 and U13. Together with S this contains row 14 or 15, a contradiction.',10.6,14,0)
end()

start(21,'21    /    Arbitrary order     •     Triples','Covering all triple targets for eight')
p('First suppose Z is empty. Relax disjointness and pay the length of each chosen blocker. If Tj is the first unhit target, choose a blocker hitting it. This covers consecutive remaining targets up to the last start strictly before the end of the blocker. Put c(j) equal to the cheapest cost to cover the suffix beginning at Tj, ignoring forbidden sets. Work backwards from zero on the empty suffix. Minimize the blocker length plus c at the next uncovered target.',10.9,14.5,6)
trirows,signals=ar.tri()
mt,_=ar.base(3,9)
table([['j']+[ar.op[z][1:]for z in ar.bits(mt)],['c(j)']+[str(ar.co(mt&-z))for z in ar.bits(mt)]],[52]+[36]*13,19,9.7)
p('Begin at j = 0 with budget 8. Keep exactly the blockers whose length plus the next c fits the remaining budget. The following list gives all reached cases as j/budget. Choose a listed block, subtract its length and continue. Even overlapping choices are included.',10.85,14.1,6)
vv=[[ar.op[tt&-tt][1:]+'/'+str(b),ar.name(sum(v))]for (tt,b),v in sorted(trirows.items(),key=lambda x:(int(ar.op[x[0][0]&-x[0][0]][1:]),-x[0][1]))]+[['','']]
table([['j / budget','Choices']*2]+[vv[i]+vv[i+9]for i in range(9)],[78,182]*2,17.5,10)
p('Every branch completes a forbidden row. Here are the prefixes partitioning the branches and a list of sufficient rows in each case. For example after U0 U3 P6 the remaining budget is four at T8. Any completion using U16 or P14 already contains row 2 or 3. The only other way to hit T14 within the budget is the branch U10 T13, giving row 5.',10.85,14.25,6)
pref=['U0 U3 P3','U0 U3 P4','U0 U3 P6','U0 U3 T5','U0 U3 T6','U0 P3 U7','U0 P3 P6','U0 P3 P7','U0 T3','P1 U3','P1 P3','P1 P4','P1 T5','T1 P6']
fs=['1','4, 16','2, 3, 5','18','6, 7','1','2','8, 9','10, 19, 20, 21','22','23','11, 25, 26, 27','12','13']
table([['Prefix','Rows']*2]+[[pref[i],fs[i],pref[i+7],fs[i+7]]for i in range(7)],[125,135]*2,17.4,9.9)
p('If a true packing met all targets, selecting its members in this order would give one of these branches. Extra members cannot repair a forbidden subset. Hence Z must be nonempty.',10.7,14.2,0)
end()

start(22,'22    /    Arbitrary order     •     Completion','When a free triple is forbidden')
p('For nonempty Z repeat the witness test from page 20, now allowing total volume at most eight. The only triple members of forbidden sets occur in rows 5, 6, 7, 10, 12, 13 and 18–21. This gives ten singleton possibilities and five compatible pairs. None extends to three. Columns Z and Remaining list triple starts. The budget is eight minus the volume of S.',10.9,14.4,6)
p('In each row pick a blocker hitting the first remaining target. Require it to be disjoint from S, earlier picks and Z. Deduct its length and cross off all hit targets. Repeat while affordable. A dash means there is no completion. Otherwise every completion contains the indicated forbidden row.',10.85,14.3,6)
rows=[['Witness rows','Z','Remaining','Budget','Forbidden row']]
for v,b,t,B,f in sorted(signals,key=lambda x:(len(x[0]),x[0])):
 rows.append([vec(v),b.replace('T',''),t.replace('T',''),str(B),vec(f)or '—'])
table(rows,[110,73,147,79,111],15.7,9.8)
p('For example witness 5 leaves U0 U3 P6 U10 live and T13 untouched. Of the blocks that could hit T14, only U16 misses T13. It completes row 2. With witness 7, T4 must be hit without touching T6 or U3. Only P4 works, completing row 4. All three availability claims follow.',10.7,14.1,6)
sec('From a single cell to every budget')
p('Three cells and one dedicated triple have width 54 and combined thresholds (30,30,30). Write M = 30q + r with 1 ≤ r ≤ 30. Use q such groups and the page 18 layout for r. Its width is at most ⌊9r/5⌋, by substitution including the two exceptions. The total thresholds are at least M, M − 1, M − 2. Thus if an admissible request arrives some cell is below its threshold for that size. This proves Theorem 5.',10.85,14.3,6)
p('Without a forecast, open a group whenever the running peak exceeds the total group budget. This gives 54⌈M/30⌉ at every prefix.',10.55,13.7,6)
p('A per-size list of eligible cells and bounded local searches give constant worst-case update work after initialization in a word RAM. The earlier implementation encodes the allowed starts and the 27 forbidden sets in 28 shared 64-bit words. Per-cell state and handles are additional. The five-batch paper proves that neither endpoint of this interval is tight.',10.65,14.1,0,gray)
end()
import sys
import systems_pages
systems_pages.render(sys.modules[__name__])
C.save()
