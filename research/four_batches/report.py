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
C=canvas.Canvas('../../docs/paper/allocation_four_batches.pdf',pagesize=(W,H),invariant=1)
C.setTitle('A second batch of pairs in online storage allocation')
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
 label(X,762,'A second batch of pairs in online storage allocation','L',9,gray)
 label(R,762,f'{page}    /    6','B',9,green,'right')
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

start(1,'01    /    Result     •     Computer-assisted proof','One extra round forces more space')
p('A second batch of length-two requests raises the lower bound for online storage allocation with block sizes 1, 2 and 3. The adversary can keep the requests in nondecreasing order. The essential freedom is to release earlier units after seeing the first pair placements.',12.1,16.6)
sec('Theorem 1   /   Four batches')
p('An allocator sees one event at a time. Blocks occupy consecutive integer positions in a fixed line of width H. They cannot move or split. Frees specify whole live blocks. The allocator knows the live-volume budget M and has no lifetime information. The adversary observes the placements. For any positive integer M, success on every such input implies')
eq('275 H  ≥  482 M − 627.                 Hence    ρ  ≥  482 / 275  ≈  1.752727.',12.2)
p('Here ρ is the limiting ratio of optimal deterministic width to M in the unrestricted game. The statement already holds for the following request order, with releases allowed only at the three batch boundaries. Each batch fills as far as the volume budget permits.')
table([['Batch','Request size','Live volume after success','Release before next batch'],['Initial units','1','M','Any units'],['First pairs','2','M − 1 or M','Any units and pairs'],['Second pairs','2','M − 1 or M','Any units and pairs'],['Final triples','3','At least M − 2','None required']],[109,87,160,164],21.8,9.85)
p('An empty batch is permitted. An inability to serve a request that fits the budget is already a loss. The proof uses a finite certificate verified by a separate checker and applies to arbitrarily large boards. It gives a linear-time adversary once its tables are loaded.')
sec('Consequences')
p('The earlier staged model fixes the surviving units throughout the pair stage. Its upper bound is ⌊7M/4⌋ + 1. At M = 929 that gives 1,626 positions. The new bound requires at least 1,627. Every completed four-batch input above has an offline placement in exactly M positions, as proved on page 2.')
p('Combining the lower bound with the earlier adaptive allocator gives <b>482/275 ≤ ρ ≤ 9/5</b>. The five-batch paper improves both bounds. The lower endpoint is sharp for the single numerical test on page 2. Determining the unrestricted ratio remains open in this work.',11.05,15.1)
p('The companion three-stage paper gives the staged upper bound on pages 4–8 and the unrestricted upper bound on pages 19–22. This supplement replaces its lower endpoint for maximum size three. No claim of publication priority is made here.',10.2,13.8,0,gray)
end()

start(2,'02    /    Reduction     •     Hand argument','The cost of refilling with pairs')
p('For a board X containing holes, units and pairs, write L(X) for its live volume. A subboard S ⊆ X keeps any subset of the blocks at the same addresses. Let E(S) consist of all extensions by disjoint pairs, including S itself. No live-volume bound is imposed in E. This enlargement makes the allocator’s minimum no larger.')
p('For a board S let D(S) be the sum of the lengths of its free gaps modulo three, reducing each length separately and including the two ends. Define three scores in succession.')
eq('W(X) = max  D(S)       over S ⊆ X')
eq('F(X) = max   min   [4 W(Y) − L(Y)]       over S ⊆ X,  Y ∈ E(S)')
eq('G(X) = max   min   [2 F(Y) − L(Y)]       over S ⊆ X,  Y ∈ E(S)')
p('Each maximum chooses one fixed survivor set before the corresponding minimum chooses the entire extension. This order is essential. In the play below each maximum may use the actual board reached, and each minimum bounds every possible allocator response.')
sec('The necessary test')
p('Write U for the initial placement of M units. Choose the first survivors attaining G(U). Fill pairs to live volume at least M − 1 to obtain Y. Choose the second survivors attaining F(Y), then refill with pairs to obtain Z of volume at least M − 1. Finally keep a subset attaining W(Z). If the triple batch succeeds, H − W(Z) ≥ M − 2 because each gap must leave its residue unused. Backward substitution gives')
eq('F(Y) ≤ 4H − 5M + 9,                     G(U) ≤ 8H − 11M + 19.                 (1)',11.8)
p('<b>Lemma 2.</b> Every binary board U of width H satisfies <b>33 G(U) ≥ 119 L(U) − 11 H</b>. Pages 3–4 prove this using an integer certificate. Combining the lemma with (1) gives 33(8H − 11M + 19) ≥ 119M − 11H, proving Theorem 1.')
sec('Offline placement in the peak')
p('Plan the board at the end of the first pair batch. Put all units and pairs surviving to triples flush left. Pack those surviving to the second pair batch alone flush right. Put the remaining live blocks anywhere together in the middle. The units can occupy their planned addresses from the start, since units dying before the first pairs can fill all other initial positions. The second release leaves a single middle gap. Put new pairs surviving to triples at its left edge, followed by any other new pairs. The last release leaves a prefix of survivors. The triples fit in the remaining suffix.',10.85,14.8,0)
end()

start(3,'03    /    Certificate     •     Score calculation','Computing the inner score exactly')
p('Encode one hole as 0, a unit as 1 and a pair as 2. A symbol b spans max(1,b) positions. A deterministic weighted machine has an initial state, a next state and an integer increment for each symbol, and a terminal weight. Its output sums the increments and the terminal weight.')
sec('The nine states for triple waste')
p('For a processed prefix X write A(j) = W(X followed by j holes) for j = 0, 1, 2. Only j modulo three matters. Keep the normalized vector a(j) = A(j) − A(0), initially (0,1,2). On reading b, compute')
eq('r(j) = a(j+1)  if b = 0,        r(j) = max{a(j+b), j}  otherwise.')
p('The first alternative inside the maximum deletes b. The second keeps b, separating the preceding gaps from the j trailing holes. Indices of a are reduced modulo three. Replace a by r − r(0) and emit 4r(0) − b. Induction gives the output 4W(X) − L(X), and closure gives nine states.')
sec('First minimize over extra pairs, then maximize over deletions')
p('<b>Extension.</b> At a hole one can either feed 0 to the waste machine or feed 2 and mark the next position pending. Pending requires a hole, consumes that hole without a second charge and cannot accept at the end. Existing live symbols pass unchanged. Minimize the output among the possible paths.')
p('<b>Deletion.</b> Now run that minimum machine. For a live block b, either pass it through or pass b consecutive holes. Take the maximum total output. This gives F, including deletion of previously allocated pairs. The implementation uses a minimum of negated costs for this maximum.')
sec('Why the finite implementation is exact')
p('For each current state store the least cost reaching it, subtract the smallest entry and emit the amount subtracted. At termination use the minimum residual cost of a completing state. For two residual states i and j of the underlying deterministic machine, compute nonnegative bounds d(i,j) on future output differences by starting at zero and closing the following inequalities for all common symbols.')
eq('d(i,j) ≥ w(i,b) − w(j,b) + d(next(i,b), next(j,b)).',11.6)
p('With terminal costs moved to edges, induction on continuation length proves the bounds. In a minimization drop j if cost(i) + d(i,j) ≤ cost(j) and the pending flags agree. Future actions can then be matched. Reverse d for negated costs. Moving terminal weights to edges adds the next terminal weight and subtracts the current one. The initial terminal weight is zero. Merging states with equal increments and equivalent successors preserves every output.',10.55,14.05,0)
end()

start(4,'04    /    Certificate     •     Universal induction','One survivor set for every response')
p('The construction on page 3 gives 41 states after pair extension and 481 after deletion. Write i → j(b) with weight w(b) for a transition of the final machine from state i. We now minimize 33[2F(Y) − L(Y)] for a fixed first survivor set, charging 119u − 11 for each original position u in {0,1}. A newly added pair incurs its full cost at its first position.')
sec('Rows and the two moves')
p('For a binary suffix a row gives simultaneous lower bounds for that minimum minus charges from every incoming state. Each row must use one choice of survivors throughout the suffix. It has 481 clear columns v(i) and 58 pending columns v*(j), one for each distinct target of a pair. A pending pair has already been charged. An impossible completion has value +∞.')
p('Prepend bit u. Write c = 119u − 11 and e(b) = 33[2w(b) − b]. The following are the updated clear and pending entries, with transition subscripts understood from the incoming state.')
table([['Action','New clear entry at i','New pending at i'],['Drop or hole','min{e(0) + v(j(0)), e(2) + v*(j(2))} − c','v(i) − c'],['Keep, only if u = 1','e(1) + v(j(1)) − c','+∞']],[115,273,132],26,10.1)
p('If the position is free, the allocator may start a pair or leave a hole. If a pair is pending, it finishes there. A retained unit rules out that completion. The row recurrence follows directly. Both updates preserve coordinatewise order.')
sec('The three checks that prove Lemma 2')
p('<b>Base.</b> Every row in family 0 has all clear entries at most zero. Pending entries are unrestricted. Hence the empty suffix realizes all these bounds.')
p('<b>Step.</b> Each family and input bit specify a target family. For every target row the certificate supplies a source row and a single allowed action whose update dominates that entire target row. Thus if every source row is realizable, so is every target row. Different target rows may have different witnesses.')
p('<b>Readout.</b> Each family has at least one row nonnegative at the initial clear state. Starting at family 0, scan U right to left. Select such a row and trace its witnesses back to obtain the first survivors. The minimum net score is nonnegative, proving the lemma for every H.')
p('The supplied checker validates 23,656 families with 266,143 row occurrences, represented by 4,308 vectors and integer shifts. It checks 373,261 updates and 195,435,761 scalar inequalities. All stored entries are interpreted as finite integers. Only logically impossible completions receive unrestricted bounds.',10.4,14.1,0,gray)
end()

start(5,'05    /    Limitation     •     Exact periodic witnesses','The limit of the numerical test')
p('The test G(U) ≤ 8H − 11M + 19 discards the intermediate states of the allocator. We can determine exactly the asymptotic width required to pass this test alone. A binary word passes if it has M ones and satisfies the test. The least passing width divided by M tends to <b>482/275</b>.')
sec('Two periodic layouts')
p('Write B(k) for three holes followed by k consecutive units. Set A = B(2) B(5) B(4) and C = B(3) B(4) B(5) B(5) B(5). Use the exact row updates on page 4 with coefficient 1 instead of 33 and zero positional charges. Start with one row of zero clear entries and infinite pending entries. After each bit take all allowed updates and remove dominated rows. This keeps the exact maximum at the initial coordinate because both updates preserve order.')
p('After each copy subtract the maximum initial entry from every finite coordinate and compare the full sets of rows. Equal normalized sets imply equal future increments, by translation invariance. The table reports the first repeated sets in the two cases. The repeat applies to the entire game, with no periodicity imposed on deletions or fillings.')
table([['Word','Width','Units','Copies i, j','Rows','G at i','Gain to j'],['A','20','11','4, 5','18','138','33'],['C','37','22','3, 4','12','207','67']],[72,67,67,91,63,75,85],22,10.3)
p('Consequently G(Aᵏ) = 33k + 6 for k ≥ 4 and G(Cᵏ) = 67k + 6 for k ≥ 3. Superscripts denote concatenation.')
sec('A layout passing the test at the lower endpoint')
p('W is subadditive under concatenation since combining two adjacent gaps can only decrease the sum of residues. F and G inherit this property successively. For any chosen survivor set, restricting the minimizing player to extensions that do not cross the join gives an upper bound by the sum of the two separate scores. Maximizing over the survivors preserves that bound.')
p('For n ≥ 1 concatenate 13n copies of A and 6n copies of C. The board has H = 482n and M = 275n. Direct substitution gives')
eq('831n  ≤  G(U)  ≤  831n + 12  ≤  8H − 11M + 19  =  831n + 19.',11.6)
p('The first inequality uses Lemma 2. Other budgets require only a bounded tail of at most 274 units and, if needed, a bounded number of empty triples of positions. A completely empty board of width divisible by three has G ≤ 0, by choosing no extra pairs twice. This proves sharpness for the test. A passing board supplies no guarantee of a viable online response. Further improvement must use more information than (1) alone.',10.7,14.6,0)
end()

start(6,'06    /    Extensions     •     Hand arguments','Other capacity guarantees')
sec('Different guarantees for different request sizes')
p('Suppose an arena of width H is promised to serve a unit whenever the current live volume is below a, a pair below b, and a triple below c. These are integer thresholds checked before the request. As usual, any whole block can be freed. Such guarantees are useful for combining independently managed regions.')
p('The first batch now inserts a units. Each pair batch ends with volume at least b, including the case when a batch starts above its threshold. The final volume is at least c. The same argument as on page 2 gives W(Z) ≤ H − c, then F(Y) ≤ 4(H − c) − b and G(U) ≤ 8(H − c) − 3b. Hence')
eq('119 a + 99 b + 264 c  ≤  275 H.',14)
p('For budget M ≥ 3 substitute (a,b,c) = (M,M − 1,M − 2). This also rules out an asymptotic factor of 7/4 for every combination of regions meeting additive thresholds. For M below 3 the main bound follows directly from H ≥ M.')
sec('Why the unrestricted limit exists')
p('Let D(m) be the minimum width for the three equal thresholds m. Separate regions with thresholds m and n give D(m+n) ≤ D(m)+D(n). If the global volume is below m+n, at least one region is below its own threshold. Each free returns to its original region. Thus D(m)/m converges to its infimum by subadditivity.')
p('Writing N(M) for ordinary optimal width, D(M−2) ≤ N(M) ≤ D(M) for M ≥ 3. The first inequality follows because any legal request under equal thresholds M−2 finishes at volume at most M. For the second, every ordinary arrival starts below M. These comparisons give the same limit ρ.')
sec('Scaling and real addresses')
p('The obstruction also applies to block lengths q, 2q and 3q for any q &gt; 0 with budget qM, even if arbitrary real starting addresses are allowed. Divide coordinates by q and round every starting address down. For an integer length k, x + k ≤ y implies ⌊x⌋ + k ≤ ⌊y⌋. Thus the projected board has width ⌊H/q⌋ and all placements remain disjoint. A deletion in the projected game names the corresponding original block.')
sec('Replay at M = 929')
p('In demo.py the first pair batch uses the earlier staged layout. Subsequent requests take the leftmost free interval. After the initial 929 units the adversary releases 182 units. The first 91 pairs restore the peak. It then releases 166 units and 45 pairs. A further 128 pairs restore the peak. After 247 units and 43 pairs are freed, only 81 triples fit, so the next triple fails at volume 839. The specific failure point depends on this placement policy.',10.7,14.4)
p('This proof concerns space for live data. Metadata, execution speed, cache effects and operating-system deployment are outside its scope.',10.5,14.2,0,gray)
end()
C.save()
