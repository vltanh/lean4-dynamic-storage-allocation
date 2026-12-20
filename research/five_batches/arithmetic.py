from fractions import Fraction
from allocator import types
if not __debug__:raise RuntimeError("enable assertions")
k=10_000
a,b,c,h=119*k+205,33*(3*k+7),33*(8*k+16),33*(8*k+16)+11*k+20
assert (a,b,c,h)==(1190205,990231,2640528,2750548)
assert a+b+c==4820964 and b+2*c==6271287
lower=Fraction(a+b+c,h)
assert lower==Fraction(1205241,687637)>Fraction(482,275)
upper=Fraction(295,164)
for key,(n,a,b,c)in types.items():
    assert 70*a+63*b+162*c<=164*n
    if key in ['D','J','L']:assert 70*a+63*b+162*c==164*n
assert upper<Fraction(9,5) and upper>lower
assert 964*275-548*482==964 and 33*(39+62)==3333
print('Interval',lower,upper,'width',upper-lower,float(upper-lower))
