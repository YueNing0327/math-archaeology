"""Check the adjacent-demand example and the uniform angle constants exactly."""
from fractions import Fraction as F

def check(ok, label):
    if not ok: raise ArithmeticError(label)

def omega(v): return F(8,9)*(1-(1-v)**9)
a=F(89,100)
s=1-a
b=F(17,100)
d=F(3,100)
r=b-d
h=F(41,100)
width=F(3,400)
slack=1+b/s+h/r+1/h-4
low=a*omega(F(10,99))
check(low>b+s*slack/2,'half fails')
check(d*omega(r)>width,'second line needs support')
check(a*omega(s)<=b+F(9,10)*s*slack,'90% suffices')
check(d<=width+r*slack/10,'10% suffices')
check(h>=b and b>=r and d/r<=h/r-h/b,'transfer inequality')
print('half:',b+s*slack/2,'< first demand lower bound:',low)
print('PASS: overlap on a set of positive volume; a 90/10 split works there.')
p=F(9411,1000)
check(29*(1-F(10,131))/(1-1/p)+1/(p-1)>=30,'angle reserve')
print('PASS: 1/30 angle reserve threshold.')


g=F(17,19)
cap=F(39,100)
low=F(1,4)/g
length=F(3,40)
check(F(25,64)>cap and 3*F(1,4)>F(16,25),'no third active endpoint')
check(1-low/cap<F(3,10),'predecessor claim')
check((F(16,25)-F(3,8))/cap<F(7,10),'small pivot')
check(cap*g*(1-(1-F(9,80))**10)<F(1,4),'short follower')
check(1+low/length>(1+F(71,500)/(4*length))**4,'mean inequality')
check(F(1,4)+F(7,10)*F(71,500)>g*cap,'70 percent suffices')
check(19**4<2*16**4,'two components, tail')
check(F(125,714)**2<F(21,25)**19,'maximizer')
check(F(125,84)*F(21,25)-F(3,4)==F(1,2),'two extra endpoints')
print('PASS: one-quarter endpoint payment and neighbor split.')
